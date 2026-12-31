// Command atg_server serves the ATG path-tree viewer (ATG.html + ATG.json)
// and the surrounding files from the research/b1b1-port directory.
//
// Usage:
//
//	go run atg_server.go
//	go run atg_server.go -addr 127.0.0.1:9000 -dir /path/to/research/b1b1-port
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"log"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"syscall"
	"time"
)

func defaultDir() string {
	// When launched with `go run atg_server.go` or built from this source,
	// prefer the directory containing this source file so the command works
	// from any working directory. Fall back to the current directory.
	if _, file, _, ok := runtime.Caller(0); ok {
		dir := filepath.Dir(file)
		if info, err := os.Stat(dir); err == nil && info.IsDir() {
			return dir
		}
	}
	return "."
}

func main() {
	addr := flag.String("addr", "127.0.0.1:8000", "listen address")
	dir := flag.String("dir", defaultDir(), "directory to serve")
	flag.Parse()

	root, err := filepath.Abs(*dir)
	if err != nil {
		log.Fatalf("resolve dir: %v", err)
	}
	info, err := os.Stat(root)
	if err != nil {
		log.Fatalf("stat dir %q: %v", root, err)
	}
	if !info.IsDir() {
		log.Fatalf("not a directory: %s", root)
	}

	mux := http.NewServeMux()
	mux.HandleFunc("/routes.json", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		_ = json.NewEncoder(w).Encode(discoverRoutes(root))
	})
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if r.URL.Path == "/" {
			http.Redirect(w, r, "/ATG.html", http.StatusFound)
			return
		}

		// Resolve the request path strictly inside root.
		rel := strings.TrimPrefix(filepath.Clean("/"+r.URL.Path), "/")
		if rel == "" || strings.HasPrefix(rel, "..") {
			http.NotFound(w, r)
			return
		}
		target := filepath.Join(root, rel)
		relCheck, err := filepath.Rel(root, target)
		if err != nil || relCheck == ".." || strings.HasPrefix(relCheck, ".."+string(filepath.Separator)) {
			http.NotFound(w, r)
			return
		}
		fileInfo, err := os.Stat(target)
		if err != nil || fileInfo.IsDir() {
			http.NotFound(w, r)
			return
		}

		// Always serve the latest HTML/JSON so edits show up on reload.
		w.Header().Set("Cache-Control", "no-store")
		http.ServeFile(w, r, target)
	})

	server := &http.Server{
		Addr:              *addr,
		Handler:           loggingMiddleware(mux),
		ReadHeaderTimeout: 5 * time.Second,
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	go func() {
		<-ctx.Done()
		shutdownCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		if err := server.Shutdown(shutdownCtx); err != nil {
			log.Printf("shutdown: %v", err)
		}
	}()

	fmt.Printf("Serving %s\n", root)
	fmt.Printf("Open http://%s/ATG.html  (Ctrl+C to stop)\n", *addr)

	if err := server.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		log.Fatalf("listen: %v", err)
	}
}

func loggingMiddleware(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		start := time.Now()
		rec := &statusRecorder{ResponseWriter: w, status: http.StatusOK}
		next.ServeHTTP(rec, r)
		log.Printf("%s %s -> %d (%s)", r.Method, r.URL.Path, rec.status, time.Since(start).Round(time.Millisecond))
	})
}

type statusRecorder struct {
	http.ResponseWriter
	status int
}

func (r *statusRecorder) WriteHeader(code int) {
	r.status = code
	r.ResponseWriter.WriteHeader(code)
}


type routeInfo struct {
	ID       string `json:"id"`
	Label    string `json:"label"`
	Subtitle string `json:"subtitle,omitempty"`
	Path     string `json:"path"`
}

type routeMeta struct {
	Meta struct {
		Title    string `json:"title"`
		Subtitle string `json:"subtitle"`
	} `json:"meta"`
}

// discoverRoutes lists ATG.json files at the repository root and in
// immediate subdirectories (e.g. Hypo-C/ATG.json).  The viewer uses this
// manifest to populate its route selector without hard-coding route names.
func discoverRoutes(root string) []routeInfo {
	candidates := []string{"ATG.json"}
	entries, err := os.ReadDir(root)
	if err == nil {
		for _, entry := range entries {
			if !entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
				continue
			}
			candidate := filepath.Join(entry.Name(), "ATG.json")
			if info, statErr := os.Stat(filepath.Join(root, candidate)); statErr == nil && !info.IsDir() {
				candidates = append(candidates, candidate)
			}
		}
	}
	routes := make([]routeInfo, 0, len(candidates))
	for _, rel := range candidates {
		if info, err := os.Stat(filepath.Join(root, rel)); err != nil || info.IsDir() {
			continue
		}
		route := routeInfo{Path: filepath.ToSlash(rel)}
		if rel == "ATG.json" {
			route.ID = "atg"
			route.Label = "ATG Path Trees"
		} else {
			base := filepath.ToSlash(filepath.Dir(rel))
			route.ID = strings.ToLower(strings.ReplaceAll(base, "/", "-"))
			route.Label = base
		}
		if data, err := os.ReadFile(filepath.Join(root, rel)); err == nil {
			var meta routeMeta
			if json.Unmarshal(data, &meta) == nil {
				if strings.TrimSpace(meta.Meta.Title) != "" {
					route.Label = meta.Meta.Title
				}
				route.Subtitle = meta.Meta.Subtitle
			}
		}
		routes = append(routes, route)
	}
	sort.SliceStable(routes, func(i, j int) bool {
		if routes[i].Path == "ATG.json" {
			return true
		}
		if routes[j].Path == "ATG.json" {
			return false
		}
		return routes[i].Path < routes[j].Path
	})
	return routes
}
