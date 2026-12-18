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
	"errors"
	"flag"
	"fmt"
	"log"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"runtime"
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
