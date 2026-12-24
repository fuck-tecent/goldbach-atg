#!/usr/bin/env python3
"""DeepSeek Search & Fetch API CLI.

Implements the endpoints documented at:
https://api-docs.deepseek.com/guides/search/

API key resolution order:
  1. --api-key
  2. DEEPSEEK_API_KEY environment variable
  3. key file passed with --key-file
  4. ~/.config/deepseek/api_key
  5. .deepseek_api_key in the current directory

Examples:
  python3 deepseek_search.py search 'DeepSeek V4 release' --count 5
  python3 deepseek_search.py search 'site:github.com "split power"' --need-content --json
  python3 deepseek_search.py fetch 'https://example.com/article'
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

BASE_URL = "https://api.deepseek.com"
SEARCH_URL = f"{BASE_URL}/v1/tools/search"
FETCH_URL = f"{BASE_URL}/v1/tools/fetch"
RETRYABLE_STATUS = {408, 429, 500, 502, 503, 504}


class ToolError(RuntimeError):
    pass


def read_secret_file(path: Path) -> str | None:
    try:
        text = path.read_text(encoding="utf-8").strip()
    except OSError:
        return None
    return text or None


def resolve_api_key(cli_key: str | None, key_file: str | None) -> str:
    if cli_key and cli_key.strip():
        return cli_key.strip()

    env_key = os.environ.get("DEEPSEEK_API_KEY", "").strip()
    if env_key:
        return env_key

    candidates: list[Path] = []
    if key_file:
        candidates.append(Path(key_file).expanduser())
    candidates.extend(
        [
            Path.home() / ".config" / "deepseek" / "api_key",
            Path.cwd() / ".deepseek_api_key",
            Path(__file__).resolve().parent / ".deepseek_api_key",
        ]
    )
    for path in candidates:
        secret = read_secret_file(path)
        if secret:
            return secret

    raise ToolError(
        "No DeepSeek API key found. Set DEEPSEEK_API_KEY, pass --api-key/--key-file, "
        "or create ~/.config/deepseek/api_key."
    )


def _error_message(raw: bytes, status: int, reason: str) -> str:
    try:
        data = json.loads(raw.decode("utf-8", errors="replace"))
        err = data.get("error") if isinstance(data, dict) else None
        if isinstance(err, dict):
            message = err.get("message")
            if message:
                return f"HTTP {status}: {message}"
    except (ValueError, AttributeError):
        pass
    text = raw.decode("utf-8", errors="replace").strip()
    return f"HTTP {status}: {text or reason}"


def request_json(
    url: str,
    payload: dict[str, Any],
    api_key: str,
    *,
    timeout: float = 60.0,
    retries: int = 3,
) -> dict[str, Any]:
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "deepseek-search-tool/1.0",
    }

    last_error: str | None = None
    for attempt in range(retries + 1):
        req = urllib.request.Request(url, data=body, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read()
                data = json.loads(raw.decode("utf-8"))
                if not isinstance(data, dict):
                    raise ToolError("API returned a non-object JSON response.")
                return data
        except urllib.error.HTTPError as exc:
            raw = exc.read()
            message = _error_message(raw, exc.code, exc.reason)
            last_error = message
            if exc.code in RETRYABLE_STATUS and attempt < retries:
                retry_after = exc.headers.get("Retry-After") if exc.headers else None
                try:
                    delay = float(retry_after) if retry_after else float(2**attempt)
                except ValueError:
                    delay = float(2**attempt)
                time.sleep(max(0.0, min(delay, 30.0)))
                continue
            raise ToolError(message) from None
        except urllib.error.URLError as exc:
            last_error = f"network error: {exc.reason}"
            if attempt < retries:
                time.sleep(min(float(2**attempt), 30.0))
                continue
            raise ToolError(last_error) from None
        except TimeoutError:
            last_error = "request timed out"
            if attempt < retries:
                time.sleep(min(float(2**attempt), 30.0))
                continue
            raise ToolError(last_error) from None
        except json.JSONDecodeError as exc:
            raise ToolError(f"invalid JSON from API: {exc}") from None

    raise ToolError(last_error or "request failed")


def validate_search_args(args: argparse.Namespace) -> dict[str, Any]:
    query = " ".join(args.query).strip()
    if not query:
        raise ToolError("query must not be empty or all whitespace")
    if len(query) > 10000:
        raise ToolError("query must be at most 10000 characters")
    if not (1 <= args.count <= 50):
        raise ToolError("count must be between 1 and 50")

    payload: dict[str, Any] = {
        "query": query,
        "count": args.count,
        "need_content": bool(args.need_content),
    }
    if args.ori_question is not None:
        if not (1 <= len(args.ori_question) <= 10000) or not args.ori_question.strip():
            raise ToolError("ori_question must contain 1 to 10000 characters")
        payload["ori_question"] = args.ori_question
    if args.localization is not None:
        payload["localization"] = args.localization
    return payload


def validate_fetch_args(args: argparse.Namespace) -> dict[str, Any]:
    url = args.url.strip()
    if not url:
        raise ToolError("url must not be empty")
    if len(url) > 8192:
        raise ToolError("url must be at most 8192 characters")
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise ToolError("url must be an http or https URL with a host")
    if parsed.username or parsed.password:
        raise ToolError("url must not contain a username or password")
    return {"url": url}


def format_search_text(data: dict[str, Any], show_content: bool) -> str:
    results = data.get("results") or []
    if not results:
        return "No results."
    lines: list[str] = []
    for idx, item in enumerate(results, 1):
        title = item.get("title") or "(untitled)"
        lines.append(f"[{idx}] {title}")
        url = item.get("url")
        if url:
            lines.append(f"    URL: {url}")
        meta = []
        for label, field in (
            ("site", "site_name"),
            ("date", "date"),
            ("authority", "authority"),
            ("score", "rerank_score"),
        ):
            value = item.get(field)
            if value is not None and value != "":
                meta.append(f"{label}: {value}")
        if meta:
            lines.append("    " + " | ".join(meta))
        summary = item.get("summary") or ""
        snippet = item.get("snippet") or ""
        if summary:
            lines.append(f"    Summary: {summary}")
        elif snippet:
            lines.append(f"    Snippet: {snippet}")
        content = item.get("content") or ""
        if show_content and content:
            lines.append("    Content:")
            lines.extend("      " + line for line in content.splitlines())
        lines.append("")
    return "\n".join(lines).rstrip()


def format_fetch_text(data: dict[str, Any]) -> str:
    title = data.get("title") or "(untitled)"
    content = data.get("content") or ""
    if content:
        return f"{title}\n\n{content}"
    return title


def emit(text: str, output: str | None) -> None:
    if output:
        Path(output).write_text(text + ("\n" if not text.endswith("\n") else ""), encoding="utf-8")
    else:
        print(text)


def cmd_search(args: argparse.Namespace) -> int:
    payload = validate_search_args(args)
    api_key = resolve_api_key(args.api_key, args.key_file)
    data = request_json(SEARCH_URL, payload, api_key, timeout=args.timeout, retries=args.retries)
    if args.json:
        out = json.dumps(data, ensure_ascii=False, indent=2)
    else:
        out = format_search_text(data, show_content=args.show_content)
    emit(out, args.output)
    return 0


def cmd_fetch(args: argparse.Namespace) -> int:
    payload = validate_fetch_args(args)
    api_key = resolve_api_key(args.api_key, args.key_file)
    data = request_json(FETCH_URL, payload, api_key, timeout=args.timeout, retries=args.retries)
    if args.json:
        out = json.dumps(data, ensure_ascii=False, indent=2)
    else:
        out = format_fetch_text(data)
    emit(out, args.output)
    return 0


def add_common(p: argparse.ArgumentParser) -> None:
    p.add_argument("--api-key", help="DeepSeek API key (prefer DEEPSEEK_API_KEY env or key file)")
    p.add_argument("--key-file", help="Path to a file containing the API key")
    p.add_argument("--timeout", type=float, default=60.0, help="HTTP timeout in seconds (default: 60)")
    p.add_argument("--retries", type=int, default=3, help="Retries for 408/429/5xx/network errors (default: 3)")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Search the web with the DeepSeek Search & Fetch API.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Query operators (site:, -site:, lang:, after:, before:, quotes, exclusion) are forwarded unchanged.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_search = sub.add_parser("search", help="Search the web with POST /v1/tools/search")
    p_search.add_argument("query", nargs="+", help="Search query (supports DeepSeek query operators)")
    p_search.add_argument("--count", type=int, default=10, help="Number of results, 1-50 (default: 10)")
    p_search.add_argument("--ori-question", help="Original user question for query understanding")
    p_search.add_argument("--localization", help="Optional IP address for localized results")
    p_search.add_argument("--need-content", action="store_true", help="Request full page content in `content`")
    p_search.add_argument("--show-content", action="store_true", help="Display returned content in text output")
    p_search.add_argument("--json", action="store_true", help="Print raw JSON response")
    p_search.add_argument("--output", help="Write output to a file instead of stdout")
    add_common(p_search)
    p_search.set_defaults(func=cmd_search)

    p_fetch = sub.add_parser("fetch", help="Fetch a page as Markdown with POST /v1/tools/fetch")
    p_fetch.add_argument("url", help="HTTP(S) URL to fetch")
    p_fetch.add_argument("--json", action="store_true", help="Print raw JSON response")
    p_fetch.add_argument("--output", help="Write output to a file instead of stdout")
    add_common(p_fetch)
    p_fetch.set_defaults(func=cmd_fetch)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except ToolError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("interrupted", file=sys.stderr)
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
