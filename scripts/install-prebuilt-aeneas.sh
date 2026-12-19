#!/usr/bin/env bash
# Install a prebuilt Aeneas bundle (made by make-prebuilt-aeneas.sh) for djinn.
#
#   scripts/install-prebuilt-aeneas.sh [BUNDLE.tar.gz [DEST]]
#
# Without a bundle, downloads the one for this machine from the newest
# GitHub release that has one. DEST defaults to tools/aeneas in this checkout, where the
# examples look. Needs rustup; installs elan if it is missing. Afterwards,
# nothing has to be compiled: the script installs Charon's pinned nightly,
# fetches Mathlib from its cache and sets up djinn's shared Lean package cache.
set -euo pipefail

REPO=shenniger/rust-djinn
checkout=$(cd "$(dirname "$0")/.." && pwd)
dest=${2:-$checkout/tools/aeneas}

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) here=macos-arm64 ;; Darwin-x86_64) here=macos-x86_64 ;;
    Linux-x86_64) here=linux-x86_64 ;; Linux-aarch64) here=linux-arm64 ;; *) here=unknown ;;
esac

say() { printf '\n== %s\n' "$*"; }

command -v rustup >/dev/null || { echo "rustup is missing: install it from https://rustup.rs first" >&2; exit 1; }

if [ -n "${1:-}" ]; then
    bundle=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    say "downloading the bundle for $here from the newest release that has one"
    # All releases, newest first (prereleases included, which /releases/latest skips).
    releases=$(curl -sSfL "https://api.github.com/repos/$REPO/releases?per_page=50") || {
        echo "could not list the releases of $REPO; check your network, or pass a downloaded bundle" >&2
        exit 1
    }
    url=$(printf '%s\n' "$releases" \
        | sed -n 's/.*"browser_download_url": *"\([^"]*-'"$here"'\.tar\.gz\)".*/\1/p' | head -1)
    if [ -z "$url" ]; then
        echo "no release of $REPO has a bundle for $here; build from source instead" >&2
        exit 1
    fi
    echo "$url"
    downloads=$(mktemp -d)
    bundle=$downloads/$(basename "$url")
    curl -sSfL -o "$bundle" "$url"
    curl -sSfL -o "$bundle.sha256" "$url.sha256"
fi

if [ -e "$bundle.sha256" ]; then
    say "checking the bundle"
    (cd "$(dirname "$bundle")" && { command -v sha256sum >/dev/null && sha256sum -c "$(basename "$bundle").sha256" || shasum -a 256 -c "$(basename "$bundle").sha256"; })
fi

if [ -e "$dest" ]; then
    echo "$dest already exists; remove it or name another destination" >&2
    exit 1
fi
say "unpacking into $dest"
mkdir -p "$(dirname "$dest")"
tmp=$(mktemp -d "$(dirname "$dest")/.unpack.XXXXXX")
tar -C "$tmp" -xzf "$bundle"
mv "$tmp/aeneas" "$dest"
rmdir "$tmp"
# shellcheck disable=SC1091
. "$dest/PREBUILT"

[ "$platform" = "$here" ] || echo "warning: this bundle is for $platform, this machine is $here" >&2

say "installing Rust $rust (for Charon)"
rustup toolchain install "$rust" --profile minimal --component rustc-dev,llvm-tools,rust-src

if ! command -v elan >/dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
    say "installing elan (Lean's version manager)"
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH=$HOME/.elan/bin:$PATH

say "fetching Mathlib from its cache"
cd "$dest/backends/lean"
# Fetching Mathlib's dependencies from GitHub sometimes times out: retry.
for i in 1 2 3; do
    lake exe cache get && break
    [ "$i" = 3 ] && { echo "could not fetch Mathlib; check your network and run this script again" >&2; exit 1; }
    echo "retrying in 30 s"; sleep 30
done

say "checking the Aeneas Lean library (should take seconds, not minutes)"
lake build

say "setting up djinn's shared Lean package cache"
mkdir -p "$HOME/.cache/djinn"
if [ -e "$HOME/.cache/djinn/lake-packages" ] && [ -n "$(ls -A "$HOME/.cache/djinn/lake-packages" 2>/dev/null)" ]; then
    echo "$HOME/.cache/djinn/lake-packages already exists; left as it is"
else
    rm -rf "$HOME/.cache/djinn/lake-packages"
    cp -R "$dest/backends/lean/.lake/packages" "$HOME/.cache/djinn/lake-packages"
fi

cat > "$dest/env.sh" <<EOF
export DJINN_CHARON=$dest/charon/bin/charon
export DJINN_AENEAS=$dest/bin/aeneas
export DJINN_AENEAS_LEAN=$dest/backends/lean
EOF

say "done"
cat <<EOF
Add this line to your shell profile (~/.bashrc, ~/.zshrc, ...):

  . $dest/env.sh

Then check the installation with:

  cd $checkout/example/sort && cargo djinn verify
EOF
