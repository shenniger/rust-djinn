#!/usr/bin/env bash
# Package a built Aeneas checkout (Aeneas, Charon and the compiled Aeneas Lean
# library) as a prebuilt bundle for this platform.
#
#   scripts/make-prebuilt-aeneas.sh AENEAS_DIR [OUT_DIR]
#
# AENEAS_DIR is a checkout in which `make`, Charon's `make build` and
# `lake build` in backends/lean have run. The bundle mirrors its layout
# (bin/aeneas, charon/bin/, backends/lean), so it can be unpacked as
# `tools/aeneas` in a rust-djinn checkout, and carries the shared libraries
# Aeneas needs beyond the system's (gmp, zstd) in lib/. Mathlib is not
# included: the installer fetches it from Mathlib's own cache.
set -euo pipefail

src=$(cd "${1:?usage: $0 AENEAS_DIR [OUT_DIR]}" && pwd)
out=$(mkdir -p "${2:-.}" && cd "${2:-.}" && pwd)

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) platform=macos-arm64 ;;
    Darwin-x86_64) platform=macos-x86_64 ;;
    Linux-x86_64) platform=linux-x86_64 ;;
    Linux-aarch64) platform=linux-arm64 ;;
    *) echo "unsupported platform $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac

for f in bin/aeneas charon/bin/charon charon/bin/charon-driver backends/lean/.lake/build; do
    [ -e "$src/$f" ] || { echo "missing $src/$f: build Aeneas, Charon and the Lean library first" >&2; exit 1; }
done

# Without its precompiled AeneasMeta (built unless CI is set), the library would be rebuilt on
# the user's machine, which is what the bundle is meant to avoid.
ls "$src"/backends/lean/.lake/build/lib/libaeneas_AeneasMeta.* >/dev/null 2>&1 || {
    echo "the Aeneas Lean library has no precompiled AeneasMeta: build it with CI unset (lake build)" >&2
    exit 1
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
stage=$tmp/aeneas
mkdir -p "$stage/bin" "$stage/lib" "$stage/charon/bin" "$stage/backends"

cp "$src/bin/aeneas" "$stage/bin/"
cp "$src/charon/bin/charon" "$src/charon/bin/charon-driver" "$stage/charon/bin/"

# The Lean library: sources and compiled .olean files, without the packages
# (Mathlib and friends), which `lake exe cache get` fetches.
rsync -a --exclude .lake/packages --exclude .lake/config "$src/backends/lean" "$stage/backends/"

# Aeneas's own shared libraries (gmp, zstd), so that it runs without opam or
# a package manager's copies of them.
if [ "$platform" = "${platform#macos}" ]; then
    command -v patchelf >/dev/null || { echo "needs patchelf" >&2; exit 1; }
    for lib in $(ldd "$stage/bin/aeneas" | awk '/libgmp|libzstd/ { print $3 }'); do
        cp -L "$lib" "$stage/lib/"
    done
    # Dune's build outputs are read-only, and the Makefiles copy them as they are.
    chmod u+w "$stage/bin/aeneas" "$stage/charon/bin/charon" "$stage/charon/bin/charon-driver"
    patchelf --set-rpath '$ORIGIN/../lib' "$stage/bin/aeneas"
    # Release builds keep their debug information on Linux (about 900 MB for
    # Charon); nothing needs it.
    strip --strip-debug "$stage/bin/aeneas" "$stage/charon/bin/charon" "$stage/charon/bin/charon-driver"
else
    for lib in $(otool -L "$stage/bin/aeneas" | awk 'NR > 1 && $1 !~ /^\/(usr\/lib|System)\// { print $1 }'); do
        name=$(basename "$lib")
        cp -L "$lib" "$stage/lib/$name"
        chmod u+w "$stage/lib/$name"
        install_name_tool -id "@rpath/$name" "$stage/lib/$name"
        install_name_tool -change "$lib" "@executable_path/../lib/$name" "$stage/bin/aeneas"
        codesign -s - -f "$stage/lib/$name"
    done
    chmod u+w "$stage/bin/aeneas"
    codesign -s - -f "$stage/bin/aeneas"
fi

aeneas_commit=$(git -C "$src" rev-parse HEAD)
charon_commit=$(git -C "$src/charon" rev-parse HEAD)
rust=$(sed -n 's/^channel *= *"\(.*\)"/\1/p' "$src/charon/rust-toolchain"* | head -1)
lean=$(cat "$src/backends/lean/lean-toolchain")
cat > "$stage/PREBUILT" <<EOF
platform=$platform
aeneas=$aeneas_commit
charon=$charon_commit
rust=$rust
lean=$lean
EOF

name=djinn-aeneas-${aeneas_commit:0:8}-$platform.tar.gz
tar -C "$tmp" -czf "$out/$name" aeneas
(cd "$out" && { command -v sha256sum >/dev/null && sha256sum "$name" || shasum -a 256 "$name"; } > "$name.sha256")
echo "$out/$name"
cat "$stage/PREBUILT"
