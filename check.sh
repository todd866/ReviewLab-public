#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 -m unittest -v test_lab test_certify
rustc --edition 2021 -D warnings --test recover.rs -o "$tmp/test"
"$tmp/test"
rustc --edition 2021 -D warnings recover.rs -o "$tmp/scan"
lean Policy.lean
printf '0 0\n8 0\n2 1\n\n-2 7\n-2 7\n' > "$tmp/data"
lean --run Recovery.lean < "$tmp/data" > "$tmp/lean"
"$tmp/scan" < "$tmp/data" | awk '{print $1,$6}' > "$tmp/rust"
printf '8 1\n0 0\n' > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/lean"
diff -u "$tmp/lean" "$tmp/rust"
echo 'Lean and Rust agree on both examples.'
