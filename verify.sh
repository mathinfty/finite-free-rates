#!/usr/bin/env bash
# Pass an absolute or relative path to a clean, pinned FiniteFreeCurves checkout.
# Full replay, including transitive dependencies: EXPORT=1 bash verify.sh /path/to/ffc /path/to/finite-free-stability
set -euo pipefail
dependency="$(cd "${2:?Pass a path to finite-free-stability as argument 2}" && pwd)"
root="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?Pass a path to the pinned FiniteFreeCurves checkout}"
upstream="$PWD"
[[ "$(git rev-parse HEAD)" = 09f98c8e56d7400042ab483dad58cda14842073f ]]
git diff --quiet HEAD -- FiniteFreeCurves ToMathlib Walsh Fujie HeltonVinnikov lean-toolchain lakefile.toml lake-manifest.json
printf 'FiniteFreeCurves %s\n' "$(git rev-parse HEAD)"
lean --version | grep 'version 4.36.0'
if [[ "${SKIP_UPSTREAM:-0}" != 1 ]]; then
  lake build FiniteFreeCurves.Outlook.Stability FiniteFreeCurves.Convolution.Permutation
fi
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
printf 'mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
libpath="$(lake env printenv LEAN_PATH)"
abs=()
IFS=: read -ra paths <<< "$libpath"
for d in "${paths[@]}"; do
  if [[ -n "$d" ]]; then abs+=("$(realpath -m "$d")"); fi
done
work="$(mktemp -d "${TMPDIR:-/tmp}/ff-rate-XXXXXXXX")"
printf 'Fresh module directory %s\n' "$work"
export LEAN_PATH="$work:$(IFS=:; echo "${abs[*]}")"
export LEAN_NUM_THREADS=1
cd "$dependency"
sha256sum -c - <<'EOT'
7eddc918fbbb02f50789ea978cc91ddd32521469e0b6761c88a379ea2f86fa96  SharpStability.lean
80d86612c61efd0f668a489ae99cf9d8b834aead801783c7822374a1581c7fa2  SharpOptimality.lean
EOT
for mod in SharpStability SharpOptimality; do
  lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
done
cd "$root"
for mod in RateLower RateUpper Rate; do
  sha256sum "$mod.lean"
  lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
done
sha256sum Statements.lean
lean -j1 -DwarningAsError=true Statements.lean
printf 'Clean elaboration complete.\n'
cd "$work"
for mod in RateLower RateUpper Rate; do
  leanchecker -v "$mod"
done
printf 'All three new modules replayed by leanchecker.\n'
if [[ -n "${LEAN4LEAN_DIR:-}" ]]; then
  checker="$LEAN4LEAN_DIR"
  [[ "$checker" = /* && -x "$checker/.lake/build/bin/lean4lean" ]]
  [[ "$(git -C "$checker" rev-parse HEAD)" = d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436 ]]
  git -C "$checker" diff --quiet HEAD
  sha256sum "$checker/.lake/build/bin/lean4lean"
  for mod in RateLower RateUpper Rate; do
    "$checker/.lake/build/bin/lean4lean" -v "$mod"
  done
  printf 'All three new modules replayed by Lean4Lean.\n'
fi
if [[ "${EXPORT:-0}" == 1 ]]; then
  pred=(HHS.Cross.row_bound HHS.Cross.effective HHS.Cross.gain HHS.RefinedPeak.trial_of_stability HHS.RefinedPeak.High.trial_upper_high HHS.finite_upper HHS.finite_upper_high HHS.remainder_greatest HHS.second_equality HHS.remainder_three_greatest HHS.third_equality HHS.rate_bound HHS.rate_equality HHS.rate_greatest)
  printf 'Exporting %s\n' "${pred[*]}"
  leanexport Rate -- "${pred[@]}" > hh.ndjson
  wc -lc hh.ndjson
  sha256sum hh.ndjson
  head -n 1 hh.ndjson
  leanchecker --from-export hh.ndjson
  nanoda_bin --help | sed -n '1p'
  nanoda_bin "$root/nanoda.json"
  printf 'Full proof closure accepted by both checkers.\n'
fi
printf 'Outputs retained in %s\n' "$work"
