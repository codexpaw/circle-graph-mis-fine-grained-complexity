#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
python3 -B cycle_reduction_check.py
python3 -B cycle_reduction_check.py --compact
(
  cd lean_proof
  if grep -nE '(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)|^[[:space:]]*(axiom|postulate)[[:space:]]' CF1399F.lean CF1399F/*.lean; then
    echo 'Bypassed proof or project-specific axiom in the Lean sources.' >&2
    exit 1
  fi
  lake build
  audit="$(lake env lean --stdin <<'LEAN'
import CF1399F
#print axioms CF1399F.Input.endpointNat_injective
#print axioms CF1399F.exact_maximum_yes
#print axioms CF1399F.exact_maximum_no
#print axioms CF1399F.numeric_decode
#print axioms CF1399F.simple_cycle_iff_split_threshold
#print axioms CF1399F.round_split_size_bound
#print axioms CF1399F.round_split_anchor_degree
#print axioms CF1399F.round_split_nonanchor_degree
#print axioms CF1399F.round_split_anchor_baseline
#print axioms CF1399F.round_split_maximal_anchor
LEAN
)"
  printf "%s\n" "$audit"
  if [ "$(printf '%s\n' "$audit" | grep -c 'depends on axioms:' || :)" -ne 10 ] ||
    printf '%s\n' "$audit" | grep 'depends on axioms:' | grep -vE '\[propext, Classical\.choice, Quot\.sound\]$'; then
    echo 'Unexpected kernel axiom audit.' >&2
    exit 1
  fi
)
