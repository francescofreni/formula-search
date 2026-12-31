#!/usr/bin/env bash
# Compile the actual IdTheory sources against PearlDoCalculus's Mathlib.
set -euo pipefail
pearl=$(realpath "${PEARL_DOCALCULUS_DIR:?Set PEARL_DOCALCULUS_DIR}")
export PEARL_DOCALCULUS_DIR=$pearl
cd "$(dirname "$0")"
root=$PWD
out=$root/.lake/pearl
mkdir -p "$out/IdTheory"
if (($# == 0)); then
    bash "$root/bridge.sh" IdTheory/Basic IdTheory/DoCalculus IdTheory/Models \
        IdTheory/Criterion IdTheory/Mixed IdTheory/Route IdTheory IdTheory/Formula \
        IdTheory/SetFormula IdTheory/SetCancel IdTheory/SetCancelTwo \
        IdTheory/SetVia IdTheory/SetJoint IdTheory/SetPart IdTheory/SetJointPart \
        IdTheory/SetMove BridgeGraph BridgeModel Bridge
    printf '%s\n' Proofs/*Shape*/Sufficient.lean | sed 's/\.lean$//' |
        xargs -P "${JOBS:-2}" -n1 bash "$root/bridge.sh"
    exit
fi
deps=$(cd "$pearl" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
ELAN_TOOLCHAIN=$(cat "$pearl/lean-toolchain")
export ELAN_TOOLCHAIN
cd "$out"
for name in "$@"; do
    mkdir -p "$(dirname "$name")"
    sed -e 's/^import Mathlib.Basic.Real.Basic$/import Mathlib.Data.Real.Basic/' \
        -e 's/\bite_eq_left\b/if_pos/g;s/\bite_eq_right\b/if_neg/g' \
        -e 's/\bdite_eq_right\b/dif_neg/g' \
        "$root/$name.lean" > "$name.lean"
    lean -o "$name.olean" "$name.lean"
    if [[ "$name" == Proofs/*/Sufficient ]]; then
        dir=$(dirname "$name")
        shape=${dir#Proofs/}
        # A shape's set and scalar files share a namespace: import separately.
        cat > "$dir/Grounded.lean" <<EOF
import Bridge
import ${name//\//.}
namespace IdTheory.Discovered.${shape#Set}
def grounded := sufficient IdTheory.Bridge.doCalculusAll
#print axioms grounded
end IdTheory.Discovered.${shape#Set}
EOF
        audit=$(lean -o "$dir/Grounded.olean" "$dir/Grounded.lean") || {
            echo "$audit" >&2
            exit 1
        }
        echo "$audit"
        grep -Fq ".grounded' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$audit"
    fi
done
