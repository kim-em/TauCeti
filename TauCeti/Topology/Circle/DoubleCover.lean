/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Degree
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# Monodromy of the double cover of the circle

The squaring map $`z \mapsto z^2` is a double cover of the circle
({name}`Circle.isQuotientCoveringMap_npow`). Lifting the loop $`t \mapsto \exp(2\pi i t)` through it
from a sheet $`z` traces the half turn $`t \mapsto z \exp(\pi i t)`, which ends at $`-z`. So the
generator of $`\pi_1(S^1)` exchanges the two sheets $`\pm1` of the fibre over $`1`
({forward}`Circle.coe_monodromy_sq_expLoop`).

## Main results

* {forward}`Circle.coe_monodromy_sq_expLoop`: the monodromy of $`z \mapsto z^2` along
  {forward_lean (ns := Circle)}`expLoop` sends $`z` to $`-z`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.3.
-/

public section

namespace Circle

open Real

/-- *For the double cover of the circle, the generator of $`\pi_1(S^1)` exchanges the sheets*:
lifting the loop $`t \mapsto \exp(2\pi i t)` through $`z \mapsto z^2` from the sheet {lean}`z`
traces the half turn $`t \mapsto z \exp(\pi i t)`, which ends at $`-z`. -/
theorem coe_monodromy_sq_expLoop (z : Circle) (hz : z ^ 2 = 1) :
    ((isQuotientCoveringMap_npow 2).isCoveringMap.monodromy (.mk expLoop) ⟨z, hz⟩ : Circle) =
      -z := by
  have hΓ : (fun w : Circle ↦ w ^ 2) ∘
      (⟨fun t : unitInterval ↦ z * exp (π * t), by fun_prop⟩ : C(unitInterval, Circle)) =
        expLoop := by
    funext t
    rw [Function.comp_apply, ContinuousMap.coe_mk, mul_pow, hz, _root_.one_mul, expLoop_apply,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [(isQuotientCoveringMap_npow 2).isCoveringMap.monodromy_eq_apply_one hΓ (by simp)]
  simp [exp_pi]

end Circle
