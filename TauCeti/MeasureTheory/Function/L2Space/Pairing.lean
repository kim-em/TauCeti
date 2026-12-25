/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairing with a real square-integrable function

A real datum $`f \in L^2(\nu)` and a continuous linear map $`T : W \to L^2(\nu)` give the bounded
functional $`v \mapsto \int f \cdot T(v) \, d\nu` on $`W`. This is how data enter the weak form of a
boundary value problem: an interior datum is paired through the value map of a Sobolev space, and a
boundary datum through a trace.

## Main declarations

* {forward}`MeasureTheory.Lp.pairingL`: the functional $`v \mapsto \int f \cdot T(v) \, d\nu`, with
  its evaluation {forward}`MeasureTheory.Lp.pairingL_apply` and the bound
  {forward}`MeasureTheory.Lp.norm_pairingL_le` by $`\|f\| \|T\|`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace MeasureTheory.Lp

variable {X W : Type*} [MeasurableSpace X] {ν : Measure X} [SeminormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The pairing $`v \mapsto \int f \cdot T(v) \, d\nu` of a space {lean}`W` with a real datum
$`f \in L^2(\nu)`, through a continuous linear map $`T : W \to L^2(\nu)`: the $`L^2` inner product
with {lean}`f` composed with {lean}`T`. -/
def pairingL (f : Lp ℝ 2 ν) (T : W →L[ℝ] Lp ℝ 2 ν) : StrongDual ℝ W :=
  (innerSL ℝ f).comp T

/-- The pairing of {lean}`W` with $`f \in L^2(\nu)` through {lean}`T` evaluates to
$`\int f \cdot T(v) \, d\nu`.
-/
@[simp]
theorem pairingL_apply (f : Lp ℝ 2 ν) (T : W →L[ℝ] Lp ℝ 2 ν) (v : W) :
    pairingL f T v = ∫ x, f x * T v x ∂ν := by
  simp only [pairingL, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
    RCLike.inner_apply, conj_trivial]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- The pairing of {lean}`W` with $`f \in L^2(\nu)` through {lean}`T` has norm at most
$`\|f\| \|T\|`. -/
theorem norm_pairingL_le (f : Lp ℝ 2 ν) (T : W →L[ℝ] Lp ℝ 2 ν) :
    ‖pairingL f T‖ ≤ ‖f‖ * ‖T‖ :=
  ((innerSL ℝ f).opNorm_comp_le T).trans_eq (by rw [innerSL_apply_norm])

end MeasureTheory.Lp
