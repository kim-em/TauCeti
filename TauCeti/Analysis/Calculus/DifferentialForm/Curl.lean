/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The curl of a one-form as a two-vector

On a finite-dimensional real inner product space $`V`, the exterior derivative of a one-form $`b'`
is a two-form, read as a two-vector through {name}`TauCeti.alternatingFormEquiv`. Paired with a
bivector $`u \land v`, the two-vector $`F' = -db'` is the curl of $`b'` in the plane of $`u` and
$`v`: the derivative of $`b'(u)` along $`v` minus that of $`b'(v)` along $`u`. As a field of
two-vectors, $`F'` loses one order of regularity from $`b'`.

## Main results

* {forward}`TauCeti.inner_alternatingFormEquiv_symm_neg_extDeriv`: the curl identity
  $`\langle F', u \land v \rangle = \partial_v b'(u) - \partial_u b'(v)` for a one-form
  differentiable at the base point.
* {forward}`TauCeti.contDiffAt_alternatingFormEquiv_symm_neg_extDeriv`,
  {forward}`TauCeti.contDiffOn_alternatingFormEquiv_symm_neg_extDeriv`: the two-vector $`F' = -db'`
  is of class $`C^r` where $`b'` is of class $`C^p`, for $`r + 1 \le p`.
-/

public section

open exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti

/-- The two-vector $`F' = -db'` of a one-form {lean}`b'` differentiable at {lean}`y`, paired with a
bivector $`u \land v`: the derivative of $`b'(u)` along {lean}`v` minus that of $`b'(v)` along
{lean}`u`. -/
theorem inner_alternatingFormEquiv_symm_neg_extDeriv {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {y : V}
    (hb' : DifferentiableAt ℝ b' y) (u v : V) :
    ⟪(alternatingFormEquiv V 2).symm (-extDeriv b' y), ιMulti ℝ 2 ![u, v]⟫ =
      fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ u)) y v - fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ v)) y u := by
  rw [inner_alternatingFormEquiv_symm_ιMulti, neg_apply,
    extDeriv_apply_pair_of_differentiableAt hb']
  ring

/-- The two-vector $`F' = -db'` of a one-form {lean}`b'` is of class $`C^r` at {lean}`x` when
{lean}`b'` is of class $`C^p` at {lean}`x`, for $`r + 1 \le p`. -/
theorem contDiffAt_alternatingFormEquiv_symm_neg_extDeriv {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}
    {p r : WithTop ℕ∞} (hb' : ContDiffAt ℝ p b' x) (hrp : r + 1 ≤ p) :
    ContDiffAt ℝ r (fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b' y)) x :=
  (alternatingFormEquiv V 2).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (contDiffAt_extDeriv hb' hrp).neg

/-- The two-vector $`F' = -db'` of a one-form {lean}`b'` is of class $`C^r` on an open set on which
{lean}`b'` is of class $`C^p`, for $`r + 1 \le p`. -/
theorem contDiffOn_alternatingFormEquiv_symm_neg_extDeriv {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set V} {p r : WithTop ℕ∞} (hU : IsOpen U) (hb' : ContDiffOn ℝ p b' U)
    (hrp : r + 1 ≤ p) :
    ContDiffOn ℝ r (fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b' y)) U := fun _ hy ↦
  (contDiffAt_alternatingFormEquiv_symm_neg_extDeriv (hb'.contDiffAt (hU.mem_nhds hy)) hrp)
    |>.contDiffWithinAt

end TauCeti
