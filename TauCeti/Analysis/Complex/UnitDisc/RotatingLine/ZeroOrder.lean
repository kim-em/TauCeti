/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Diagonal
import TauCeti.Analysis.Fredholm.CompactPerturbation
import scripts.DocRoles

set_option doc.verso true

/-!
# Real Cauchy–Riemann operators on the disc with a diagonal boundary condition

Let $`D` be the open unit disc, $`0 < \alpha < 1`, $`\iota` a finite index type and
$`k : \iota \to \mathbb{Z}`. On the closed subspace $`X_k` of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})` of the maps whose boundary values lie in the diagonal
totally real subspaces $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`
({name}`TauCeti.rotatingLinePiSubspace`), consider, for a coefficient
$`B \in C^{0,\alpha}(D, \mathbb{C}^{\iota} \to_{L[\mathbb{R}]} \mathbb{C}^{\iota})`, the operator

$`u \mapsto \partial u/\partial(\operatorname{conj}(z)) + B u : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})`
({forward}`TauCeti.rotatingLinePiRealCauchyRiemannL`).

In the trivialization $`D \times \mathbb{C}^{\iota}`, a real linear Cauchy–Riemann operator on the
trivial bundle is the Cauchy–Riemann operator plus a real-linear zero-order term, so these are the
real linear Cauchy–Riemann operators on $`D \times \mathbb{C}^{\iota}` with Hölder coefficients and
the boundary loop $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}` of Maslov index $`\mu = \sum_i k(i)`.
The coefficient $`B` is arbitrary: it need not be small, nor complex linear.

*The Riemann–Roch formula.* Each such operator is Fredholm
({forward}`TauCeti.isFredholm_rotatingLinePiRealCauchyRiemannL`) of index
$`n + \sum_i k(i) = n \chi(D) + \mu`, for $`n` the cardinality of $`\iota`
({forward}`TauCeti.index_rotatingLinePiRealCauchyRiemannL`). The zero-order term $`u \mapsto B u` is
a compact operator from $`C^{1,\alpha}(D, \iota \to \mathbb{C})` to
$`C^{0,\alpha}(D, \iota \to \mathbb{C})`
({name}`TauCeti.CkHolderSpaceOn.isCompactOperator_wirtingerPerturbationL_zero_left`), because the
inclusion $`C^{1,\alpha}(D) \to C^{0,\alpha}(D)` is compact. So the operator is a compact
perturbation of the Cauchy–Riemann operator on $`X_k`, whose Fredholm property and index
({name}`TauCeti.index_rotatingLinePiConjWirtingerDerivL`) it inherits.

The kernel and the cokernel themselves depend on $`B`; only their difference is fixed. For $`\iota`
a singleton, $`k = 0` and the constant coefficient $`B = -c \cdot id` with $`c \ne 0` real, the
operator $`u \mapsto \partial u/\partial(\operatorname{conj}(z)) - c u` has the solution
$`u = \exp(c(z + \operatorname{conj}(z)))`, which is real on the boundary circle. It is not
constant, unlike the solutions of $`\partial u/\partial(\operatorname{conj}(z)) = 0` with real
boundary values.

## Main declarations

* {forward}`TauCeti.rotatingLinePiRealCauchyRiemannL`: the operator
  $`u \mapsto \partial u/\partial(\operatorname{conj}(z)) + B u` on $`X_k`.
* {forward}`TauCeti.isFredholm_rotatingLinePiRealCauchyRiemannL`,
  {forward}`TauCeti.index_rotatingLinePiRealCauchyRiemannL`: it is Fredholm of index
  $`n + \sum_i k(i)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C (Theorem C.1.10, the Riemann–Roch theorem for
  real linear Cauchy–Riemann operators on the disc).
-/

public section

noncomputable section

namespace TauCeti

open Metric CkHolderSpaceOn
open scoped NNReal

variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {α : ℝ≥0}

/-! ### The operator -/

variable (k α) in
/-- The real Cauchy–Riemann operator $`u \mapsto \partial u/\partial(\operatorname{conj}(z)) + B u`
on the closed subspace $`X_k` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` of the maps with boundary
values in $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`, with values in
$`C^{0,\alpha}(D, \iota \to \mathbb{C})`, for the open unit disc $`D`, a real-linear coefficient
$`B \in C^{0,\alpha}(D, E)`, with $`E` the space of continuous $`\mathbb{R}`-linear maps from
$`\mathbb{C}^{\iota}` to itself and $`\alpha \le 1`. -/
def rotatingLinePiRealCauchyRiemannL (hα : α ≤ 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    rotatingLinePiSubspace k α →L[ℝ] HolderSpace α (unitBallOpens ℂ) (ι → ℂ) :=
  rotatingLinePiConjWirtingerDerivL k α +
    wirtingerPerturbationL (unitBallOpens ℂ) (ι → ℂ) (convex_unitBallOpens ℂ) hα 0 B ∘L
      (rotatingLinePiSubspace k α).subtypeL

/-- The values of the real Cauchy–Riemann operator:
$`\partial u/\partial(\operatorname{conj}(z)) + B(u)` at each point of the disc. -/
@[simp]
theorem rotatingLinePiRealCauchyRiemannL_apply (hα : α ≤ 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) (u : rotatingLinePiSubspace k α)
    (z : unitBallOpens ℂ) :
    rotatingLinePiRealCauchyRiemannL k α hα B u z =
      conjWirtingerDerivL α (unitBallOpens ℂ) (ι → ℂ) u z +
        B z ((u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)) z) := by
  simp [rotatingLinePiRealCauchyRiemannL]

/-- Without a zero-order term the real Cauchy–Riemann operator is the Cauchy–Riemann operator. -/
@[simp]
theorem rotatingLinePiRealCauchyRiemannL_zero (hα : α ≤ 1) :
    rotatingLinePiRealCauchyRiemannL k α hα 0 = rotatingLinePiConjWirtingerDerivL k α :=
  ContinuousLinearMap.ext fun u ↦ HolderSpace.ext fun z ↦ by simp

/-! ### The Riemann–Roch formula on the disc -/

/-- The real Cauchy–Riemann operator differs from the Cauchy–Riemann operator by the compact
zero-order term $`u \mapsto B u`. -/
private theorem isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    IsCompactOperator (rotatingLinePiRealCauchyRiemannL k α hα1.le B -
      rotatingLinePiConjWirtingerDerivL k α) := by
  have hD : TotallyBounded (unitBallOpens ℂ : Set ℂ) := by
    rw [coe_unitBallOpens]
    exact (isCompact_closedBall (0 : ℂ) 1).totallyBounded.subset ball_subset_closedBall
  rw [rotatingLinePiRealCauchyRiemannL, add_sub_cancel_left, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_wirtingerPerturbationL_zero_left (convex_unitBallOpens ℂ) hD hα1
    B).comp_clm _

/-- *Real Cauchy–Riemann operators with a diagonal boundary condition are Fredholm.* For every
$`k : \iota \to \mathbb{Z}`, $`0 < \alpha < 1` and every coefficient
$`B \in C^{0,\alpha}(D, \mathbb{C}^{\iota} \to_{L[\mathbb{R}]} \mathbb{C}^{\iota})`, the operator
$`u \mapsto \partial u/\partial(\operatorname{conj}(z)) + B u : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})`
is a Fredholm operator. -/
theorem isFredholm_rotatingLinePiRealCauchyRiemannL (hα0 : 0 < α) (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B).IsFredholm := by
  rw [← add_sub_cancel (rotatingLinePiConjWirtingerDerivL k α)
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B)]
  exact (isFredholm_rotatingLinePiConjWirtingerDerivL hα0 hα1).add_of_isCompactOperator
    (isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub hα1 B)

/-- *The Riemann–Roch formula on the disc for real Cauchy–Riemann operators.* For every
$`k : \iota \to \mathbb{Z}`, $`0 < \alpha < 1` and every coefficient
$`B \in C^{0,\alpha}(D, \mathbb{C}^{\iota} \to_{L[\mathbb{R}]} \mathbb{C}^{\iota})`, the
Fredholm index of
$`u \mapsto \partial u/\partial(\operatorname{conj}(z)) + B u : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})`
is $`n + \sum_i k(i) = n \chi(D) + \mu`, for the rank $`n` of $`\mathbb{C}^{\iota}`, the Euler
characteristic $`\chi(D) = 1` and the Maslov index $`\mu = \sum_i k(i)` of the boundary loop
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`. -/
theorem index_rotatingLinePiRealCauchyRiemannL (hα0 : 0 < α) (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B).index = Fintype.card ι + ∑ i, k i := by
  rw [← index_rotatingLinePiConjWirtingerDerivL (k := k) hα0 hα1, ← add_sub_cancel
    (rotatingLinePiConjWirtingerDerivL k α) (rotatingLinePiRealCauchyRiemannL k α hα1.le B)]
  exact ContinuousLinearMap.index_add_of_isCompactOperator
    (isFredholm_rotatingLinePiConjWirtingerDerivL hα0 hα1)
    (isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub hα1 B)

end TauCeti
