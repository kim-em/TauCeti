/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.FiniteDimensional
public import TauCeti.Analysis.Fredholm.Spectral.Neg
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
public import TauCeti.Analysis.Matrix.Hermitian.Signature.RegularCrossings
public import TauCeti.Analysis.ODE.EnergyEstimate.Index
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the trajectory operator is the spectral flow

Let $`A : \mathbb{R} \to \operatorname{End}(E)` be a differentiable family of symmetric operators on
a finite-dimensional real inner product space $`E`, with invertible limits $`A\pm` at $`\pm\infty`,
so that the trajectory operator $`D_A u = u' + A u : W^{1,2}(\mathbb{R}, E) \to L^2(\mathbb{R}, E)`
is Fredholm. A _crossing_ of $`A` is a time $`t` at which $`A(t)` is not invertible, and its
_crossing form_ is the quadratic form $`v \mapsto \langle A'(t) v, v \rangle` on the kernel of
$`A(t)`. The crossing is _regular_ when its crossing form is nondegenerate.

This file proves the formula of Robbin and Salamon for the index of $`D_A` in this setting: if all
crossings of $`A` are regular, then there are finitely many of them, and the index of $`D_A` is the
sum over the crossings of the signatures of the crossing forms,

$`\operatorname{index}(D_A) = \sum_t (\operatorname{sigPos}(\Gamma_t) - \operatorname{sigNeg}(\Gamma_t))`.

The right side is the spectral flow of $`A`, the net number of eigenvalues of $`A(t)` that cross
zero from negative to positive as $`t` increases, so the index of $`u \mapsto u' + A u` is the
spectral flow of $`A`. For instance, for $`A(s) = \operatorname{tanh}(s)` on $`\mathbb{R}` the only
crossing is at $`0`, where the crossing form $`v \mapsto v^2` is positive definite, so the index is
$`1`: the kernel is spanned by $`1 / \cosh`.

Without any assumption on the crossings, the index is Phillips' spectral flow
{name}`TauCeti.spectralFlow` of $`A` from $`a` to $`b` for every $`a` far enough to the left and
every $`b` far enough to the right
({forward}`TauCeti.WeakDerivStep.eventually_index_trajectoryOperator_eq_spectralFlow`).
Equivalently, in the convention of the operator $`\frac{d}{ds} - A`, whose coefficient is $`-A`, the
index is minus the spectral flow of $`A`
({forward}`TauCeti.WeakDerivStep.eventually_index_trajectoryOperator_neg_eq_neg_spectralFlow`): for
$`A(s) = \operatorname{tanh}(s)` the spectral flow is $`1` and the index of
$`\frac{d}{ds} - \tanh(s)` is $`-1`, its cokernel being spanned by $`1 / \cosh`. The first follows
from the computation of the spectral flow in finite dimensions as the drop $`n^-(A a) - n^-(A b)` of
the number of negative eigenvalues
({name}`TauCeti.spectralFlow_eq_finrank_pointSpectralSubspace_sub_finrank`), which for such $`a` and
$`b` is $`n^-(A^-) - n^-(A^+)`. The second follows from the first applied to $`-A`, together with
{name}`TauCeti.spectralFlow_neg_of_ker_eq_bot`.

The proof combines two computations. The index of $`D_A` is the number of negative eigenvalues of
$`A^-` minus that of $`A^+`
({name}`TauCeti.WeakDerivStep.index_trajectoryOperator_eq_finrank_pointSpectralSubspace_sub_finrank`).
On the other hand, along the path of symmetric bilinear forms $`\langle A(t) \cdot, \cdot \rangle`,
the negative index drops between two invertible times by the sum of the signatures of the crossing
forms in between
({name}`ContinuousLinearMap.sigNeg_sub_sigNeg_eq_finsum_sigPos_sub_sigNeg_crossingForm`). The
negative index of $`\langle B \cdot, \cdot \rangle` is the number of negative eigenvalues of $`B`
({name}`LinearMap.IsSymmetric.sigNeg_toBilinForm_innerSL_comp`), and it is locally constant at an
invertible symmetric operator, so it agrees with that of $`A\pm` at all large enough $`\pm t`, where
$`A(t)` is invertible ({name}`TauCeti.exists_le_forall_ker_eq_bot_and_sigNeg_eq_of_tendsto`).

## Main results

* {forward}`TauCeti.finite_setOf_ker_ne_bot_of_tendsto`: a family of symmetric operators with
  invertible limits and only regular crossings has finitely many crossings.
* {forward}`TauCeti.WeakDerivStep.index_trajectoryOperator_eq_finsum_sigPos_sub_sigNeg_crossingForm`:
  the index of $`u \mapsto u' + A u` is the sum of the signatures of the crossing forms of $`A`.
* {forward}`TauCeti.WeakDerivStep.eventually_index_trajectoryOperator_eq_spectralFlow`: the index of
  $`u \mapsto u' + A u` is the spectral flow of $`A` from $`a` to $`b`, for every $`a` far enough to
  the left and $`b` far enough to the right.
* {forward}`TauCeti.WeakDerivStep.eventually_index_trajectoryOperator_neg_eq_neg_spectralFlow`: the
  index of $`u \mapsto u' - A u` is minus the spectral flow of $`A` from $`a` to $`b`, for every
  $`a` far enough to the left and $`b` far enough to the right.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc. *27*
  (1995), 1--33, Section 4 (the index of $`\frac{d}{ds} + A(s)` as the spectral flow, computed as a
  sum of crossing signatures).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic Geometry and Topology_, IAS/Park City
  Math. Ser. *7* (1999), Section 2.3 (the spectral flow and the index of the linearized
  gradient-flow operator).
-/

public section

open MeasureTheory TopologicalSpace Filter Set ContinuousLinearMap
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : ℝ → E →L[ℝ] E}

/-- Regularity of the crossings of {lean}`A`, stated with the kernels of {lean}`A t`, in the form
used for the path of bilinear forms $`\langle A(t) \cdot, \cdot \rangle`: the crossing form is
nondegenerate wherever $`\langle A(t) \cdot, \cdot \rangle` is degenerate. -/
private theorem nondegenerate_crossingForm_of_not_nondegenerate
    (hreg : ∀ t, LinearMap.ker (A t : E →ₗ[ℝ] E) ≠ ⊥ →
      (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t))).Nondegenerate)
    (t : ℝ) (ht : ¬((innerSL ℝ).comp (A t)).toBilinForm.Nondegenerate) :
    (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t))).Nondegenerate :=
  hreg t (mt nondegenerate_toBilinForm_innerSL_comp_iff.2 ht)

/-- *Regular crossings are finitely many.* Let {lean}`A` be a differentiable family of symmetric
operators on a finite-dimensional real inner product space with invertible limits at $`\pm\infty`.
If at every crossing $`t`, where $`A(t)` is not injective, the crossing form
$`v \mapsto \langle A'(t) v, v \rangle` on the kernel of $`A(t)` is nondegenerate, then there are
finitely many crossings. -/
theorem finite_setOf_ker_ne_bot_of_tendsto (hA : Differentiable ℝ A)
    (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric) {Aminus Aplus : E →L[ℝ] E}
    (hminus : LinearMap.ker (Aminus : E →ₗ[ℝ] E) = ⊥)
    (hplus : LinearMap.ker (Aplus : E →ₗ[ℝ] E) = ⊥)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (hreg : ∀ t, LinearMap.ker (A t : E →ₗ[ℝ] E) ≠ ⊥ →
      (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t))).Nondegenerate) :
    {t | LinearMap.ker (A t : E →ₗ[ℝ] E) ≠ ⊥}.Finite := by
  obtain ⟨a, b, -, hout, -, -⟩ :=
    exists_le_forall_ker_eq_bot_and_sigNeg_eq_of_tendsto hsym hminus hplus hbot htop
  have hfin := finite_setOf_not_nondegenerate_toBilinForm
    (hA.continuous.const_clm_comp _).continuousOn (a := a) (b := b)
    (fun t _ ↦ (hsym t).isSymm_toBilinForm_innerSL_comp)
    (nondegenerate_toBilinForm_innerSL_comp_iff.2 (hout a (by simp)))
    (nondegenerate_toBilinForm_innerSL_comp_iff.2 (hout b (by simp)))
    (fun t _ _ ↦ (hA t).hasDerivAt.const_clm_comp _)
    (fun t _ ↦ nondegenerate_crossingForm_of_not_nondegenerate hreg t)
  refine hfin.subset fun t ht ↦ ⟨?_, mt nondegenerate_toBilinForm_innerSL_comp_iff.1 ht⟩
  by_contra hab
  exact ht (hout t fun h ↦ hab (Ioo_subset_Icc_self h))

/-- For a family of symmetric operators whose limits $`A\pm` at $`\pm\infty` are bounded below by
$`\alpha > 0`, for every $`a` far enough to the left and every $`b` far enough to the right, the
operators $`A(a)` and $`A(b)` are injective and the negative indices of their bilinear forms are the
numbers of negative eigenvalues of $`A^-` and $`A^+`. -/
private theorem eventually_ker_eq_bot_and_sigNeg_eq_of_forall_mul_norm_le
    (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric) {Aminus Aplus : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hminus : ∀ v, α * ‖v‖ ≤ ‖Aminus v‖) (hplus : ∀ v, α * ‖v‖ ≤ ‖Aplus v‖)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus)) :
    ∀ᶠ ab in atBot ×ˢ atTop, (LinearMap.ker (A ab.1 : E →ₗ[ℝ] E) = ⊥ ∧
        sigNeg ((innerSL ℝ).comp (A ab.1)).toBilinForm.toQuadraticMap =
          Module.finrank ℝ (Module.End.pointSpectralSubspace (Aminus : E →ₗ[ℝ] E) (Iio 0))) ∧
      (LinearMap.ker (A ab.2 : E →ₗ[ℝ] E) = ⊥ ∧
        sigNeg ((innerSL ℝ).comp (A ab.2)).toBilinForm.toQuadraticMap =
          Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Iio 0))) :=
  (eventually_ker_eq_bot_and_sigNeg_eq_of_tendsto hsym
    (ker_eq_bot_of_forall_mul_norm_le hα hminus) hbot).prod_mk
    (eventually_ker_eq_bot_and_sigNeg_eq_of_tendsto hsym
      (ker_eq_bot_of_forall_mul_norm_le hα hplus) htop)

namespace WeakDerivStep

/-- *The index of the trajectory operator is the sum of the crossing signatures.* Let {lean}`A` be a
differentiable family of symmetric operators on a finite-dimensional real inner product space with
invertible limits $`A\pm` at $`\pm\infty`. Suppose that every crossing $`t` of {lean}`A`, where
$`A(t)` is not injective, is regular: the crossing form
$`\Gamma_t : v \mapsto \langle A'(t) v, v \rangle` on the kernel of $`A(t)` is nondegenerate. Then
the index of the trajectory operator $`u \mapsto u' + A u` from $`W^{1,2}(\mathbb{R}, E)` to
$`L^2(\mathbb{R}, E)` is the sum over the crossings of the signatures
$`\operatorname{sigPos}(\Gamma_t) - \operatorname{sigNeg}(\Gamma_t)`. Times at which $`A(t)` is
invertible contribute zero to the sum. For the same sum as the spectral flow
{name}`TauCeti.spectralFlow`, see
{name (scope := "TauCeti.Analysis.Fredholm.Spectral.RegularCrossings")}`TauCeti.spectralFlow_eq_finsum_sigPos_sub_sigNeg_crossingForm`
and {forward}`eventually_index_trajectoryOperator_eq_spectralFlow`. -/
theorem index_trajectoryOperator_eq_finsum_sigPos_sub_sigNeg_crossingForm
    (hA : Differentiable ℝ A) (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric)
    {Aminus Aplus : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hminus : ∀ v, α * ‖v‖ ≤ ‖Aminus v‖) (hplus : ∀ v, α * ‖v‖ ≤ ‖Aplus v‖)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (hreg : ∀ t, LinearMap.ker (A t : E →ₗ[ℝ] E) ≠ ⊥ →
      (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t))).Nondegenerate) :
    (trajectoryOperator (p := 2) AL).index =
      ∑ᶠ t, ((sigPos (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t))) : ℤ) -
        sigNeg (crossingForm ((innerSL ℝ).comp (A t)) ((innerSL ℝ).comp (deriv A t)))) := by
  obtain ⟨a, b, hab, hout, ha, hb⟩ := exists_le_forall_ker_eq_bot_and_sigNeg_eq_of_tendsto hsym
    (LinearMap.ker_eq_bot.2 (injective_of_forall_norm_le fun v ↦ (le_inv_mul_iff₀ hα).2 (hminus v)))
    (LinearMap.ker_eq_bot.2 (injective_of_forall_norm_le fun v ↦ (le_inv_mul_iff₀ hα).2 (hplus v)))
    hbot htop
  have hnd {s : ℝ} (hs : s ∉ Ioo a b) : ((innerSL ℝ).comp (A s)).toBilinForm.Nondegenerate :=
    nondegenerate_toBilinForm_innerSL_comp_iff.2 (hout s hs)
  have hcross := sigNeg_sub_sigNeg_eq_finsum_sigPos_sub_sigNeg_crossingForm hab
    (hA.continuous.const_clm_comp _).continuousOn
    (fun t _ ↦ (hsym t).isSymm_toBilinForm_innerSL_comp) (hnd (by simp)) (hnd (by simp))
    (fun t _ _ ↦ (hA t).hasDerivAt.const_clm_comp _)
    (fun t _ ↦ nondegenerate_crossingForm_of_not_nondegenerate hreg t)
  rw [index_trajectoryOperator_eq_finrank_pointSpectralSubspace_sub_finrank hA.continuous
      (isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hsym))
      (isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hsym)) hα hminus hplus hbot htop
      AL hAL, ← ha, ← hb, hcross]
  -- Only crossings contribute, and all crossings lie in `(a, b)`.
  refine (finsum_mem_inter_support_eq' _ (Ioo a b) univ fun t ht ↦
    iff_of_true ?_ (mem_univ t)).trans (finsum_mem_univ _)
  by_contra hab
  exact ht (sigPos_sub_sigNeg_crossingForm_eq_zero (hnd hab) _)

/-- *The index of the trajectory operator is the spectral flow.* Let {lean}`A` be a continuous
family of symmetric operators on a finite-dimensional real inner product space with invertible
limits $`A\pm` at $`\pm\infty`. Then for every $`a` far enough to the left and every $`b` far enough
to the right, the index of the trajectory operator $`u \mapsto u' + A u` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is the spectral flow {name}`TauCeti.spectralFlow`
of $`A` from $`a` to $`b`. Neither differentiability of {lean}`A` nor regularity of its crossings is
needed. -/
theorem eventually_index_trajectoryOperator_eq_spectralFlow (hA : Continuous A)
    (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric) {Aminus Aplus : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hminus : ∀ v, α * ‖v‖ ≤ ‖Aminus v‖) (hplus : ∀ v, α * ‖v‖ ≤ ‖Aplus v‖)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (trajectoryOperator (p := 2) AL).index = spectralFlow A ab.1 ab.2 := by
  filter_upwards [eventually_ker_eq_bot_and_sigNeg_eq_of_forall_mul_norm_le hsym hα hminus hplus
      hbot htop, (eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)]
    with ⟨a, b⟩ ⟨ha, hb⟩ ⟨ha0, hb0⟩
  rw [index_trajectoryOperator_eq_finrank_pointSpectralSubspace_sub_finrank hA
      (isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hsym))
      (isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hsym)) hα hminus hplus hbot htop
      AL hAL,
    spectralFlow_eq_finrank_pointSpectralSubspace_sub_finrank (ha0.trans hb0) hA.continuousOn
      fun t _ ↦ isSelfAdjoint_iff_isSymmetric.2 (hsym t),
    ← (hsym a).sigNeg_toBilinForm_innerSL_comp, ← (hsym b).sigNeg_toBilinForm_innerSL_comp,
    ha.2, hb.2]

/-- *The index of $`\frac{d}{ds} - A` is minus the spectral flow of {lean}`A`.* Let {lean}`A` be a
continuous family of symmetric operators on a finite-dimensional real inner product space with
invertible limits $`A\pm` at $`\pm\infty`. Then for every $`a` far enough to the left and every $`b`
far enough to the right, the index of the trajectory operator $`u \mapsto u' - A u` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)`, whose coefficient is $`-A`, is minus the
spectral flow of {lean}`A` from $`a` to $`b`. -/
theorem eventually_index_trajectoryOperator_neg_eq_neg_spectralFlow (hA : Continuous A)
    (hsym : ∀ s, (A s : E →ₗ[ℝ] E).IsSymmetric) {Aminus Aplus : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hminus : ∀ v, α * ‖v‖ ≤ ‖Aminus v‖) (hplus : ∀ v, α * ‖v‖ ≤ ‖Aplus v‖)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -A s) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (trajectoryOperator (p := 2) AL).index = -spectralFlow A ab.1 ab.2 := by
  have hsymneg (s : ℝ) : ((-A s : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    rw [toLinearMap_neg]
    exact (hsym s).neg
  filter_upwards [eventually_index_trajectoryOperator_eq_spectralFlow (A := fun s ↦ -A s) hA.neg
      hsymneg hα (Aminus := -Aminus) (Aplus := -Aplus) (by simpa using hminus)
      (by simpa using hplus) hbot.neg htop.neg AL hAL,
    eventually_ker_eq_bot_and_sigNeg_eq_of_forall_mul_norm_le hsym hα hminus hplus hbot htop,
    (eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)]
    with ⟨a, b⟩ hab ⟨ha, hb⟩ ⟨ha0, hb0⟩
  rw [hab, spectralFlow_neg_of_ker_eq_bot (ha0.trans hb0) hA.continuousOn
    (fun t _ ↦ isSelfAdjoint_iff_isSymmetric.2 (hsym t))
    (fun t _ ↦ (A t).isFredholm_of_finiteDimensional) ha.1 hb.1]

end WeakDerivStep

end TauCeti
