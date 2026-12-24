/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuously differentiable representatives of Sobolev functions

For a continuously differentiable function on an open set, first-order Sobolev membership is
determined by integrability of the function and its classical gradient. Conversely the weak
gradient of a Sobolev function agrees almost everywhere with the classical gradient of any
continuously differentiable representative.

* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn`: a $`C^1` function on $`\Omega`
  with $`u` and $`\nabla u` in $`L^p(\Omega)` is an element of $`W^{1,p}(\Omega)`.
* {forward}`TauCeti.W1p.gradient_ae_eq_of_contDiffOn`: conversely, the weak gradient of an element
  of $`W^{1,p}(\Omega)` with a $`C^1` representative is the classical gradient of the
  representative; {forward}`TauCeti.W1p.memLp_fderiv_of_contDiffOn`: in particular its derivative
  lies in $`L^p(\Omega)`.
* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`: a function of class
  $`C^1` on an open set $`U` is an element of $`W^{1,p}(\Omega)` for every $`\Omega` inside a
  compact subset of $`U`.
* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure`: on
  $`\Omega` with compact closure, a function differentiable on $`\Omega` whose value and derivative
  are continuous on the closure is an element of $`W^{1,p}(\Omega)`.
* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap`: on a bounded $`\Omega`, a
  continuous linear functional is an element of $`W^{1,p}(\Omega)` whose weak gradient is its dual
  vector.
* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_apply`: on a bounded $`\Omega` in Euclidean
  space, the coordinate $`x \mapsto x_i` is an element of $`W^{1,p}(\Omega)` with weak gradient
  $`e_i`.
* {forward}`TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport`: a compactly supported
  $`C^1` function is an element of $`W^{1,p}(E)`, with the $`L^p` norms of the function and its
  gradient.

## References

* L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.2.
-/

public section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
variable {mu : Measure E} {Omega : Opens E} {p : ENNReal}
variable [InnerProductSpace ℝ E] [Fact (1 ≤ p)]

section

variable [BorelSpace E] [mu.IsAddHaarMeasure] [FiniteDimensional ℝ E]

open scoped Gradient in
/-- *A $`C^1` function with integrable gradient is a Sobolev function.* If {lean}`u` is $`C^1` on
the open set $`\Omega` and both {lean}`u` and its classical gradient $`\nabla u` lie in
$`L^p(\Omega)`, then {lean}`u` is represented by an element of $`W^{1,p}(\Omega)` whose weak
gradient is $`\nabla u`. Nothing is assumed about {lean}`u` at the boundary of $`\Omega`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Omega)
    (hv : MemLp u p (mu.restrict Omega)) (hg : MemLp (∇ u) p (mu.restrict Omega)) :
    ∃ U : W1p mu Omega p, W1p.value U =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient U =ᵐ[mu.restrict Omega] ∇ u := by
  refine ⟨W1p.mk (hv.toLp u) (hg.toLp _)
    (((hasWeakFDerivOn_gradient_of_contDiffOn hu).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_),
    ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  · rw [W1p.value_mk]
    exact hv.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hg.coeFn_toLp

open scoped Gradient in
/-- *The weak gradient of a $`C^1` representative is its classical gradient.* If the value of
$`u \in W^{1,p}(\Omega)` agrees almost everywhere on $`\Omega` with a function {lean}`v` that is
$`C^1` on $`\Omega`, then the weak gradient of {lean}`u` is $`\nabla v` almost everywhere on
$`\Omega`. In particular $`\nabla v \in L^p(\Omega)`. -/
theorem W1p.gradient_ae_eq_of_contDiffOn (u : W1p mu Omega p) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v Omega) (huv : W1p.value u =ᵐ[mu.restrict Omega] v) :
    W1p.gradient u =ᵐ[mu.restrict Omega] ∇ v := by
  have h := ((W1p.hasWeakFDerivOn u).congr_ae huv).ae_eq
    (hasWeakFDerivOn_gradient_of_contDiffOn hv)
  filter_upwards [h] with x hx
  exact innerSL_inj.mp hx

open scoped Gradient in
/-- *A $`C^1` representative has an $`L^p` derivative.* If the value of $`u \in W^{1,p}(\Omega)`
agrees almost everywhere on $`\Omega` with a function {lean}`v` that is $`C^1` on $`\Omega`, then
$`Dv \in L^p(\Omega)`. -/
theorem W1p.memLp_fderiv_of_contDiffOn (u : W1p mu Omega p) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v Omega) (huv : W1p.value u =ᵐ[mu.restrict Omega] v) :
    MemLp (fderiv ℝ v) p (mu.restrict Omega) :=
  ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    ((Lp.memLp (W1p.gradient u)).ae_eq (W1p.gradient_ae_eq_of_contDiffOn u hv huv))).ae_eq
    (ae_of_all _ fun _ ↦ toDual_gradient)

open scoped Gradient in
/-- *A $`C^1` function is a Sobolev function on compactly contained subdomains.* If {lean}`u` is
$`C^1` on an open set {lean}`U` and $`\Omega` lies in a compact subset {lean}`K` of {lean}`U`, then
{lean}`u` is represented by an element of $`W^{1,p}(\Omega)` whose weak gradient is the classical
gradient $`\nabla u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact {u : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hK : IsCompact K) (hΩK : (Omega : Set E) ⊆ K)
    (hKU : K ⊆ U) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] ∇ u := by
  have hgrad : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (hu.mono (hΩK.trans hKU))
    ((hu.continuousOn.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet
      hΩK p)
    ((hgrad.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet hΩK p)

open scoped Gradient in
/-- *A function $`C^1` up to the boundary is a Sobolev function.* If $`\Omega` has compact closure,
{lean}`u` has derivative $`\operatorname{du}(x)` at every point of $`\Omega`, and {lean}`u` and
{lean}`du` are continuous on the closure of $`\Omega`, then {lean}`u` is represented by an element
of $`W^{1,p}(\Omega)` whose weak gradient is the classical gradient $`\nabla u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure {u : E → ℝ}
    {du : E → E →L[ℝ] ℝ} (hΩ : IsCompact (closure (Omega : Set E)))
    (hu : ContinuousOn u (closure Omega)) (hdu : ContinuousOn du (closure Omega))
    (hder : ∀ x ∈ Omega, HasFDerivAt u (du x) x) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] ∇ u := by
  have hC : ContDiffOn ℝ 1 u Omega := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen Omega.isOpen]
    refine ⟨fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hdu.mono subset_closure).congr fun x hx ↦ (hder x hx).fderiv
  have hG : ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (du x)) (closure Omega) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hdu
  have hgrad : MemLp (∇ u) p (mu.restrict Omega) := by
    refine (hG.memLp_restrict_of_subset_isCompact hΩ Omega.isOpen.measurableSet subset_closure
      p).ae_eq ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply]
    exact (hder x hx).fderiv.symm
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn hC
    (hu.memLp_restrict_of_subset_isCompact hΩ Omega.isOpen.measurableSet subset_closure p) hgrad

open scoped Gradient in
/-- *A continuous linear functional is a Sobolev function on a bounded domain.* If $`\Omega` is
bounded, then {lean}`ℓ : E →L[ℝ] ℝ` is represented by an element of $`W^{1,p}(\Omega)` whose weak
gradient is the constant vector {lean}`(InnerProductSpace.toDual ℝ E).symm ℓ` dual to {lean}`ℓ`. -/
theorem W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (hΩ : Bornology.IsBounded (Omega : Set E)) (ℓ : StrongDual ℝ E) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] ℓ ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] fun _ => (InnerProductSpace.toDual ℝ E).symm ℓ := by
  have hgrad : ∇ (ℓ : E → ℝ) = fun _ => (InnerProductSpace.toDual ℝ E).symm ℓ :=
    gradient_eq fun _ => hasGradientAt_iff_hasFDerivAt.2 (by simpa using ℓ.hasFDerivAt)
  simpa only [hgrad] using W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    ℓ.contDiff.contDiffOn hΩ.isCompact_closure subset_closure (Set.subset_univ _)

open scoped Gradient in
/-- *A compactly supported $`C^1` function is a Sobolev function on the whole space.* It is
represented by an element of $`W^{1,p}(E)` whose weak gradient is the classical gradient
$`\nabla u`, and whose value and gradient components have the $`L^p` norms of {lean}`u` and of
$`\nabla u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasCompactSupport {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) :
    ∃ v : W1p mu ⊤ p, W1p.value v =ᵐ[mu] u ∧ W1p.gradient v =ᵐ[mu] ∇ u ∧
      ‖W1p.value v‖ = (eLpNorm u p mu).toReal ∧ ‖W1p.gradient v‖ = (eLpNorm (∇ u) p mu).toReal := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (p := p) hu.contDiffOn
    (by rw [hμ]; exact hu.continuous.memLp_of_hasCompactSupport hus)
    (by rw [hμ]; exact hus.memLp_gradient hu)
  refine ⟨v, by simpa only [hμ] using hv, by simpa only [hμ] using hg, ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hv, hμ]
  · rw [Lp.norm_def, eLpNorm_congr_ae hg, hμ]

end

section Coordinate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- *A coordinate function is a Sobolev function on a bounded domain.* If $`\Omega` is a bounded
subset of {lean}`EuclideanSpace ℝ ι`, then the coordinate $`x \mapsto x_i` is represented by an
element of $`W^{1,p}(\Omega)` whose weak gradient is the constant basis vector $`e_i`. -/
theorem W1p.exists_value_gradient_ae_eq_apply
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (i : ι) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] (fun x => x i) ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] fun _ => EuclideanSpace.single i 1 := by
  simpa using W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := mu) (p := p) hΩ
    (EuclideanSpace.proj i)

end Coordinate

end TauCeti
