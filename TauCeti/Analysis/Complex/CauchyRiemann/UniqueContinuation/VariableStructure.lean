/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Weak
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique continuation for linear Cauchy–Riemann equations with a variable complex structure

Let $`V` be a finite-dimensional real normed space, $`\Omega \subseteq \mathbb{C}` open, $`J`, a map
from $`\mathbb{C}` to the continuous real-linear endomorphisms of $`V`, a $`C^1` field of complex
structures on $`V`, $`J(z)^2 = -1`, and $`\xi : \mathbb{C} \to V` a map of class $`C^1` on $`\Omega`
solving the linear Cauchy–Riemann equation

$`\partial_s \xi + J(z)\, \partial_t \xi + C(z)\, \xi = 0`

on $`\Omega`, in the coordinate $`z = s + i t`, for a measurable, locally bounded (for instance
continuous) field $`C` of real-linear endomorphisms. This is the shape of the linearized operator
of a pseudoholomorphic curve or of a Floer solution, with $`J` the almost complex structure along
the map and $`C` collecting the zeroth-order terms. This file proves that such solutions have the
zero structure of holomorphic maps:

* a solution vanishing to infinite order at one point of a connected open $`\Omega` vanishes on
  $`\Omega` ({forward}`TauCeti.eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure`);
* so does a solution vanishing on a nonempty open subset of $`\Omega`
  ({forward}`TauCeti.eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure`);
* near each point of $`\Omega`, a solution vanishes identically or has no other zero
  ({forward}`TauCeti.eventually_eq_zero_or_eventually_ne_zero_of_contDiffOn_of_complexStructure`);
* otherwise its zeros are isolated
  ({forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_complexStructure`), and
  each of them has a finite positive order
  ({forward}`TauCeti.exists_isTheta_pow_of_contDiffOn_of_complexStructure`).

For a constant structure $`J = i` on a complex space these are the classical statements of
{module}`TauCeti.Analysis.Complex.CauchyRiemann.Similarity`. The variable structure is handled in
two steps.

* *The weak similarity principle.* When $`V` is a complex space, a $`C^1` solution is a weak
  solution in the sense of {name}`TauCeti.IsWeakLinearCauchyRiemannOn`, the $`C^1` field $`J` is
  continuous and of class $`W^{1,p}_{\mathrm{loc}}`, and the locally bounded $`C` is locally $`L^p`
  for every $`p` ({name}`TauCeti.memLpLoc_of_forall_eventually_norm_le`), say $`p = 3`. The
  similarity principle for weak solutions with a variable structure
  ({name}`TauCeti.hasSimilarityFactorizationAt_of_isWeakLinearCauchyRiemannOn`) then gives $`\xi` a
  similarity factorization at every point of $`\Omega`
  ({forward}`TauCeti.hasSimilarityFactorizationAt_of_contDiffOn_of_complexStructure`).
* *A complex model of $`V`.* A real space carrying one complex structure $`J(z_1)` has even
  dimension, so it is real-linearly isomorphic to $`\mathbb{C}^n`
  ({name}`ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul`).
  Conjugating $`J` and $`C` by such an isomorphism $`T` gives the same kind of equation for
  $`T^{-1} \xi` on $`\mathbb{C}^n`, and $`T^{-1} \xi` vanishes exactly where $`\xi` does.

The zero structure then follows from the factorizations by
{module}`TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3 (Theorem 2.3.5, the Carleman similarity principle, and its consequences for
  unique continuation).
* T. Carleman, *Sur les systèmes linéaires aux dérivées partielles du premier ordre à deux
  variables*, C. R. Acad. Sci. Paris *197* (1933), 471–474.
-/

public noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The local factorization on a complex space -/

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Ω : Set ℂ} {J C : ℂ → V →L[ℝ] V} {ξ : ℂ → V}

/-- *The similarity principle for a variable complex structure.* Let {lean}`ξ` be of class $`C^1` on
an open set $`\Omega \subseteq \mathbb{C}` and solve
$`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0` on {lean}`Ω`, for a $`C^1` field {lean}`J` of
real-linear complex structures, $`J(z)^2 = -1`, on a finite-dimensional complex normed space
{lean}`V` and a measurable, locally bounded field {lean}`C` of real-linear endomorphisms. Then
{lean}`ξ` has a similarity factorization at every point of {lean}`Ω`. -/
theorem hasSimilarityFactorizationAt_of_contDiffOn_of_complexStructure (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 1 J Ω) (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) : HasSimilarityFactorizationAt ξ z₀ := by
  have := FiniteDimensional.completeSpace ℂ V
  -- `ξ` is a weak solution on `Ω`, `J` is `W^{1,3}_loc` and the locally bounded `C` is `L³_loc`
  let B : Opens ℂ := ⟨Ω, hΩ⟩
  have h : IsWeakLinearCauchyRiemannOn ((3 : ℝ≥0) : ℝ≥0∞) B J C ξ :=
    isWeakCauchyRiemannOn_of_contDiffOn hξ fun z hz ↦ eq_neg_of_add_eq_zero_left (heq z hz)
  exact hasSimilarityFactorizationAt_of_isWeakLinearCauchyRiemannOn (Ω := B) (by norm_num)
    (hJ.memWkpLoc subset_rfl) hJ.continuousOn hJJ (memLpLoc_of_forall_eventually_norm_le hCm hCb)
    h hz₀

end Complex

/-! ### The zero structure on a real space -/

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Set ℂ} {J C : ℂ → V →L[ℝ] V} {ξ : ℂ → V}

/-- Under the hypotheses of the unique continuation theorems, {lean}`ξ` read in a complex model
$`T : \mathbb{C}^n \simeq V` of {lean}`V` has a similarity factorization at every point of
{lean}`Ω`. -/
private theorem exists_hasSimilarityFactorizationAt_symm_comp (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 1 J Ω) (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) {z₁ : ℂ}
    (hz₁ : z₁ ∈ Ω) : ∃ (n : ℕ) (T : EuclideanSpace ℂ (Fin n) ≃L[ℝ] V),
      ∀ z ∈ Ω, HasSimilarityFactorizationAt (T.symm ∘ ξ) z := by
  obtain ⟨n, T, -⟩ :=
    (J z₁).exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul (hJJ z₁ hz₁)
  -- Conjugation by `T` carries the equation on `V` to the same kind of equation on `ℂⁿ`.
  let c : (V →L[ℝ] V) →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
    (T.symm.arrowCongr T.symm : _)
  have hc (A : V →L[ℝ] V) (v : V) : c A (T.symm v) = T.symm (A v) := by simp [c]
  refine ⟨n, T, fun z hz ↦ hasSimilarityFactorizationAt_of_contDiffOn_of_complexStructure
    (J := fun z ↦ c (J z)) (C := fun z ↦ c (C z)) hΩ (c.contDiff.comp_contDiffOn hJ)
    (fun z hz ↦ ?_) (T.symm.contDiff.comp_contDiffOn hξ)
    (c.continuous.comp_aestronglyMeasurable hCm) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hz⟩
  · have hJJ' (v : V) : J z (J z v) = -v := congr($(hJJ z hz) v)
    ext w
    simp [c, hJJ']
  · obtain ⟨M, hM⟩ := hCb z hz
    exact ⟨‖c‖ * M, hM.mono fun w hw ↦ (c.le_opNorm _).trans (by gcongr)⟩
  · rw [T.symm.comp_fderiv]
    simpa [hc] using congr(T.symm $(heq z hz))

/-- *Unique continuation from a zero of infinite order* for a variable complex structure. On a
connected open set {lean}`Ω`, a $`C^1` solution of
$`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0`, for a $`C^1` field {lean}`J` of complex
structures, $`J(z)^2 = -1`, on a finite-dimensional real normed space and a measurable, locally
bounded real-linear coefficient {lean}`C`, that vanishes to infinite order at one point of {lean}`Ω`
vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (h₀ : ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) : EqOn ξ 0 Ω := by
  obtain ⟨n, T, hfac⟩ :=
    exists_hasSimilarityFactorizationAt_symm_comp hΩ hJ hJJ hξ hCm hCb heq hz₀
  have h := eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO hΩ hΩc
    (T.symm.continuous.comp_continuousOn hξ.continuousOn) (fun z hz _ ↦ hfac z hz) hz₀
    fun k ↦ (T.symm.isBigO_comp ξ _).trans (h₀ k)
  exact fun z hz ↦ by simpa using congr(T $(h hz))

/-- *Unique continuation* for a variable complex structure. On a connected open set {lean}`Ω`, a
$`C^1` solution of $`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0`, for a $`C^1` field
{lean}`J` of complex structures, $`J(z)^2 = -1`, on a finite-dimensional real normed space and a
measurable, locally bounded real-linear coefficient {lean}`C`, that vanishes on a nonempty open
subset of {lean}`Ω` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) {U : Set ℂ}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) : EqOn ξ 0 Ω := by
  obtain ⟨z₁, hz₁⟩ := hUne
  obtain ⟨n, T, hfac⟩ :=
    exists_hasSimilarityFactorizationAt_symm_comp hΩ hJ hJJ hξ hCm hCb heq (hUΩ hz₁)
  have h := eqOn_zero_of_hasSimilarityFactorizationAt_of_eqOn_zero hΩ hΩc
    (T.symm.continuous.comp_continuousOn hξ.continuousOn) (fun z hz _ ↦ hfac z hz) hU
    ⟨z₁, hz₁⟩ hUΩ fun z hz ↦ by simp [h₀ hz]
  exact fun z hz ↦ by simpa using congr(T $(h hz))

/-- *Local isolated zeros* for a variable complex structure. Near each point {lean}`z₀` of an open
set {lean}`Ω`, a $`C^1` solution of $`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0`, for a
$`C^1` field {lean}`J` of complex structures, $`J(z)^2 = -1`, on a finite-dimensional real normed
space and a measurable, locally bounded real-linear coefficient {lean}`C`, either vanishes
identically or has no zero other than {lean}`z₀`. -/
theorem eventually_eq_zero_or_eventually_ne_zero_of_contDiffOn_of_complexStructure
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) : (∀ᶠ z in 𝓝 z₀, ξ z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, ξ z ≠ 0 := by
  obtain ⟨n, T, hfac⟩ :=
    exists_hasSimilarityFactorizationAt_symm_comp hΩ hJ hJJ hξ hCm hCb heq hz₀
  simpa using (hfac z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero

/-- *Isolated zeros* for a variable complex structure. On a connected open set {lean}`Ω`, the zeros
of a $`C^1` solution of $`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0`, for a $`C^1` field
{lean}`J` of complex structures, $`J(z)^2 = -1`, on a finite-dimensional real normed space and a
measurable, locally bounded real-linear coefficient {lean}`C`, that is not identically zero on
{lean}`Ω` form a discrete subset of {lean}`Ω`. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_complexStructure (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0)
    (hne : ∃ z ∈ Ω, ξ z ≠ 0) : {z | ξ z ≠ 0} ∈ codiscreteWithin Ω := by
  obtain ⟨z₁, hz₁, hξz₁⟩ := hne
  obtain ⟨n, T, hfac⟩ :=
    exists_hasSimilarityFactorizationAt_symm_comp hΩ hJ hJJ hξ hCm hCb heq hz₁
  simpa using setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt hΩ hΩc
    (T.symm.continuous.comp_continuousOn hξ.continuousOn) (fun z hz _ ↦ hfac z hz)
    ⟨z₁, hz₁, by simpa using hξz₁⟩

/-- *Positive orders* for a variable complex structure. On a connected open set {lean}`Ω`, let
{lean}`ξ` be a $`C^1` solution of $`\partial_s \xi + J\, \partial_t \xi + C\, \xi = 0`, for a $`C^1`
field {lean}`J` of complex structures, $`J(z)^2 = -1`, on a finite-dimensional real normed space and
a measurable, locally bounded real-linear coefficient {lean}`C`, that is not identically zero on
{lean}`Ω`. Then each zero $`z_0 \in \Omega` of {lean}`ξ` has a finite positive order $`m`:
$`\|\xi z\|` is comparable to $`\|z - z_0\|^m` near {lean}`z₀`. -/
theorem exists_isTheta_pow_of_contDiffOn_of_complexStructure (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0)
    (hne : ∃ z ∈ Ω, ξ z ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hξ₀ : ξ z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m := by
  obtain ⟨z₁, hz₁, hξz₁⟩ := hne
  obtain ⟨n, T, hfac⟩ :=
    exists_hasSimilarityFactorizationAt_symm_comp hΩ hJ hJJ hξ hCm hCb heq hz₁
  exact exists_isTheta_pow_of_continuousLinearEquiv_of_hasSimilarityFactorizationAt T.symm hΩ
    hΩc (T.symm.continuous.comp_continuousOn hξ.continuousOn) (fun z hz _ ↦ hfac z hz)
    ⟨z₁, hz₁, hξz₁⟩ hz₀ hξ₀

end Real

end TauCeti
