/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SubSigmaAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The Radon–Nikodým property on sub-σ-algebras and separable determination

Let $`\mu` be a measure on a measurable space $`(S, \mathcal{A})` and let $`m \le \mathcal{A}` be a
sub-σ-algebra on which the trimmed measure $`\operatorname{trim}(\mu, hm)` is σ-finite, for instance
any sub-σ-algebra when $`\mu` is finite. If a real normed space $`X` has the Radon–Nikodým property
with respect to $`\mu`, then it has it with respect to $`\operatorname{trim}(\mu, hm)`
({forward}`TauCeti.HasRNPWith.trim`). Thus every $`X`-valued vector measure on $`m` of finite
variation whose variation is absolutely continuous with respect to $`\operatorname{trim}(\mu, hm)`
has an $`m`-measurable density, integrable with respect to $`\operatorname{trim}(\mu, hm)`.

The σ-finiteness of the trimmed measure cannot be dropped. The scalar field has the Radon–Nikodým
property with respect to Lebesgue measure on $`\mathbb{R}`, but not with respect to its trim to the
trivial σ-algebra: that trim gives the whole line infinite mass, so the only integrable functions
measurable for the trivial σ-algebra are the constant $`0`, while the vector measure with value $`1`
on the whole line is nonzero.

As a consequence, the Radon–Nikodým property with respect to a σ-finite measure is separably
determined on an arbitrary measurable space: $`X` has it exactly when each closed separable subspace
of $`X` has it ({forward}`TauCeti.hasRNPWith_iff_forall_isSeparable_of_sigmaFinite`). On a countably
generated measurable space this is {name}`TauCeti.hasRNPWith_iff_forall_isSeparable`, which holds
for every measure. Here the measurable space is arbitrary, and a vector measure of finite variation
can have nonseparable range.

## The arguments

For the passage to $`m`, use the operator criterion
{name}`TauCeti.hasRNPWith_iff_forall_exists_apply_eq_integral_smul`: a bounded operator
$`T : L^1(\operatorname{trim}(\mu, hm)) \to X` has to be represented by an essentially bounded
$`m`-measurable density. Composing $`T` with conditional expectation, which maps $`L^1(\mu)` onto
the $`m`-measurable classes, that is onto $`L^1(\operatorname{trim}(\mu, hm))`, gives a bounded
operator on $`L^1(\mu)`. The Radon–Nikodým property with respect to $`\mu` represents it by an
essentially bounded density $`\varphi`. Its conditional expectation $`\mu[\varphi | m]` is
$`m`-measurable and essentially bounded, and it represents $`T`: for an $`m`-measurable integrable
$`\psi`, the pull-out property gives
$`\int \psi \cdot \varphi \, d\mu = \int \psi \cdot \mu[\varphi | m] \, d\mu`.

For separable determination, pass from $`\mu` to the equivalent finite measure
$`\operatorname{toFinite}(\mu)`. By {name}`TauCeti.hasRNPWith_of_forall_countablyGenerated_trim` it
suffices to have the property with respect to the trims of $`\operatorname{toFinite}(\mu)` to all
countably generated sub-σ-algebras. There it reduces to closed separable subspaces of $`X` by the
countably generated case, and each closed separable subspace has the property with respect to these
trims by the passage to sub-σ-algebras.

## Main results

* {forward}`TauCeti.HasRNPWith.trim`: the Radon–Nikodým property with respect to $`\mu` gives it
  with respect to the trim of $`\mu` to any sub-σ-algebra on which this trim is σ-finite.
* {forward}`TauCeti.hasRNPWith_iff_forall_isSeparable_of_sigmaFinite`: for a σ-finite measure, the
  Radon–Nikodým property is determined by the closed separable subspaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Lemma 1.3.17 and Theorem 1.3.18.
* J. Diestel and J. J. Uhl, Jr., _Vector Measures_, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III, §1.
-/

public section

open MeasureTheory Filter

namespace TauCeti

variable {S X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Trim

variable {m m0 : MeasurableSpace S} {μ : Measure S}

/-- Under the Radon–Nikodým property with respect to {lean}`μ`, a bounded operator on
$`L^1(\operatorname{trim}(\mu, hm))` is represented by an essentially bounded {lean}`m`-measurable
density. Precomposed with conditional expectation it is an operator on $`L^1(\mu)`, represented by a
bounded density $`\varphi`, and the conditional expectation of $`\varphi` in $`L^\infty` represents
the operator itself. -/
private theorem HasRNPWith.exists_apply_eq_integral_smul_trim [CompleteSpace X]
    (h : HasRNPWith X μ) (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (T : Lp ℝ 1 (μ.trim hm) →L[ℝ] X) :
    ∃ g : S → X, MemLp g ⊤ (μ.trim hm) ∧
      ∀ ψ : Lp ℝ 1 (μ.trim hm), T ψ = ∫ x, ψ x • g x ∂μ.trim hm := by
  have : SigmaFinite μ := SigmaFinite.of_trim hm
  -- Conditional expectation `L¹(μ) → L¹(μ.trim hm)`, onto the `m`-measurable classes.
  set P : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 (μ.trim hm) :=
    (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((condExpL1CLM ℝ hm μ).codRestrict (lpMeas ℝ ℝ m 1 μ) fun f =>
        mem_lpMeas_iff_aestronglyMeasurable.2 (aestronglyMeasurable_condExpL1CLM f))
  -- A bounded density `φ` of `T ∘ P`, and an `m`-measurable version `G` of its conditional
  -- expectation in `L∞`.
  obtain ⟨φ, hφm, hφb, hTφ⟩ := h.exists_apply_eq_integral_smul (T.comp P)
  have hφ : MemLp φ ⊤ μ := memLp_top_of_bound hφm _ hφb
  have hE := aestronglyMeasurable_condExpLinftyCLM ℝ (F := X) (hm := hm) (μ := μ) (hφ.toLp φ)
  set G := hE.mk _
  have hG : StronglyMeasurable[m] G := hE.stronglyMeasurable_mk
  have hGm : MemLp G ⊤ (μ.trim hm) := by
    rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_trim hm hG,
      ← eLpNorm_congr_ae hE.ae_eq_mk]
    exact (Lp.memLp _).eLpNorm_lt_top
  refine ⟨G, hGm, fun ψ => ?_⟩
  -- An `m`-measurable representative `ψ'` of `ψ`, and its class `Ψ` in `L¹(μ)`, with `P Ψ = ψ`.
  set ψ' := (Lp.aestronglyMeasurable ψ).mk ψ
  have hψ' : StronglyMeasurable[m] ψ' := (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk
  have hψψ' : ψ =ᵐ[μ.trim hm] ψ' := (Lp.aestronglyMeasurable ψ).ae_eq_mk
  set Ψm : lpMeas ℝ ℝ m 1 μ := (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).symm ψ
  set Ψ : Lp ℝ 1 μ := Ψm.val
  have hΨ : Ψ =ᵐ[μ] ψ' := (lpTrimToLpMeas_ae_eq hm ψ).trans (ae_eq_of_ae_eq_trim hψψ')
  have hPΨ : P Ψ = ψ := by
    simp only [P, ContinuousLinearMap.comp_apply]
    rw [show (condExpL1CLM ℝ hm μ).codRestrict (lpMeas ℝ ℝ m 1 μ) _ Ψ = Ψm from
      Subtype.ext (condExpL1CLM_lpMeas Ψm)]
    simp [Ψm]
  have hψi : Integrable ψ' μ := (integrable_congr hΨ).1 (L1.integrable_coeFn _)
  calc T ψ = T (P Ψ) := by rw [hPΨ]
    _ = ∫ x, Ψ x • φ x ∂μ := hTφ Ψ
    _ = ∫ x, ψ' x • hφ.toLp φ x ∂μ := integral_congr_ae (hΨ.smul hφ.coeFn_toLp.symm)
    _ = ∫ x, ψ' x • condExpLinftyCLM ℝ X hm μ (hφ.toLp φ) x ∂μ :=
        (integral_smul_condExpLinftyCLM_of_aestronglyMeasurable ℝ _
          hψ'.aestronglyMeasurable hψi).symm
    _ = ∫ x, ψ' x • G x ∂μ := integral_congr_ae (EventuallyEq.rfl.smul hE.ae_eq_mk)
    _ = ∫ x, ψ' x • G x ∂μ.trim hm := integral_trim hm (hψ'.smul hG)
    _ = ∫ x, ψ x • G x ∂μ.trim hm := integral_congr_ae (hψψ'.symm.smul .rfl)

/-- *The Radon–Nikodým property passes to sub-σ-algebras.* If a real normed space {lean}`X` has the
Radon–Nikodým property with respect to {lean}`μ`, then it has it with respect to the trim
{lean}`μ.trim hm` of {lean}`μ` to every sub-σ-algebra {lean}`m` on which this trim is σ-finite, in
particular to every sub-σ-algebra when {lean}`μ` is finite. -/
theorem HasRNPWith.trim (h : HasRNPWith X μ) (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] :
    @HasRNPWith S m X _ _ (μ.trim hm) := by
  have : SigmaFinite μ := SigmaFinite.of_trim hm
  by_cases hX : CompleteSpace X
  · exact (@hasRNPWith_iff_forall_exists_apply_eq_integral_smul ℝ S X _ _ m (μ.trim hm)).2
      (h.exists_apply_eq_integral_smul_trim hm)
  -- In an incomplete space the property forces `μ = 0`.
  by_cases hμ : μ = 0
  · subst hμ
    rw [zero_trim]
    exact @hasRNPWith_zero S m X _ _
  · exact absurd (h.completeSpace (ν := μ.toFinite) (by rwa [Ne, toFinite_eq_zero_iff])
      (toFinite_absolutelyContinuous μ)) hX

end Trim

variable [MeasurableSpace S] {μ : Measure S}

/-- *Separable determination of the Radon–Nikodým property for σ-finite measures.* A real normed
space has the Radon–Nikodým property with respect to a σ-finite measure {lean}`μ` exactly when each
of its closed separable subspaces has it. The measurable space is arbitrary. -/
theorem hasRNPWith_iff_forall_isSeparable_of_sigmaFinite [SigmaFinite μ] :
    HasRNPWith X μ ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) →
      TopologicalSpace.IsSeparable (E : Set X) → HasRNPWith E μ := by
  refine ⟨fun h E hE _ => h.submodule E hE, fun h => ?_⟩
  -- Pass to the equivalent finite measure `μ.toFinite`.
  have h' (E : Submodule ℝ X) (hE : IsClosed (E : Set X))
      (hEsep : TopologicalSpace.IsSeparable (E : Set X)) : HasRNPWith E μ.toFinite :=
    (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ) (toFinite_absolutelyContinuous μ)).1
      (h E hE hEsep)
  refine (hasRNPWith_congr_ac (absolutelyContinuous_toFinite μ)
    (toFinite_absolutelyContinuous μ)).2 <|
      hasRNPWith_of_forall_countablyGenerated_trim fun m hm hmcg => ?_
  exact (@hasRNPWith_iff_forall_isSeparable S m X _ _ _ hmcg).2 fun E hE hEsep =>
    (h' E hE hEsep).trim hm

end TauCeti
