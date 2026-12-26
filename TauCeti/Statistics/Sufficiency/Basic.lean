/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Disintegration.CDFToKernel
import TauCeti.Probability.Kernel.Disintegration.Map
import TauCeti.Probability.Kernel.Disintegration.StandardBorel
import scripts.DocRoles

set_option doc.verso true

/-!
# Sufficient and minimal sufficient statistics

This file defines sufficient and minimal sufficient statistics for parametric families of measures
and develops the conditional-expectation characterization of sufficiency:

* {forward}`TauCeti.IsSufficientStatistic` $`P` $`T`: $`T : X \to S` is measurable and there exists
  a single Markov kernel $`K : \operatorname{Kernel}(S, X)` disintegrating every joint law
  $`(x \mapsto (T(x), x))_* (P \theta)` as $`T_* (P \theta) \otimes_m K`.
* {forward}`TauCeti.isSufficientStatistic_of_forall_setLIntegral_eq`,
  {forward}`TauCeti.isSufficientStatistic_iff_forall_setLIntegral_eq`: rectangle introduction and
  characterization lemmas for sufficiency of finite families.
* {forward}`TauCeti.IsSufficientStatistic.sFinite`, {forward}`TauCeti.isSufficientStatistic_id_iff`:
  sufficiency implies s-finiteness of every model law, characterizing identity sufficiency.
* {forward}`TauCeti.IsSufficientStatistic.comp_of_ae_leftInverse`,
  {forward}`TauCeti.isSufficientStatistic_comp_iff_of_ae_leftInverse`,
  {forward}`TauCeti.IsMinimalSufficientStatistic.comp_of_ae_leftInverse`,
  {forward}`TauCeti.isMinimalSufficientStatistic_comp_iff_of_ae_leftInverse`: transport of
  sufficiency and minimal sufficiency under recodings that are invertible almost everywhere.
* {forward}`TauCeti.IsSufficientStatistic.kernel_comp`,
  {forward}`TauCeti.IsSufficientStatistic.sumElim_kernel_comp`: preservation of sufficiency under
  kernel mixtures, retaining the same common Markov kernel.
* {forward}`TauCeti.IsMinimalSufficientStatistic` at universe parameters $`u, v, w, r` applied to
  $`P` and $`T`: $`T` is sufficient and factors $`P \theta`-almost everywhere through every
  sufficient statistic $`U : X \to S'` whose codomain {forward_lean}`(S' : Type r)` lies in the
  explicit universe parameter $`r`, via a measurable map $`\varphi : S' \to S`.
* {forward}`TauCeti.IsMinimalSufficientStatistic.exists_ae_eq_comp_of_max_universe`: elimination of
  minimal sufficiency at universe $`\max(r, r')` against sufficient statistics with codomain in
  {forward_lean}`Type r'`.
* {forward}`TauCeti.isSufficientStatistic_iff_exists_condExp_ae_eq`: on a nonempty standard Borel
  space $`X`, a measurable statistic $`T` is sufficient for a family of finite measures $`P` if and
  only if every bounded measurable $`\varphi : X \to \mathbb{R}` admits a single measurable
  $`\psi : S \to \mathbb{R}` with $`(P \theta)[\varphi \mid \operatorname{comap}(T)] = \psi \circ T`
  holding $`P \theta`-almost everywhere for all $`\theta`.

The generic disintegration infrastructure used here lives in
{module}`TauCeti.Probability.Kernel.Disintegration.Map`,
{module}`TauCeti.Probability.Kernel.Disintegration.CDFToKernel`, and
{module}`TauCeti.Probability.Kernel.Disintegration.StandardBorel`. The converse direction
({forward}`TauCeti.isSufficientStatistic_of_exists_condExp_ae_eq`) adapts Mathlib's
{name (full := ProbabilityTheory.Kernel.condKernelReal)}`condKernelReal` construction
({name (full := ProbabilityTheory.stieltjesOfMeasurableRat)}`stieltjesOfMeasurableRat`,
{name (full := ProbabilityTheory.isRatCondKernelCDF_preCDF)}`isRatCondKernelCDF_preCDF`,
{name (full := ProbabilityTheory.isCondKernelCDF_stieltjesOfMeasurableRat)}`isCondKernelCDF_stieltjesOfMeasurableRat`,
{name (full := ProbabilityTheory.compProd_toKernel)}`compProd_toKernel`, and
{name (full := ProbabilityTheory.Kernel.borelMarkovFromReal)}`Kernel.borelMarkovFromReal` from
{module}`Mathlib.Probability.Kernel.Disintegration.StandardBorel`, the Mathlib file
CDFToKernel.lean, the Mathlib file MeasurableStieltjes.lean, and the Mathlib file CondCDF.lean),
replacing {name (full := ProbabilityTheory.preCDF)}`preCDF` with the parameter-free
conditional-expectation versions.

## References

* J. Pfanzagl, _Parametric Statistical Theory_, de Gruyter (1994), Definitions 1.1.1 (p. 2) and
  1.4.1 (p. 12), Corollary 1.3.11 (p. 10).
* M. J. Schervish, _Theory of Statistics_, Springer (1995), Definitions 2.8 (p. 85) and 2.28
  (p. 92).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {Θ X S S' F : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace S']

/-! ### Sufficient statistics -/

/-- A statistic $`T : X \to S` is sufficient for a family of measures {lean}`P : Θ → Measure X` if
{lean}`T` is measurable and there exists a single Markov kernel $`K : \operatorname{Kernel}(S, X)`
disintegrating every joint law $`(x \mapsto (T(x), x))_* (P \theta)` as
$`T_* (P \theta) \otimes_m K`. -/
def IsSufficientStatistic (P : Θ → Measure X) (T : X → S) : Prop :=
  Measurable T ∧ ∃ K : Kernel S X, IsMarkovKernel K ∧
    ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K

/-- Unfolding lemma for {name}`IsSufficientStatistic`. -/
theorem isSufficientStatistic_def {P : Θ → Measure X} {T : X → S} :
    IsSufficientStatistic P T ↔
      Measurable T ∧ ∃ K : Kernel S X, IsMarkovKernel K ∧
        ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K :=
  (Iff.rfl)

/-- For a family of finite measures, a measurable statistic {lean}`T` is sufficient if there is a
Markov kernel {lean}`K` matching the joint rectangle masses
{lean}`∀ θ (A : Set S) (B : Set X), ∫⁻ x in T ⁻¹' A, K (T x) B ∂(P θ) = P θ (T ⁻¹' A ∩ B)` for all
measurable $`A` of type {lean}`Set S` and $`B` of type {lean}`Set X`. -/
theorem isSufficientStatistic_of_forall_setLIntegral_eq {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} (hT : Measurable T)
    (K : Kernel S X) [IsMarkovKernel K]
    (hrect : ∀ θ {A : Set S} {B : Set X}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in T ⁻¹' A, K (T x) B ∂P θ = P θ (T ⁻¹' A ∩ B)) :
    IsSufficientStatistic P T :=
  ⟨hT, K, inferInstance, fun θ ↦ (map_prodMk_eq_compProd_iff hT).mpr (hrect θ)⟩

/-- Rectangle characterization of sufficiency for a family of finite measures: {lean}`T` is
sufficient if and only if {lean}`T` is measurable and there exists a single Markov kernel $`K`
matching the joint rectangle masses
$`\int_{T^{-1}(A)} K(T(x), B) \, \mathrm{d}(P \theta)(x) = P \theta (T^{-1}(A) \cap B)` for every
$`\theta` and all measurable $`A` of type {lean}`Set S` and $`B` of type {lean}`Set X`. -/
theorem isSufficientStatistic_iff_forall_setLIntegral_eq {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} :
    IsSufficientStatistic P T ↔
      Measurable T ∧ ∃ K : Kernel S X, IsMarkovKernel K ∧
        ∀ θ {A : Set S} {B : Set X}, MeasurableSet A → MeasurableSet B →
          ∫⁻ x in T ⁻¹' A, K (T x) B ∂P θ = P θ (T ⁻¹' A ∩ B) :=
  ⟨fun ⟨hT, K, hK, hdis⟩ ↦ ⟨hT, K, hK, fun θ _ _ hA hB ↦
    (map_prodMk_eq_compProd_iff hT).mp (hdis θ) hA hB⟩,
    fun ⟨hT, K, _, hrect⟩ ↦ isSufficientStatistic_of_forall_setLIntegral_eq hT K hrect⟩

/-- A sufficient statistic is measurable. -/
@[fun_prop]
theorem IsSufficientStatistic.measurable {P : Θ → Measure X} {T : X → S}
    (h : IsSufficientStatistic P T) : Measurable T :=
  h.1

/-- A sufficient statistic admits a parameter-free Markov kernel disintegrating every joint law
of $`(T, \operatorname{id})`. -/
theorem IsSufficientStatistic.exists_kernel {P : Θ → Measure X} {T : X → S}
    (h : IsSufficientStatistic P T) :
    ∃ K : Kernel S X, IsMarkovKernel K ∧
      ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K :=
  h.2

/-- Every measure in a family admitting a sufficient statistic is s-finite. -/
theorem IsSufficientStatistic.sFinite {P : Θ → Measure X} {T : X → S}
    (h : IsSufficientStatistic P T) (θ : Θ) : SFinite (P θ) := by
  obtain ⟨hT, _, _, hdis⟩ := h
  exact sfinite_of_map_prodMk_eq_compProd hT.aemeasurable (hdis θ)

/-- The identity statistic is sufficient for every family of s-finite measures. -/
@[simp]
theorem isSufficientStatistic_id (P : Θ → Measure X) [∀ θ, SFinite (P θ)] :
    IsSufficientStatistic P id := by
  refine ⟨measurable_id, Kernel.id, inferInstance, fun θ ↦ ?_⟩
  rw [Measure.map_id, Measure.compProd_id, Function.diag_def]
  simp only [id_eq]

/-- The identity statistic is sufficient for a family {lean}`P` if and only if every measure
$`P \theta` is s-finite. -/
@[simp]
theorem isSufficientStatistic_id_iff (P : Θ → Measure X) :
    IsSufficientStatistic P id ↔ ∀ θ, SFinite (P θ) :=
  ⟨fun h ↦ h.sFinite, fun _ ↦ isSufficientStatistic_id P⟩

/-- A constant statistic is sufficient for a nonempty family of probability measures if and only
if all measures in the family are equal. -/
@[simp]
theorem isSufficientStatistic_const_iff [Nonempty Θ] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] (s₀ : S) :
    IsSufficientStatistic P (fun _ ↦ s₀) ↔ ∀ θ₁ θ₂, P θ₁ = P θ₂ := by
  refine ⟨fun h θ₁ θ₂ ↦ ?_, fun hconst ↦ ?_⟩
  · obtain ⟨_, K, _, hdis⟩ := h
    have hrec (θ : Θ) : P θ = K ∘ₘ Measure.dirac s₀ := by
      have hmap : (P θ).map (fun _ : X ↦ s₀) = Measure.dirac s₀ := by
        rw [Measure.map_const, measure_univ, one_smul]
      rw [← comp_map_eq_self_of_map_prodMk_eq_compProd measurable_const (hdis θ), hmap]
    exact (hrec θ₁).trans (hrec θ₂).symm
  · let θ₀ : Θ := Classical.arbitrary Θ
    refine isSufficientStatistic_of_forall_setLIntegral_eq measurable_const
      (Kernel.const S (P θ₀)) fun θ A B _ _ ↦ ?_
    rw [hconst θ θ₀]
    by_cases hs : s₀ ∈ A <;> simp [hs]

/-- Any constant statistic is sufficient for a constant nonempty family of probability measures. -/
theorem isSufficientStatistic_const [Nonempty Θ] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] (hconst : ∀ θ₁ θ₂, P θ₁ = P θ₂) (s₀ : S) :
    IsSufficientStatistic P (fun _ ↦ s₀) :=
  (isSufficientStatistic_const_iff s₀).mpr hconst

/-- Composing a sufficient statistic $`T : X \to S` with a measurable map $`e : S \to S'` that
admits a measurable left inverse $`d : S' \to S` almost everywhere under every $`P \theta` preserves
sufficiency. -/
theorem IsSufficientStatistic.comp_of_ae_leftInverse {P : Θ → Measure X} {T : X → S}
    (h : IsSufficientStatistic P T) {e : S → S'} (he : Measurable e) {d : S' → S}
    (hd : Measurable d) (hae : ∀ θ, d ∘ e ∘ T =ᵐ[P θ] T) :
    IsSufficientStatistic P (e ∘ T) := by
  obtain ⟨hT, K, _, hdis⟩ := h
  refine ⟨he.comp hT, K.comap d hd, inferInstance, fun θ ↦ ?_⟩
  exact map_prodMk_eq_compProd_comap_of_ae_eq hT (he.comp hT) he hd Filter.EventuallyEq.rfl
    (hae θ) (hdis θ)

/-- If $`e : S \to S'` and $`d : S' \to S` are measurable with $`d \circ e \circ T = T`
$`P \theta`-almost everywhere for every $`\theta`, then a measurable statistic {lean}`T` is
sufficient if and only if $`e \circ T` is sufficient. -/
theorem isSufficientStatistic_comp_iff_of_ae_leftInverse {P : Θ → Measure X} {T : X → S}
    (hT : Measurable T) {e : S → S'} (he : Measurable e) {d : S' → S} (hd : Measurable d)
    (hae : ∀ θ, d ∘ e ∘ T =ᵐ[P θ] T) :
    IsSufficientStatistic P (e ∘ T) ↔ IsSufficientStatistic P T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_of_ae_leftInverse he hd hae⟩
  obtain ⟨_, K, _, hdis⟩ := h
  exact ⟨hT, K.comap e he, inferInstance, fun θ ↦
    map_prodMk_eq_compProd_comap_of_ae_eq (he.comp hT) hT hd he (hae θ)
      Filter.EventuallyEq.rfl (hdis θ)⟩

/-- Composing a sufficient statistic with a measurable equivalence preserves sufficiency. -/
theorem IsSufficientStatistic.comp_measurableEquiv {P : Θ → Measure X}
    {T : X → S} (h : IsSufficientStatistic P T) (e : S ≃ᵐ S') :
    IsSufficientStatistic P (e ∘ T) :=
  h.comp_of_ae_leftInverse e.measurable e.symm.measurable fun _ ↦ by simp [Function.comp_def]

/-- Composing a statistic with a measurable equivalence preserves sufficiency. -/
@[simp]
theorem isSufficientStatistic_comp_measurableEquiv_iff {P : Θ → Measure X}
    {T : X → S} (e : S ≃ᵐ S') :
    IsSufficientStatistic P (e ∘ T) ↔ IsSufficientStatistic P T :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_measurableEquiv e.symm,
    fun h ↦ h.comp_measurableEquiv e⟩

/-- A measurable statistic agreeing almost everywhere under every $`P \theta` with a sufficient
statistic is itself sufficient. -/
theorem IsSufficientStatistic.of_ae_eq {P : Θ → Measure X} {T₁ T₂ : X → S}
    (h : IsSufficientStatistic P T₁) (hT₂ : Measurable T₂) (hae : ∀ θ, T₁ =ᵐ[P θ] T₂) :
    IsSufficientStatistic P T₂ := by
  obtain ⟨_, K, hK, hdis⟩ := h
  refine ⟨hT₂, K, hK, fun θ ↦ ?_⟩
  have hpair : (fun x ↦ (T₁ x, x)) =ᵐ[P θ] fun x ↦ (T₂ x, x) :=
    (hae θ).mono fun x hx ↦ congrArg (·, x) hx
  rw [← Measure.map_congr hpair, ← Measure.map_congr (hae θ)]
  exact hdis θ

/-- Mixing a sufficient kernel {lean}`P : Kernel Θ X` against a family of s-finite priors
{lean}`Λ : Ι → Measure Θ` preserves sufficiency of {lean}`T`, with a single common Markov kernel. -/
theorem IsSufficientStatistic.kernel_comp [MeasurableSpace Θ] {P : Kernel Θ X} [IsSFiniteKernel P]
    {T : X → S} (h : IsSufficientStatistic P T) {Ι : Type*} (Λ : Ι → Measure Θ)
    [∀ ι, SFinite (Λ ι)] :
    IsSufficientStatistic (fun ι ↦ P ∘ₘ Λ ι) T := by
  obtain ⟨hT, K, hK, hdis⟩ := h
  exact ⟨hT, K, hK, fun ι ↦ map_prodMk_comp_eq_compProd hT (ae_of_all _ hdis)⟩

/-- Adjoining kernel mixtures $`P \circ_m \Lambda(\iota)` to a sufficient kernel {lean}`P` preserves
sufficiency with a single common Markov kernel shared by {lean}`P` and all mixtures. -/
theorem IsSufficientStatistic.sumElim_kernel_comp [MeasurableSpace Θ] {P : Kernel Θ X}
    [IsSFiniteKernel P] {T : X → S} (h : IsSufficientStatistic P T) {Ι : Type*}
    (Λ : Ι → Measure Θ) [∀ ι, SFinite (Λ ι)] :
    IsSufficientStatistic (Sum.elim P (fun ι ↦ P ∘ₘ Λ ι)) T := by
  obtain ⟨hT, K, hK, hdis⟩ := h
  refine ⟨hT, K, hK, ?_⟩
  rintro (θ | ι)
  · exact hdis θ
  · exact map_prodMk_comp_eq_compProd hT (ae_of_all _ hdis)

/-! ### Minimal sufficient statistics -/

/-- A statistic $`T : X \to S` is minimal sufficient for {lean}`P : Θ → Measure X` (with respect to
the explicit universe parameter $`r`) if it is sufficient and factors almost everywhere under every
$`P \theta` through every sufficient statistic $`U : X \to S'` whose codomain
{forward_lean}`(S' : Type r)` lies in universe $`r`, via a measurable map $`\varphi : S' \to S`. -/
def IsMinimalSufficientStatistic.{u, v, w, r} {Θ : Type u} {X : Type v} {S : Type w}
    [MeasurableSpace X] [MeasurableSpace S] (P : Θ → Measure X) (T : X → S) : Prop :=
  IsSufficientStatistic P T ∧ ∀ (S' : Type r) [MeasurableSpace S'] (U : X → S'),
    IsSufficientStatistic P U → ∃ φ : S' → S, Measurable φ ∧ ∀ θ, T =ᵐ[P θ] φ ∘ U

/-- Unfolding lemma for {name}`IsMinimalSufficientStatistic` at universe parameters $`u, v, w, r`,
making explicit the quantification over sufficient statistics with codomain
{forward_lean}`(S' : Type r)` in universe $`r`. -/
theorem isMinimalSufficientStatistic_def.{u, v, w, r} {Θ : Type u} {X : Type v} {S : Type w}
    [MeasurableSpace X] [MeasurableSpace S] {P : Θ → Measure X} {T : X → S} :
    IsMinimalSufficientStatistic.{u, v, w, r} P T ↔
      IsSufficientStatistic P T ∧ ∀ (S' : Type r) [MeasurableSpace S'] (U : X → S'),
        IsSufficientStatistic P U → ∃ φ : S' → S, Measurable φ ∧ ∀ θ, T =ᵐ[P θ] φ ∘ U :=
  (Iff.rfl)

/-- A minimal sufficient statistic is sufficient. -/
theorem IsMinimalSufficientStatistic.isSufficientStatistic {P : Θ → Measure X} {T : X → S}
    (h : IsMinimalSufficientStatistic P T) : IsSufficientStatistic P T :=
  h.1

/-- A minimal sufficient statistic {name}`IsMinimalSufficientStatistic` at universe parameters
$`u, v, w, r` applied to {lean}`P` and {lean}`T` factors almost everywhere through any sufficient
statistic $`U : X \to S'` whose codomain {forward_lean}`(S' : Type r)` lies in universe $`r`, via a
measurable map $`\varphi : S' \to S`. -/
theorem IsMinimalSufficientStatistic.exists_ae_eq_comp.{u, v, w, r} {Θ : Type u} {X : Type v}
    {S : Type w} [MeasurableSpace X] [MeasurableSpace S] {P : Θ → Measure X} {T : X → S}
    (h : IsMinimalSufficientStatistic.{u, v, w, r} P T) {S' : Type r} [MeasurableSpace S']
    {U : X → S'} (hU : IsSufficientStatistic P U) :
    ∃ φ : S' → S, Measurable φ ∧ ∀ θ, T =ᵐ[P θ] φ ∘ U :=
  h.2 S' U hU

/-- A minimal sufficient statistic {name}`IsMinimalSufficientStatistic` at universe parameters
$`u, v, w, \max(r, r')` applied to {lean}`P` and {lean}`T` factors almost everywhere through any
sufficient statistic $`U : X \to S'` whose codomain {lean}`S'` lies in the smaller universe
$`r'`, by lifting {lean}`S'` via {name}`MeasurableEquiv.ulift`. -/
theorem IsMinimalSufficientStatistic.exists_ae_eq_comp_of_max_universe.{u, v, w, r, r'}
    {Θ : Type u} {X : Type v} {S : Type w} [MeasurableSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} {T : X → S} (h : IsMinimalSufficientStatistic.{u, v, w, max r r'} P T)
    {S' : Type r'} [MeasurableSpace S'] {U : X → S'} (hU : IsSufficientStatistic P U) :
    ∃ φ : S' → S, Measurable φ ∧ ∀ θ, T =ᵐ[P θ] φ ∘ U := by
  let e : S' ≃ᵐ ULift.{r, r'} S' := (MeasurableEquiv.ulift.{r', r}).symm
  obtain ⟨φ, hφ, hfac⟩ := h.exists_ae_eq_comp (hU.comp_measurableEquiv e)
  exact ⟨φ ∘ e, hφ.comp e.measurable, hfac⟩

/-- Any constant statistic is minimal sufficient for a constant nonempty family of probability
measures. -/
theorem isMinimalSufficientStatistic_const [Nonempty Θ] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] (hconst : ∀ θ₁ θ₂, P θ₁ = P θ₂) (s₀ : S) :
    IsMinimalSufficientStatistic P (fun _ ↦ s₀) :=
  ⟨isSufficientStatistic_const hconst s₀, fun _ _ _ _ ↦
    ⟨fun _ ↦ s₀, measurable_const, fun _ ↦ Filter.EventuallyEq.rfl⟩⟩

/-- A constant statistic is minimal sufficient for a nonempty family of probability measures if and
only if all measures in the family are equal. -/
@[simp]
theorem isMinimalSufficientStatistic_const_iff [Nonempty Θ] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] (s₀ : S) :
    IsMinimalSufficientStatistic P (fun _ ↦ s₀) ↔ ∀ θ₁ θ₂, P θ₁ = P θ₂ :=
  ⟨fun h ↦ (isSufficientStatistic_const_iff s₀).mp h.isSufficientStatistic,
    fun hconst ↦ isMinimalSufficientStatistic_const hconst s₀⟩

/-- Composing a minimal sufficient statistic $`T : X \to S` with a measurable map $`e : S \to S'`
that admits a measurable left inverse $`d : S' \to S` almost everywhere under every $`P \theta`
preserves minimal sufficiency. -/
theorem IsMinimalSufficientStatistic.comp_of_ae_leftInverse.{u, v, w, w', r} {Θ : Type u}
    {X : Type v} {S : Type w} {S' : Type w'} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace S'] {P : Θ → Measure X} {T : X → S}
    (h : IsMinimalSufficientStatistic.{u, v, w, r} P T) {e : S → S'} (he : Measurable e)
    {d : S' → S} (hd : Measurable d) (hae : ∀ θ, d ∘ e ∘ T =ᵐ[P θ] T) :
    IsMinimalSufficientStatistic.{u, v, w', r} P (e ∘ T) := by
  refine ⟨h.isSufficientStatistic.comp_of_ae_leftInverse he hd hae, fun U_ty _ U hU ↦ ?_⟩
  obtain ⟨φ, hφ, hfac⟩ := h.exists_ae_eq_comp hU
  exact ⟨e ∘ φ, he.comp hφ, fun θ ↦ (hfac θ).fun_comp e⟩

/-- If $`e : S \to S'` and $`d : S' \to S` are measurable with $`d \circ e \circ T = T`
$`P \theta`-almost everywhere for every $`\theta`, then a measurable statistic {lean}`T` is minimal
sufficient if and only if $`e \circ T` is minimal sufficient. -/
theorem isMinimalSufficientStatistic_comp_iff_of_ae_leftInverse.{u, v, w, w', r}
    {Θ : Type u} {X : Type v} {S : Type w} {S' : Type w'} [MeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace S'] {P : Θ → Measure X} {T : X → S}
    (hT : Measurable T) {e : S → S'} (he : Measurable e) {d : S' → S} (hd : Measurable d)
    (hae : ∀ θ, d ∘ e ∘ T =ᵐ[P θ] T) :
    IsMinimalSufficientStatistic.{u, v, w', r} P (e ∘ T) ↔
      IsMinimalSufficientStatistic.{u, v, w, r} P T := by
  refine ⟨fun h ↦ ⟨(isSufficientStatistic_comp_iff_of_ae_leftInverse hT he hd hae).mp
      h.isSufficientStatistic, fun U_ty _ U hU ↦ ?_⟩,
    fun h ↦ h.comp_of_ae_leftInverse he hd hae⟩
  obtain ⟨φ, hφ, hfac⟩ := h.exists_ae_eq_comp hU
  exact ⟨d ∘ φ, hd.comp hφ, fun θ ↦ (hae θ).symm.trans ((hfac θ).fun_comp d)⟩

/-- Composing a minimal sufficient statistic with a measurable equivalence preserves minimal
sufficiency. -/
theorem IsMinimalSufficientStatistic.comp_measurableEquiv.{u, v, w, w', r} {Θ : Type u}
    {X : Type v} {S : Type w} {S' : Type w'} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace S'] {P : Θ → Measure X} {T : X → S}
    (h : IsMinimalSufficientStatistic.{u, v, w, r} P T) (e : S ≃ᵐ S') :
    IsMinimalSufficientStatistic.{u, v, w', r} P (e ∘ T) :=
  h.comp_of_ae_leftInverse e.measurable e.symm.measurable fun _ ↦ by simp [Function.comp_def]

/-- Composing a statistic with a measurable equivalence preserves minimal sufficiency. -/
@[simp]
theorem isMinimalSufficientStatistic_comp_measurableEquiv_iff.{u, v, w, w', r} {Θ : Type u}
    {X : Type v} {S : Type w} {S' : Type w'} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace S'] {P : Θ → Measure X} {T : X → S}
    (e : S ≃ᵐ S') :
    IsMinimalSufficientStatistic.{u, v, w', r} P (e ∘ T) ↔
      IsMinimalSufficientStatistic.{u, v, w, r} P T :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_measurableEquiv e.symm,
    fun h ↦ h.comp_measurableEquiv e⟩

/-- A measurable statistic agreeing almost everywhere under every $`P \theta` with a minimal
sufficient statistic is itself minimal sufficient. -/
theorem IsMinimalSufficientStatistic.of_ae_eq.{u, v, w, r} {Θ : Type u} {X : Type v} {S : Type w}
    [MeasurableSpace X] [MeasurableSpace S] {P : Θ → Measure X} {T₁ T₂ : X → S}
    (h : IsMinimalSufficientStatistic.{u, v, w, r} P T₁) (hT₂ : Measurable T₂)
    (hae : ∀ θ, T₁ =ᵐ[P θ] T₂) :
    IsMinimalSufficientStatistic.{u, v, w, r} P T₂ := by
  refine ⟨h.isSufficientStatistic.of_ae_eq hT₂ hae, fun S' _ U hU ↦ ?_⟩
  obtain ⟨φ, hφ, hfac⟩ := h.exists_ae_eq_comp hU
  exact ⟨φ, hφ, fun θ ↦ (hae θ).symm.trans (hfac θ)⟩

/-! ### Conditional-expectation characterization of sufficiency -/

/-- If {lean}`T` is sufficient for a family of finite measures {lean}`P`, then every strongly
measurable function $`\varphi : X \to F` integrable under each $`P \theta` admits a single strongly
measurable function $`\psi : S \to F` whose composition $`\psi \circ T` equals
$`(P \theta)[\varphi | \sigma(T)]` almost everywhere for every $`\theta`. -/
theorem IsSufficientStatistic.exists_condExp_ae_eq [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)] {T : X → S}
    (h : IsSufficientStatistic P T) {φ : X → F} (hφ : StronglyMeasurable φ)
    (hint : ∀ θ, Integrable φ (P θ)) :
    ∃ ψ : S → F, StronglyMeasurable ψ ∧
      ∀ θ, (P θ)[φ | MeasurableSpace.comap T inferInstance] =ᵐ[P θ] ψ ∘ T := by
  obtain ⟨hT, K, hK, hdis⟩ := h
  exact ⟨fun s ↦ ∫ y, φ y ∂K s, hφ.integral_kernel, fun θ ↦
    condExp_ae_eq_integral_of_map_prodMk_eq_compProd hT (hdis θ) (hint θ)⟩

/-- On a nonempty standard Borel space {lean}`X`, if every bounded measurable
$`\varphi : X \to \mathbb{R}` has a parameter-free measurable version $`\psi \circ T` of the
conditional expectation $`(P \theta)[\varphi | \sigma(T)]`, then {lean}`T` is sufficient for the
family of finite measures {lean}`P`.

Adapts Mathlib's {name (full := ProbabilityTheory.Kernel.condKernelReal)}`condKernelReal`
construction ({name}`stieltjesOfMeasurableRat`, {name}`isRatCondKernelCDF_preCDF`,
{name}`isCondKernelCDF_stieltjesOfMeasurableRat`, {name}`compProd_toKernel`, and
{name}`Kernel.borelMarkovFromReal`), via {name}`ProbabilityTheory.kernelOfMeasurableRat`,
{name}`ProbabilityTheory.compProd_fst_kernelOfMeasurableRat_of_forall_setIntegral_eq`, and
{name}`MeasureTheory.Measure.compProd_fst_borelMarkovFromReal`, replacing {name}`preCDF` with the
parameter-free conditional expectations of the rational half-line indicators
$`1_{\operatorname{embeddingReal}(X) \le q}`. -/
theorem isSufficientStatistic_of_exists_condExp_ae_eq [StandardBorelSpace X] [Nonempty X]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} (hT : Measurable T)
    (hce : ∀ φ : X → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∃ ψ : S → ℝ, Measurable ψ ∧
        ∀ θ, (P θ)[φ | MeasurableSpace.comap T inferInstance] =ᵐ[P θ] ψ ∘ T) :
    IsSufficientStatistic P T := by
  let e : X → ℝ := embeddingReal X
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal X
  -- Phase 1: choose parameter-free measurable conditional-expectation versions `ψ q` for
  -- the rational half-line indicators `1_{e ≤ q}`.
  have hchoice : ∀ q : ℚ, ∃ ψ : S → ℝ, Measurable ψ ∧
      ∀ θ, (P θ)[(e ⁻¹' Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap T inferInstance] =ᵐ[P θ] ψ ∘ T := fun q ↦
    hce _ (measurable_const.indicator (he.measurable measurableSet_Iic)) ⟨1, fun x ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self (s := e ⁻¹' Iic (q : ℝ))
        (f := fun _ ↦ (1 : ℝ)) (a := x)).trans_eq norm_one⟩
  choose ψ hψm hψce using hchoice
  -- Phase 2: build a single parameter-free Markov kernel `K` from `ψ` via
  -- `kernelOfMeasurableRat` and `Kernel.borelMarkovFromReal`.
  let f : S → ℚ → ℝ := fun s q ↦ ψ q s
  have hfm : Measurable f := measurable_pi_iff.mpr hψm
  let η : Kernel S ℝ := kernelOfMeasurableRat f hfm
  let K : Kernel S X := Kernel.borelMarkovFromReal X η
  -- Phase 3: for each `θ`, verify that `η` disintegrates `(P θ).map (T, e)` via the set-integral
  -- identity, then transport the disintegration back to `(P θ).map (T, id)`.
  refine ⟨hT, K, inferInstance, fun θ ↦ ?_⟩
  let ρX : Measure (S × X) := (P θ).map (fun x ↦ (T x, x))
  let ρ : Measure (S × ℝ) := (P θ).map (fun x ↦ (T x, e x))
  have hρXfst : ρX.fst = (P θ).map T := Measure.fst_map_prodMk hT measurable_id'
  have hρfst : ρ.fst = (P θ).map T := Measure.fst_map_prodMk hT he.measurable
  have hρeq : ρX.map (Prod.map (id : S → S) e) = ρ := by
    rw [Measure.map_map (measurable_id.prodMap he.measurable) (hT.prodMk measurable_id')]
    simp only [ρ, Function.comp_def, Prod.map_apply, id_eq]
  have hint : ∀ q : ℚ, Integrable (fun s ↦ f s q) ρ.fst := fun q ↦ by
    rw [hρfst, integrable_map_measure (hψm q).aestronglyMeasurable hT.aemeasurable]
    exact integrable_condExp.congr (hψce q θ)
  have hreal : ρ.fst ⊗ₘ η = ρ :=
    compProd_fst_kernelOfMeasurableRat_of_forall_setIntegral_eq hfm hint fun hA q ↦
      setIntegral_fst_map_prodMk_eq_measureReal_of_condExp_ae_eq hT he.measurable
        measurableSet_Iic (hψm q).aestronglyMeasurable (hψce q θ) hA
  have hX : ρX.fst ⊗ₘ K = ρX :=
    Measure.compProd_fst_borelMarkovFromReal ρX η (by rw [hρXfst, ← hρfst, hreal, hρeq])
  rw [← hρXfst, hX]

/-- *Conditional-expectation characterization of sufficiency* (Pfanzagl, Corollary 1.3.11): on a
nonempty standard Borel space {lean}`X`, a measurable statistic {lean}`T` is sufficient for a family
of finite measures {lean}`P` if and only if every bounded measurable function
$`\varphi : X \to \mathbb{R}` admits a parameter-free measurable $`\psi : S \to \mathbb{R}` with
$`(P \theta)[\varphi \mid \sigma(T)] = \psi \circ T` holding $`P \theta`-almost everywhere for all
$`\theta`. -/
theorem isSufficientStatistic_iff_exists_condExp_ae_eq [StandardBorelSpace X] [Nonempty X]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} (hT : Measurable T) :
    IsSufficientStatistic P T ↔
      ∀ φ : X → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
        ∃ ψ : S → ℝ, Measurable ψ ∧
          ∀ θ, (P θ)[φ | MeasurableSpace.comap T inferInstance] =ᵐ[P θ] ψ ∘ T := by
  refine ⟨fun h φ hφ ⟨C, hC⟩ ↦ ?_, isSufficientStatistic_of_exists_condExp_ae_eq hT⟩
  have hint : ∀ θ, Integrable φ (P θ) := fun θ ↦
    Integrable.of_bound hφ.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  obtain ⟨ψ, hψ, hce⟩ := h.exists_condExp_ae_eq hφ.stronglyMeasurable hint
  exact ⟨ψ, hψ.measurable, hce⟩

end TauCeti
