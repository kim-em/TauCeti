/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Analysis.Fredholm.VanishingStabilizer
import TauCeti.MeasureTheory.Function.Lp.VanishingOn
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of bounded support over the strip

A Fredholm operator $`D` with values in $`L^p(\mathbb{R} \times [0, 1], W)` need not be onto.
Adjoining a finite-dimensional space $`S` of sections that complements the range of $`D` makes the
stabilized operator $`(\xi, \sigma) \mapsto D \xi + \sigma` onto. The linear gluing of operators
over the strip
({name}`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`)
needs such stabilizers whose sections vanish near the ends that are glued. This file provides them
for every finite $`p`.

* *Bounded support.* If every element of a finite-dimensional space of $`L^p` sections vanishes
  for $`|s|` large, they all vanish beyond a common bound $`T`
  ({forward}`TauCeti.StripSobolev.exists_forall_ae_eq_zero_of_finiteDimensional`, an instance of the
  general {name}`Submodule.FG.exists_forall_ae_eq_zero_of_antitone`), so beyond any $`T' \ge T`
  they vanish on either side ({forward}`TauCeti.StripSobolev.ae_subtypeL_eq_zero_of_lt`,
  {forward}`TauCeti.StripSobolev.ae_subtypeL_eq_zero_of_lt_neg`).
* *Stabilizers.* For $`p \ne \infty`, a Fredholm operator $`D` from a Banach space into $`L^p` has a
  finite-dimensional stabilizer $`S`, a topological complement of its range, whose sections all
  vanish for $`|s|` beyond some $`T`, and the stabilized operator has a bounded linear right inverse
  ({forward}`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`). This is the
  general {name}`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`
  for the function $`|s|`.
* *Gluing Fredholm pieces.* For two first-order operators $`D_1`, $`D_2` over the strip with
  matching ends, Fredholm on $`\operatorname{jetClosure}(p, S)`, such stabilizers $`S_1` and $`S_2`
  stabilize every glued operator $`D_R` with a long neck, with right inverses of $`D_R \oplus j_R`
  bounded independently of $`R`
  ({forward (full := TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm)}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞}

/-- *Bounded support of finitely many sections.* If every section of a finite-dimensional space of
$`L^p` sections vanishes for $`|s|` large, they all vanish for $`|s|` beyond a common bound $`T`. -/
theorem exists_forall_ae_eq_zero_of_finiteDimensional {S : Submodule ℝ (Lp W p stripMeasure)}
    [FiniteDimensional ℝ S] (hS : ∀ η ∈ S, ∃ T : ℝ, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) :
    ∃ T : ℝ, ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0 :=
  Submodule.FG.exists_forall_ae_eq_zero_of_antitone (s := fun T ↦ {z : ℝ × ℝ | T < |z.1|})
    ((Submodule.fg_iff_finiteDimensional S).2 inferInstance)
    (fun _ _ hTT' _ hz ↦ hTT'.trans_lt hz) hS

variable [Fact (1 ≤ p)]

/-- Sections of {lean}`S` vanishing for $`|s| > T` vanish for $`s > T'` whenever $`T \le T'`: as a
stabilizer {lean}`S.subtypeL` of the left piece of a gluing, they vanish beyond its glued end. -/
theorem ae_subtypeL_eq_zero_of_lt {S : Submodule ℝ (Lp W p stripMeasure)} {T T' : ℝ}
    (hT : ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) (hTT' : T ≤ T') (σ : S) :
    ∀ᵐ z ∂stripMeasure, T' < z.1 → S.subtypeL σ z = 0 := by
  filter_upwards [hT σ σ.property] with z hz h using
    hz (hTT'.trans_lt (h.trans_le (le_abs_self _)))

/-- Sections of {lean}`S` vanishing for $`|s| > T` vanish for $`s < -T'` whenever $`T \le T'`: as a
stabilizer {lean}`S.subtypeL` of the right piece of a gluing, they vanish beyond its glued end. -/
theorem ae_subtypeL_eq_zero_of_lt_neg {S : Submodule ℝ (Lp W p stripMeasure)} {T T' : ℝ}
    (hT : ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) (hTT' : T ≤ T') (σ : S) :
    ∀ᵐ z ∂stripMeasure, z.1 < -T' → S.subtypeL σ z = 0 := by
  filter_upwards [hT σ σ.property] with z hz h using
    hz (hTT'.trans_lt (lt_neg_of_lt_neg h |>.trans_le (neg_le_abs _)))

end TauCeti.StripSobolev

namespace ContinuousLinearMap

open TauCeti.StripSobolev

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Stabilizers of bounded support.* For $`p \ne \infty`, a Fredholm operator {lean}`D` from a
Banach space into $`L^p(\mathbb{R} \times [0, 1], W)` has a stabilizer $`S` that is a topological
complement of the range of {lean}`D`, hence finite-dimensional and isomorphic to the cokernel of
{lean}`D`, whose sections all vanish for $`|s|` beyond some $`T`. The stabilized operator
$`(\xi, \sigma) \mapsto D \xi + \sigma` has a bounded linear right inverse $`Q`. -/
theorem IsFredholm.exists_isTopCompl_forall_ae_eq_zero {D : E →L[ℝ] Lp W p stripMeasure}
    (hD : D.IsFredholm) (hp : p ≠ ∞) :
    ∃ S : Submodule ℝ (Lp W p stripMeasure), S.IsTopCompl D.range ∧ FiniteDimensional ℝ S ∧
      (∃ T : ℝ, ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) ∧
      ∃ Q : Lp W p stripMeasure →L[ℝ] E × S,
        (D.coprod S.subtypeL).comp Q = ContinuousLinearMap.id ℝ _ :=
  hD.exists_isTopCompl_forall_ae_eq_zero_of_measurable
    (continuous_abs.comp continuous_fst).measurable hp

end ContinuousLinearMap

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]

/-- *Stabilized linear gluing of Fredholm pieces.* Let $`D_1` and $`D_2` be first-order operators
over the strip, from {lean}`jetClosure p S` to $`L^p`, $`p \ne \infty`, with essentially bounded
coefficient fields {lean}`M₁` and {lean}`M₂` whose ends match, and suppose that $`D_1` and $`D_2`
are Fredholm. There are finite-dimensional stabilizers $`S_1` and $`S_2`, topological complements of
the ranges of $`D_1` and $`D_2`, whose sections vanish for $`s > T` and for $`s < -T` respectively,
such that the stabilized operators $`(\xi, \sigma) \mapsto D_i \xi + \sigma` have bounded linear
right inverses $`Q_i`, and for every sufficiently long neck the glued operator $`D_R`, stabilized by
the translates $`j_R` of $`S_1` and $`S_2` to the two ends of the neck
({name}`TauCeti.StripSobolev.gluedStabilizer`), has a bounded linear right inverse of norm at most
$`4 (\|Q_1\| + \|Q_2\|)`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).IsFredholm) :
    ∃ S₁ S₂ : Submodule ℝ (Lp W p stripMeasure),
      S₁.IsTopCompl ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → S₂.subtypeL σ z = 0) ∧
      ∃ (Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁)
        (Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂),
        (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod
            S₁.subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
            S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
          (((jetOperator p stripMeasure
              (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
              (jetClosure p S).subtypeL).coprod (gluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp
              Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖) := by
  obtain ⟨S₁, hc₁, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ := hD₁.exists_isTopCompl_forall_ae_eq_zero hp
  obtain ⟨S₂, hc₂, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ := hD₂.exists_isTopCompl_forall_ae_eq_zero hp
  have hι₁ := ae_subtypeL_eq_zero_of_lt hT₁ (le_max_left T₁ T₂)
  have hι₂ := ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)
  exact ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, _, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂,
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁
      hQ₂⟩

end TauCeti.StripSobolev
