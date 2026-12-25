/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.Integration
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditioning a function of a known and an independent variable

Let $`m` be a sub-σ-algebra, $`X` an $`m`-measurable random variable and $`Y` a random variable
independent of $`m`. Given the information in $`m`, the value of $`X` is known while $`Y` keeps its
law, so the conditional expectation of $`f(X, Y)` is obtained by freezing $`X` and integrating $`Y`
out:

$`E[f(X, Y) \mid m] = (x \mapsto E[f(x, Y)]) \circ X`  almost everywhere.

This is the computation behind every Markov property of a process with independent increments:
the state at a later time is a function of the present state, which is known, and of an increment
independent of the past.

The proof checks the defining property on each event $`A` of $`m`: restricted to $`A`, the joint law
of $`X` and $`Y` is the product of the restricted law of $`X` and the law of $`Y`, and Fubini's
theorem integrates $`Y` out first.

Information independent of what is already known cannot improve a prediction: let $`m_1` and $`m_2`
be sub-σ-algebras of the ambient σ-algebra that are independent under $`\mu`, and let $`m \le m_1`.
If $`f` is known to $`m_1`, then $`E[f | m \sqcup m_2] = E[f | m]` $`\mu`-almost everywhere. No
finiteness of $`\mu` is assumed. The proof compares set integrals over the π-system of intersections
generating $`m \sqcup m_2` ({name}`ProbabilityTheory.Indep.setIntegral_eq_of_measurableSet_sup`).
The analogue for relative conditional expectations is
{name (scope := "TauCeti.Probability.Independence.RelativeCondExp")}`TauCeti.IsRelativeCondExp.sup_of_indep`,
in a separate module.

## Main declarations

* {forward}`TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep`: on an event of $`m`, the
  joint law of $`X` and $`Y` is a product measure.
* {forward}`TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`: the conditional
  expectation of $`f(X, Y)` given $`m`.
* {forward}`TauCeti.Probability.integral_comp_prodMk_eq_integral_integral_of_indep`: its
  expectation, with $`Y` integrated out first.
* {forward}`ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup`: extra information
  independent of the future does not change the conditional prediction of a past/future observable.
* {forward}`ProbabilityTheory.Indep.condExp_sup_eq`: *adjoining independent information.* For
  sub-σ-algebras $`m \le m_1` and $`m_2` of the ambient σ-algebra with $`m_1` and $`m_2`
  independent, if $`f` is known to $`m_1`, then $`\mu[f | m \sqcup m_2] = \mu[f | m]` $`\mu`-almost
  everywhere.
* {forward}`ProbabilityTheory.Indep.condExp_smul_sup_eq`,
  {forward}`ProbabilityTheory.Indep.condExp_smul_eq`,
  {forward}`ProbabilityTheory.Indep.condExp_smul_sup_sub_eq`: *conditioning a product with an
  independent bounded factor.* If $`a` is known to $`m_1` and $`g` is bounded and known to $`m_2`,
  then $`\mu[a \cdot g | m \sqcup m_2] = \mu[a | m] \cdot g` and
  $`\mu[a \cdot g | m] = \mu[a | m] \cdot E g`.

## References

* S. E. Shreve, _Stochastic Calculus for Finance II: Continuous-Time Models_, Springer, 2004,
  Lemma 2.3.4 (the Independence Lemma).
* D. Williams, _Probability with Martingales_, Cambridge University Press, 1991, §9.7(k)
  (dropping an independent σ-algebra from the conditioning).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}

/-- Restricted to an event {lean}`A` of {lean}`m`, the joint law of an {lean}`m`-measurable
{lean}`X` and of a {lean}`Y` independent of {lean}`m` is the product of the law of {lean}`X` under
{lean}`μ.restrict A` and the law of {lean}`Y`. -/
theorem map_restrict_prodMk_eq_prod_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (μ.restrict A).map (fun ω ↦ (X ω, Y ω)) = ((μ.restrict A).map X).prod (μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  simp only [Measure.map_apply (hX'.prodMk hY) (hs.prod ht), Measure.map_apply hX' hs,
    Measure.map_apply hY ht, Measure.restrict_apply' (hm A hA), Set.mk_preimage_prod]
  -- The event `{X ∈ s} ∩ A` lies in `m`, so it is independent of `{Y ∈ t}`.
  rw [mul_comm, ← (Indep_iff _ _ μ).1 hindep _ _ ⟨t, ht, rfl⟩ ((hX hs).inter hA)]
  congr 1
  ac_rfl

/-- *Freezing the known variable.* If {lean}`X` is {lean}`m`-measurable and {lean}`Y` is independent
of {lean}`m`, the conditional expectation of $`f(X, Y)` given {lean}`m` is almost everywhere the
integral of $`y \mapsto f(X(\omega), y)` against the law of {lean}`Y`. -/
theorem condExp_comp_prodMk_ae_eq_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    μ[fun ω ↦ f (X ω, Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY
  have hg : StronglyMeasurable fun x ↦ ∫ y, f (x, y) ∂(μ.map Y) := hf.integral_prod_right'
  -- On an event `A` of `m`, Fubini's theorem for the product law integrates `Y` out first.
  have key (A : Set Ω) (hA : MeasurableSet[m] A) :
      IntegrableOn (fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) A μ ∧
        ∫ ω in A, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ = ∫ ω in A, f (X ω, Y ω) ∂μ := by
    have hprod := map_restrict_prodMk_eq_prod_of_indep hm hX hY hindep hA
    have hfi : Integrable f (((μ.restrict A).map X).prod (μ.map Y)) := by
      rw [← hprod, integrable_map_measure hf.aestronglyMeasurable hXY.aemeasurable]
      exact hint.integrableOn
    refine ⟨(integrable_map_measure hg.aestronglyMeasurable hX'.aemeasurable).1
      hfi.integral_prod_left, ?_⟩
    rw [← integral_map hXY.aemeasurable hf.aestronglyMeasurable, hprod, integral_prod _ hfi,
      integral_map hX'.aemeasurable hg.aestronglyMeasurable]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (g := fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) hm hint
    (fun A hA _ ↦ (key A hA).1) (fun A hA _ ↦ (key A hA).2)
    (hg.comp_measurable hX).aestronglyMeasurable).symm

/-- *Integrating out an independent variable.* If {lean}`X` is {lean}`m`-measurable and {lean}`Y` is
independent of {lean}`m`, the expectation of $`f(X, Y)` is the expectation of
$`y \mapsto f(X(\omega), y)` integrated against the law of {lean}`Y`. -/
theorem integral_comp_prodMk_eq_integral_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    ∫ ω, f (X ω, Y ω) ∂μ = ∫ ω, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ := by
  rw [← integral_condExp hm,
    integral_congr_ae (condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hY hindep hf hint)]

end TauCeti.Probability

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m₁ m₂ m₃ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If {lean}`m₂` is independent of {lean}`m₃`, then an integrable observable of $`m_1 \sqcup m_3`,
with $`m_1 \le m_2`, has the same conditional expectation given {lean}`m₂` as given {lean}`m₁`. Thus
the extra information in {lean}`m₂` does not help predict such an observable. -/
theorem condExp_eq_of_le_of_stronglyMeasurable_sup (h : Indep m₂ m₃ μ)
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) {f : Ω → E}
    (hf : StronglyMeasurable[m₁ ⊔ m₃] f) (hint : Integrable f μ) :
    μ[f | m₂] =ᵐ[μ] μ[f | m₁] := by
  -- Factor through the diagonal into m₁.prod m₃, not the ambient product σ-algebra.
  let : MeasurableSpace (Ω × Ω) := m₁.prod m₃
  have hdiag : (m₁.prod m₃).comap (fun ω => (ω, ω)) = m₁ ⊔ m₃ := by
    simpa only [MeasurableSpace.comap_id, id_eq] using
      (MeasurableSpace.comap_prodMk (mβ := m₁) (mγ := m₃) id id)
  have hf' : StronglyMeasurable[(m₁.prod m₃).comap (fun ω => (ω, ω))] f :=
    hdiag.symm ▸ hf
  obtain ⟨g, hg, rfl⟩ := hf'.exists_eq_measurable_comp
  have hY : @Measurable Ω Ω mΩ m₃ id := measurable_id.mono h₃ le_rfl
  have hX : @Measurable Ω Ω m₂ m₁ id := measurable_id.mono h₁₂ le_rfl
  have hbig := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mα := m₁) (mβ := m₃) h₂ hX hY (by simpa using h.symm) hg
    (by simpa only [Function.comp_def, id_eq] using hint)
  have hsmall := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mα := m₁) (mβ := m₃) (h₁₂.trans h₂) measurable_id hY
    (by simpa using indep_of_indep_of_le_left h h₁₂ |>.symm) hg
    (by simpa only [Function.comp_def, id_eq] using hint)
  exact hbig.trans hsmall.symm

end ProbabilityTheory.Indep

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open scoped ENNReal in
/-- *Adjoining independent information.* Let {lean}`m₁` and {lean}`m₂` be sub-σ-algebras of the
ambient σ-algebra that are independent under {lean}`μ`, let $`m \le m_1`, and let {lean}`f` be
almost everywhere strongly {lean}`m₁`-measurable. Then conditioning {lean}`f` on $`m \sqcup m_2`
gives {lean}`μ`-almost everywhere the same result as conditioning on {lean}`m`. One may take
$`m_1 = \sigma(f_0) \sqcup m` for a strongly measurable representative $`f_0` of {lean}`f`. The
measure {lean}`μ` need not be finite: if it has infinite total mass, an integrable {lean}`f`
vanishes almost everywhere ({name}`ProbabilityTheory.Indep.ae_eq_zero_of_measure_univ_eq_top`). -/
theorem condExp_sup_eq (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {f : Ω → E} (hf : AEStronglyMeasurable[m₁] f μ) :
    μ[f | m ⊔ m₂] =ᵐ[μ] μ[f | m] := by
  by_cases hint : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hint, Filter.EventuallyEq.rfl]
  by_cases hμ : μ Set.univ = ∞
  · have hf0 := h.ae_eq_zero_of_measure_univ_eq_top hμ hint hf
    exact (condExp_congr_ae hf0).trans (by simp only [condExp_zero, Filter.EventuallyEq.rfl])
      |>.trans (condExp_congr_ae hf0).symm
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le (hm.trans h₁) h₂) hint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left)).symm
  exact h.setIntegral_eq_of_measurableSet_sup hm h₁ h₂ integrable_condExp hint
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hm) hf
    (fun t ht ↦ setIntegral_condExp (hm.trans h₁) hint ht) hs

section Smul

variable {a : Ω → ℝ} {g : Ω → E}

/-- *Conditioning on the information of an independent factor.* Let $`m \le m_1`, let {lean}`a` be
integrable and {lean}`m₁`-measurable, and let {lean}`g` be bounded and measurable for a σ-algebra
{lean}`m₂` independent of {lean}`m₁`. Given $`m \sqcup m_2`, the factor {lean}`g` is known and the
best prediction of {lean}`a` is still {forward_lean}`E[a | m]`. -/
theorem condExp_smul_sup_eq (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m ⊔ m₂] =ᵐ[μ] μ[a | m] • g := by
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := m ⊔ m₂) hai
    (hai.smul_of_top_left hgb) (hg.mono le_sup_right)
  filter_upwards [hpull, h.condExp_sup_eq hm h₁ h₂ ha] with ω hω₁ hω₂
  rw [hω₁, Pi.smul_apply', Pi.smul_apply', hω₂]

/-- *Conditioning a product with an independent bounded factor.* Let $`m \le m_1`, let {lean}`a` be
integrable and {lean}`m₁`-measurable, and let {lean}`g` be bounded and measurable for a σ-algebra
{lean}`m₂` independent of {lean}`m₁`. Then $`E[a \cdot g | m] = E[a | m] \cdot E g`. -/
theorem condExp_smul_eq [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m] =ᵐ[μ] fun ω => μ[a | m] ω • ∫ x, g x ∂μ := by
  have hmΩ : m ≤ mΩ := hm.trans h₁
  -- Condition first on `m ⊔ m₂`, where `g` is known, then on `m`, which is independent of `g`.
  have htower := condExp_condExp_of_le (μ := μ) (f := a • g) le_sup_left (sup_le hmΩ h₂)
  have hsup := condExp_congr_ae (m := m) (h.condExp_smul_sup_eq hm h₁ h₂ ha hai hg hgb)
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := m) (f := μ[a | m])
    stronglyMeasurable_condExp.aestronglyMeasurable (integrable_condExp.smul_of_top_left hgb)
    (hgb.integrable le_top)
  have hindg : μ[g | m] =ᵐ[μ] fun _ => ∫ x, g x ∂μ := by
    have hind := condExp_indep_eq h₂ hmΩ hg.stronglyMeasurable_mk
      (indep_of_indep_of_le_right h.symm hm)
    have hmk : g =ᵐ[μ] hg.mk g := hg.ae_eq_mk
    filter_upwards [condExp_congr_ae (m := m) hmk, hind] with ω hω₁ hω₂
    rw [hω₁, hω₂, integral_congr_ae hmk]
  filter_upwards [htower, hsup, hpull, hindg] with ω hω₁ hω₂ hω₃ hω₄
  rw [← hω₁, hω₂, hω₃, Pi.smul_apply', hω₄]

/-- *The conditional difference revealing an independent factor.* Under the hypotheses of
{name}`ProbabilityTheory.Indep.condExp_smul_eq`, adjoining {lean}`m₂` to {lean}`m` changes the
conditional expectation of $`a \cdot g` by $`E[a | m] \cdot (g - E g)`. -/
theorem condExp_smul_sup_sub_eq [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) (hm : m ≤ m₁)
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m ⊔ m₂] - μ[a • g | m] =ᵐ[μ] fun ω => μ[a | m] ω • (g ω - ∫ x, g x ∂μ) := by
  filter_upwards [h.condExp_smul_sup_eq hm h₁ h₂ ha hai hg hgb,
    h.condExp_smul_eq hm h₁ h₂ ha hai hg hgb] with ω hω₁ hω₂
  rw [Pi.sub_apply, hω₁, hω₂, Pi.smul_apply', smul_sub]

end Smul

end ProbabilityTheory.Indep
