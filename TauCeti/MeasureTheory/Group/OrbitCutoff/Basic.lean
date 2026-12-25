/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Fibre
import scripts.DocRoles

set_option doc.verso true

/-!
# Integration over orbit spaces by cutoffs

Let a group $`H` with a measure $`\nu` act measurably on a measure space $`(X, \mu)`. An integral
over the orbit space $`H \backslash X` can be taken on $`X` itself, against a weight whose integral
along every orbit is one. Such a weight is an _orbit cutoff_ ({forward}`MeasureTheory.IsOrbitCutoff`
for ν and β): a measurable $`\beta : X \to [0, \infty]` with $`\int \beta(h \cdot x) \, d\nu(h) = 1`
for every $`x`. For an $`H`-invariant function $`F`, $`\int_{H \backslash X} F` is
$`\int_X F \beta \, d\mu`. No orbit space, section or quotient measure is needed, and the action
need not come from a subgroup acting on its group.

When $`\nu` is invariant under inversion and $`\mu` is $`H`-invariant, both s-finite, the map
$`(x, h) \mapsto h \cdot x` carries $`(\beta \mu) \times \nu` to $`\mu`
({forward}`MeasureTheory.IsOrbitCutoff.measurePreserving_smul`). This is the unfolding identity
$`\int_X \left(\int_H f(h \cdot x) \, d\nu(h)\right) \beta(x) \, d\mu(x) = \int_X f \, d\mu`, from
which the rest follows by Fubini's theorem. In particular an invariant function has the same
distribution under $`\beta \mu` for every cutoff $`\beta`
({forward}`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`), so the integral over the orbit
space does not depend on the cutoff.

{forward}`MeasureTheory.Measure.cutoffMeasure` applied to ν and μ is $`\mu` weighted by a cutoff
chosen once and for all; it is the measure that computes integrals over $`H \backslash X` when the
action has a cutoff ({forward}`MeasureTheory.HasOrbitCutoff`). For a subgroup $`\Gamma` of a group
$`G`, acting by left multiplication with counting measure, {forward}`Subgroup.cutoffMeasure` applied
to Γ and μ computes integrals over $`\Gamma \backslash G`.

This is a measure-theoretic notion, distinct from the topological cutoff functions
{name (scope := "TauCeti.Topology.Algebra.GroupAction.Cutoff")}`TauCeti.MulAction.IsCutoff`:
real-valued nonnegative functions whose translates sum to one at every point and whose support meets
the translates of each compact set for only finitely many group elements. For a countable group with
counting measure an orbit cutoff is a measurable weight whose values along every orbit sum to one
({forward}`MeasureTheory.isOrbitCutoff_count_iff`).

## Main definitions

* {forward}`MeasureTheory.IsOrbitCutoff` for ν and β: $`\beta` is a measurable weight with integral
  one on every orbit.
* {forward}`MeasureTheory.HasOrbitCutoff` for ν and X: the action of $`H` on $`X` has an orbit
  cutoff for $`\nu`.
* {forward}`MeasureTheory.Measure.cutoffMeasure` applied to ν and μ: $`\mu` weighted by a chosen
  orbit cutoff.
* {forward}`Subgroup.cutoffMeasure` applied to Γ and μ: the measure computing integrals over
  $`\Gamma \backslash G`.
* {forward}`MeasureTheory.IsAddOrbitCutoff`, {forward}`MeasureTheory.HasAddOrbitCutoff`,
  {forward}`MeasureTheory.Measure.addCutoffMeasure` and {forward}`AddSubgroup.cutoffMeasure`: the
  same for an additive action. Each result below has an additive form.

## Main results

* {forward}`MeasureTheory.IsOrbitCutoff.measurePreserving_smul`: unfolding,
  $`(\beta \mu) \times \nu \mapsto \mu`.
* {forward}`MeasureTheory.IsOrbitCutoff.lintegral_lintegral_smul_mul`,
  {forward}`MeasureTheory.IsOrbitCutoff.integral_integral_smul`: unfolding for nonnegative and for
  integrable functions.
* {forward}`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity_of_measurePreserving`: an invariant
  $`F` under $`\beta \mu` has the distribution of $`F \circ T` under any measure $`m` unfolding to
  $`\mu` along $`T`.
* {forward}`MeasureTheory.identDistrib_cutoffMeasure_of_measurePreserving`: the same for the measure
  {forward}`MeasureTheory.Measure.cutoffMeasure` applied to ν and μ weighted by the chosen cutoff.
* {forward}`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`: independence of the cutoff.
* {forward}`MeasureTheory.identDistrib_cutoffMeasure_comp`: change of variables along an equivariant
  measure preserving map.

## References

* O. Kallenberg, *Invariant measures and disintegrations with applications to Palm and related
  kernels*, Probab. Theory Related Fields 139 (2007), 285–310, as cited in D. Gentner and G. Last,
  _Palm pairs and the general mass-transport principle_, Math. Z. 267 (2011), §2.
* N. Bourbaki, _Intégration_, chapitre VII, Hermann, 1963.

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), the file src/Lib/Adelic/QuotientMeasure/Basic.lean (its cutoff
predicate, its measure preservation lemma for the product action, its measure preservation lemma for
cutoffs, its identical distribution lemma from unfolding, its identical distribution lemma for orbit
measures, its change of variables lemma for orbit measures) and the file
src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean (its integrability criterion for orbit
measures).
-/

public section

open MeasureTheory Measure ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

section Defs

variable [SMul H X]

omit [SMul H X] in
/-- An *additive orbit cutoff* for the additive action of {lean}`H` on {lean}`X` and the measure
{lean}`ν` on {lean}`H` is a measurable weight $`\beta : X \to [0, \infty]` whose integral along
every orbit is one: $`\int \beta(h +_v x) \, d\nu(h) = 1` for every $`x`. -/
structure IsAddOrbitCutoff [VAdd H X] (ν : Measure H) (β : X → ℝ≥0∞) : Prop where
  /-- An additive orbit cutoff is measurable. -/
  measurable : Measurable β
  /-- An additive orbit cutoff has integral one along every orbit. -/
  lintegral_vadd (x : X) : ∫⁻ h, β (h +ᵥ x) ∂ν = 1

/-- An *orbit cutoff* for the action of {lean}`H` on {lean}`X` and the measure {lean}`ν` on
{lean}`H` is a measurable weight $`\beta : X \to [0, \infty]` whose integral along every orbit is
one: $`\int \beta(h \cdot x) \, d\nu(h) = 1` for every $`x`. Integrating an {lean}`H`-invariant
function against $`\beta \mu` computes its integral over $`H \backslash X`. -/
@[to_additive existing IsAddOrbitCutoff]
structure IsOrbitCutoff (ν : Measure H) (β : X → ℝ≥0∞) : Prop where
  /-- An orbit cutoff is measurable. -/
  measurable : Measurable β
  /-- An orbit cutoff has integral one along every orbit. -/
  lintegral_smul (x : X) : ∫⁻ h, β (h • x) ∂ν = 1

/-- The additive action of {lean}`H` on {lean}`X` *has an orbit cutoff* for the measure {lean}`ν` on
{lean}`H`. -/
class HasAddOrbitCutoff (ν : Measure H) (X : Type*) [MeasurableSpace X] [VAdd H X] : Prop where
  /-- Some weight is an additive orbit cutoff. -/
  exists_isAddOrbitCutoff : ∃ β : X → ℝ≥0∞, IsAddOrbitCutoff ν β

/-- The action of {lean}`H` on {lean}`X` *has an orbit cutoff* for the measure {lean}`ν` on
{lean}`H`. -/
@[to_additive existing HasAddOrbitCutoff]
class HasOrbitCutoff (ν : Measure H) (X : Type*) [MeasurableSpace X] [SMul H X] : Prop where
  /-- Some weight is an orbit cutoff. -/
  exists_isOrbitCutoff : ∃ β : X → ℝ≥0∞, IsOrbitCutoff ν β

variable (ν : Measure H)

/-- A weight on {lean}`X` that is an orbit cutoff for {lean}`ν` whenever the action has one
({forward}`MeasureTheory.Measure.isOrbitCutoff_orbitCutoff`), chosen once and for all; otherwise it
is an unspecified function. -/
@[to_additive Measure.addOrbitCutoff
  /-- A weight on `X` that is an additive orbit cutoff for `ν` whenever the additive action has
one (`MeasureTheory.Measure.isAddOrbitCutoff_addOrbitCutoff`), chosen once and for all;
otherwise it is an unspecified function. -/]
noncomputable def Measure.orbitCutoff : X → ℝ≥0∞ :=
  Classical.epsilon (IsOrbitCutoff ν)

/-- The measure {lean}`μ` weighted by the chosen orbit cutoff {lean}`(ν.orbitCutoff : X → ℝ≥0∞)`.
When the action has a cutoff, {lean}`ν` is inversion invariant and {lean}`μ` is {lean}`H`-invariant,
both s-finite, integrating an {lean}`H`-invariant function against it computes its integral over
$`H \backslash X`, and every cutoff gives the same result
({forward}`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`). -/
@[to_additive Measure.addCutoffMeasure
  /-- The measure `μ` weighted by the chosen additive orbit cutoff `ν.addOrbitCutoff`. -/]
noncomputable def Measure.cutoffMeasure (μ : Measure X) : Measure X :=
  μ.withDensity ν.orbitCutoff

/-- If the action has an orbit cutoff, the chosen weight {lean}`(ν.orbitCutoff : X → ℝ≥0∞)` is an
orbit cutoff. -/
@[to_additive Measure.isAddOrbitCutoff_addOrbitCutoff]
theorem Measure.isOrbitCutoff_orbitCutoff [h : HasOrbitCutoff ν X] :
    IsOrbitCutoff ν (ν.orbitCutoff : X → ℝ≥0∞) :=
  Classical.epsilon_spec h.exists_isOrbitCutoff

/-- An orbit cutoff gives the action an orbit cutoff. -/
@[to_additive IsAddOrbitCutoff.hasAddOrbitCutoff]
theorem IsOrbitCutoff.hasOrbitCutoff {ν : Measure H} {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) :
    HasOrbitCutoff ν X :=
  ⟨β, hβ⟩

/-- An equivariant measurable equivalence transports an orbit cutoff to a cutoff for
the pushforward of the acting measure. -/
@[to_additive /-- An equivariant measurable equivalence transports an additive orbit cutoff
to a cutoff for the pushforward of the acting measure. -/]
theorem IsOrbitCutoff.map {ν : Measure H} {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β)
    {H' Y : Type*} [MeasurableSpace H'] [MeasurableSpace Y] [SMul H' Y] [MeasurableSMul H' Y]
    {σ : H → H'} (hσ : Measurable σ) (T : X ≃ᵐ Y)
    (hT : ∀ (h : H) (x : X), T (h • x) = σ h • T x) :
    IsOrbitCutoff (ν.map σ) (β ∘ T.symm) := by
  have hm := hβ.measurable.comp T.symm.measurable
  refine ⟨hm, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [lintegral_map (f := fun h ↦ (β ∘ T.symm) (h • T x))
    (hm.comp (measurable_smul_const (T x))) hσ]
  simp only [Function.comp_apply, ← hT, MeasurableEquiv.symm_apply_apply, hβ.lintegral_smul]

/-- The measure {lean}`cutoffMeasure ν μ` is {lean}`μ` weighted by the chosen cutoff. -/
@[to_additive Measure.addCutoffMeasure_def]
theorem Measure.cutoffMeasure_def (μ : Measure X) :
    ν.cutoffMeasure μ = μ.withDensity ν.orbitCutoff :=
  (rfl)

/-- The cutoff measure of the zero measure is zero. -/
@[to_additive (attr := simp) Measure.addCutoffMeasure_zero]
theorem Measure.cutoffMeasure_zero : ν.cutoffMeasure (0 : Measure X) = 0 := by
  rw [cutoffMeasure_def, withDensity_zero_left]

/-- The cutoff measure is additive in the measure. -/
@[to_additive Measure.addCutoffMeasure_add]
theorem Measure.cutoffMeasure_add (μ μ' : Measure X) :
    ν.cutoffMeasure (μ + μ') = ν.cutoffMeasure μ + ν.cutoffMeasure μ' := by
  rw [cutoffMeasure_def, cutoffMeasure_def, cutoffMeasure_def, withDensity_add_measure]

/-- The cutoff measure commutes with scaling the measure. -/
@[to_additive Measure.addCutoffMeasure_smul]
theorem Measure.cutoffMeasure_smul (c : ℝ≥0∞) (μ : Measure X) :
    ν.cutoffMeasure (c • μ) = c • ν.cutoffMeasure μ := by
  rw [cutoffMeasure_def, cutoffMeasure_def, withDensity_smul_measure]

end Defs

/-- For counting measure, an orbit cutoff is a measurable weight whose values along every orbit sum
to one. -/
@[to_additive isAddOrbitCutoff_count_iff]
theorem isOrbitCutoff_count_iff [SMul H X] [MeasurableSingletonClass H] {β : X → ℝ≥0∞} :
    IsOrbitCutoff (count : Measure H) β ↔ Measurable β ∧ ∀ x : X, ∑' h : H, β (h • x) = 1 := by
  simp only [← lintegral_count]
  exact ⟨fun h ↦ ⟨h.measurable, h.lintegral_smul⟩, fun ⟨hm, h⟩ ↦ ⟨hm, h⟩⟩

/-- A counting orbit cutoff is pointwise bounded by one, since the identity term occurs in
its normalized orbit sum. -/
@[to_additive IsAddOrbitCutoff.le_one
  /-- An additive counting orbit cutoff is pointwise bounded by one, since the zero translate
occurs in its normalized orbit sum. -/]
theorem IsOrbitCutoff.le_one [Monoid H] [MulAction H X] [MeasurableSingletonClass H]
    {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure H) β) (x : X) : β x ≤ 1 := by
  rw [← (isOrbitCutoff_count_iff.mp hβ).2 x]
  simpa using le_tsum (fun h : H ↦ β (h • x)) 1

/-! ### Unfolding along a measure that unfolds to $`\mu` -/

section Unfold

variable [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H} {μ : Measure X} {β : X → ℝ≥0∞}
  {Y : Type*} [MeasurableSpace Y] {F : X → Y}

/-- *The quotient integral does not depend on how {lean}`μ` is unfolded.* Let {lean}`β` be an orbit
cutoff for {lean}`ν`, let {lean}`σ` carry an s-finite measure {lean}`ρ` to {lean}`ν`, and let
$`(z, l) \mapsto \sigma l \cdot T z` carry $`m \times \rho` to {lean}`μ`, with {lean}`T` measurable.
Then a measurable {lean}`H`-invariant function {lean}`F` has the same distribution under
$`\beta \mu` as $`F \circ T` under {lean}`m`. -/
@[to_additive]
theorem IsOrbitCutoff.identDistrib_withDensity_of_measurePreserving (hβ : IsOrbitCutoff ν β)
    {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L} [SFinite ρ]
    {σ : L → H} (hσ : MeasurePreserving σ ρ ν) {T : Z → X} {m : Measure Z}
    (hT_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ)
    (hF : Measurable F) (hT : Measurable T) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (μ.withDensity β) m := by
  have hβm := hβ.measurable
  have h_orbit (z : Z) : ∫⁻ l, β (σ l • T z) ∂ρ = 1 := by
    rw [← hβ.lintegral_smul (T z), ← hσ.lintegral_comp (by fun_prop)]
  simpa only [one_smul] using hT_unfold.identDistrib_withDensity_of_lintegral_const
    hβ.measurable (ae_of_all _ h_orbit) hF (hF.comp hT) (ae_of_all _ fun p ↦ hF_inv _ _)

/-- *The quotient integral does not depend on how {lean}`μ` is unfolded*, for the chosen cutoff. Let
{lean}`σ` carry an s-finite measure {lean}`ρ` to {lean}`ν`, and let
$`(z, l) \mapsto \sigma l \cdot T z` carry $`m \times \rho` to {lean}`μ`, with {lean}`T` measurable.
Then a measurable {lean}`H`-invariant function {lean}`F` has the same distribution under
{lean}`ν.cutoffMeasure μ` as $`F \circ T` under {lean}`m`. -/
@[to_additive identDistrib_addCutoffMeasure_of_measurePreserving]
theorem identDistrib_cutoffMeasure_of_measurePreserving [HasOrbitCutoff ν X] {Z L : Type*}
    [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L} [SFinite ρ] {σ : L → H}
    (hσ : MeasurePreserving σ ρ ν) {T : Z → X} {m : Measure Z}
    (hT_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ)
    (hF : Measurable F) (hT : Measurable T) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (ν.cutoffMeasure μ) m := by
  rw [cutoffMeasure_def]
  exact (isOrbitCutoff_orbitCutoff ν).identDistrib_withDensity_of_measurePreserving hσ hT_unfold hF
    hT hF_inv

end Unfold

/-! ### Unfolding with a cutoff -/

section Group

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite ν] {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
  {β : X → ℝ≥0∞}

/-- For any measurable weight {lean}`β`, the map $`(x, h) \mapsto h \cdot x` carries
$`(\beta \mu) \times \nu` to {lean}`μ` weighted by the integral of {lean}`β` along orbits,
$`x \mapsto \int \beta(h \cdot x) \, d\nu^{-1}(h)`. -/
@[to_additive measurePreserving_vadd_prod_withDensity]
theorem measurePreserving_smul_prod_withDensity (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x ↦ ∫⁻ h, β (h • x) ∂ν.inv) := by
  have h_smul : Measurable fun p : X × H ↦ p.2 • p.1 := by fun_prop
  refine ⟨h_smul, ext fun s hs ↦ ?_⟩
  -- For fixed `h` substitute `x ↦ h • x`, which preserves `μ`; then swap the integrals.
  have h_slice (h : H) : μ.withDensity β ((h • ·) ⁻¹' s) = ∫⁻ x in s, β (h⁻¹ • x) ∂μ := by
    rw [← (measurePreserving_smul h μ).setLIntegral_comp_preimage hs (by fun_prop),
      withDensity_apply _ (measurable_const_smul h hs)]
    simp
  rw [map_apply h_smul hs, prod_apply_symm (h_smul hs), withDensity_apply _ hs]
  calc _ = ∫⁻ h, ∫⁻ x in s, β (h⁻¹ • x) ∂μ ∂ν := lintegral_congr h_slice
    _ = ∫⁻ x in s, ∫⁻ h, β (h⁻¹ • x) ∂ν ∂μ := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x in s, ∫⁻ h, β (h • x) ∂ν.inv ∂μ := by
        refine setLIntegral_congr_fun hs fun x _ ↦ ?_
        rw [Measure.inv, lintegral_map (f := fun h ↦ β (h • x)) (hβ.comp (measurable_smul_const x))
          measurable_inv]

variable [ν.IsInvInvariant]

/-- *Unfolding.* For an orbit cutoff {lean}`β`, an inversion-invariant measure {lean}`ν` and an
{lean}`H`-invariant measure {lean}`μ`, both s-finite, the map $`(x, h) \mapsto h \cdot x` carries
$`(\beta \mu) \times \nu` to {lean}`μ`. -/
@[to_additive]
theorem IsOrbitCutoff.measurePreserving_smul (hβ : IsOrbitCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  simpa [Measure.inv_eq_self, hβ.lintegral_smul] using
    measurePreserving_smul_prod_withDensity (ν := ν) (μ := μ) hβ.measurable

/-- *Unfolding for nonnegative functions*: for an orbit cutoff {lean}`β`,
$`\int_X \left(\int_H f(h \cdot x) \, d\nu(h)\right) \beta(x) \, d\mu(x) = \int_X f \, d\mu` for
every measurable $`f \ge 0`. -/
@[to_additive IsAddOrbitCutoff.lintegral_lintegral_vadd_mul]
theorem IsOrbitCutoff.lintegral_lintegral_smul_mul (hβ : IsOrbitCutoff ν β) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, (∫⁻ h, f (h • x) ∂ν) * β x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← hβ.measurePreserving_smul.lintegral_comp hf, lintegral_prod _ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hβ.measurable (by fun_prop)]
  simp only [Pi.mul_apply, mul_comm]

/-- *Unfolding for integrable functions*: for an orbit cutoff {lean}`β` and a {lean}`μ`-integrable
{lean}`f` with values in a real Banach space, $`x \mapsto \int_H f(h \cdot x) \, d\nu(h)` is
integrable for $`\beta \mu`, and
$`\int_X \left(\int_H f(h \cdot x) \, d\nu(h)\right) \beta(x) \, d\mu(x) = \int_X f \, d\mu`. -/
@[to_additive]
theorem IsOrbitCutoff.integral_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hβ : IsOrbitCutoff ν β) {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ ∫ h, f (h • x) ∂ν) (μ.withDensity β) ∧
      ∫ x, ∫ h, f (h • x) ∂ν ∂μ.withDensity β = ∫ x, f x ∂μ :=
  ⟨(hβ.measurePreserving_smul.integrable_comp_of_integrable hf).integral_prod_left,
    hβ.measurePreserving_smul.integral_integral_comp hf⟩

/-- *Independence of the cutoff.* For two orbit cutoffs {lean}`β` and {lean}`β'`, a measurable
{lean}`H`-invariant function has the same distribution under $`\beta \mu` and under $`\beta' \mu`.
-/
@[to_additive]
theorem IsOrbitCutoff.identDistrib_withDensity {Y : Type*} [MeasurableSpace Y] {F : X → Y}
    {β' : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) (hβ' : IsOrbitCutoff ν β') (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (μ.withDensity β) (μ.withDensity β') :=
  hβ.identDistrib_withDensity_of_measurePreserving (.id ν) hβ'.measurePreserving_smul hF
    measurable_id hF_inv

/-- An orbit cutoff is finite almost everywhere. -/
@[to_additive]
theorem IsOrbitCutoff.ae_lt_top (hβ : IsOrbitCutoff ν β) : ∀ᵐ x ∂μ, β x < ∞ := by
  -- Along each orbit `β` has finite integral, so it is finite almost everywhere there; unfold.
  have h_orbit (x : X) : ∀ᵐ h ∂ν, β (h • x) < ∞ :=
    MeasureTheory.ae_lt_top (hβ.measurable.comp (measurable_smul_const x))
      (by simp [hβ.lintegral_smul])
  have h_set : MeasurableSet {x | β x < ∞} := measurableSet_lt hβ.measurable measurable_const
  have h_prod : ∀ᵐ p ∂(μ.withDensity β).prod ν, β (p.2 • p.1) < ∞ :=
    (ae_prod_iff_ae_ae (h_set.preimage (by fun_prop))).2 (.of_forall h_orbit)
  rw [← (hβ.measurePreserving_smul (μ := μ)).map_eq]
  exact (ae_map_iff (by fun_prop) h_set).2 h_prod

end Group

/-! ### The measure weighted by the chosen cutoff -/

section CutoffMeasure

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite ν] [ν.IsInvInvariant] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure H X μ] {β : X → ℝ≥0∞} {Y : Type*} [MeasurableSpace Y] {F : X → Y}

@[to_additive instSFiniteAddCutoffMeasure]
instance (ν : Measure H) (μ : Measure X) [SFinite μ] : SFinite (ν.cutoffMeasure μ) := by
  rw [cutoffMeasure_def]; infer_instance

/-- *Unfolding* for the chosen cutoff: $`(x, h) \mapsto h \cdot x` carries
{lean}`(ν.cutoffMeasure μ).prod ν` to {lean}`μ`. -/
@[to_additive measurePreserving_addCutoffMeasure]
theorem measurePreserving_cutoffMeasure [HasOrbitCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ :=
  (isOrbitCutoff_orbitCutoff ν).measurePreserving_smul

/-- *Unfolding for nonnegative functions* over the orbit space:
$`\int_{H \backslash X} \int_H f(h \cdot x) \, d\nu(h) = \int_X f \, d\mu`. -/
@[to_additive lintegral_addCutoffMeasure_lintegral]
theorem lintegral_cutoffMeasure_lintegral [HasOrbitCutoff ν X] {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, ∫⁻ h, f (h • x) ∂ν ∂ν.cutoffMeasure μ = ∫⁻ x, f x ∂μ := by
  rw [← (measurePreserving_cutoffMeasure (ν := ν) (μ := μ)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

/-- *Unfolding for integrable functions* over the orbit space: for {lean}`f` integrable on
{lean}`X`, $`x \mapsto \int_H f(h \cdot x) \, d\nu(h)` is integrable on $`H \backslash X` and its
integral there is $`\int_X f \, d\mu`.
-/
@[to_additive integral_addCutoffMeasure_integral]
theorem integral_cutoffMeasure_integral [HasOrbitCutoff ν X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ ∫ h, f (h • x) ∂ν) (ν.cutoffMeasure μ) ∧
      ∫ x, ∫ h, f (h • x) ∂ν ∂ν.cutoffMeasure μ = ∫ x, f x ∂μ :=
  (isOrbitCutoff_orbitCutoff ν).integral_integral_smul hf

/-- For any orbit cutoff {lean}`β`, a measurable {lean}`H`-invariant function has the same
distribution under {lean}`ν.cutoffMeasure μ` as under $`\beta \mu`. -/
@[to_additive IsAddOrbitCutoff.identDistrib_addCutoffMeasure]
theorem IsOrbitCutoff.identDistrib_cutoffMeasure (hβ : IsOrbitCutoff ν β) (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (ν.cutoffMeasure μ) (μ.withDensity β) :=
  haveI : HasOrbitCutoff ν X := hβ.hasOrbitCutoff
  (isOrbitCutoff_orbitCutoff ν).identDistrib_withDensity hβ hF hF_inv

/-- For any orbit cutoff {lean}`β`, the lower integral of a measurable {lean}`H`-invariant function
over $`H \backslash X` is $`\int_X F \beta \, d\mu`. -/
@[to_additive IsAddOrbitCutoff.lintegral_addCutoffMeasure]
theorem IsOrbitCutoff.lintegral_cutoffMeasure (hβ : IsOrbitCutoff ν β) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫⁻ x, F x ∂ν.cutoffMeasure μ = ∫⁻ x, β x * F x ∂μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).lintegral_eq,
    lintegral_withDensity_eq_lintegral_mul _ hβ.measurable hF]
  simp only [Pi.mul_apply]

/-- For any orbit cutoff {lean}`β`, the integral of a measurable {lean}`H`-invariant function over
$`H \backslash X` is $`\int_X \beta F \, d\mu`. -/
@[to_additive IsAddOrbitCutoff.integral_addCutoffMeasure]
theorem IsOrbitCutoff.integral_cutoffMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hβ : IsOrbitCutoff ν β) {F : X → E} (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫ x, F x ∂ν.cutoffMeasure μ = ∫ x, (β x).toReal • F x ∂μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).integral_eq,
    integral_withDensity_eq_integral_toReal_smul hβ.measurable hβ.ae_lt_top]

/-- For any orbit cutoff {lean}`β`, a measurable {lean}`H`-invariant function is integrable over
$`H \backslash X` if and only if $`\beta F` is {lean}`μ`-integrable. -/
@[to_additive IsAddOrbitCutoff.integrable_addCutoffMeasure_iff]
theorem IsOrbitCutoff.integrable_cutoffMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (hβ : IsOrbitCutoff ν β) {F : X → E}
    (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    Integrable F (ν.cutoffMeasure μ) ↔ Integrable (fun x ↦ (β x).toReal • F x) μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).integrable_iff,
    integrable_withDensity_iff_integrable_smul' hβ.measurable hβ.ae_lt_top]

/-- *Change of variables on orbit spaces.* Let $`\sigma : H \to H'` and $`T : X \to Y` preserve the
measures, with $`T (h \cdot x) = \sigma h \cdot T x`, and let both actions have orbit cutoffs. For a
measurable {lean}`H'`-invariant {lean}`F` on {lean}`Y`, the function $`F \circ T` on
$`H \backslash X` and the function {lean}`F` on $`H' \backslash Y` have the same distribution. -/
@[to_additive identDistrib_addCutoffMeasure_comp]
theorem identDistrib_cutoffMeasure_comp [HasOrbitCutoff ν X] {H' Z : Type*} [MeasurableSpace H']
    [MeasurableSpace Z] [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'} {μ' : Measure Y}
    [HasOrbitCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (hT_equiv : ∀ (h : H) (x : X), T (h • x) = σ h • T x)
    {F : Y → Z} (hF : Measurable F) (hF_inv : ∀ (h : H') (y : Y), F (h • y) = F y) :
    IdentDistrib (F ∘ T) F (ν.cutoffMeasure μ) (ν'.cutoffMeasure μ') := by
  -- `ν.cutoffMeasure μ` unfolds to `μ`, and `T` is equivariant, so along `σ` it unfolds to `μ'`.
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • T p.1)
      ((ν.cutoffMeasure μ).prod ν) μ' := by
    simpa only [Function.comp_def, hT_equiv] using
      hT.comp (measurePreserving_cutoffMeasure (ν := ν) (μ := μ))
  exact ((isOrbitCutoff_orbitCutoff ν').identDistrib_withDensity_of_measurePreserving hσ h_unfold
    hF hT.measurable hF_inv).symm

/-- If {lean}`μ` is right invariant on the group {lean}`X`, and the action of {lean}`H` commutes
with right multiplication, then right translation by {lean}`g` does not change the distribution on
$`H \backslash X` of a measurable {lean}`H`-invariant function. -/
@[to_additive identDistrib_addCutoffMeasure_add_right]
theorem identDistrib_cutoffMeasure_mul_right [HasOrbitCutoff ν X] [Group X] [MeasurableMul X]
    [IsScalarTower H X X] [μ.IsMulRightInvariant] (g : X) (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib (fun x ↦ F (x * g)) F (ν.cutoffMeasure μ) (ν.cutoffMeasure μ) :=
  identDistrib_cutoffMeasure_comp (.id ν) (measurePreserving_mul_right μ g)
    (fun h x ↦ smul_mul_assoc h x g) hF hF_inv

end CutoffMeasure

end MeasureTheory

/-- For a subgroup {lean}`Γ` of a group {lean}`G` acting on {lean}`G` by left multiplication, with
counting measure, {lean}`Γ.cutoffMeasure μ` is {lean}`μ` weighted by a chosen orbit cutoff. When
{lean}`Γ` is discrete in a second countable locally compact group and {lean}`μ` is a left Haar
measure, it computes integrals over $`\Gamma \backslash G`
({name (scope := "TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete")}`Subgroup.integral_cutoffMeasure_tsum`),
and its total mass is the covolume $`\operatorname{vol}(\Gamma \backslash G)`. -/
@[to_additive
  /-- For an additive subgroup `Γ` of an additive group `G` acting on `G` by left addition, with
counting measure, `Γ.cutoffMeasure μ` is `μ` weighted by a chosen additive orbit cutoff. -/]
noncomputable abbrev Subgroup.cutoffMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) : Measure G :=
  (count : Measure Γ).cutoffMeasure μ

namespace Subgroup

/-- An almost-everywhere bound for the averages of a nonnegative left {lean}`Λ`-invariant function
bounds its integral over $`\Lambda \backslash H` by the same constant times the covolume. The
s-finite measure {lean}`ν` is invariant under left multiplication by {lean}`Λ` and under
{lean}`κ`-almost every selected right translation. The averaging measure {lean}`κ` is finite and
nonzero; it need not be normalized.

Adapted from the source's averaging bound for cutoff integrals in [grh-lean,
SchurTest.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/RemainingTerms/SchurTest.lean).
-/
@[to_additive]
theorem lintegral_cutoffMeasure_le_of_mul_right_average {H X : Type*} [Group H]
    [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableSpace X]
    (Λ : Subgroup H) [MeasurableSingletonClass Λ] [Countable Λ]
    [HasOrbitCutoff (count : Measure Λ) H] {ν : Measure H} [SFinite ν]
    [SMulInvariantMeasure Λ H ν] {κ : Measure X} [IsFiniteMeasure κ] (hκ : κ ≠ 0)
    {t : X → H} (ht : Measurable t) (hpres : ∀ᵐ x ∂κ, MeasurePreserving (· * t x) ν ν)
    {F : H → ℝ≥0∞} (hF : Measurable F) (hinv : ∀ (γ : Λ) h, F (γ • h) = F h)
    {C : ℝ≥0∞} (hmean : ∀ᵐ h ∂Λ.cutoffMeasure ν, (∫⁻ x, F (h * t x) ∂κ) ≤ C * κ Set.univ) :
    (∫⁻ h, F h ∂Λ.cutoffMeasure ν) ≤ C * Λ.cutoffMeasure ν Set.univ := by
  let : MeasurableSMul₂ Λ H := ⟨by
    simp only [Subgroup.smul_def, smul_eq_mul, Function.uncurry_def]
    exact (measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  let : MeasurableInv Λ := ⟨measurable_of_countable Inv.inv⟩
  have hjoint : Measurable (fun p : X × H ↦ F (p.2 * t p.1)) := by fun_prop
  have hright : ∀ᵐ x ∂κ,
      (∫⁻ h, F (h * t x) ∂Λ.cutoffMeasure ν) = ∫⁻ h, F h ∂Λ.cutoffMeasure ν := by
    filter_upwards [hpres] with x hx
    exact (identDistrib_cutoffMeasure_comp (.id (count : Measure Λ)) hx
      (fun γ h ↦ smul_mul_assoc γ h (t x)) hF hinv).lintegral_eq
  have hcompare : (∫⁻ h, F h ∂Λ.cutoffMeasure ν) * κ Set.univ ≤
      (C * Λ.cutoffMeasure ν Set.univ) * κ Set.univ := calc
    _ = ∫⁻ x, ∫⁻ h, F (h * t x) ∂Λ.cutoffMeasure ν ∂κ := by
      rw [lintegral_congr_ae hright, lintegral_const]
    _ = ∫⁻ h, ∫⁻ x, F (h * t x) ∂κ ∂Λ.cutoffMeasure ν :=
      lintegral_lintegral_swap hjoint.aemeasurable
    _ ≤ ∫⁻ _ : H, C * κ Set.univ ∂Λ.cutoffMeasure ν := lintegral_mono_ae hmean
    _ = _ := by rw [lintegral_const, mul_right_comm]
  exact (ENNReal.mul_le_mul_iff_left (measure_univ_ne_zero.mpr hκ) (measure_ne_top κ _)).mp hcompare

end Subgroup
