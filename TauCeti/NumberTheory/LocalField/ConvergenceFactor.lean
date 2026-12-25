/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.NumberTheory.LocalField.Haar.Character
public import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.LocalField.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Form measures on the multiplicative group need convergence factors

Let $`K` be a nonarchimedean local field whose residue field has $`q` elements, and let $`\mu` be
the additive Haar measure on $`K` with $`\mu \mathcal{O}[K] = 1`. The invariant form
$`\omega = dx/x` on $`\mathbb{G}_m` defines the local measure $`|\omega| = |x|_K^{-1} \mu`, the
measure with density $`|x|_K^{-1}` with respect to $`\mu`. On the units
$`\mathcal{O}[K]^\times = \{x \mid v(x) = 1\}` the density is $`1`, and the maximal ideal
$`\varpi \mathcal{O}[K]` has mass $`q^{-1}`, so the units have mass $`1 - q^{-1}` for both $`\mu`
({name}`MeasureTheory.Measure.addHaar_setOf_valuation_eq_one`) and $`|\omega|`
({forward}`MeasureTheory.Measure.withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one`).
The measure $`|\omega|` is invariant under multiplication by every nonzero scalar
({forward}`MeasureTheory.Measure.map_smul_withDensity_inv_normalizedAbsoluteValue`): multiplication
by $`c` scales $`\mu` by $`|c|_K^{-1}` and the density by $`|c|_K`.

For $`K = \mathbb{Q}_p` this mass is $`1 - p^{-1}`, and the product of these local masses over all
primes is $`0`: the partial products $`\prod_{p \le n} (1 - p^{-1})` tend to $`0`, because the sum
of the reciprocals of the primes diverges
({name (scope := "TauCeti.NumberTheory.SumPrimeReciprocals")}`Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_atTop_nhds_zero`).
This is why the Tamagawa measure of $`\mathbb{G}_m` uses the convergence factors
$`(1 - p^{-1})^{-1}`.

Separately, since $`1 - q^{-1} \ne 1`, the local measures $`|\omega|_p` do not give the units
$`\mathbb{Z}_p^\times` mass $`1` at all but finitely many primes, and no single rescaling
$`c \cdot |\omega|_p` repairs this
({forward}`TauCeti.not_eventually_smul_withDensity_setOf_valuation_eq_one`). This is the analogue,
for these measures on the additive field $`K`, of the normalization hypothesis of the restricted
product of Haar measures
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic")}`TauCeti.restrictedHaar`).
The multiplicative Haar measure on $`K^x` that $`|\omega|` restricts to is
{name (scope := "TauCeti.NumberTheory.LocalField.Units.FormMeasure")}`TauCeti.unitsFormMeasure`; the
application to
{name (scope := "TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic")}`TauCeti.restrictedHaar`
is not formalized here.

## Main declarations

* {forward}`MeasureTheory.Measure.withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one`:
  the form measure $`|x|_K^{-1} \mu` gives the units of $`\mathcal{O}[K]` mass
  $`(1 - q^{-1}) \mu \mathcal{O}[K]`.
* {forward}`MeasureTheory.Measure.map_smul_withDensity_inv_normalizedAbsoluteValue`: the form
  measure $`|x|_K^{-1} \mu` is invariant under multiplication by every nonzero scalar.
* {forward}`TauCeti.withDensity_inv_nnnorm_setOf_norm_eq_one`: over $`\mathbb{Q}_p`, the form
  measure of $`\mathbb{Z}_p^\times` is $`1 - p^{-1}`.
* {forward}`TauCeti.not_eventually_smul_withDensity_setOf_valuation_eq_one`: for local fields each
  of whose residue cardinalities occurs only finitely often, such as the $`\mathbb{Q}_p`, no
  rescaling of the form measures gives the units mass one at all but finitely many places.

## References

* Z. Rosengarten, *Tamagawa numbers and other invariants of pseudo-reductive groups over global
  function fields*, arXiv:1806.10723v3, §1, p. 2.
* A. Borel, _Some finiteness properties of adele groups over number fields_, Publ. Math. IHÉS 16
  (1963), §5.5, p. 21.
-/

public section

open MeasureTheory Measure Filter Topology TauCeti ValuativeRel
open scoped NNReal ENNReal Pointwise

namespace MeasureTheory.Measure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

/-- *The form measure of the units.* The measure $`|dx/x|_K`, with density $`|x|_K^{-1}` with
respect to an additive Haar measure {lean}`μ`, gives the units of $`\mathcal{O}[K]` the mass
$`(1 - q^{-1}) \mu \mathcal{O}[K]`, since the density is $`1` there. -/
theorem withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one :
    (μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹)
        {x : K | valuation K x = 1} =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * μ 𝒪[K] := by
  rw [withDensity_apply _ measurableSet_setOf_valuation_eq_one,
    setLIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_setOf_valuation_eq_one fun x hx ↦ by
      simp [(normalizedAbsoluteValue_eq_one_iff x).2 hx],
    setLIntegral_one, addHaar_setOf_valuation_eq_one]

/-- *Invariance of the form measure.* The measure $`|x|_K^{-1} \mu` on {lean}`K` is invariant under
multiplication by every nonzero scalar {lean}`c`. -/
theorem map_smul_withDensity_inv_normalizedAbsoluteValue {c : K} (hc : c ≠ 0) :
    (μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹).map (c • ·) =
      μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have hc' : ((normalizedAbsoluteValue K c : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hc
  refine map_smul_withDensity μ (Units.mk0 c hc) fun x ↦ ?_
  rw [distribHaarChar_eq_normalizedAbsoluteValue, Units.smul_def, Units.val_mk0, smul_eq_mul,
    map_mul, NNRat.cast_mul, ENNReal.coe_mul,
    ENNReal.mul_inv (Or.inl hc') (Or.inl ENNReal.coe_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hc' ENNReal.coe_ne_top, one_mul]

end MeasureTheory.Measure

namespace TauCeti

section Padic

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- *The form measure of $`\mathbb{Z}_p^\times`.* For the additive Haar measure {lean}`μ` on
$`\mathbb{Q}_p` with $`\mu \mathbb{Z}_p = 1`, the measure $`|dx/x|_p` with density $`\|x\|^{-1}`
gives the units $`\|x\| = 1` the mass $`1 - p^{-1}`. -/
theorem withDensity_inv_nnnorm_setOf_norm_eq_one (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (hμ : μ 𝒪[ℚ_[p]] = 1) :
    (μ.withDensity fun x ↦ (‖x‖₊ : ℝ≥0∞)⁻¹) {x : ℚ_[p] | ‖x‖ = 1} = 1 - (p : ℝ≥0∞)⁻¹ := by
  have hset : {x : ℚ_[p] | ‖x‖ = 1} = {x : ℚ_[p] | valuation ℚ_[p] x = 1} := by
    ext x
    simpa using (Padic.valuation_eq_valuation_iff_norm_eq (x := x) (y := 1)).symm
  have h := μ.withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one
  simp only [Padic.normalizedAbsoluteValue_eq_nnnorm, Padic.natCard_residueField, hμ, mul_one] at h
  rwa [hset]

end Padic

/-- A rescaling $`c (1 - n^{-1})` takes the value $`1` for at most one positive natural $`n`. -/
private theorem eq_of_mul_one_sub_inv_eq_one {c : ℝ≥0∞} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : c * (1 - (a : ℝ≥0∞)⁻¹) = 1) (h₂ : c * (1 - (b : ℝ≥0∞)⁻¹) = 1) : a = b := by
  have h := (ENNReal.eq_inv_of_mul_eq_one_left h₁).symm.trans (ENNReal.eq_inv_of_mul_eq_one_left h₂)
  rwa [inv_inj, ENNReal.sub_right_inj ENNReal.one_ne_top
    (ENNReal.inv_le_one.2 (by exact_mod_cast ha)) (ENNReal.inv_le_one.2 (by exact_mod_cast hb)),
    inv_inj, Nat.cast_inj] at h

/-- *Form measures need convergence factors.* Let $`K i` be a family of nonarchimedean local fields,
indexed by an infinite type, such that each residue cardinality $`q` is taken by only finitely many
$`K i`, for instance the $`\mathbb{Q}_p` ({name}`Padic.natCard_residueField`) or the completions of
a number field at its finite places, and let $`\mu i` be the additive Haar measure on $`K i` with
$`\mu i \mathcal{O}[K i] = 1`. No single rescaling $`c \cdot |dx/x|_i` of the form measures gives
the units of $`\mathcal{O}[K i]` mass one for all but finitely many $`i`: their masses are
$`c (1 - q_i^{-1})`, which take the value $`1` only for the $`i` sharing a single value of $`q_i`.
This is the analogue, for the measures $`|x|^{-1} \mu i` on the additive fields $`K i`, of the
normalization hypothesis of the restricted product of Haar measures
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic")}`TauCeti.restrictedHaar`);
the Haar measures on the $`(K i)^x` that these would restrict to are not constructed here. -/
theorem not_eventually_smul_withDensity_setOf_valuation_eq_one {ι : Type*} [Infinite ι]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsNonarchimedeanLocalField (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)] (μ : ∀ i, Measure (K i)) [∀ i, (μ i).IsAddHaarMeasure]
    (hμ : ∀ i, μ i 𝒪[K i] = 1) (hq : ∀ n, {i | Nat.card 𝓀[K i] = n}.Finite) (c : ℝ≥0∞) :
    ¬ ∀ᶠ i in cofinite,
      (c • (μ i).withDensity fun x ↦ ((normalizedAbsoluteValue (K i) x : ℝ≥0) : ℝ≥0∞)⁻¹)
        {x : K i | valuation (K i) x = 1} = 1 := by
  intro h
  simp only [smul_apply, withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one, hμ,
    mul_one, smul_eq_mul] at h
  have hinf := Set.infinite_of_finite_compl (Filter.mem_cofinite.1 h)
  obtain ⟨i, hi⟩ := hinf.nonempty
  exact hinf <| (hq (Nat.card 𝓀[K i])).subset fun j hj ↦
    eq_of_mul_one_sub_inv_eq_one Nat.card_pos Nat.card_pos hj hi

end TauCeti
