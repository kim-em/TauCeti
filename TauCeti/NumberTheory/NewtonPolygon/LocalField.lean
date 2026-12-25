/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.NewtonPolygon.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.Minpoly
public import TauCeti.NumberTheory.NewtonPolygon.Ramification
import TauCeti.NumberTheory.LocalField.NormedField
import scripts.DocRoles

set_option doc.verso true

/-!
# Newton polygons over nonarchimedean local fields

Equipping a nonarchimedean local field $`K` with {name}`TauCeti.normalizedNontriviallyNormedField`
applied to $`K` gives a complete ultrametric nontrivially normed field with
$`\|x\| = (\operatorname{Nat.card} 𝓀[K])^{-\operatorname{untop_0}(\operatorname{normalizedRealAddVal}(\operatorname{valuation} K)(x))}`
on $`K^x`. Specialising the analytic Newton polygon theorems to
{name}`Valuation.normalizedRealAddVal` of {name}`ValuativeRel.valuation` $`K` removes all
auxiliary norm hypotheses.

## Main results

* {forward}`Polynomial.exists_rat_untop₀_newtonPolygon_normalizedRealAddVal`: the heights of a
  Newton polygon for {name}`Valuation.normalizedRealAddVal` of {name}`ValuativeRel.valuation` $`K`
  are rational.
* {forward}`Polynomial.forall_mem_newtonSlopes_normalizedRealAddVal_eq_of_irreducible`,
  {forward}`Polynomial.existsUnique_isPureSlopeFactorization_normalizedRealAddVal`, and
  {forward}`Polynomial.splits_of_nodup_newtonSlopes_normalizedRealAddVal`: purity of irreducibles,
  unique pure slope factorisation, and distinct-slope splitting over a nonarchimedean local field.
* {forward}`minpoly.newtonSlopes_normalizedRealAddVal_eq_replicate`: Newton slopes of a minimal
  polynomial in a compatible extension $`L / K` of nonarchimedean local fields.
* {forward}`Polynomial.den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq`,
  {forward}`Polynomial.den_dvd_finrank_of_forall_mem_newtonSlopes_eq`,
  {forward}`Polynomial.isTotallyRamified_of_forall_mem_newtonSlopes_eq`,
  {forward}`Polynomial.IsPureSlopeFactorization.den_dvd_ramificationIndex_of_aeval_eq_zero`, and the
  corresponding {forward}`minpoly.den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq`,
  {forward}`minpoly.den_dvd_finrank_of_forall_mem_newtonSlopes_eq`,
  {forward}`minpoly.isTotallyRamified_of_forall_mem_newtonSlopes_eq` theorems: ramification and
  degree divisibility forced by rational Newton slopes over local fields.

## References

* J. Neukirch, _Algebraic Number Theory_, Grundlehren 322, Springer, 1999, Chapter II, §6.
* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter I, §4 and Chapter II, §2.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField TauCeti

/-- Bundles the ultrametricity, completeness, residue-cardinality bound, and norm-valuation formula
for {lean}`normalizedNontriviallyNormedField K` needed by the analytic Newton polygon theorems. -/
private theorem localField_norm_hypotheses (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    letI := normalizedNontriviallyNormedField K
    IsUltrametricDist K ∧ CompleteSpace K ∧ 1 < (Nat.card 𝓀[K] : ℝ) ∧
      ∀ x : K, x ≠ 0 →
        ‖x‖ = (Nat.card 𝓀[K] : ℝ) ^ (-((valuation K).normalizedRealAddVal x).untop₀) :=
  ⟨normalizedNormedField_isUltrametricDist K, normalizedNormedField_completeSpace K,
    Nat.one_lt_cast.mpr Finite.one_lt_card,
    fun _ hx ↦ normalizedNormedField_norm_eq_rpow_neg_normalizedRealAddVal_valuation hx⟩

section SingleField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

namespace Polynomial

/-- Every height of the Newton polygon of $`f : K[X]` for {lean}`(valuation K).normalizedRealAddVal`
is rational, where {name}`WithTop.untop₀` reads an infinite height as $`0`. -/
theorem exists_rat_untop₀_newtonPolygon_normalizedRealAddVal (f : K[X]) (i : ℕ) :
    ∃ q : ℚ, (f.newtonPolygon (valuation K).normalizedRealAddVal i).untop₀ = q :=
  exists_rat_untop₀_newtonPolygon (fun _ hx ↦
    let ⟨m, hm⟩ := (valuation K).exists_int_normalizedRealAddVal
      ((valuation K).normalizedRealAddVal_eq_top_iff.not.mp hx)
    ⟨m, by rw [hm, Rat.cast_intCast]⟩) i

/-- *Irreducible polynomials over a nonarchimedean local field are pure.* Every finite slope of an
irreducible $`f : K[X]` for {lean}`(valuation K).normalizedRealAddVal` equals
$`(v(\operatorname{lc}(f)) - v(f(0))) / \deg f`.
-/
theorem forall_mem_newtonSlopes_normalizedRealAddVal_eq_of_irreducible {f : K[X]}
    (hf : Irreducible f) :
    ∀ s ∈ f.newtonSlopes (valuation K).normalizedRealAddVal,
      s = (((valuation K).normalizedRealAddVal f.leadingCoeff).untop₀ -
        ((valuation K).normalizedRealAddVal (f.coeff 0)).untop₀) / f.natDegree := by
  let _ := normalizedNontriviallyNormedField K
  obtain ⟨_, _, hb, hv⟩ := localField_norm_hypotheses K
  exact forall_mem_newtonSlopes_eq_of_irreducible hb hv hf

/-- Every $`f : K[X]` with {lean}`f.coeff 0 = 1` admits a unique pure slope factorisation for
{lean}`(valuation K).normalizedRealAddVal`. -/
theorem existsUnique_isPureSlopeFactorization_normalizedRealAddVal {f : K[X]}
    (hf0 : f.coeff 0 = 1) :
    ∃! g : ℝ → K[X], f.IsPureSlopeFactorization (valuation K).normalizedRealAddVal g := by
  let _ := normalizedNontriviallyNormedField K
  obtain ⟨_, _, hb, hv⟩ := localField_norm_hypotheses K
  exact existsUnique_isPureSlopeFactorization (valuation K).normalizedRealAddVal hb hv hf0

/-- Any $`f : K[X]` with nodup finite Newton slopes for {lean}`(valuation K).normalizedRealAddVal`
splits over {lean}`K`.
-/
theorem splits_of_nodup_newtonSlopes_normalizedRealAddVal {f : K[X]}
    (hf : (f.newtonSlopes (valuation K).normalizedRealAddVal).Nodup) : f.Splits := by
  let _ := normalizedNontriviallyNormedField K
  obtain ⟨_, _, hb, hv⟩ := localField_norm_hypotheses K
  exact splits_of_nodup_newtonSlopes (valuation K).normalizedRealAddVal hb hv hf

end Polynomial

end SingleField

section Extension

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

namespace Polynomial

/-- *Pure Newton slopes divide {lean}`ramificationIndex K L`.* If nonzero $`f : K[X]` is pure of
slope {lean}`q` for {lean}`(valuation K).normalizedRealAddVal` with a nonzero root in {lean}`L`,
then {lean}`q.den ∣ ramificationIndex K L`.
-/
theorem den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq {f : K[X]} (hf : f ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ f.newtonSlopes (valuation K).normalizedRealAddVal, m = q) {α : L} (hα : α ≠ 0)
    (hroot : aeval α f = 0) : q.den ∣ ramificationIndex K L := by
  rw [← ramificationIdx_valuation_eq_ramificationIndex]
  exact den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq (valuation K) (valuation L) hf hq hα
    hroot

/-- *Pure Newton slopes divide $`[L : K]`.* Under the hypotheses of
{name}`den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq`, {lean}`q.den ∣ Module.finrank K L`.
-/
theorem den_dvd_finrank_of_forall_mem_newtonSlopes_eq {f : K[X]} (hf : f ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ f.newtonSlopes (valuation K).normalizedRealAddVal, m = q) {α : L} (hα : α ≠ 0)
    (hroot : aeval α f = 0) : q.den ∣ Module.finrank K L :=
  (den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq hf hq hα hroot).trans
    ⟨_, (ramificationIndex_mul_inertiaDegree K L).symm⟩

/-- *Criterion for total ramification of local fields.* If nonzero $`f : K[X]` is pure of slope
{lean}`q`, has a nonzero root in {lean}`L`, and {lean}`Module.finrank K L ≤ q.den`, then
{lean}`IsTotallyRamified K L`. -/
theorem isTotallyRamified_of_forall_mem_newtonSlopes_eq {f : K[X]} (hf : f ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ f.newtonSlopes (valuation K).normalizedRealAddVal, m = q) {α : L} (hα : α ≠ 0)
    (hroot : aeval α f = 0) (hdeg : Module.finrank K L ≤ q.den) :
    IsTotallyRamified K L := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  rw [isTotallyRamified_iff_ramificationIdx_eq_finrank]
  exact ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq (valuation K) (valuation L) hf hq
    hα hroot hdeg

/-- If {lean}`g` is a pure slope factorisation of $`f : K[X]` for
{lean}`(valuation K).normalizedRealAddVal` and $`\alpha : L` is a root of {lean}`g q`, then
{lean}`q.den ∣ ramificationIndex K L`. -/
theorem IsPureSlopeFactorization.den_dvd_ramificationIndex_of_aeval_eq_zero {f : K[X]}
    {g : ℝ → K[X]} (hg : f.IsPureSlopeFactorization (valuation K).normalizedRealAddVal g)
    {q : ℚ} {α : L} (hroot : aeval α (g q) = 0) : q.den ∣ ramificationIndex K L := by
  rw [← ramificationIdx_valuation_eq_ramificationIndex]
  exact hg.den_dvd_ramificationIdx_of_aeval_eq_zero (valuation K) (valuation L) hroot

end Polynomial

namespace minpoly

/-- In a compatible extension $`L / K` of local fields, {lean}`minpoly K α` for $`\alpha \ne 0` has
the single Newton slope {lean}`-((valuation L).realAddValOver K α).untop₀` with multiplicity
{lean}`(minpoly K α).natDegree`. -/
theorem newtonSlopes_normalizedRealAddVal_eq_replicate {α : L} (hα : α ≠ 0) :
    (minpoly K α).newtonSlopes (valuation K).normalizedRealAddVal =
      Multiset.replicate (minpoly K α).natDegree (-((valuation L).realAddValOver K α).untop₀) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  let _ := normalizedNontriviallyNormedField K
  obtain ⟨_, _, hb, hv⟩ := localField_norm_hypotheses K
  exact newtonSlopes_eq_replicate hb hv
    (Valuation.realAddValOver_algebraMap (valuation K) (valuation L))
    (Algebra.IsIntegral.isIntegral α) hα

/-- *Pure minimal-polynomial slopes divide {lean}`ramificationIndex K L`.* If $`\alpha : L` is
nonzero and {lean}`minpoly K α` is pure of slope {lean}`q`, then
{lean}`q.den ∣ ramificationIndex K L`. -/
theorem den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq {α : L} (hα : α ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes (valuation K).normalizedRealAddVal, m = q) :
    q.den ∣ ramificationIndex K L := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  exact Polynomial.den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)) hq hα (minpoly.aeval K α)

/-- *Pure minimal-polynomial slopes divide $`[L : K]`.* If $`\alpha : L` is nonzero and
{lean}`minpoly K α` is pure of slope {lean}`q`, then {lean}`q.den ∣ Module.finrank K L`. -/
theorem den_dvd_finrank_of_forall_mem_newtonSlopes_eq {α : L} (hα : α ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes (valuation K).normalizedRealAddVal, m = q) :
    q.den ∣ Module.finrank K L :=
  (den_dvd_ramificationIndex_of_forall_mem_newtonSlopes_eq hα hq).trans
    ⟨_, (ramificationIndex_mul_inertiaDegree K L).symm⟩

/-- *Criterion for total ramification from a pure minimal polynomial.* If $`\alpha : L` is nonzero,
{lean}`minpoly K α` is pure of slope {lean}`q`, and {lean}`Module.finrank K L ≤ q.den`, then
{lean}`IsTotallyRamified K L`. -/
theorem isTotallyRamified_of_forall_mem_newtonSlopes_eq {α : L} (hα : α ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes (valuation K).normalizedRealAddVal, m = q)
    (hdeg : Module.finrank K L ≤ q.den) :
    IsTotallyRamified K L := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  exact Polynomial.isTotallyRamified_of_forall_mem_newtonSlopes_eq
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)) hq hα (minpoly.aeval K α) hdeg

end minpoly

end Extension

end
