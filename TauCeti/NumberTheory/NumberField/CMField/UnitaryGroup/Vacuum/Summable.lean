/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Sum
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Summability of the vacuum coefficients over the cosets of any level

If the CM field $`E` contains roots of $`X^2 + X + 1` and $`X^2 + 1` and $`2n < M`, the moduli
$`[L : L \cap r(q)^{-1}L]^{-M/2}` of the vacuum coefficients are summable over $`G_f/K_A` for every
set $`A` of finite places
({forward (full := TauCeti.finiteAdelicUnitaryGroup.summable_vacuumCoeffNorm_cosetRep)}`summable_vacuumCoeffNorm_cosetRep`),
via
{name (full := IsDedekindDomain.HeightOneSpectrum.induction_on_stepWeight)}`induction_on_stepWeight`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC): the source's
lemma stating that the norms of the vacuum coefficients are summable, the source's lemma stating
that the vacuum coefficient is multiplicative on disjoint sets and
[New.SiegelWeil.summable\_norm\_vacuumCoeff\_union][VacuumCoefficients-356] of
[src/Lib/SiegelWeil/UnramifiedSeries/](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/SiegelWeil/UnramifiedSeries).

[VacuumCoefficients-356]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean#L356
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- *Summability at a union.* For {lean}`A₂` disjoint from $`A_1 \cup \operatorname{conj}(A_1)`,
summability of the moduli over $`G_f/K_{A_1}` and over $`G_f/K_{A_2}` gives summability over
$`G_f/K_{A_1 \cup A_2}`. -/
theorem summable_vacuumCoeffNorm_cosetRep_union {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}
    (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) {M : ℕ}
    (h₁ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁ ↦
      vacuumCoeffNorm M (cosetRep q))
    (h₂ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂ ↦
      vacuumCoeffNorm M (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      vacuumCoeffNorm M (cosetRep q) := by
  have h_prod := h₁.mul_of_nonneg h₂ (fun _ ↦ (vacuumCoeffNorm_pos _ _).le)
    fun _ ↦ (vacuumCoeffNorm_pos _ _).le
  refine (Equiv.ofBijective _ (bijective_mk_cosetRep_mul h)).summable_iff.1
    (h_prod.congr fun p ↦ ?_)
  have h_disj : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) (A₂ ∪ conjPlace ⁻¹' A₂) := by
    exact Set.disjoint_union_right.2 ⟨h, by
      simpa [Set.preimage_preimage, conjPlace_conjPlace, and_comm] using h.preimage conjPlace⟩
  have h_supp : cosetRep p.1 * cosetRep p.2 ∈
      supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)) :=
    mul_mem (supportedOn_mono (by gcongr <;> simp) (cosetRep_mem_supportedOn _))
      (supportedOn_mono (by gcongr <;> simp) (cosetRep_mem_supportedOn _))
  rw [Function.comp_apply, Equiv.ofBijective_apply,
    vacuumCoeffNorm_cosetRep_mk h_supp, vacuumCoeffNorm_def, vacuumCoeffNorm_def,
    vacuumCoeffNorm_def, relIndexLattice_mul_of_mem_supportedOn_compl (cosetRep_mem_supportedOn _)
      (supportedOn_mono h_disj.subset_compl_left (cosetRep_mem_supportedOn _)),
    Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

/-- *The vacuum coefficients are summable over the cosets of any level.* Let {lean}`E` contain roots
{lean}`ω` of $`X^2 + X + 1` and {lean}`i` of $`X^2 + 1`. If $`2n < M`
({forward_lean}`n = Nat.card ι`), then for every {lean}`A` the moduli
$`[L : L \cap r(q)^{-1}L]^{-M/2}` are summable over $`G_f/K_A`. -/
theorem summable_vacuumCoeffNorm_cosetRep {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M) (A : Set (HeightOneSpectrum (𝓞 E))) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q) := by
  choose π hπ using fun w : HeightOneSpectrum (𝓞 E) ↦ w.valuation_exists_uniformizer E
  have hϖ (w) : Valued.v (π w : adicCompletion E w) = WithZero.exp (-1 : ℤ) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  have hi' := ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hi)
  have hω' := ringOfIntegersComplexConj_eq_neg_one_sub_of_sq_add_add_one hω
  let ι' := algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E)
  have hc₀ : ((ι' (-ω) : _) : 𝔸ᶠ[E]) + star ((ι' (-ω) : _) : 𝔸ᶠ[E]) = 1 := by
    have h : -ω + ringOfIntegersComplexConj E (-ω) = 1 := by rw [map_neg, hω']; ring
    rw [← coe_star_integralAdeles, ← AddMemClass.coe_add, star_algebraMap_integralAdeles, ← map_add,
      h, map_one, OneMemClass.coe_one]
  let ν := Units.mkOfMulEqOne (ι' i) (ι' (-i))
    (by rw [← map_mul, show i * -i = 1 by linear_combination -hi, map_one])
  have hν : star ν = -ν := Units.ext (by simp [ν, ι', hi'])
  refine induction_on_stepWeight ι A hM hϖ hω hi (fun A hA ↦ ?_)
    fun _ _ h ↦ summable_vacuumCoeffNorm_cosetRep_union h
  have h_le := tsum_ofReal_vacuumCoeffNorm_cosetRep_le (ι' (-ω)).property hc₀ hν (fun w _ ↦ hϖ w) hA
  exact (ENNReal.summable_toReal (ne_top_of_le_ne_top (by finiteness) h_le)).congr fun q ↦
    ENNReal.toReal_ofReal (vacuumCoeffNorm_pos _ _).le

end TauCeti.finiteAdelicUnitaryGroup

end
