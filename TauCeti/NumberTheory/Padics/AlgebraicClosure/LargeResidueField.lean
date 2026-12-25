/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Polynomial.ExpGrowth
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.LocalRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient rings with a large residue field

Adjoining a primitive $`(p^k - 1)`-th root of unity to a finite Galois extension $`K_0` of
$`\mathbb{Q}_p` inside {name}`PadicAlgCl` $`p` multiplies the degree over $`\mathbb{Q}_p` by at
most $`k` and produces a residue field with at least $`p^k - 1` elements. Because the ramification
index $`\operatorname{addVal}(O, p)` of a coefficient ring $`O` is bounded above by the degree of
any finite extension containing it, while $`p^k` grows exponentially in $`k`, cofinally many
coefficient rings have residue field arbitrarily large compared with any affine function of their
ramification index.

## Main results

* {forward}`TauCeti.PadicAlgCl.CoeffRing.frequently_lt_natCard_residueField`: for any
  $`c b : \mathbb{N}`, cofinally many coefficient rings $`O` in {name}`TauCeti.PadicAlgCl.CoeffRing`
  $`p` satisfy
  $`c \cdot \operatorname{addVal}(O, p) + b < \operatorname{Nat.card}(\operatorname{ResidueField}(O))`.

## Provenance

Adapted from the source's auxiliary lemma and
the source's main theorem on large residue fields in
[grh/src/Lib/General/NumberTheory/LargeResidueField.lean][LargeResidueField] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), unified onto {name}`TauCeti.PadicAlgCl.CoeffRing`,
{name}`IsPrimitiveRoot.le_natCard_residueField`, and
{name}`TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`, and generalized to
arbitrary affine offsets $`b : \mathbb{N}`.

[LargeResidueField]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/LargeResidueField.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IntermediateField IsDiscreteValuationRing IsLocalRing Module

namespace TauCeti.PadicAlgCl.CoeffRing

/-- For every $`c b : \mathbb{N}` and every coefficient ring $`O_0` in {lean}`CoeffRing p`, there is
a coefficient ring $`O \ge O_0` whose residue field has more than
$`c \cdot \operatorname{addVal}(O, p) + b` elements.
-/
theorem frequently_lt_natCard_residueField (p : ℕ) [Fact p.Prime] (c b : ℕ) :
    ∃ᶠ O : CoeffRing p in Filter.atTop,
      c * addVal O.val (p : O.val) + b < Nat.card (ResidueField O.val) := by
  refine Filter.frequently_atTop.mpr fun O₀ ↦ ?_
  obtain ⟨K₀, rfl⟩ := ofField_surjective O₀
  let d : ℕ := finrank ℚ_[p] K₀
  obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ c * (d * k) + b < p ^ k - 1 := by
    simpa only [← mul_assoc] using
      Nat.exists_mul_add_lt_pow_sub_one (Fact.out : p.Prime).one_lt (c * d) b
  have hm_ne : p ^ k - 1 ≠ 0 := by
    have : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk_pos.ne'
    omega
  have : NeZero (p ^ k - 1) := ⟨hm_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ k - 1)
  have hζ_int : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  have : IsCyclotomicExtension {p ^ k - 1} ℚ_[p] ℚ_[p]⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := adjoin.finiteDimensional hζ_int
  have : IsGalois ℚ_[p] ℚ_[p]⟮ζ⟯ := IsCyclotomicExtension.isGalois {p ^ k - 1} _ _
  let K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p) := ⟨K₀.toIntermediateField ⊔ ℚ_[p]⟮ζ⟯⟩
  have hζ_mem : ζ ∈ (ofField K).val :=
    mem_ofField_iff.mpr ⟨(hζ.isOfFinOrder hm_ne).norm_eq_one.le,
      (le_sup_right : ℚ_[p]⟮ζ⟯ ≤ K.toIntermediateField) (mem_adjoin_simple_self _ ζ)⟩
  have hdeg : finrank ℚ_[p] K ≤ d * k := by
    have hmin : (minpoly ℚ_[p] ζ).natDegree ≤ k :=
      Nat.le_of_dvd hk_pos (natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one hζ.pow_eq_one)
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left d ((adjoin.finrank hζ_int).trans_le hmin))
  have hnot_dvd : ¬ p ∣ p ^ k - 1 := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (Nat.coprime_pow_sub_one (Fact.out : p.Prime).ne_zero hk_pos.ne')
  have haddVal : addVal (ofField K).val (p : (ofField K).val) ≤ (d * k : ℕ) :=
    (addVal_p_le_finrank (ofField K) K.toIntermediateField fun _ hx ↦
      (mem_ofField_iff.mp hx).2).trans (Nat.cast_le.mpr hdeg)
  have hζO : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : (ofField K).val) (p ^ k - 1) :=
    hζ.of_map_of_injective (f := (ofField K).val.val.toRingHom) Subtype.val_injective
  refine ⟨ofField K, ofField_le_iff.mpr (le_sup_left : K₀.toIntermediateField ≤ K), ?_⟩
  calc
    c * addVal (ofField K).val (p : (ofField K).val) + b ≤ c * (d * k : ℕ) + b := by gcongr
    _ < (p ^ k - 1 : ℕ) := by exact_mod_cast hk
    _ ≤ Nat.card (ResidueField (ofField K).val) := Nat.cast_le.mpr <|
      hζO.le_natCard_residueField (isUnit_natCast_of_not_dvd (ofField K) hnot_dvd)

end TauCeti.PadicAlgCl.CoeffRing
