/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.PrimitiveRepsCard
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Indices of the congruence subgroups $`\Gamma_0(N)` and $`\Gamma_1(N)`

Coset representatives give the index of $`\Gamma_0(p)` and the relative index from one power of $`p`
to the next. Multiplying along this tower gives the prime-power formula. The Chinese remainder
decomposition of the level then gives Dedekind's formula at every positive level.

The prime-power calculation is ported from Chris Birkbeck's AINTLIB file
LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean
({url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`).

The count by primitive determinant-N representatives uses Xiangmiao Yin’s formalization of Cox’s
[determinant-N
matrices](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean).

## Main results

* {forward}`CongruenceSubgroup.Gamma0_prime_index`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p)] = p + 1` for prime $`p`.
* {forward}`CongruenceSubgroup.Gamma1_prime_index`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_1(p)] = (p - 1) (p + 1)` for prime $`p`.
* {forward}`CongruenceSubgroup.Gamma0_relIndex_pow_succ`: $`[\Gamma_0(p^k) : \Gamma_0(p^{k+1})] = p`
  for $`0 < p` and $`0 < k`.
* {forward}`CongruenceSubgroup.Gamma0_prime_power_index`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p^k)] = p^{k-1} \cdot (p + 1)` for prime $`p` and
  $`k \ge 1`.
* {forward}`CongruenceSubgroup.Gamma0_four_index`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(4)] = 6`.
* {forward}`CongruenceSubgroup.Gamma0_index_dvd_of_dvd`: $`M \mid N` implies
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(M)] \mid [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)]`.
* {forward}`CongruenceSubgroup.upperGamma0`: the transpose $`\Gamma^0(N)` of $`\Gamma_0(N)`, cut out
  by $`N \mid b` ({forward}`CongruenceSubgroup.mem_upperGamma0_iff_dvd`), with the same index as
  $`\Gamma_0(N)` ({forward}`CongruenceSubgroup.upperGamma0_index`), so $`p + 1` for prime $`p`
  ({forward}`CongruenceSubgroup.upperGamma0_prime_index`).
* {forward}`CongruenceSubgroup.relIndex_eq_index_of_Gamma_le`: for coprime $`M` and $`N`, a subgroup
  containing $`\Gamma(M)` has the same index in any subgroup containing $`\Gamma(N)` as in
  $`\operatorname{SL}_2(\mathbb{Z})`.
* {forward}`CongruenceSubgroup.Gamma0_relIndex_Gamma0_of_coprime`: for coprime $`a` and $`b`,
  $`[\Gamma_0(b) : \Gamma_0(a) \sqcap \Gamma_0(b)] = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(a)]`.
* {forward}`CongruenceSubgroup.Gamma0_index_mul_of_coprime`: the index of $`\Gamma_0` is
  multiplicative in the level.
* {forward}`CongruenceSubgroup.Gamma0_index_eq_prod_factorization` and
  {forward}`CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)]` is
  $`\prod_{p^k \parallel N} p^{k-1} (p + 1) = N \prod_{p \mid N} (1 + 1/p)` for $`N \ne 0`.
* {forward}`CongruenceSubgroup.Gamma0_index_eq_mul_prod_one_add_inv`: the same formula with the
  reciprocals $`1/p` taken in a field of characteristic zero.
* {forward}`CongruenceSubgroup.Gamma0_index_eq_card_primitiveReps` identifies the index of
  $`\Gamma_0(N)` with the number of primitive determinant-$`N` representatives.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Theorem 3.24.
* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Exercise 1.2.3, for the
  index of $`\Gamma_0(N)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

/-! ## The index of $`\Gamma_0(p^k)`

The coset representatives of $`\Gamma_0(p)` in $`\operatorname{SL}_2(\mathbb{Z})` are $`T^jS` for
$`0 \le j < p` together with the identity, giving
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p)] = p + 1`; the relative index of
$`\Gamma_0(p^{k+1})` in $`\Gamma_0(p^k)` is $`p` via lower-unitriangular representatives, and the
tower multiplies to $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p^k)] = p^{k-1}(p + 1)` for prime
$`p` and $`k \ge 1` — the degree count of Shimura, Theorem 3.24. -/

section BaseCase

open ModularGroup

private lemma TjS_00 (j : ℤ) : (T ^ j * S).val 0 0 = j := by
  simp [coe_T_zpow, coe_S]

private lemma TjS_10 (j : ℤ) : (T ^ j * S).val 1 0 = 1 := by
  simp [coe_S]

private lemma TjS_inv_10 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 0 = -1 := by
  rw [inv_apply_one_zero, TjS_10]

private lemma TjS_inv_11 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 1 = j := by
  rw [inv_apply_one_one, TjS_00]

private lemma TjS_inv_mul_10 (j : ℤ) (σ : SL(2, ℤ)) :
    ((T ^ j * S)⁻¹ * σ).val 1 0 = j * σ.val 1 0 - σ.val 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TjS_inv_10, TjS_inv_11]
  ring

private lemma rep_diff_10 (i j : ℤ) :
    ((T ^ j * S)⁻¹ * (T ^ i * S)).val 1 0 = j - i := by
  rw [TjS_inv_mul_10, TjS_10, TjS_00]
  ring

variable (p : ℕ)

private def Gamma0Rep (j : Fin (p + 1)) : SL(2, ℤ) :=
  if j.val < p then T ^ (j.val : ℤ) * S else 1

private lemma mk_Gamma0Rep_injective (hp : p ≠ 1) :
    Function.Injective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hf
  rw [QuotientGroup.eq, Gamma0_mem] at hf
  simp only [Gamma0Rep] at hf
  split_ifs at hf with h1 h2
  · rw [rep_diff_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
    exact Fin.mk_eq_mk.mpr (by omega)
  · rw [mul_one, TjS_inv_10] at hf
    exact absurd hf (by norm_num)
  · rw [inv_one, one_mul, TjS_10] at hf
    exact absurd hf (by norm_num)
  · exact Fin.mk_eq_mk.mpr (by omega)

variable (hp : Nat.Prime p)
include hp

private lemma mk_Gamma0Rep_surjective :
    Function.Surjective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases h : ((σ.val 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨⟨p, p.lt_succ_self⟩, ?_⟩
    rw [QuotientGroup.eq, Gamma0_mem]
    simpa [Gamma0Rep] using h
  · have hunit : IsUnit ((σ.val 1 0 : ℤ) : ZMod p) := Ne.isUnit h
    obtain ⟨j₀, hj₀⟩ := ZMod.exists_dvd_sub_val_mul p (σ.val 0 0) (σ.val 1 0) hunit
    refine ⟨⟨j₀.val, Nat.lt_succ_of_lt (ZMod.val_lt j₀)⟩, ?_⟩
    rw [QuotientGroup.eq, mem_Gamma0_iff_dvd]
    simp only [Gamma0Rep, ZMod.val_lt j₀, ite_true]
    rwa [TjS_inv_mul_10, dvd_sub_comm]

/-- $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p)] = p + 1` for prime {lean}`p`. -/
theorem Gamma0_prime_index : (Gamma0 p).index = p + 1 :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨mk_Gamma0Rep_injective p hp.ne_one, mk_Gamma0Rep_surjective p hp⟩).symm

/-- $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_1(p)] = (p - 1) (p + 1)` for prime {lean}`p`. -/
theorem Gamma1_prime_index : (Gamma1 p).index = (p - 1) * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Gamma1_index, Gamma0_prime_index p hp, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]

end BaseCase

section InductiveStep

variable (p : ℕ)

private def lowerTriRep (k : ℕ) (c : Fin p) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) ((c : ℤ) * (p : ℤ) ^ k)

private lemma lowerTriRep_mem_Gamma0 (k : ℕ) (c : Fin p) :
    lowerTriRep p k c ∈ Gamma0 (p ^ k) := by
  rw [Gamma0_mem]
  simp [lowerTriRep, ← Nat.cast_pow, -Int.natCast_pow]

private lemma lowerTriRep_diff_entry (k : ℕ) (c₁ c₂ : Fin p) :
    ((lowerTriRep p k c₁)⁻¹ * lowerTriRep p k c₂).val 1 0 =
    ((c₂ : ℤ) - (c₁ : ℤ)) * (p : ℤ) ^ k := by
  rw [lowerTriRep, lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add]
  simp
  ring

private lemma lowerTriRep_inv_mul_10 (k : ℕ) (c : Fin p) (σ : SL(2, ℤ)) :
    ((lowerTriRep p k c)⁻¹ * σ).val 1 0 = σ.val 1 0 - (c : ℤ) * (p : ℤ) ^ k * σ.val 0 0 := by
  rw [lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def relindexRep (k : ℕ) (c : Fin p) : ↥(Gamma0 (p ^ k)) :=
  ⟨lowerTriRep p k c, lowerTriRep_mem_Gamma0 p k c⟩

private lemma Gamma0_relindex_step_inj (k : ℕ) :
    Function.Injective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hf
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Gamma0_iff_dvd] at hf
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul] at hf
  rw [lowerTriRep_diff_entry p, Nat.cast_pow, pow_succ,
    mul_comm ((↑c₂ : ℤ) - ↑c₁) ((p : ℤ) ^ k),
    mul_dvd_mul_iff_left (pow_ne_zero k (Int.natCast_ne_zero.mpr (by omega)))] at hf
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
  exact Fin.mk_eq_mk.mpr (by omega)

variable (hp : 0 < p)
include hp

private lemma Gamma0_relindex_step_surj (k : ℕ) (hk : 0 < k) :
    Function.Surjective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro x
  obtain ⟨⟨σ, hσ_K⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨q, hq⟩ : (↑(p ^ k) : ℤ) ∣ σ.val 1 0 := by
    rwa [← mem_Gamma0_iff_dvd]
  push_cast at hq
  have h00_unit : IsUnit ((σ.val 0 0 : ℤ) : ZMod p) :=
    isUnit_intCast_apply_zero_zero_of_mem_Gamma0
      (mem_Gamma0_iff_dvd.mpr (hq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') q))
  obtain ⟨c₀, hc₀⟩ := ZMod.exists_dvd_sub_val_mul p q (σ.val 0 0) h00_unit
  refine ⟨⟨c₀.val, ZMod.val_lt c₀⟩, ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul]
  rw [mem_Gamma0_iff_dvd, lowerTriRep_inv_mul_10, hq, pow_succ]
  push_cast
  calc (p : ℤ) ^ k * (p : ℤ)
      ∣ (p : ℤ) ^ k * (q - ↑c₀.val * σ.val 0 0) := mul_dvd_mul_left _ hc₀
    _ = (p : ℤ) ^ k * q - ↑c₀.val * (p : ℤ) ^ k * σ.val 0 0 := by ring

/-- $`[\Gamma_0(p^k) : \Gamma_0(p^{k+1})] = p` for any positive base {lean}`p` and $`k \ge 1`. -/
theorem Gamma0_relIndex_pow_succ (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ (k + 1))).relIndex (Gamma0 (p ^ k)) = p :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_relindex_step_inj p k, Gamma0_relindex_step_surj p hp k hk⟩).symm

end InductiveStep

/-- $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(p^k)] = p^{k-1} \cdot (p + 1)` for prime {lean}`p`
and $`k \ge 1`. -/
theorem Gamma0_prime_power_index (p : ℕ) (hp : Nat.Prime p) (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ k)).index = p ^ (k - 1) * (p + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Gamma0_prime_index p hp
  | succ m hm ih =>
    rw [Nat.add_sub_cancel,
      ← Subgroup.relIndex_mul_index (Gamma0_le_Gamma0_of_dvd (pow_dvd_pow p m.le_succ)),
      Gamma0_relIndex_pow_succ p hp.pos m hm, ih, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]

/-- $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(4)] = 2 \cdot 3 = 6`. -/
theorem Gamma0_four_index : (Gamma0 4).index = 6 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)

/-- The index of $`\Gamma_0` is monotone for divisibility of the level: if $`M \mid N`, then
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(M)]` divides
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)]`. -/
theorem Gamma0_index_dvd_of_dvd {M N : ℕ} (h : M ∣ N) : (Gamma0 M).index ∣ (Gamma0 N).index :=
  Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd h)

/-! ### The transpose $`\Gamma^0(N)` of $`\Gamma_0(N)` -/

/-- $`\Gamma^0(N)`, the subgroup of $`\operatorname{SL}_2(\mathbb{Z})` whose upper right entry
vanishes modulo {lean}`N`. It is the transpose of $`\Gamma_0(N)`, realised as the preimage of
$`\Gamma_0(N)` under conjugation by $`S`. -/
def upperGamma0 (N : ℕ) : Subgroup SL(2, ℤ) :=
  (Gamma0 N).comap (MulAut.conj ModularGroup.S).toMonoidHom

/-- A matrix lies in $`\Gamma^0(N)` exactly when {lean}`N` divides its upper right entry. -/
@[simp]
theorem mem_upperGamma0_iff_dvd {N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ upperGamma0 N ↔ (N : ℤ) ∣ γ 0 1 := by
  rw [upperGamma0, Subgroup.mem_comap, mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_S, coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- $`\Gamma(N) \le \Gamma^0(N)`. -/
theorem Gamma_le_upperGamma0 (N : ℕ) : Gamma N ≤ upperGamma0 N := fun γ hγ ↦
  Gamma_le_Gamma0 N ((Gamma_normal N).conj_mem γ hγ ModularGroup.S)

/-- $`\Gamma^0(N)` and $`\Gamma_0(N)` have the same index in $`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem upperGamma0_index (N : ℕ) : (upperGamma0 N).index = (Gamma0 N).index :=
  Subgroup.index_comap_of_surjective _ (MulAut.conj ModularGroup.S).surjective

/-- $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma^0(p)] = p + 1` for prime {lean}`p`. -/
theorem upperGamma0_prime_index {p : ℕ} (hp : p.Prime) : (upperGamma0 p).index = p + 1 := by
  rw [upperGamma0_index, Gamma0_prime_index p hp]

/-! ### The index of $`\Gamma_0(N)` at every level -/

open scoped Pointwise in
/-- A subgroup containing $`\Gamma(M)` has the same index in every subgroup containing $`\Gamma(N)`,
for coprime {lean}`M` and {lean}`N`, as in $`\operatorname{SL}_2(\mathbb{Z})`:
$`[B : K \sqcap B] = [\operatorname{SL}_2(\mathbb{Z}) : K]`. -/
theorem relIndex_eq_index_of_Gamma_le {M N : ℕ} (hMN : Nat.Coprime M N)
    {K B : Subgroup SL(2, ℤ)} (hK : Gamma M ≤ K) (hB : Gamma N ≤ B) :
    K.relIndex B = K.index := by
  -- `Γ(M) ⊔ Γ(N) = Γ(1) = ⊤` and `Γ(M) ≤ K`, so `Γ(N)` and `K` generate everything
  have hsup : Gamma N ⊔ K = ⊤ := top_unique <| by
    rw [← Gamma_one_top, ← hMN.gcd_eq_one, Gamma_gcd_eq_sup, sup_comm]
    exact sup_le_sup_left hK _
  -- `Γ(N)` is normal, so `B K ⊇ Γ(N) K = Γ(N) ⊔ K = SL₂(ℤ)`
  refine Subgroup.relIndex_eq_index_of_mul_eq_univ (Set.eq_univ_of_univ_subset ?_)
  rw [← Subgroup.coe_top, ← hsup, Subgroup.normal_mul]
  exact Set.mul_subset_mul_right hB

/-- For coprime levels {lean}`a` and {lean}`b`, $`\Gamma_0(a)` has the same index in $`\Gamma_0(b)`
as in $`\operatorname{SL}_2(\mathbb{Z})`:
$`[\Gamma_0(b) : \Gamma_0(a) \sqcap \Gamma_0(b)] = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(a)]`.
-/
theorem Gamma0_relIndex_Gamma0_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 a).relIndex (Gamma0 b) = (Gamma0 a).index :=
  relIndex_eq_index_of_Gamma_le hab (Gamma_le_Gamma0 a) (Gamma_le_Gamma0 b)

/-- *The index of $`\Gamma_0` is multiplicative in the level.* For coprime {lean}`a` and {lean}`b`,
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(a b)] = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(a)] \cdot [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(b)]`.
-/
theorem Gamma0_index_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 (a * b)).index = (Gamma0 a).index * (Gamma0 b).index := by
  rw [Gamma0_mul_eq_inf_of_coprime hab, Subgroup.index_inf,
    Gamma0_relIndex_Gamma0_of_coprime hab]

/-- *The index of $`\Gamma_0(N)`*, as a product over the prime factorization of the level:
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)] = \prod_{p^k \parallel N} p^{k-1} (p + 1)` for
$`N \ne 0`.

The proof is adapted from Mathlib's {name}`Nat.totient_eq_prod_factorization`. -/
theorem Gamma0_index_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma0 N).index = N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) := by
  rw [Nat.multiplicative_factorization (fun n ↦ (Gamma0 n).index)
    (fun _ _ ↦ Gamma0_index_mul_of_coprime) (by simp) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact Gamma0_prime_power_index p (Nat.prime_of_mem_primeFactors hp) _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- *Dedekind's formula for the index of $`\Gamma_0(N)`*:
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(N)] = N \prod_{p \mid N} (1 + 1/p)`, with the
denominators cleared.

At level zero both sides vanish, since $`\Gamma_0(0)` has infinite index.
The proof is adapted from Mathlib's {name}`Nat.totient_mul_prod_primeFactors`. -/
theorem Gamma0_index_mul_prod_primeFactors {N : ℕ} :
    (Gamma0 N).index * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  by_cases hN : N = 0
  · simp [hN]
  rw [Gamma0_index_eq_prod_factorization hN]
  conv_rhs => arg 1; rw [← Nat.prod_factorization_pow_eq_self hN]
  simp only [Nat.prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr (M := ℕ) (N := ℕ) fun p hp ↦ ?_
  rw [Finsupp.mem_support_iff, ← pos_iff_ne_zero] at hp
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]

/-- The index of $`\Gamma_0(N)` equals $`N \prod_{p \mid N} (1 + 1/p)` in any field of
characteristic zero. -/
theorem Gamma0_index_eq_mul_prod_one_add_inv (N : ℕ) {K : Type*} [Field K] [CharZero K] :
    ((Gamma0 N).index : K) = N * ∏ p ∈ N.primeFactors, (1 + (p : K)⁻¹) := by
  have hp0 {p : ℕ} (hp : p ∈ N.primeFactors) : (p : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ N.primeFactors, (p : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ ↦ hp0
  have h := congrArg (Nat.cast (R := K)) (Gamma0_index_mul_prod_primeFactors (N := N))
  push_cast at h
  rw [eq_div_of_mul_eq hprod h, mul_div_assoc, ← Finset.prod_div_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p hp ↦ ?_)
  field_simp [hp0 hp]

open ArithmeticFunction FixedDetMatrices in
/-- The index of Γ₀(N) counts the primitive determinant-N representatives. -/
theorem Gamma0_index_eq_card_primitiveReps (n : ℕ) :
    (Gamma0 n).index = (primitiveReps (n : ℤ)).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_primitiveReps, Int.natAbs_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Gamma0_zero_index]
  exact_mod_cast (Gamma0_index_eq_mul_prod_one_add_inv n (K := ℚ)).trans
    (dedekindPsi_eq_prod hn).symm

end CongruenceSubgroup
