/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.FormalCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\alpha`-string of weights above a weight

Let $`M` be a finite-dimensional module over a nilpotent Lie algebra $`H` -- in practice a Cartan
subalgebra -- and let $`\mu` and $`\alpha` be linear forms on $`H`. The *$`\alpha`-string above
$`\mu`* is the set of $`j` for which $`\mu + j \cdot \alpha` is a weight of $`M`. Because $`M` has
only finitely many weights and, for $`\alpha \ne 0`, the forms $`\mu + j \cdot \alpha` are pairwise
distinct, the string is *finite*: this is the statement that makes the inner sum of Freudenthal's
multiplicity recursion a sum over a {name}`Finset`.

This file proves that finiteness, packages the string as {forward}`TauCeti.weightString`, records
the resulting uniform bound ($`\mu + j \cdot \alpha` is not a weight once $`j` is large), and
computes the string in the degenerate direction $`\alpha = 0`, where it is all of $`\mathbb{N}` as
soon as $`\mu` is a weight.

## Main definitions

* {forward}`TauCeti.weightString` (applied to $`M`, a proof $`h\alpha` of $`\alpha \ne 0`, and
  $`\mu`): the $`\alpha`-string above $`\mu`, as a {lean}`Finset ℕ`.

## Main results

* {forward}`TauCeti.finite_setOf_genWeightSpace_add_nsmul_ne_bot`: for $`\alpha \ne 0` the
  $`\alpha`-string above $`\mu` is finite. This is the finiteness the Freudenthal recursion's inner
  sum rests on.
* {forward}`TauCeti.exists_genWeightSpace_add_nsmul_eq_bot_of_le` and
  {forward}`TauCeti.exists_genWeightSpace_add_zsmul_eq_bot_of_le_natAbs`: the one-sided and
  two-sided strings terminate -- past some $`N`, no $`\mu + j \cdot \alpha` (nor
  $`\mu + i \cdot \alpha` with $`N \le |i|`) is a weight.
* {forward}`TauCeti.sum_finrank_genWeightSpace_weightString_le`: the multiplicities along the string
  add up to at most {name}`Module.finrank` of $`M` over $`K`, because distinct members of the string
  are distinct weights and the weight spaces of $`M` are independent.
* {forward}`TauCeti.weightString_congr`: the string is an isomorphism invariant of the Lie module.
* {forward}`TauCeti.sum_weightString_eq_sum_of_subset`: a sum over the string may be replaced by a
  sum over any finite superset of it, the form in which a Freudenthal-style double sum is
  manipulated.

## Implementation notes

The string is indexed by $`j : \mathbb{N}` and the displacement is the $`\mathbb{N}`-scalar multiple
$`j \cdot \alpha` in {name}`Module.Dual` of $`H` over $`K`; {name}`Nat.cast_smul_eq_nsmul` converts
to the $`(j : K) \cdot \alpha` spelling where a computation in the base field is wanted.

The index $`j = 0` is *included*: $`0 \in \operatorname{weightString}(M, h\alpha, \mu)` exactly when
$`\mu` itself is a weight, so {forward (full := TauCeti.weightString)}`weightString` is the whole
$`\alpha`-string above $`\mu` and
{forward (full := TauCeti.mem_weightString_iff)}`mem_weightString_iff` characterises membership with
no side condition on $`j`. Freudenthal's inner sum runs over $`j \ge 1` instead, i.e. over
$`\operatorname{weightString}(M, h\alpha, \mu) \setminus \{0\}`; being a subset of the string, that
index set is finite for the same reason, which is the finiteness this file supplies. Restricting the
definition itself to $`j \ge 1` would lose the $`j = 0` term, which is the multiplicity
$`\operatorname{mult}_\mu` standing on the _left_ of the recursion, and would make every statement
below carry a $`0 < j` hypothesis.

{forward}`TauCeti.weightString` carries the hypothesis $`\alpha \ne 0` as an explicit argument
rather than choosing a junk value, because the $`\alpha = 0` case is genuinely infinite (whenever
$`\mu` is a weight) rather than merely uninteresting;
{forward}`TauCeti.infinite_setOf_genWeightSpace_add_nsmul_zero_ne_bot` records that degenerate case
separately.

## References

* H. Freudenthal, _Zur Berechnung der Charaktere der halbeinfachen Lieschen Gruppen I_,
  Indag. Math. *16* (1954), 369--376.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §22.3, where
  the finiteness of the string is what makes the multiplicity recursion effective.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w w₁

section Distinct

variable {K : Type u} {H : Type v} [Field K] [CharZero K] [AddCommMonoid H] [Module K H]

/-- Translating $`\mu` by the multiples of a nonzero $`\alpha` gives pairwise distinct linear forms.
Only the {lean}`K`-module structure of {lean}`H` is involved, so no Lie bracket is assumed here. -/
theorem injective_add_nsmul {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) :
    Function.Injective fun j : ℕ ↦ ((mu + j • alpha : Dual K H) : H → K) := by
  intro a b hab
  have h : (mu + a • alpha : Dual K H) = mu + b • alpha := DFunLike.coe_injective hab
  have h' : (a : K) • alpha = (b : K) • alpha := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact add_left_cancel h
  have h'' : ((a : K) - (b : K)) • alpha = 0 := by
    rw [sub_smul (a : K) (b : K) alpha, h', sub_self]
  rcases smul_eq_zero.mp h'' with h₀ | h₀
  · exact Nat.cast_injective (sub_eq_zero.mp h₀)
  · exact absurd h₀ halpha

end Distinct

section WeightString

variable {K : Type u} {H : Type v} {M : Type w} [Field K] [CharZero K] [LieRing H]
  [LieAlgebra K H] [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M] [LieRingModule H M]
  [LieModule K H M] [FiniteDimensional K M]

variable (M)

/-- *The $`\alpha`-string above $`\mu` is finite* for $`\alpha \ne 0`: the forms
$`\mu + j \cdot \alpha` are pairwise distinct, and a finite-dimensional module has only finitely
many weights. -/
theorem finite_setOf_genWeightSpace_add_nsmul_ne_bot {alpha : Dual K H} (halpha : alpha ≠ 0)
    (mu : Dual K H) :
    {j : ℕ | genWeightSpace M ((mu + j • alpha : Dual K H) : H → K) ≠ ⊥}.Finite :=
  Set.Finite.preimage ((injective_add_nsmul halpha mu).injOn)
    (LieModule.finite_genWeightSpace_ne_bot K H M)

/-- *The $`\alpha`-string above $`\mu`*: the $`j : \mathbb{N}` for which $`\mu + j \cdot \alpha` is
a weight of {lean}`M`. The hypothesis $`\alpha \ne 0` is what makes the string finite. The index
$`j = 0` is included, so this is the full string; the $`j \ge 1` index set of Freudenthal's inner
sum is the subset {lean}`(weightString M halpha mu).erase 0`. -/
noncomputable def weightString {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) :
    Finset ℕ :=
  (finite_setOf_genWeightSpace_add_nsmul_ne_bot M halpha mu).toFinset

variable {M}

@[simp]
theorem mem_weightString_iff {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) {j : ℕ} :
    j ∈ weightString M halpha mu ↔ genWeightSpace M ((mu + j • alpha : Dual K H) : H → K) ≠ ⊥ :=
  Set.Finite.mem_toFinset _

/-- Membership in the string, read off the formal character. -/
theorem mem_weightString_iff_formalCharacter_coeff_ne_zero [LinearWeights K H M]
    {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) {j : ℕ} :
    j ∈ weightString M halpha mu ↔ (formalCharacter K H M).coeff (mu + j • alpha) ≠ 0 := by
  rw [mem_weightString_iff, Ne, Ne, not_iff_not, formalCharacter_coeff_eq_zero_iff]

/-- *The string is an isomorphism invariant*: an equivalence of Lie modules carries the
$`\chi`-weight space of one onto the $`\chi`-weight space of the other, so the two modules have the
same $`\alpha`-string above any $`\mu`. -/
theorem weightString_congr {N : Type w₁} [AddCommGroup N] [Module K N]
    [LieRingModule H N] [LieModule K H N] [FiniteDimensional K N]
    (e : M ≃ₗ⁅K,H⁆ N) {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) :
    weightString M halpha mu = weightString N halpha mu := by
  have hker : (e : M →ₗ⁅K,H⁆ N).ker = ⊥ := (LieModuleHom.ker_eq_bot _).mpr e.injective
  ext j
  rw [mem_weightString_iff, mem_weightString_iff, ← map_genWeightSpace_eq e, Ne, Ne,
    ← LieModuleHom.le_ker_iff_map, hker, le_bot_iff]

/-- *The string terminates*: past some $`N`, no $`\mu + j \cdot \alpha` is a weight. This is the
bound that turns the Freudenthal inner sum into a finite one. -/
theorem exists_genWeightSpace_add_nsmul_eq_bot_of_le {alpha : Dual K H} (halpha : alpha ≠ 0)
    (mu : Dual K H) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → genWeightSpace M ((mu + j • alpha : Dual K H) : H → K) = ⊥ := by
  classical
  refine ⟨(weightString M halpha mu).sup id + 1, fun j hj ↦ ?_⟩
  by_contra h
  have hmem : j ∈ weightString M halpha mu := (mem_weightString_iff halpha mu).mpr h
  have hle := Finset.le_sup (f := id) hmem
  simp only [id_eq] at hle
  omega

/-- *The two-sided string terminates*: past a uniform bound, no $`\mu + i \cdot \alpha`
($`i : \mathbb{Z}`) is a weight. -/
theorem exists_genWeightSpace_add_zsmul_eq_bot_of_le_natAbs {alpha : Dual K H}
    (halpha : alpha ≠ 0) (mu : Dual K H) :
    ∃ N : ℕ, ∀ i : ℤ, N ≤ i.natAbs →
      genWeightSpace M ((mu + i • alpha : Dual K H) : H → K) = ⊥ := by
  obtain ⟨N₁, hN₁⟩ := exists_genWeightSpace_add_nsmul_eq_bot_of_le (M := M) halpha mu
  obtain ⟨N₂, hN₂⟩ :=
    exists_genWeightSpace_add_nsmul_eq_bot_of_le (M := M) (neg_ne_zero.mpr halpha) mu
  refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
  rcases le_or_gt 0 i with h | h
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, by omega⟩
    rw [natCast_zsmul]
    exact hN₁ j (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
    simpa only [neg_zsmul, natCast_zsmul, smul_neg] using hN₂ j (by omega)

/-- The string is empty exactly when no translate of $`\mu` by a multiple of $`\alpha` is a weight.
-/
theorem weightString_eq_empty_iff {alpha : Dual K H} (halpha : alpha ≠ 0) (mu : Dual K H) :
    weightString M halpha mu = ∅ ↔
      ∀ j : ℕ, genWeightSpace M ((mu + j • alpha : Dual K H) : H → K) = ⊥ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun j ↦ ?_
  rw [mem_weightString_iff, not_ne_iff]

/-- *The multiplicities along the string add up to at most the dimension of {lean}`M`.* The forms
$`\mu + j \cdot \alpha` for $`j` in the string are pairwise distinct, so the corresponding weight
spaces are an independent family of subspaces of {lean}`M`; their span therefore has the sum of
their dimensions, and that span sits inside {lean}`M`. -/
theorem sum_finrank_genWeightSpace_weightString_le {alpha : Dual K H} (halpha : alpha ≠ 0)
    (mu : Dual K H) :
    ∑ j ∈ weightString M halpha mu,
        (finrank K (genWeightSpace M ((mu + j • alpha : Dual K H) : H → K)) : ℤ)
      ≤ (finrank K M : ℤ) := by
  classical
  have hindep : iSupIndep fun j : {j // j ∈ weightString M halpha mu} ↦
      (genWeightSpace M ((mu + (j : ℕ) • alpha : Dual K H) : H → K) : Submodule K M) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H M)).comp
      fun a b hab ↦ Subtype.ext (injective_add_nsmul halpha mu hab)
  have hle : ∑ j : {j // j ∈ weightString M halpha mu},
      finrank K ((genWeightSpace M ((mu + (j : ℕ) • alpha : Dual K H) : H → K) : Submodule K M))
        ≤ finrank K M := by
    rw [← finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
    exact Submodule.finrank_le _
  simp only [LieSubmodule.finrank_toSubmodule] at hle
  rw [← Finset.sum_coe_sort (weightString M halpha mu)]
  exact_mod_cast hle

/-- A sum over the string is a sum over any finite superset of it, the terms off the string
vanishing.  This is how a Freudenthal-style double sum is compared with a sum over a common
index set. -/
theorem sum_weightString_eq_sum_of_subset {A : Type*} [AddCommMonoid A] {alpha : Dual K H}
    (halpha : alpha ≠ 0) (mu : Dual K H) (f : ℕ → A) {s : Finset ℕ}
    (hs : weightString M halpha mu ⊆ s)
    (hf : ∀ j ∈ s, genWeightSpace M ((mu + j • alpha : Dual K H) : H → K) = ⊥ → f j = 0) :
    ∑ j ∈ weightString M halpha mu, f j = ∑ j ∈ s, f j := by
  refine Finset.sum_subset hs fun j hjs hj ↦ hf j hjs ?_
  by_contra h
  exact hj ((mem_weightString_iff halpha mu).mpr h)

end WeightString

section Zero

variable {K : Type u} {H : Type v} {M : Type w} [CommRing K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

/-- *The hypothesis $`\alpha \ne 0` cannot be dropped*: in the degenerate direction $`\alpha = 0`
every $`j` translates $`\mu` to itself, so the string above a weight is all of $`\mathbb{N}`. -/
theorem infinite_setOf_genWeightSpace_add_nsmul_zero_ne_bot (mu : Dual K H)
    (h : genWeightSpace M (mu : H → K) ≠ ⊥) :
    {j : ℕ | genWeightSpace M ((mu + j • (0 : Dual K H) : Dual K H) : H → K) ≠ ⊥}.Infinite := by
  have huniv : {j : ℕ | genWeightSpace M ((mu + j • (0 : Dual K H) : Dual K H) : H → K) ≠ ⊥}
      = Set.univ := by
    ext j
    simp [h]
  rw [huniv]
  exact Set.infinite_univ

end Zero

end TauCeti
