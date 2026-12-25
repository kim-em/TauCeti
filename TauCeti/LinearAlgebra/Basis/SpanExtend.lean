/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending an independent family to a basis from a spanning set

In a finite-dimensional vector space $`V` over a division ring $`K`, any finite linearly independent
family $`y : \iota \to V` can be completed to a basis
$`b : \operatorname{Basis}(\iota \oplus \operatorname{Fin}(n'), K, V)` by appending $`n'` vectors
$`z : \operatorname{Fin}(n') \to V` chosen from any given spanning set $`S`
($`\operatorname{span}_K(S) = \top`), with
$`\operatorname{finrank}_K(V) = \operatorname{card}(\iota) + n'`
({forward}`LinearIndependent.exists_basis_sumElim_of_span_eq_top`).

More generally, in any (possibly infinite-dimensional) space $`V`, a finite-dimensional submodule
$`W = \operatorname{span}_K(S)` admits the corresponding completion of any finite independent family
$`y : \iota \to V` taking values in $`W` to a basis of $`W` using vectors from $`S`
({forward}`LinearIndependent.exists_basis_sumElim_of_span_eq` and
{forward}`LinearIndependent.exists_sumElim_mem_of_span_eq`).

For an arbitrary spanning family, a basis can retain all indices in a prescribed
independent subset. This statement has no finiteness assumption.

## Main results

* {forward}`LinearIndepOn.exists_basis_of_span_range_eq_top` extends the prescribed set of
  indices to a basis drawn from the same family.

* {forward}`LinearIndependent.exists_basis_sumElim_of_span_eq_top`: completes a finite linearly
  independent family $`y : \iota \to V` to a basis of $`V` over $`K` indexed by
  $`\iota \oplus \operatorname{Fin}(n')` using vectors from a spanning set $`S`.
* {forward}`LinearIndependent.exists_sumElim_mem_of_span_eq_top`: unpacks the extended family
  {forward_lean}`Sum.elim y z` with linear independence, spanning property, and
  {name}`Module.finrank` identity.
* {forward}`LinearIndependent.exists_basis_sumElim_of_span_eq`: submodule version completing an
  independent family in a finite-dimensional $`W = \operatorname{span}_K(S)` to a
  basis of $`W` over $`K` indexed by $`\iota \oplus \operatorname{Fin}(n')`.
* {forward}`LinearIndependent.exists_sumElim_mem_of_span_eq`: unpacked submodule version for
  {forward_lean}`Sum.elim y z`.

## Provenance

Adapted and generalized (from $`\mathbb{C}` and {forward_lean}`Fin n` to arbitrary
{forward_lean}`[DivisionRing K]` and {forward_lean}`[Fintype ι]`, constructing the basis of $`V`
over $`K` indexed by $`\iota \oplus \operatorname{Fin}(n')` directly and adding the submodule
versions for finite-dimensional $`W` in an arbitrary ambient space $`V`) from
[New.exists_extend_basis_of_span_eq_top][GramDeterminant-34] in
[grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean][GramDeterminant] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[GramDeterminant]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean
[GramDeterminant-34]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean#L34
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace LinearIndependent

variable {ι K V : Type*} [Fintype ι] [DivisionRing K] [AddCommGroup V] [Module K V]

section Top

variable [Module.Finite K V]

/-- In a finite-dimensional space over a division ring, a finite linearly independent family
$`y : \iota \to V` can be completed to a basis
$`b : \operatorname{Basis}(\iota \oplus \operatorname{Fin}(n'), K, V)` by $`n'` vectors
$`z : \operatorname{Fin}(n') \to V` chosen from a spanning set {lean}`S`, with
$`\operatorname{finrank}_K(V) = \operatorname{card}(\iota) + n'`. -/
theorem exists_basis_sumElim_of_span_eq_top {S : Set V} {y : ι → V} (hy : LinearIndependent K y)
    (hS : Submodule.span K S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V) (b : Module.Basis (ι ⊕ Fin n') K V),
      (∀ i, z i ∈ S) ∧
      (∀ i, b (.inl i) = y i) ∧
      (∀ j, b (.inr j) = z j) ∧
      Module.finrank K V = Fintype.card ι + n' := by
  let Y : Submodule K V := Submodule.span K (Set.range y)
  obtain ⟨w, hw, -, w_indep⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have z_indep : LinearIndependent K (Y.mkQ ∘ z) := by
    rwa [← funext hzw] at w_indep
  have h_indep : LinearIndependent K (Sum.elim y z) :=
    (linearIndependent_span hy).sumElim_of_quotient z z_indep
  have h_img : Submodule.span K (Y.mkQ '' S) = ⊤ := by
    rw [← Submodule.map_span, hS, Submodule.map_top, Submodule.range_mkQ]
  have h_rank :
      Module.finrank K V = Fintype.card ι + Module.finrank K (Submodule.span K (Y.mkQ '' S)) := by
    rw [h_img, finrank_top, ← Y.finrank_quotient_add_finrank, finrank_span_eq_card hy, add_comm]
  have h_card : Fintype.card (ι ⊕ Fin (Module.finrank K (Submodule.span K (Y.mkQ '' S)))) =
      Module.finrank K V := by
    rw [Fintype.card_sum, Fintype.card_fin, h_rank]
  let b : Module.Basis (ι ⊕ Fin (Module.finrank K (Submodule.span K (Y.mkQ '' S)))) K V :=
    basisOfLinearIndependentOfCardEqFinrank' (Sum.elim y z) h_indep h_card
  exact ⟨_, z, b, hz, fun i ↦ by simp [b], fun j ↦ by simp [b], h_rank⟩

/-- In a finite-dimensional space over a division ring, a finite linearly independent family
$`y : \iota \to V` can be extended by $`n'` vectors $`z : \operatorname{Fin}(n') \to V` in a
spanning set {lean}`S` so that {forward_lean}`Sum.elim y z` is a spanning linearly independent
family with $`\operatorname{finrank}_K(V) = \operatorname{card}(\iota) + n'`. -/
theorem exists_sumElim_mem_of_span_eq_top {S : Set V} {y : ι → V} (hy : LinearIndependent K y)
    (hS : Submodule.span K S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i, z i ∈ S) ∧
      LinearIndependent K (Sum.elim y z) ∧
      Submodule.span K (Set.range (Sum.elim y z)) = ⊤ ∧
      Module.finrank K V = Fintype.card ι + n' := by
  obtain ⟨n', z, b, hz, hbl, hbr, hrank⟩ := hy.exists_basis_sumElim_of_span_eq_top hS
  have hb : (b : ι ⊕ Fin n' → V) = Sum.elim y z := funext fun x ↦ by
    cases x with
    | inl i => exact hbl i
    | inr j => exact hbr j
  exact ⟨n', z, hz, hb ▸ b.linearIndependent, hb ▸ b.span_eq, hrank⟩

end Top

section Submodule

/-- Submodule version of {name}`LinearIndependent.exists_basis_sumElim_of_span_eq_top`: if
$`y : \iota \to V` is a finite linearly independent family in a finite-dimensional submodule
{lean}`W = Submodule.span K S`, then {lean}`y` can be completed to a basis
$`b : \operatorname{Basis}(\iota \oplus \operatorname{Fin}(n'), K, W)` by $`n'` vectors
$`z : \operatorname{Fin}(n') \to V` chosen from {lean}`S`, with
$`\operatorname{finrank}_K(W) = \operatorname{card}(\iota) + n'`. -/
theorem exists_basis_sumElim_of_span_eq {W : Submodule K V} [Module.Finite K W] {S : Set V}
    {y : ι → V} (hy : LinearIndependent K y) (hyW : ∀ i, y i ∈ W) (hS : Submodule.span K S = W) :
    ∃ (n' : ℕ) (z : Fin n' → V) (b : Module.Basis (ι ⊕ Fin n') K W),
      (∀ i, z i ∈ S) ∧
      (∀ i, (b (.inl i) : V) = y i) ∧
      (∀ j, (b (.inr j) : V) = z j) ∧
      Module.finrank K W = Fintype.card ι + n' := by
  let y' : ι → W := fun i ↦ ⟨y i, hyW i⟩
  have hy' : LinearIndependent K y' := hy.of_comp W.subtype
  have hS' : Submodule.span K (W.subtype ⁻¹' S) = ⊤ := by
    subst W
    exact Submodule.span_span_coe_preimage
  obtain ⟨n', z', b, hz', hbl, hbr, h_rank⟩ := hy'.exists_basis_sumElim_of_span_eq_top hS'
  exact ⟨n', fun j ↦ (z' j : V), b, hz', fun i ↦ congrArg Subtype.val (hbl i),
    fun j ↦ congrArg Subtype.val (hbr j), h_rank⟩

/-- Unpacked submodule version of {name}`LinearIndependent.exists_basis_sumElim_of_span_eq`: if
$`y : \iota \to V` is a finite linearly independent family in a finite-dimensional submodule
{lean}`W = Submodule.span K S`, then {lean}`y` can be completed by $`n'` vectors
$`z : \operatorname{Fin}(n') \to V` chosen from {lean}`S` so that {forward_lean}`Sum.elim y z` is
linearly independent and spans {lean}`W`, with
$`\operatorname{finrank}_K(W) = \operatorname{card}(\iota) + n'`. -/
theorem exists_sumElim_mem_of_span_eq {W : Submodule K V} [Module.Finite K W] {S : Set V}
    {y : ι → V} (hy : LinearIndependent K y) (hyW : ∀ i, y i ∈ W) (hS : Submodule.span K S = W) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i, z i ∈ S) ∧
      LinearIndependent K (Sum.elim y z) ∧
      Submodule.span K (Set.range (Sum.elim y z)) = W ∧
      Module.finrank K W = Fintype.card ι + n' := by
  obtain ⟨n', z, b, hz, hbl, hbr, h_rank⟩ := hy.exists_basis_sumElim_of_span_eq hyW hS
  have h_comp : W.subtype ∘ (b : ι ⊕ Fin n' → W) = Sum.elim y z := funext fun x ↦ by
    cases x with
    | inl i => exact hbl i
    | inr j => exact hbr j
  refine ⟨n', z, hz, ?_, ?_, h_rank⟩
  · simpa only [h_comp] using b.linearIndependent.map' W.subtype W.ker_subtype
  · have h_map := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, h_comp, Submodule.map_top,
      Submodule.range_subtype] at h_map
    exact h_map

end Submodule

end LinearIndependent

/-- In a vector space, extract an indexed basis from a spanning family
while retaining any prescribed linearly independent subset of its indices. -/
theorem LinearIndepOn.exists_basis_of_span_range_eq_top {ι K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : ι → V} {s : Set ι}
    (hi : LinearIndepOn K v s) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (t : Set ι) (b : Module.Basis t K V), s ⊆ t ∧ ∀ i : t, v i = b i := by
  classical
  let t := hi.extend (Set.subset_univ s)
  let b : Module.Basis t K V :=
    Module.Basis.mk (hi.linearIndepOn_extend (Set.subset_univ s)).linearIndependent_restrict
      (by rw [Set.range_domRestrict, hi.span_image_extend_eq_span_image, Set.image_univ, hv])
  exact ⟨t, b, hi.subset_extend (Set.subset_univ s), fun i ↦ by simp [b]⟩
