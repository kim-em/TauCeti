/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.System

/-!
# The crystal lattice of a two-sided boson system

Let `S` be a `TauCeti.BosonSystem` with nonzero parameters and let `A` be a local ring whose maximal
ideal has these parameters in its image. This file proves, by one induction on the degree, that the
lattices spanned by words in the raising operators and the classes of these words behave like
Kashiwara's `(L(∞), B(∞))`. The induction hypothesis `TauCeti.BosonSystem.IsLoopStep` in degree `β`
has four parts:

1. the lattices and classes built from the left and from the right raising operators agree;
2. the lowering operators of both sides preserve the lattices;
3. modulo the maximal ideal, a lowering operator sends a class to zero or to a class, from which the
   raising operator recovers the first class;
4. for every index `i`, each class is congruent to a string vector of a primitive vector of a
   lattice.

The first step writes a word `Fᵢ w` as `Fₖ' y` modulo the maximal ideal. For `k ≠ i` the operators
commute; for `k = i` this is the comparison of left and right strings of a primitive vector.

This is not Kashiwara's grand loop: it uses the two sides of the half algebra in place of the
highest weight modules `V(λ)` and their tensor products.

## Main results

* `TauCeti.BosonSystem.isLoopStep`: the four parts hold in every degree.
* `TauCeti.BosonSystem.coeff_mem_of_sum_mem`: distinct classes are linearly independent modulo the
  maximal ideal.
* `TauCeti.BosonSystem.lower_sub_mem_iff_raise_sub_mem`: `Eᵢ y ≡ x` if and only if `Fᵢ x ≡ y`.
* `TauCeti.BosonSystem.eq_zero_of_forall_lower_mem`: only the class of `u` is killed by every `Eᵢ`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §4, for the original induction.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonSystem

open Finset IsLocalRing Finsupp BosonBimodule

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem lt_add_single (γ : I →₀ ℕ) (i : I) : γ < γ + single i 1 :=
  lt_of_le_of_ne le_self_add fun h => by simpa using DFunLike.congr_fun h i

/-- Two ways to remove a simple root commute. -/
theorem exists_common_of_add_single_eq {γ δ : I →₀ ℕ} {j k : I} (hjk : j ≠ k)
    (h : γ + single j 1 = δ + single k 1) :
    ∃ η, γ = η + single k 1 ∧ δ = η + single j 1 := by
  have hk : single k 1 ≤ γ := by
    rw [Finsupp.single_le_iff]
    have := DFunLike.congr_fun h k
    simp [hjk] at this
    omega
  refine ⟨γ - single k 1, (tsub_add_cancel_of_le hk).symm, ?_⟩
  apply add_right_cancel (b := single k 1)
  rw [← h, add_right_comm, tsub_add_cancel_of_le hk]

variable (S : BosonSystem I K V) (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]

/-- The lattice of degree `β` is the same for the two sides, and stable under the lowering
operators. -/
structure IsStable (β : I →₀ ℕ) : Prop where
  lattice_flip : S.flip.lattice A β = S.lattice A β
  lower_mem {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.lattice A β) :
    S.E i x ∈ S.lattice A γ
  flip_lower_mem {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.lattice A β) :
    S.E' i x ∈ S.lattice A γ

/-- **The induction hypothesis of the loop** in degree `β`. -/
structure IsLoopStep (β : I →₀ ℕ) : Prop extends IsStable S A β where
  classes_flip : S.flip.classes A β = S.classes A β
  lower_classes {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1) (hx : x ∈ S.classes A β) :
    S.E i x ∈ maximalIdeal A • S.lattice A γ ∨
      S.E i x ∈ S.classes A γ ∧ S.F i (S.E i x) - x ∈ maximalIdeal A • S.lattice A β
  flip_lower_classes {i : I} {γ : I →₀ ℕ} {x : V} (h : β = γ + single i 1)
    (hx : x ∈ S.classes A β) : S.E' i x ∈ maximalIdeal A • S.lattice A γ ∨
      S.E' i x ∈ S.classes A γ ∧ S.F' i (S.E' i x) - x ∈ maximalIdeal A • S.lattice A β
  exists_string (i : I) {x : V} (hx : x ∈ S.classes A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.bimod i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.bimod i).stringVec c n s ∈ maximalIdeal A • S.lattice A β

variable {S A}

theorem wt_add_single_nat (i : I) (β : I →₀ ℕ) (n : ℕ) :
    S.wt i (β + single i n) = S.wt i β - 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [single_add, ← add_assoc, S.wt_add_single, ih]; push_cast; ring

omit [IsLocalRing A] in
/-- The lattices along the line `β.erase i + j αᵢ`. -/
theorem isStringFamily {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) (i : I) :
    IsStringFamily (S.bimod i) (S.F i) (S.E i) (S.F' i) (S.E' i)
      (fun j => S.lattice A (β.erase i + single i j)) (S.wt i (β.erase i)) (β i) := by
  have hle : ∀ {j}, j ≤ β i → β.erase i + single i j ≤ β := fun {j} hj => by
    conv_rhs => rw [← β.erase_add_single i]
    exact add_le_add_right (Finsupp.single_le_single.2 hj) _
  have hsucc : ∀ j, β.erase i + single i (j + 1) = β.erase i + single i j + single i 1 :=
    fun j => by rw [single_add, add_assoc]
  have hi : ∀ j : ℕ, (β.erase i + single i j : I →₀ ℕ) i = j := fun j => by simp
  exact {
    scale_eq := fun {j} _ x hx => by
      rw [S.scale_eq (mem_piece_of_mem_lattice hx), wt_add_single_nat]
    removeRight_pow := fun {j} _ x hx => by
      simpa [hi] using S.removeRight_pow (i := i) (mem_piece_of_mem_lattice hx)
    raise := fun {j} _ x hx => by rw [hsucc]; exact raise_mem_lattice i hx
    flip_raise := fun {j} hj x hx => by
      rw [← (hst _ (hle hj)).lattice_flip, hsucc]
      rw [← (hst _ (hle hj.le)).lattice_flip] at hx
      exact raise_mem_lattice (S := S.flip) i hx
    lower := fun {j} hj x hx => (hst _ (hle hj)).lower_mem (hsucc j) hx
    flip_lower := fun {j} hj x hx => (hst _ (hle hj)).flip_lower_mem (hsucc j) hx
    lower_zero := fun {x} hx => by
      refine (S.ops i).lower_eq_zero x ?_
      simpa [hi] using S.removeLeft_pow (i := i) (mem_piece_of_mem_lattice hx) }

section

variable (h0 : ∀ i, S.param i ≠ 0) (hpA : ∀ i, S.param i ∈ maximalImage (K := K) A)
include h0 hpA

/-- The string lattice of a primitive vector of a lattice stays inside the lattices. -/
theorem stringLattice_le_lattice {β γ : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) {i : I} {n m : ℕ}
    {c : V} (hβ : β = γ + single i n) (hc : c ∈ S.lattice A γ)
    (hprim : (S.bimod i).IsPrimitive m c) :
    stringLattice A (S.bimod i) m c n ≤ S.lattice A β := by
  have hγ : β.erase i + single i (γ i) = γ := by
    rw [hβ, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_add_single]
  have hi : γ i + n = β i := by simp [hβ]
  have h := (isStringFamily hst i).stringLattice_le (h0 i) (hpA i) (S.nil i) (S.ops i)
    (S.flip_ops i) (i := γ i) (n := n) hprim (by simpa only [hγ] using hc) hi.le
  simpa only [hi, Finsupp.erase_add_single] using h

/-- `Eᵢ Fᵢ = 1` on the lattices. -/
theorem lower_raise_of_mem_lattice {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) (i : I) {x : V}
    (hx : x ∈ S.lattice A β) : S.E i (S.F i x) = x :=
  (isStringFamily hst i).lower_raise (h0 i) (hpA i) (S.nil i) (S.ops i)
    (S.flip_ops i) (j := β i) le_rfl (x := x) (by simpa only [Finsupp.erase_add_single] using hx)

/-- `Eᵢ Fᵢ'` preserves the lattices. -/
theorem lower_flip_raise_mem_lattice {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) (i : I) {x : V}
    (hx : x ∈ S.lattice A β) : S.E i (S.F' i x) ∈ S.lattice A β := by
  have h := (isStringFamily hst i).lower_flip_raise_mem (h0 i) (hpA i) (S.nil i) (S.ops i)
    (S.flip_ops i) (j := β i) le_rfl (x := x) (by simpa only [Finsupp.erase_add_single] using hx)
  simpa only [Finsupp.erase_add_single] using h

/-- A vector killed by `Eᵢ` and `Eᵢ'` modulo the maximal ideal is congruent to a primitive
vector. -/
theorem exists_isPrimitive_of_lower_mem {β γ : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) {i : I}
    (hβ : β = γ + single i 1) {x : V} (hx : x ∈ S.lattice A β)
    (hE : S.E i x ∈ maximalIdeal A • S.lattice A γ)
    (hE' : S.E' i x ∈ maximalIdeal A • S.lattice A γ) :
    ∃ (m : ℕ) (c : V), (S.bimod i).IsPrimitive m c ∧ c ∈ S.lattice A β ∧
      x - c ∈ maximalIdeal A • S.lattice A β := by
  have hγ : β.erase i + single i (γ i) = γ := by
    rw [hβ, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_add_single]
  have hi : γ i + 1 = β i := by simp [hβ]
  have h := (isStringFamily hst i).exists_isPrimitive_sub_mem (h0 i) (hpA i) (S.nil i) (S.ops i)
    (S.flip_ops i) (j := γ i) hi.le (x := x)
    (by simpa only [hi, Finsupp.erase_add_single] using hx) (by simpa only [hγ] using hE)
    (by simpa only [hγ] using hE')
  simpa only [hi, Finsupp.erase_add_single] using h

omit [Module A V] [IsScalarTower A K V] in
/-- In a degree without `αᵢ` every vector is primitive for `i`. -/
theorem exists_isPrimitive_of_apply_eq_zero {β : I →₀ ℕ} {i : I} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : ∃ m : ℕ, (S.bimod i).IsPrimitive m x := by
  have hL := S.removeLeft_pow (i := i) hx
  have hR := S.removeRight_pow (i := i) hx
  rw [hβ, zero_add, pow_one] at hL hR
  have hprim : (S.bimod i).IsPrimitive (S.wt i β) x := ⟨hL, hR, S.scale_eq hx⟩
  rcases lt_or_ge (S.wt i β) 0 with h | h
  · rw [(S.nil i).eq_zero_of_isPrimitive (isGenericQuantumParameter_of_mem (h0 i) (hpA i)) h hprim]
    exact ⟨0, map_zero _, map_zero _, by simp⟩
  · exact ⟨(S.wt i β).toNat, by rwa [Int.toNat_of_nonneg h]⟩

omit h0 hpA in
theorem isPrimitive_u (i : I) : (S.bimod i).IsPrimitive (0 : ℕ) S.u := by
  have hL := S.removeLeft_pow (i := i) S.u_mem
  have hR := S.removeRight_pow (i := i) S.u_mem
  have hS := S.scale_eq (i := i) S.u_mem
  rw [S.wt_zero] at hS
  exact ⟨by simpa using hL, by simpa using hR, by simpa using hS⟩

omit [Module A V] [IsScalarTower A K V] in
/-- For a primitive vector of weight `m`, the vector `κ_(m+1)` vanishes. -/
theorem adString_eq_zero {i : I} {m : ℕ} {c : V}
    (hc : (S.bimod i).IsPrimitive m c) : (S.bimod i).adString c (m + 1) = 0 :=
  (S.nil i).adString_eq_zero (isGenericQuantumParameter_of_mem (h0 i) (hpA i)) hc

/-- One degree higher, the string lattice lies in the sum of the lattices of the two sides. -/
theorem stringLattice_succ_le_sup {β γ : I →₀ ℕ} {i : I} (hβ : β = γ + single i 1)
    (hγ : S.flip.lattice A γ = S.lattice A γ) {n m : ℕ} {c : V}
    (hprim : (S.bimod i).IsPrimitive m c)
    (h : stringLattice A (S.bimod i) m c n ≤ S.lattice A γ) :
    stringLattice A (S.bimod i) m c (n + 1) ≤ S.lattice A β ⊔ S.flip.lattice A β := by
  refine (stringLattice_succ_le (h0 i) (hpA i) hprim (adString_eq_zero h0 hpA hprim) (S.ops i)
    (S.flip_ops i) n).trans (sup_le_sup ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hβ]
    exact raise_mem_lattice i (h hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hβ]
    have hx' := h hx
    rw [← hγ] at hx'
    exact raise_mem_lattice (S := S.flip) i hx'

/-- **Exchange of the raising operators of one index on a class**: `F F' x` is congruent to
`F' F x` or to `F' F' x`. -/
theorem raise_flip_raise_classes {β γ δ : I →₀ ℕ} {i : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single i 1) (hγ : γ = δ + single i 1) {x : V} (hx : x ∈ S.classes A δ) :
    S.F i (S.F' i x) - S.F' i (S.F i x) ∈
        maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) ∨
      S.F i (S.F' i x) - S.F' i (S.F' i x) ∈
        maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  have hδβ : δ < β := (hγ ▸ lt_add_single δ i : δ < γ).trans hγβ
  obtain ⟨η, n, s, m, c, hδ, hc, hprim, hsm, hsn, hcong⟩ := (hP δ hδβ).exists_string i hx
  have hΛ : stringLattice A (S.bimod i) m c (n + 1) ≤ S.lattice A γ :=
    stringLattice_le_lattice h0 hpA (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable)
      (by rw [hγ, hδ, single_add, add_assoc]) hc hprim
  have hX := stringLattice_succ_le_sup h0 hpA hβ (hP γ hγβ).lattice_flip hprim hΛ
  have hF : ∀ y ∈ S.lattice A δ, S.F i y ∈ S.lattice A γ := fun y hy => by
    rw [hγ]; exact raise_mem_lattice i hy
  have hF' : ∀ y ∈ S.lattice A δ, S.F' i y ∈ S.lattice A γ := fun y hy => by
    rw [← (hP δ hδβ).lattice_flip] at hy
    rw [← (hP γ hγβ).lattice_flip, hγ]
    exact raise_mem_lattice (S := S.flip) i hy
  have hG : ∀ y ∈ S.lattice A γ, S.F i y ∈ S.lattice A β ⊔ S.flip.lattice A β := fun y hy =>
    Submodule.mem_sup_left (by rw [hβ]; exact raise_mem_lattice i hy)
  have hG' : ∀ y ∈ S.lattice A γ, S.F' i y ∈ S.lattice A β ⊔ S.flip.lattice A β := fun y hy => by
    refine Submodule.mem_sup_right ?_
    rw [← (hP γ hγβ).lattice_flip] at hy
    rw [hβ]
    exact raise_mem_lattice (S := S.flip) i hy
  have h1 := Submodule.map_mem_smul_of_forall_mem _ hG
    (Submodule.map_mem_smul_of_forall_mem _ hF' hcong)
  have h2 := Submodule.map_mem_smul_of_forall_mem _ hG'
    (Submodule.map_mem_smul_of_forall_mem _ hF hcong)
  have h3 := Submodule.map_mem_smul_of_forall_mem _ hG'
    (Submodule.map_mem_smul_of_forall_mem _ hF' hcong)
  simp only [map_sub] at h1 h2 h3
  refine (raise_flip_raise_stringVec (h0 i) (hpA i) hprim (adString_eq_zero h0 hpA hprim)
    (S.ops i) (S.flip_ops i) hsn hsm).imp (fun h => ?_) (fun h => ?_)
  · have := add_mem (smul_mono_right _ hX h) (sub_mem h1 h2)
    convert this using 1
    abel
  · have := add_mem (smul_mono_right _ hX h) (sub_mem h1 h3)
    convert this using 1
    abel

/-- **Exchange lemma.** The image of a word under `Fᵢ` is congruent to the image of a class under
some `Fₖ'`. -/
theorem exists_flip_raise_of_isWord {β γ : I →₀ ℕ} {i : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single i 1) {w : V} (hw : S.IsWord γ w) :
    ∃ k δ y, β = δ + single k 1 ∧ y ∈ S.classes A δ ∧
      S.F i w - S.F' k y ∈ maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  by_cases hγ : γ = 0
  · subst hγ
    rw [hw.eq_u]
    refine ⟨i, 0, S.u, hβ, IsWord.nil.mem_classes, ?_⟩
    have hprim := S.isPrimitive_u i
    have hm := adString_eq_zero h0 hpA hprim
    have h1 := (S.flip_ops i).flip_raise_stringVec_sub_mem (h0 i) (hpA i) hprim hm
      (le_refl 0) (le_refl 0)
    have e : (S.bimod i).stringVec S.u 0 0 = S.u := by simp [stringVec_of_le]
    rw [ite_eq_right (lt_irrefl 0), ← (S.ops i).raise_stringVec hprim le_rfl,
      e] at h1
    have h2 : stringLattice A (S.bimod i) 0 S.u 0 ≤ S.lattice A 0 :=
      stringLattice_le_lattice h0 hpA (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable)
        (i := i) (n := 0) (by simp) IsWord.nil.mem_lattice hprim
    have h3 := stringLattice_succ_le_sup h0 hpA hβ (hP 0 hγβ).lattice_flip hprim h2
    simpa using neg_mem (smul_mono_right (maximalIdeal A) h3 h1)
  · have hw' := hw.mem_classes (A := A)
    rw [← (hP γ hγβ).classes_flip] at hw'
    obtain ⟨k, δ, y, hγ', hy, hcong⟩ := exists_raise_of_mem_classes (S := S.flip) hγ hw'
    have hδβ : δ < β := (hγ' ▸ lt_add_single δ k : δ < γ).trans hγβ
    have hyc := hy.mem_classes (A := A)
    rw [(hP δ hδβ).classes_flip] at hyc
    rw [(hP γ hγβ).lattice_flip] at hcong
    have h1 := raise_mem_smul_lattice i hcong
    rw [← hβ, map_sub] at h1
    have h1 := smul_mono_right (maximalIdeal A)
      (le_sup_left : S.lattice A β ≤ S.lattice A β ⊔ S.flip.lattice A β) h1
    change S.F i w - S.F i (S.F' k y) ∈ _ at h1
    by_cases hk : i = k
    · subst hk
      rcases raise_flip_raise_classes h0 hpA hP hβ hγ' hyc with h | h
      · exact ⟨i, γ, S.F i y, hβ, hγ' ▸ raise_mem_classes i hyc, by simpa using add_mem h1 h⟩
      · refine ⟨i, γ, S.F' i y, hβ, ?_, by simpa using add_mem h1 h⟩
        rw [← (hP γ hγβ).classes_flip, hγ']
        exact raise_mem_classes (S := S.flip) i hy.mem_classes
    · rw [S.raise_flip_raise hk] at h1
      exact ⟨k, δ + single i 1, S.F i y, by rw [hβ, hγ', add_right_comm],
        raise_mem_classes i hyc, h1⟩

/-- Half of the equality of the two lattices. -/
theorem lattice_le_flip_sup {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.lattice A β ≤ S.flip.lattice A β ⊔
      maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
  refine Submodule.span_le.2 fun w hw => ?_
  rcases IsWord.cases_eq hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, hβ, hv, rfl⟩
  · exact Submodule.mem_sup_left (IsWord.nil (S := S.flip)).mem_lattice
  · obtain ⟨k, δ, y, hδ, hy, h⟩ := exists_flip_raise_of_isWord h0 hpA hP hβ hv
    have hδβ : δ < β := hδ ▸ lt_add_single δ k
    rw [← (hP δ hδβ).classes_flip] at hy
    have h1 := raise_mem_lattice k (mem_lattice_of_mem_classes hy)
    rw [← hδ] at h1
    simpa using add_mem (Submodule.mem_sup_right h) (Submodule.mem_sup_left h1)

end

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
/-- The conditions of stability are symmetric. -/
theorem IsStable.flip {β : I →₀ ℕ} (hst : ∀ γ ≤ β, IsStable S A γ) : IsStable S.flip A β where
  lattice_flip := (hst β le_rfl).lattice_flip.symm
  lower_mem {i γ x} h hx := by
    rw [(hst β le_rfl).lattice_flip] at hx
    rw [(hst γ (h ▸ le_self_add)).lattice_flip]
    exact (hst β le_rfl).flip_lower_mem h hx
  flip_lower_mem {i γ x} h hx := by
    rw [(hst β le_rfl).lattice_flip] at hx
    rw [(hst γ (h ▸ le_self_add)).lattice_flip]
    exact (hst β le_rfl).lower_mem h hx

variable (h0 : ∀ i, S.param i ≠ 0) (hpA : ∀ i, S.param i ∈ maximalImage (K := K) A)
include h0 hpA

/-- The induction hypothesis is symmetric. -/
theorem IsLoopStep.flip {β : I →₀ ℕ} (hP : ∀ γ ≤ β, IsLoopStep S A γ) : IsLoopStep S.flip A β where
  toIsStable := IsStable.flip fun γ hγ => (hP γ hγ).toIsStable
  classes_flip := (hP β le_rfl).classes_flip.symm
  lower_classes {i γ x} h hx := by
    have hγ := hP γ (h ▸ le_self_add)
    rw [(hP β le_rfl).classes_flip] at hx
    rw [hγ.classes_flip, hγ.lattice_flip, (hP β le_rfl).lattice_flip]
    exact (hP β le_rfl).flip_lower_classes h hx
  flip_lower_classes {i γ x} h hx := by
    have hγ := hP γ (h ▸ le_self_add)
    rw [(hP β le_rfl).classes_flip] at hx
    rw [hγ.classes_flip, hγ.lattice_flip, (hP β le_rfl).lattice_flip]
    exact (hP β le_rfl).lower_classes h hx
  exists_string i x hx := by
    rw [(hP β le_rfl).classes_flip] at hx
    obtain ⟨γ, n, s, m, c, hβ, hc, hprim, hsm, hsn, h⟩ := (hP β le_rfl).exists_string i hx
    have hm := adString_eq_zero h0 hpA hprim
    have hΛ := stringLattice_le_lattice h0 hpA (fun κ hκ => (hP κ hκ).toIsStable) hβ hc hprim
    have h1 := flip_stringVec_sub_mem (M := (S.bimod i).flip) (h0 i) (hpA i) hprim.flip
      (flip_adString_eq_zero hprim (isGenericQuantumParameter_of_mem (h0 i) (hpA i)) hm) hsm hsn
    rw [stringLattice_flip (h0 i) (hpA i) hprim hm] at h1
    refine ⟨γ, n, min (n - s) (m - s), m, c, hβ, ?_, hprim.flip, by omega, by omega, ?_⟩
    · rwa [(hP γ (hβ ▸ le_self_add)).lattice_flip]
    · rw [(hP β le_rfl).lattice_flip]
      have h2 := add_mem h (smul_mono_right _ hΛ h1)
      rwa [BosonBimodule.flip_flip, sub_add_sub_cancel] at h2

/-- **Step 1 of the loop**: the lattices of the two sides agree. -/
theorem lattice_flip_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.flip.lattice A β = S.lattice A β := by
  have hP' : ∀ γ < β, IsLoopStep S.flip A γ := fun γ hγ =>
    IsLoopStep.flip h0 hpA fun κ hκ => hP κ (hκ.trans_lt hγ)
  have h1 := lattice_le_flip_sup h0 hpA hP
  have h2 : S.flip.lattice A β ≤ S.lattice A β ⊔
      maximalIdeal A • (S.lattice A β ⊔ S.flip.lattice A β) := by
    have h := lattice_le_flip_sup (S := S.flip) h0 hpA hP'
    rwa [sup_comm (S.flip.lattice A β)] at h
  have hfg : (S.lattice A β ⊔ S.flip.lattice A β).FG := (lattice_fg β).sup (lattice_fg β)
  have hJ := (ringJacobson_eq_maximalIdeal A).ge
  have h3 := Submodule.le_of_le_smul_of_le_jacobson hfg hJ (sup_le h1 le_sup_left)
  have h4 := Submodule.le_of_le_smul_of_le_jacobson hfg hJ (sup_le le_sup_left h2)
  exact (le_sup_right.trans h4).antisymm (le_sup_left.trans h3)

/-- **Step 1 of the loop**, for the classes: one inclusion. -/
theorem classes_subset_flip {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.classes A β ⊆ S.flip.classes A β := by
  have hL := lattice_flip_of_forall_lt h0 hpA hP
  rintro x ⟨w, hw, hx⟩
  rcases hw.cases_eq with ⟨rfl, rfl⟩ | ⟨i, γ, v, hβ, hv, rfl⟩
  · exact ⟨S.u, IsWord.nil (S := S.flip), by rwa [hL]⟩
  · obtain ⟨k, δ, y, hδ, hy, h⟩ := exists_flip_raise_of_isWord h0 hpA hP hβ hv
    rw [hL, sup_idem] at h
    have hδβ : δ < β := hδ ▸ lt_add_single δ k
    rw [← (hP δ hδβ).classes_flip] at hy
    have h1 := raise_mem_classes k hy
    rw [← hδ] at h1
    refine mem_classes_of_sub_mem h1 ?_
    rw [hL]
    simpa using add_mem hx h

theorem classes_flip_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) :
    S.flip.classes A β = S.classes A β :=
  (classes_subset_flip (S := S.flip) h0 hpA fun _ hγ =>
    IsLoopStep.flip h0 hpA fun κ hκ => hP κ (hκ.trans_lt hγ)).antisymm
    (classes_subset_flip h0 hpA hP)

/-- **Step 2 of the loop**: the lattice is stable under the lowering operators on the left. -/
theorem lower_mem_of_forall_lt {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {x : V} (hx : x ∈ S.lattice A β) : S.E j x ∈ S.lattice A γ := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  rw [← lattice_flip_of_forall_lt h0 hpA hP] at hx
  have key : S.flip.lattice A β ≤ (S.lattice A γ).comap ((S.E j).restrictScalars A) := by
    refine Submodule.span_le.2 fun w hw => ?_
    rcases IsWord.cases_eq hw with ⟨h, -⟩ | ⟨k, δ, v, hδ, hv, rfl⟩
    · exact absurd (h ▸ hγβ) (not_lt_of_ge zero_le)
    change S.E j (S.F' k v) ∈ S.lattice A γ
    have hδβ : δ < β := hδ ▸ lt_add_single δ k
    have hvL := hv.mem_lattice (A := A)
    rw [(hP δ hδβ).lattice_flip] at hvL
    by_cases hk : j = k
    · subst hk
      obtain rfl : γ = δ := add_right_cancel (hβ.symm.trans hδ)
      exact lower_flip_raise_mem_lattice h0 hpA
        (fun κ hκ => (hP κ (hκ.trans_lt hγβ)).toIsStable) j hvL
    · obtain ⟨η, hη, hη'⟩ := exists_common_of_add_single_eq hk (hβ.symm.trans hδ)
      rw [S.lower_flip_raise hk, ← (hP γ hγβ).lattice_flip, hη]
      refine raise_mem_lattice (S := S.flip) k ?_
      have hηβ : η < β := (hη' ▸ lt_add_single η j : η < δ).trans hδβ
      rw [(hP η hηβ).lattice_flip]
      exact (hP δ hδβ).lower_mem hη' hvL
  exact key hx

/-- Steps 1 and 2 of the loop together. -/
theorem isStable_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) : IsStable S A β where
  lattice_flip := lattice_flip_of_forall_lt h0 hpA hP
  lower_mem h hx := lower_mem_of_forall_lt h0 hpA hP h hx
  flip_lower_mem {i γ x} h hx := by
    have hγβ : γ < β := h ▸ lt_add_single γ i
    rw [← (hP γ hγβ).lattice_flip]
    rw [← lattice_flip_of_forall_lt h0 hpA hP] at hx
    exact lower_mem_of_forall_lt (S := S.flip) h0 hpA
      (fun γ hγ => IsLoopStep.flip h0 hpA fun κ hκ => hP κ (hκ.trans_lt hγ)) h hx

omit [IsLocalRing A] h0 hpA in
theorem IsStable.flip_raise_mem {β γ : I →₀ ℕ} {i : I} (hβ : β = γ + single i 1)
    (hsβ : IsStable S A β) (hsγ : IsStable S A γ) {x : V} (hx : x ∈ S.lattice A γ) :
    S.F' i x ∈ S.lattice A β := by
  rw [← hsγ.lattice_flip] at hx
  rw [← hsβ.lattice_flip, hβ]
  exact raise_mem_lattice (S := S.flip) i hx

/-- Step 3 of the loop for `Fⱼ' v`, when `v ≡ y` and `Fⱼ' y ≡ Fⱼ y`. -/
theorem lower_classes_flip_raise_of_sub_mem {β γ : I →₀ ℕ} {j : I}
    (hst : ∀ κ ≤ β, IsStable S A κ) (hβ : β = γ + single j 1) {v y : V}
    (hv : v ∈ S.classes A γ) (hy : y ∈ S.lattice A γ)
    (hd : v - y ∈ maximalIdeal A • S.lattice A γ)
    (h : S.F' j y - S.F j y ∈ maximalIdeal A • S.lattice A β) :
    S.E j (S.F' j v) ∈ S.classes A γ ∧
      S.F j (S.E j (S.F' j v)) - S.F' j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hF : ∀ x ∈ S.lattice A γ, S.F j x ∈ S.lattice A β := fun x hx => by
    rw [hβ]; exact raise_mem_lattice j hx
  have hE : ∀ x ∈ S.lattice A β, S.E j x ∈ S.lattice A γ := fun x hx =>
    (hst β le_rfl).lower_mem hβ hx
  have a1 := Submodule.map_mem_smul_of_forall_mem _
    (fun x hx => (hst β le_rfl).flip_raise_mem hβ (hst γ hγβ.le) hx) hd
  have a3 := Submodule.map_mem_smul_of_forall_mem _ hE a1
  have h2 := Submodule.map_mem_smul_of_forall_mem _ hE h
  simp only [map_sub] at a1 a3
  rw [map_sub, lower_raise_of_mem_lattice h0 hpA (fun κ hκ => hst κ (hκ.trans hγβ.le)) j hy] at h2
  have h3 : S.E j (S.F' j v) - v ∈ maximalIdeal A • S.lattice A γ := by
    have := sub_mem (add_mem a3 h2) hd
    convert this using 1; abel
  refine ⟨mem_classes_of_sub_mem hv h3, ?_⟩
  have h4 := Submodule.map_mem_smul_of_forall_mem _ hF (add_mem h3 hd)
  rw [sub_add_sub_cancel, map_sub] at h4
  have := sub_mem (sub_mem h4 h) a1
  convert this using 1; abel

/-- Step 3 of the loop for `Fⱼ' v`, when `v ≡ y` and `Eⱼ Fⱼ' y ≡ Fⱼ' Eⱼ y`. -/
theorem lower_classes_flip_raise_of_comm {β γ κ : I →₀ ℕ} {j : I}
    (hP : ∀ γ < β, IsLoopStep S A γ) (hβ : β = γ + single j 1) (hγ : γ = κ + single j 1) {v y : V}
    (hv : v ∈ S.classes A γ) (hd : v - y ∈ maximalIdeal A • S.lattice A γ)
    (h1 : S.E j (S.F' j y) - S.F' j (S.E j y) ∈ maximalIdeal A • S.lattice A γ)
    (h2 : S.E j y = 0 ∨ S.F j (S.F' j (S.E j y)) - S.F' j y ∈ maximalIdeal A • S.lattice A β) :
    S.E j (S.F' j v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.F' j v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.F' j v)) - S.F' j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hκβ : κ < β := (hγ ▸ lt_add_single κ j : κ < γ).trans hγβ
  have hsβ := isStable_of_forall_lt h0 hpA hP
  have hsγ := (hP γ hγβ).toIsStable
  have hF : ∀ x ∈ S.lattice A γ, S.F j x ∈ S.lattice A β := fun x hx => by
    rw [hβ]; exact raise_mem_lattice j hx
  have hG : ∀ x ∈ S.lattice A κ, S.F' j x ∈ S.lattice A γ := fun x hx =>
    hsγ.flip_raise_mem hγ (hP κ hκβ).toIsStable hx
  have a1 := Submodule.map_mem_smul_of_forall_mem _
    (fun x hx => hsβ.flip_raise_mem hβ hsγ hx) hd
  have a3 := Submodule.map_mem_smul_of_forall_mem _ (fun x hx => hsβ.lower_mem hβ hx) a1
  have b1 := Submodule.map_mem_smul_of_forall_mem _ (fun x hx => hsγ.lower_mem hγ hx) hd
  have b2 := Submodule.map_mem_smul_of_forall_mem _ hG b1
  have b3 := Submodule.map_mem_smul_of_forall_mem _ hF b2
  simp only [map_sub] at a1 a3 b1 b2 b3
  have h3 : S.E j (S.F' j v) - S.F' j (S.E j v) ∈ maximalIdeal A • S.lattice A γ := by
    have := sub_mem (add_mem a3 h1) b2
    convert this using 1; abel
  have left_of (h : S.E j v ∈ maximalIdeal A • S.lattice A κ) :
      S.E j (S.F' j v) ∈ maximalIdeal A • S.lattice A γ := by
    simpa using add_mem h3 (Submodule.map_mem_smul_of_forall_mem _ hG h)
  rcases (hP γ hγβ).lower_classes hγ hv with h | ⟨h, -⟩
  · exact Or.inl (left_of h)
  rcases h2 with h2 | h2
  · rw [h2, sub_zero] at b1
    exact Or.inl (left_of b1)
  have h4 : S.F' j (S.E j v) ∈ S.classes A γ := by
    rw [← (hP _ hκβ).classes_flip] at h
    rw [← (hP γ hγβ).classes_flip, hγ]
    exact raise_mem_classes (S := S.flip) j h
  refine Or.inr ⟨mem_classes_of_sub_mem h4 h3, ?_⟩
  have h5 := Submodule.map_mem_smul_of_forall_mem _ hF h3
  rw [map_sub] at h5
  have := sub_mem (add_mem (add_mem h5 b3) h2) a1
  convert this using 1; abel

/-- **Step 3 of the loop**, for a class `Fⱼ' v`. -/
theorem lower_classes_flip_raise {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {v : V} (hv : v ∈ S.classes A γ) :
    S.E j (S.F' j v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.F' j v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.F' j v)) - S.F' j v ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hsβ := isStable_of_forall_lt h0 hpA hP
  have hst : ∀ κ ≤ β, IsStable S A κ := fun κ hκ => by
    rcases hκ.eq_or_lt with rfl | hκ
    · exact hsβ
    · exact (hP κ hκ).toIsStable
  obtain ⟨η, n, s, m, c, hγ, hc, hprim, hsm, hsn, hd⟩ := (hP γ hγβ).exists_string j hv
  have hm := adString_eq_zero h0 hpA hprim
  have hΛ : stringLattice A (S.bimod j) m c n ≤ S.lattice A γ :=
    stringLattice_le_lattice h0 hpA (fun κ hκ => hst κ (hκ.trans hγβ.le)) hγ hc hprim
  have hΛ' : stringLattice A (S.bimod j) m c (n + 1) ≤ S.lattice A β :=
    stringLattice_le_lattice h0 hpA hst (by rw [hβ, hγ, single_add, add_assoc]) hc hprim
  have hyL : (S.bimod j).stringVec c n s ∈ S.lattice A γ := hΛ (stringVec_mem_stringLattice hsm)
  have caseA h := Or.inr (a := S.E j (S.F' j v) ∈ maximalIdeal A • S.lattice A γ)
    (lower_classes_flip_raise_of_sub_mem h0 hpA hst hβ hv hyL hd (smul_mono_right _ hΛ' h))
  rcases n with _ | n
  · obtain rfl : s = 0 := by omega
    have e : (S.bimod j).stringVec c 0 0 = c := by simp [stringVec_of_le]
    rcases lower_flip_raise_self (h0 j) (hpA j) hprim hm (S.ops j) (S.flip_ops j) with h | h
    · exact caseA (by rwa [e])
    · have a3 := Submodule.map_mem_smul_of_forall_mem _ (fun x hx => hsβ.lower_mem hβ hx)
        (Submodule.map_mem_smul_of_forall_mem _
          (fun x hx => hsβ.flip_raise_mem hβ (hst γ hγβ.le) hx) hd)
      rw [e, map_sub, map_sub] at a3
      left
      simpa using add_mem a3 (smul_mono_right (maximalIdeal A) hΛ h)
  · rcases lower_flip_raise_stringVec (h0 j) (hpA j) hprim hm (S.ops j) (S.flip_ops j) hsn hsm
      with h | ⟨h1, h2⟩
    · exact caseA h
    · exact lower_classes_flip_raise_of_comm h0 hpA hP hβ
        (by rw [hγ, single_add, add_assoc]) hv hd (smul_mono_right _ hΛ h1)
        (h2.imp_right fun h => smul_mono_right _ hΛ' h)

/-- **Step 3 of the loop**: a lowering operator sends a class to a class or to zero, and the raising
operator recovers the class. -/
theorem lower_classes_of_forall_lt {β γ : I →₀ ℕ} {j : I} (hP : ∀ γ < β, IsLoopStep S A γ)
    (hβ : β = γ + single j 1) {x : V} (hx : x ∈ S.classes A β) :
    S.E j x ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j x ∈ S.classes A γ ∧ S.F j (S.E j x) - x ∈ maximalIdeal A • S.lattice A β := by
  have hγβ : γ < β := hβ ▸ lt_add_single γ j
  have hsβ := isStable_of_forall_lt h0 hpA hP
  have hβ0 : β ≠ 0 := fun h => not_lt_of_ge zero_le (h ▸ hγβ)
  rw [← classes_flip_of_forall_lt h0 hpA hP] at hx
  obtain ⟨k, δ, v, hδ, hv, hcong⟩ := exists_raise_of_mem_classes (S := S.flip) hβ0 hx
  rw [hsβ.lattice_flip] at hcong
  change x - S.F' k v ∈ _ at hcong
  have hδβ : δ < β := hδ ▸ lt_add_single δ k
  have hvc := hv.mem_classes (A := A)
  rw [(hP δ hδβ).classes_flip] at hvc
  have hE : ∀ x ∈ S.lattice A β, S.E j x ∈ S.lattice A γ := fun x hx => hsβ.lower_mem hβ hx
  have hF : ∀ x ∈ S.lattice A γ, S.F j x ∈ S.lattice A β := fun x hx => by
    rw [hβ]; exact raise_mem_lattice j hx
  have e1 := Submodule.map_mem_smul_of_forall_mem _ hE hcong
  have e2 := Submodule.map_mem_smul_of_forall_mem _ hF e1
  simp only [map_sub] at e1 e2
  have key : S.E j (S.F' k v) ∈ maximalIdeal A • S.lattice A γ ∨
      S.E j (S.F' k v) ∈ S.classes A γ ∧
        S.F j (S.E j (S.F' k v)) - S.F' k v ∈ maximalIdeal A • S.lattice A β := by
    by_cases hk : j = k
    · subst hk
      obtain rfl : γ = δ := add_right_cancel (hβ.symm.trans hδ)
      exact lower_classes_flip_raise h0 hpA hP hβ hvc
    · obtain ⟨η, hη, hη'⟩ := exists_common_of_add_single_eq hk (hβ.symm.trans hδ)
      have hηβ : η < β := (hη' ▸ lt_add_single η j : η < δ).trans hδβ
      rw [S.lower_flip_raise hk]
      refine ((hP δ hδβ).lower_classes hη' hvc).imp (fun h => ?_) (fun h => ⟨?_, ?_⟩)
      · exact Submodule.map_mem_smul_of_forall_mem _ (fun y hy =>
          (hP γ hγβ).flip_raise_mem hη (hP η hηβ).toIsStable hy) h
      · have h1 := h.1
        rw [← (hP η hηβ).classes_flip] at h1
        rw [← (hP γ hγβ).classes_flip, hη]
        exact raise_mem_classes (S := S.flip) k h1
      · rw [S.raise_flip_raise hk, ← map_sub]
        exact Submodule.map_mem_smul_of_forall_mem _ (fun y hy =>
          hsβ.flip_raise_mem hδ (hP δ hδβ).toIsStable hy) h.2
  refine key.imp (fun h => by simpa using add_mem e1 h) (fun h => ⟨?_, ?_⟩)
  · exact mem_classes_of_sub_mem h.1 e1
  · have := sub_mem (add_mem e2 h.2) hcong
    convert this using 1; abel

/-- If `x ≡ Fᵢ' v` for a class `v` that is congruent to a string vector, then so is `x`. -/
theorem exists_string_of_flip_raise {β γ : I →₀ ℕ} {i : I} (hst : ∀ κ ≤ β, IsStable S A κ)
    (hγ : IsLoopStep S A γ) (hβ : β = γ + single i 1) {x v : V} (hv : v ∈ S.classes A γ)
    (hx : S.F' i v - x ∈ maximalIdeal A • S.lattice A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.bimod i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.bimod i).stringVec c n s ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨δ, n, s, m, c, hδ, hc, hprim, hsm, hsn, h⟩ := hγ.exists_string i hv
  have hβδ : β = δ + single i (n + 1) := by rw [hβ, hδ, single_add, add_assoc]
  have h1 := Submodule.map_mem_smul_of_forall_mem _ (fun y hy =>
      (hst β le_rfl).flip_raise_mem hβ hγ.toIsStable hy) h
  have h2 := smul_mono_right (maximalIdeal A)
    (stringLattice_le_lattice h0 hpA hst hβδ hc hprim)
    ((S.flip_ops i).flip_raise_stringVec_sub_mem (h0 i) (hpA i) hprim
      (adString_eq_zero h0 hpA hprim) hsn hsm)
  refine ⟨δ, n + 1, if n < m then s + 1 else s, m, c, hβδ, hc, hprim, by split_ifs <;> omega,
    by split_ifs <;> omega, ?_⟩
  rw [map_sub] at h1
  have := sub_mem (add_mem h1 h2) hx
  convert this using 1; abel

/-- **Step 4 of the loop**: every class is congruent to a string vector of a primitive vector of a
lattice. -/
theorem exists_string_of_forall_lt {β : I →₀ ℕ} (hP : ∀ γ < β, IsLoopStep S A γ) (i : I) {x : V}
    (hx : x ∈ S.classes A β) :
    ∃ (γ : I →₀ ℕ) (n s m : ℕ) (c : V), β = γ + single i n ∧ c ∈ S.lattice A γ ∧
      (S.bimod i).IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      x - (S.bimod i).stringVec c n s ∈ maximalIdeal A • S.lattice A β := by
  have hxL := mem_lattice_of_mem_classes hx
  by_cases hi : β i = 0
  · obtain ⟨m, hm⟩ := exists_isPrimitive_of_apply_eq_zero h0 hpA hi (mem_piece_of_mem_lattice hxL)
    exact ⟨β, 0, 0, m, x, by simp, hxL, hm, Nat.zero_le _, le_rfl, by simp [stringVec_of_le]⟩
  obtain ⟨γ, hβ⟩ : ∃ γ, β = γ + single i 1 := ⟨β - single i 1, (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
  have hγβ : γ < β := hβ ▸ lt_add_single γ i
  have hsβ := isStable_of_forall_lt h0 hpA hP
  have hst : ∀ κ ≤ β, IsStable S A κ := fun κ hκ => by
    rcases hκ.eq_or_lt with rfl | hκ
    · exact hsβ
    · exact (hP κ hκ).toIsStable
  have hP' : ∀ κ < β, IsLoopStep S.flip A κ := fun κ hκ =>
    IsLoopStep.flip h0 hpA fun κ' hκ' => hP κ' (hκ'.trans_lt hκ)
  rcases lower_classes_of_forall_lt h0 hpA hP hβ hx with hE | ⟨hE, hFE⟩
  · have hx' := hx
    rw [← classes_flip_of_forall_lt h0 hpA hP] at hx'
    rcases lower_classes_of_forall_lt (S := S.flip) h0 hpA hP' hβ hx' with hE' | ⟨hE', hFE'⟩
    · rw [(hP γ hγβ).lattice_flip] at hE'
      obtain ⟨m, c, hprim, hc, h⟩ := exists_isPrimitive_of_lower_mem h0 hpA hst hβ hxL hE hE'
      exact ⟨β, 0, 0, m, c, by simp, hc, hprim, Nat.zero_le _, le_rfl,
        by simpa [stringVec_of_le] using h⟩
    · rw [(hP γ hγβ).classes_flip] at hE'
      rw [hsβ.lattice_flip] at hFE'
      exact exists_string_of_flip_raise h0 hpA hst (hP γ hγβ) hβ hE' hFE'
  · obtain ⟨δ, n, s, m, c, hδ, hc, hprim, hsm, hsn, h⟩ := (hP γ hγβ).exists_string i hE
    have h1 := raise_mem_smul_lattice i h
    rw [← hβ, map_sub, (S.ops i).raise_stringVec hprim hsn] at h1
    refine ⟨δ, n + 1, s, m, c, by rw [hβ, hδ, single_add, add_assoc], hc, hprim, hsm, by omega, ?_⟩
    have := sub_mem h1 hFE
    convert this using 1; abel

/-- **The loop.** All statements of the induction hold in every degree. -/
theorem isLoopStep (β : I →₀ ℕ) : IsLoopStep S A β := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    have hP : ∀ γ < β, IsLoopStep S A γ := fun γ hγ => by
      exact ih γ.degree (hn ▸ Finsupp.degree_strictMono hγ) γ rfl
    exact {
      toIsStable := isStable_of_forall_lt h0 hpA hP
      classes_flip := classes_flip_of_forall_lt h0 hpA hP
      lower_classes := fun h hx => lower_classes_of_forall_lt h0 hpA hP h hx
      flip_lower_classes := fun {i γ x} h hx => by
        have hγβ : γ < β := h ▸ lt_add_single γ i
        rw [← classes_flip_of_forall_lt h0 hpA hP] at hx
        rw [← (hP γ hγβ).classes_flip, ← (hP γ hγβ).lattice_flip,
          ← lattice_flip_of_forall_lt h0 hpA hP]
        exact lower_classes_of_forall_lt (S := S.flip) h0 hpA (fun γ hγ =>
          IsLoopStep.flip h0 hpA fun κ hκ => hP κ (hκ.trans_lt hγ)) h hx
      exists_string := fun i _ hx => exists_string_of_forall_lt h0 hpA hP i hx }

omit [Algebra A K] [IsScalarTower A K V] h0 hpA in
/-- **Distinct classes are linearly independent**, in degree zero. -/
theorem coeff_mem_of_sum_mem_zero (hu : S.u ≠ 0) {ι : Type*} (t : Finset ι) (b : ι → V)
    (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A 0)
    (hne : ∀ i ∈ t, ∀ j ∈ t, b i - b j ∈ maximalIdeal A • S.lattice A 0 → i = j)
    (hsum : ∑ i ∈ t, a i • b i ∈ maximalIdeal A • S.lattice A 0) {i : ι} (hi : i ∈ t) :
    a i ∈ maximalIdeal A := by
  have hL : S.lattice A 0 = Submodule.span A {S.u} := by
    refine le_antisymm (Submodule.span_mono fun x hx => hx.eq_u) ?_
    exact Submodule.span_le.2 (by rintro _ rfl; exact IsWord.nil.mem_lattice)
  have hbu : ∀ j ∈ t, b j - S.u ∈ maximalIdeal A • S.lattice A 0 := fun j hj => by
    obtain ⟨w, hw, h⟩ := hb j hj
    rwa [hw.eq_u] at h
  have ht : t = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => hne j hj i hi ?_⟩
    simpa using sub_mem (hbu j hj) (hbu i hi)
  subst ht
  rw [sum_singleton] at hsum
  have h1 := sub_mem hsum (Submodule.smul_mem _ (a i) (hbu i hi))
  rw [← smul_sub, sub_sub_cancel, hL] at h1
  obtain ⟨e, he, h1⟩ := Submodule.mem_smul_span_singleton.1 h1
  by_contra hai
  have hunit : IsUnit (a i - e) := by
    by_contra h
    exact hai (by simpa using add_mem ((mem_maximalIdeal _).2 h) he)
  refine hu ((hunit.smul_eq_zero).1 ?_)
  rw [sub_smul, h1, sub_self]

/-- **Distinct classes are linearly independent** modulo the maximal ideal. -/
theorem coeff_mem_of_sum_mem (hu : S.u ≠ 0) {ι : Type*} {β : I →₀ ℕ} (t : Finset ι) (b : ι → V)
    (a : ι → A) (hb : ∀ i ∈ t, b i ∈ S.classes A β)
    (hne : ∀ i ∈ t, ∀ j ∈ t, b i - b j ∈ maximalIdeal A • S.lattice A β → i = j)
    (hsum : ∑ i ∈ t, a i • b i ∈ maximalIdeal A • S.lattice A β) {i : ι} (hi : i ∈ t) :
    a i ∈ maximalIdeal A := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n generalizing β t b a i with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    exact coeff_mem_of_sum_mem_zero hu t b a hb hne hsum hi
  | succ n ih =>
    have hβ0 : β ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨j, γ, y, hβ, hy, hcong⟩ := exists_raise_of_mem_classes hβ0 (hb i hi)
    have hγn : γ.degree = n := by
      rw [hβ, map_add, Finsupp.degree_single] at hn; omega
    have hP := fun κ => isLoopStep (S := S) (A := A) h0 hpA κ
    have hE : ∀ x ∈ S.lattice A β, S.E j x ∈ S.lattice A γ := fun x hx =>
      (hP β).lower_mem hβ hx
    -- a class is not zero modulo the maximal ideal
    have hy0 : y ∉ maximalIdeal A • S.lattice A γ := fun h => by
      have := ih {i} (fun _ => y) (fun _ => 1) (fun _ _ => hy.mem_classes)
        (fun k hk l hl _ => (Finset.mem_singleton.1 hk).trans (Finset.mem_singleton.1 hl).symm)
        (by simpa using h) (Finset.mem_singleton_self i) hγn
      exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal A).ne_top this
    have hEi : S.E j (b i) ∉ maximalIdeal A • S.lattice A γ := fun h => hy0 <| by
      have h1 := Submodule.map_mem_smul_of_forall_mem _ hE hcong
      rw [map_sub, lower_raise_of_mem_lattice h0 hpA (fun κ _ => (hP κ).toIsStable) j
        hy.mem_lattice] at h1
      simpa using sub_mem h h1
    let t' := t.filter fun k => S.E j (b k) ∉ maximalIdeal A • S.lattice A γ
    refine ih t' (fun k => S.E j (b k)) a ?_ ?_ ?_ (Finset.mem_filter.2 ⟨hi, hEi⟩) hγn
    · intro k hk
      have hk := Finset.mem_filter.1 hk
      exact (((hP β).lower_classes hβ (hb k hk.1)).resolve_left hk.2).1
    · intro k hk l hl h
      have hk := Finset.mem_filter.1 hk
      have hl := Finset.mem_filter.1 hl
      have h1 := (((hP β).lower_classes hβ (hb k hk.1)).resolve_left hk.2).2
      have h2 := (((hP β).lower_classes hβ (hb l hl.1)).resolve_left hl.2).2
      have h3 := raise_mem_smul_lattice j h
      rw [← hβ, map_sub] at h3
      refine hne k hk.1 l hl.1 ?_
      have := add_mem (sub_mem h3 h1) h2
      convert this using 1; abel
    · have h1 := Submodule.map_mem_smul_of_forall_mem _ hE hsum
      have h2 : S.E j (∑ k ∈ t, a k • b k) = ∑ k ∈ t, a k • S.E j (b k) := by
        rw [map_sum]
        exact sum_congr rfl fun k _ => LinearMap.map_smul_of_tower _ _ _
      rw [h2, ← Finset.sum_filter_not_add_sum_filter t
        (fun k => S.E j (b k) ∉ maximalIdeal A • S.lattice A γ)] at h1
      refine (Submodule.add_mem_iff_right _ (sum_mem fun k hk => ?_)).1 h1
      exact Submodule.smul_mem _ _ (not_not.1 (Finset.mem_filter.1 hk).2)

/-- A class is not zero modulo the maximal ideal. -/
theorem notMem_smul_of_mem_classes (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β) :
    x ∉ maximalIdeal A • S.lattice A β := fun h => by
  have := coeff_mem_of_sum_mem h0 hpA hu (Finset.univ : Finset Unit) (fun _ => x) (fun _ => 1)
    (fun _ _ => hx) (fun _ _ _ _ _ => rfl) (by simpa using h) (Finset.mem_univ ())
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal A).ne_top this

/-- The raising and lowering operators are inverse to each other on the classes: `Eᵢ y ≡ x` if and
only if `Fᵢ x ≡ y`. -/
theorem lower_sub_mem_iff_raise_sub_mem (hu : S.u ≠ 0) {β : I →₀ ℕ} {i : I} {x y : V}
    (hx : x ∈ S.classes A β) (hy : y ∈ S.classes A (β + single i 1)) :
    S.E i y - x ∈ maximalIdeal A • S.lattice A β ↔
      S.F i x - y ∈ maximalIdeal A • S.lattice A (β + single i 1) := by
  have hst (γ : I →₀ ℕ) : IsStable S A γ := (isLoopStep h0 hpA γ).toIsStable
  constructor
  · intro h
    rcases (isLoopStep h0 hpA _).lower_classes rfl hy with h1 | ⟨-, h1⟩
    · exact absurd (by simpa using sub_mem h1 h) (notMem_smul_of_mem_classes h0 hpA hu hx)
    · have h2 := raise_mem_smul_lattice i h
      rw [map_sub] at h2
      simpa using sub_mem h1 h2
  · intro h
    have h1 := Submodule.map_mem_smul_of_forall_mem (S.E i) (fun _ => (hst _).lower_mem rfl) h
    rw [map_sub, lower_raise_of_mem_lattice h0 hpA (fun γ _ => hst γ) i
      (mem_lattice_of_mem_classes hx)] at h1
    simpa using neg_mem h1

/-- The class of `u` is the only class killed by every lowering operator modulo the maximal
ideal. -/
theorem eq_zero_of_forall_lower_mem (hu : S.u ≠ 0) {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β)
    (h : ∀ i γ, β = γ + single i 1 → S.E i x ∈ maximalIdeal A • S.lattice A γ) : β = 0 := by
  have hst (γ : I →₀ ℕ) : IsStable S A γ := (isLoopStep h0 hpA γ).toIsStable
  by_contra hβ
  obtain ⟨i, γ, y, rfl, hy, h1⟩ := exists_raise_of_mem_classes hβ hx
  have h2 := Submodule.map_mem_smul_of_forall_mem (S.E i) (fun _ => (hst _).lower_mem rfl) h1
  rw [map_sub, lower_raise_of_mem_lattice h0 hpA (fun γ _ => hst γ) i hy.mem_lattice] at h2
  exact notMem_smul_of_mem_classes h0 hpA hu hy.mem_classes
    (by simpa using sub_mem (h i γ rfl) h2)

end BosonSystem

end TauCeti
