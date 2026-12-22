/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.StringFamily
public import Mathlib.Data.Finsupp.Weight

/-!
# Boson operators for several indices, and the lattice spanned by words

A `TauCeti.BosonSystem` consists of a graded vector space `V` with a `TauCeti.BosonBimodule` for
every index `i`, raising and lowering operators `Fᵢ`, `Eᵢ` for the strings of the left action,
`Fᵢ'`, `Eᵢ'` for those of the right action, and a vector `u` of degree zero. For `i ≠ j` it is
assumed that `Fᵢ` commutes with `Fⱼ'`, `Eᵢ` with `Fⱼ'`, and `Eᵢ'` with `Fⱼ`. It is also assumed that
the scaling operators act on the part of degree `β` through an additive weight, that the adjoint
actions of both sides are locally nilpotent, and that the `(βᵢ + 1)`-st powers of the two removal
operators at `i` are zero on the part of degree `β`.

Raising and lowering refer to the degree. For the half algebra as the negative part of a quantum
group, `Fᵢ` raises the degree and lowers the weight: it is Kashiwara's lowering operator.

For a local ring `A` with an algebra map to the field, the `A`-span of the words `F_(i₁) ⋯ F_(iₙ)
u` of content `β` is `TauCeti.BosonSystem.lattice`, and the vectors congruent to such a word modulo
the maximal ideal form `TauCeti.BosonSystem.classes`. The intended example is Lusztig's half
algebra with `u = 1`, where these are the homogeneous parts of Kashiwara's `L(∞)` and of the
preimage of `B(∞)` in it.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4.
-/

public section

noncomputable section

namespace TauCeti

open Finset IsLocalRing Finsupp

/-- A graded vector space with a two-sided boson action for every index `i`, together with raising
and lowering operators for the strings of the two sides, such that `Fᵢ` and `Eᵢ` commute with
`Fⱼ'`, and `Eᵢ'` with `Fⱼ`, for `i ≠ j`, and a vector `u` of degree zero. The adjoint actions are
locally nilpotent, the scaling operators act through a weight, and the removal operators at `i` are
nilpotent of order `βᵢ + 1` on degree `β`. The intended example is Lusztig's half algebra with
`u = 1`. -/
structure BosonSystem (I K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The parameter of the index `i`. -/
  param : I → K
  /-- The two-sided action at the index `i`. -/
  bimod (i : I) : BosonBimodule (param i) V
  /-- The raising operators on the left. -/
  F : I → Module.End K V
  /-- The lowering operators on the left. -/
  E : I → Module.End K V
  /-- The raising operators on the right. -/
  F' : I → Module.End K V
  /-- The lowering operators on the right. -/
  E' : I → Module.End K V
  /-- The homogeneous parts. -/
  piece : (I →₀ ℕ) → Submodule K V
  /-- The weight of the degree `β` at the index `i`. -/
  wt : I → (I →₀ ℕ) → ℤ
  /-- The vector of degree zero. -/
  u : V
  ops (i : I) : (bimod i).IsStringOperators (F i) (E i)
  flip_ops (i : I) : (bimod i).flip.IsStringOperators (F' i) (E' i)
  nil (i : I) : (bimod i).IsAdNilpotent
  flip_nil (i : I) : (bimod i).flip.IsAdNilpotent
  raise_flip_raise {i j : I} (h : i ≠ j) (x : V) : F i (F' j x) = F' j (F i x)
  lower_flip_raise {i j : I} (h : i ≠ j) (x : V) : E i (F' j x) = F' j (E i x)
  flip_lower_raise {i j : I} (h : i ≠ j) (x : V) : E' i (F j x) = F j (E' i x)
  raise_mem {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) : F i x ∈ piece (β + single i 1)
  flip_raise_mem {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    F' i x ∈ piece (β + single i 1)
  scale_eq {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    (bimod i).scale x = param i ^ wt i β • x
  removeRight_pow {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    ((bimod i).removeRight ^ (β i + 1)) x = 0
  removeLeft_pow {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    ((bimod i).removeLeft ^ (β i + 1)) x = 0
  wt_zero (i : I) : wt i 0 = 0
  wt_add_single (i : I) (β : I →₀ ℕ) : wt i (β + single i 1) = wt i β - 2
  u_mem : u ∈ piece 0

namespace BosonSystem

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : BosonSystem I K V)

/-- The same operators with the two sides exchanged. -/
@[expose, simps]
def flip : BosonSystem I K V where
  param := S.param
  bimod i := (S.bimod i).flip
  F := S.F'
  E := S.E'
  F' := S.F
  E' := S.E
  piece := S.piece
  wt := S.wt
  u := S.u
  ops := S.flip_ops
  flip_ops := S.ops
  nil := S.flip_nil
  flip_nil := S.nil
  raise_flip_raise h x := (S.raise_flip_raise h.symm x).symm
  lower_flip_raise := S.flip_lower_raise
  flip_lower_raise := S.lower_flip_raise
  raise_mem := S.flip_raise_mem
  flip_raise_mem := S.raise_mem
  scale_eq := S.scale_eq
  removeRight_pow := S.removeLeft_pow
  removeLeft_pow := S.removeRight_pow
  wt_zero := S.wt_zero
  wt_add_single := S.wt_add_single
  u_mem := S.u_mem

@[simp] theorem flip_flip : S.flip.flip = S := (rfl)

/-- `S.IsWord β x`: the vector `x` is obtained from `u` by raising operators on the left whose
indices have content `β`. -/
inductive IsWord : (I →₀ ℕ) → V → Prop
  | nil : IsWord 0 S.u
  | cons (i : I) {β : I →₀ ℕ} {x : V} : IsWord β x → IsWord (β + single i 1) (S.F i x)

variable {S}

theorem IsWord.cases_eq {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) :
    β = 0 ∧ x = S.u ∨ ∃ i γ y, β = γ + single i 1 ∧ S.IsWord γ y ∧ x = S.F i y := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons i h => exact Or.inr ⟨i, _, _, rfl, h, rfl⟩

theorem IsWord.mem_piece {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.piece β := by
  induction h with
  | nil => exact S.u_mem
  | cons i _ ih => exact S.raise_mem ih

theorem IsWord.eq_u {x : V} (h : S.IsWord 0 x) : x = S.u := by
  rcases h.cases_eq with ⟨-, h⟩ | ⟨i, γ, y, h, -⟩
  · exact h
  · have := DFunLike.congr_fun h i
    simp at this

theorem finite_isWord (β : I →₀ ℕ) : {x | S.IsWord β x}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n generalizing β with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    exact (Set.finite_singleton S.u).subset fun x hx => hx.eq_u
  | succ n ih =>
    refine ((β.support.finite_toSet).biUnion
      (t := fun i => S.F i '' {x | S.IsWord (β - single i 1) x}) fun i hi =>
        (ih _ ?_).image _).subset ?_
    · have h1 : β = β - single i 1 + single i 1 := (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (by simpa using hi)))).symm
      rw [h1, map_add, Finsupp.degree_single] at hn
      omega
    · intro x hx
      rcases hx.cases_eq with ⟨rfl, -⟩ | ⟨i, γ, y, rfl, hy, rfl⟩
      · simp at hn
      · refine Set.mem_biUnion (x := i) (by simp) ⟨y, ?_, rfl⟩
        simpa using hy

variable (S) (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V]
  [IsScalarTower A K V]

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
/-- The `A`-lattice spanned by the words of content `β`. -/
@[expose] def lattice (β : I →₀ ℕ) : Submodule A V := Submodule.span A {x | S.IsWord β x}

/-- The vectors congruent to a word of content `β` modulo the maximal ideal. -/
@[expose] def classes (β : I →₀ ℕ) : Set V :=
  {x | ∃ w, S.IsWord β w ∧ x - w ∈ maximalIdeal A • S.lattice A β}

variable {S A}

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
theorem lattice_fg (β : I →₀ ℕ) : (S.lattice A β).FG := Submodule.fg_span (finite_isWord β)

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
theorem IsWord.mem_lattice {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.lattice A β :=
  Submodule.subset_span h

omit [Algebra A K] [IsScalarTower A K V] in
theorem IsWord.mem_classes {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.classes A β :=
  ⟨x, h, by simp⟩

omit [Algebra A K] [IsScalarTower A K V] in
theorem mem_lattice_of_mem_classes {β : I →₀ ℕ} {x : V} (h : x ∈ S.classes A β) :
    x ∈ S.lattice A β := by
  obtain ⟨w, hw, h⟩ := h
  simpa using add_mem (Submodule.smul_le_right h) hw.mem_lattice

omit [Algebra A K] [IsScalarTower A K V] in
theorem mem_classes_of_sub_mem {β : I →₀ ℕ} {x y : V} (h : x ∈ S.classes A β)
    (hxy : y - x ∈ maximalIdeal A • S.lattice A β) : y ∈ S.classes A β := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, by simpa using add_mem hxy h⟩

omit [IsLocalRing A] in
theorem lattice_le_piece (β : I →₀ ℕ) : S.lattice A β ≤ (S.piece β).restrictScalars A :=
  Submodule.span_le.2 fun _ h => h.mem_piece

omit [IsLocalRing A] in
theorem mem_piece_of_mem_lattice {β : I →₀ ℕ} {x : V} (h : x ∈ S.lattice A β) : x ∈ S.piece β :=
  lattice_le_piece (A := A) β h

omit [IsLocalRing A] in
theorem raise_mem_lattice {β : I →₀ ℕ} {x : V} (i : I) (h : x ∈ S.lattice A β) :
    S.F i x ∈ S.lattice A (β + single i 1) := by
  have : S.lattice A β ≤ (S.lattice A (β + single i 1)).comap ((S.F i).restrictScalars A) :=
    Submodule.span_le.2 fun _ h => (h.cons i).mem_lattice
  exact this h

theorem raise_mem_smul_lattice {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ maximalIdeal A • S.lattice A β) :
    S.F i x ∈ maximalIdeal A • S.lattice A (β + single i 1) :=
  Submodule.map_mem_smul_of_forall_mem _ (fun _ => raise_mem_lattice i) h

theorem raise_mem_classes {β : I →₀ ℕ} {x : V} (i : I) (h : x ∈ S.classes A β) :
    S.F i x ∈ S.classes A (β + single i 1) := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨_, hw.cons i, by rw [← map_sub]; exact raise_mem_smul_lattice i h⟩

omit [Algebra A K] [IsScalarTower A K V] in
/-- A vector in a class of positive degree is congruent to the image of a word under a raising
operator. -/
theorem exists_raise_of_mem_classes {β : I →₀ ℕ} {x : V} (hβ : β ≠ 0) (h : x ∈ S.classes A β) :
    ∃ i γ y, β = γ + single i 1 ∧ S.IsWord γ y ∧ x - S.F i y ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨w, hw, h⟩ := h
  rcases hw.cases_eq with ⟨h0, -⟩ | ⟨i, γ, y, h1, hy, rfl⟩
  · exact absurd h0 hβ
  · exact ⟨i, γ, y, h1, hy, h⟩

/-- The words are the vectors `F_(i₁) ⋯ F_(iₙ) u`. -/
theorem exists_isWord_iff {x : V} :
    (∃ β, S.IsWord β x) ↔ ∃ l : List I, l.foldr (fun i => S.F i) S.u = x := by
  constructor
  · rintro ⟨β, h⟩
    induction h with
    | nil => exact ⟨[], rfl⟩
    | cons i _ ih =>
      obtain ⟨l, rfl⟩ := ih
      exact ⟨i :: l, rfl⟩
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨0, .nil⟩
    | cons i l ih =>
      obtain ⟨β, h⟩ := ih
      exact ⟨_, h.cons i⟩

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
/-- The sum of the lattices of all degrees is spanned by all words. -/
theorem iSup_lattice : ⨆ β, S.lattice A β =
    Submodule.span A (Set.range fun l : List I => l.foldr (fun i => S.F i) S.u) := by
  simp only [lattice, ← Submodule.span_iUnion]
  congr 1
  ext x
  simpa using exists_isWord_iff

end BosonSystem

end TauCeti
