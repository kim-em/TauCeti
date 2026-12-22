/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.QuantumGroups.BosonBimodule.Form
public import TauCeti.RepresentationTheory.Crystal.Basis

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The crystal basis of a two-sided boson system

Let `S` be a two-sided boson system over a field `K` whose homogeneous parts are spanned by words in
the raising operators and form a direct sum decomposition, with a contravariant form `φ` such that
`φ u u = 1`. Let `A` be a local ring with fraction field `K` whose maximal ideal contains the
parameters, and let the parameters be nonzero. Choose one
word in every class of `TauCeti.BosonSystem.classes`. This file proves that the chosen words are a
`K`-basis, and that with their `A`-span they form a crystal basis.

The linear independence over `K` holds because the matrix of the form on the chosen words of one
degree is congruent to the identity matrix modulo the maximal ideal.

## Main definitions

* `TauCeti.BosonSystem.ClassIndex`: the classes of one degree.
* `TauCeti.BosonSystem.basis`: the basis of chosen words.

## Main results

* `TauCeti.BosonSystem.isCrystalBasis`: the chosen words form a crystal basis.
-/

public section

noncomputable section

namespace TauCeti

open Finset IsLocalRing Finsupp BosonBimodule

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace BosonSystem

section Index

variable (S : BosonSystem I K V) (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]

/-- Congruence of words of content `β` modulo the maximal ideal. -/
def wordSetoid (β : I →₀ ℕ) : Setoid {x // S.IsWord β x} where
  r x y := (x : V) - y ∈ maximalIdeal A • S.lattice A β
  iseqv := ⟨fun x => by simp, fun {x y} h => by simpa using neg_mem h,
    fun {x y z} h h' => by simpa using add_mem h h'⟩

/-- The set of classes of degree `β`. -/
def ClassIndex (β : I →₀ ℕ) : Type _ := Quotient (S.wordSetoid A β)

variable {S A}

/-- The chosen word of a class. -/
def ClassIndex.rep {β : I →₀ ℕ} (b : S.ClassIndex A β) : V := (Quotient.out b).val

omit [Algebra A K] [IsScalarTower A K V] in
theorem ClassIndex.isWord {β : I →₀ ℕ} (b : S.ClassIndex A β) : S.IsWord β b.rep :=
  (Quotient.out b).property

instance (β : I →₀ ℕ) : Finite (S.ClassIndex A β) :=
  have : Finite {x // S.IsWord β x} := finite_isWord β
  Quotient.finite _

omit [Algebra A K] [IsScalarTower A K V] in
theorem ClassIndex.eq_of_sub_mem {β : I →₀ ℕ} {b b' : S.ClassIndex A β}
    (h : b.rep - b'.rep ∈ maximalIdeal A • S.lattice A β) : b = b' := by
  rw [← Quotient.out_eq b, ← Quotient.out_eq b']
  exact Quotient.sound h

omit [Algebra A K] [IsScalarTower A K V] in
/-- Every vector of a class is congruent to the chosen word. -/
theorem exists_sub_rep_mem {β : I →₀ ℕ} {x : V} (hx : x ∈ S.classes A β) :
    ∃ b : S.ClassIndex A β, x - b.rep ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨w, hw, h⟩ := hx
  have h1 : ((⟨w, hw⟩ : {x // S.IsWord β x}) : V) -
      (Quotient.out (Quotient.mk (S.wordSetoid A β) ⟨w, hw⟩)).val ∈
        maximalIdeal A • S.lattice A β :=
    Quotient.exact (s := S.wordSetoid A β) (Quotient.out_eq _).symm
  have h2 := add_mem h h1
  rw [sub_add_sub_cancel] at h2
  exact ⟨Quotient.mk (S.wordSetoid A β) ⟨w, hw⟩, h2⟩

omit [Algebra A K] [IsScalarTower A K V] in
/-- The chosen words of degree `β` generate the lattice. -/
theorem span_range_rep (β : I →₀ ℕ) :
    Submodule.span A (Set.range (ClassIndex.rep (S := S) (A := A) (β := β))) =
      S.lattice A β := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact b.isWord.mem_lattice
  · refine Submodule.le_of_le_smul_of_le_jacobson (lattice_fg β)
      (ringJacobson_eq_maximalIdeal A).ge (Submodule.span_le.2 fun w hw => ?_)
    obtain ⟨b, hb⟩ := exists_sub_rep_mem (IsWord.mem_classes (A := A) hw)
    have h1 : b.rep ∈ Submodule.span A (Set.range (ClassIndex.rep (S := S) (A := A) (β := β))) :=
      Submodule.subset_span (Set.mem_range_self b)
    have h2 := add_mem (Submodule.mem_sup_left (T := maximalIdeal A • S.lattice A β) h1)
      (Submodule.mem_sup_right hb)
    rwa [add_sub_cancel] at h2

end Index

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]
variable (h0 : ∀ i, S.param i ≠ 0) (hpA : ∀ i, S.param i ∈ maximalImage (K := K) A)
variable {φ : LinearMap.BilinForm K V} (hφ : ∀ i, (S.bimod i).IsContravariant φ)
  (hu : φ S.u S.u = 1)

include h0 hpA hφ hu in
/-- The chosen words of one degree are linearly independent over the field. -/
theorem linearIndependent_rep (β : I →₀ ℕ) :
    LinearIndependent K (ClassIndex.rep (S := S) (A := A) (β := β)) := by
  classical
  have := Fintype.ofFinite (S.ClassIndex A β)
  choose g hg using fun b b' : S.ClassIndex A β =>
    apply_mem_range h0 hpA hφ hu (b.isWord.mem_lattice (A := A)) (b'.isWord.mem_lattice (A := A))
  let G : Matrix (S.ClassIndex A β) (S.ClassIndex A β) A := Matrix.of g
  have hG (b b') : algebraMap A K (G b b') = φ b.rep b'.rep := hg b b'
  -- An element of the image of the maximal ideal is not a unit.
  have hunit {a : A} (ha : algebraMap A K a ∈ maximalImage (K := K) A) :
      residue A a = 0 := by
    obtain ⟨m, hm, h⟩ := mem_maximalImage.1 ha
    by_contra hne
    have h1 : IsUnit (a - m) := by
      rw [← notMem_maximalIdeal]
      exact fun h2 => hne ((residue_eq_zero_iff a).2 (by simpa using add_mem h2 hm))
    exact (h1.map (algebraMap A K)).ne_zero (by rw [map_sub, h, sub_self])
  have h1 : G.map (residue A) = 1 := by
    ext b b'
    obtain ⟨h1, h2⟩ := apply_classes_sub_mem h0 hpA hφ hu (b.isWord.mem_classes (A := A))
      (b'.isWord.mem_classes (A := A))
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs with hb
    · subst hb
      have h3 := h1 (by simp)
      rw [← hG, ← map_one (algebraMap A K), ← map_sub] at h3
      simpa [sub_eq_zero] using hunit h3
    · have h3 := h2 fun h => hb (ClassIndex.eq_of_sub_mem h)
      rw [← hG] at h3
      exact hunit h3
  have hdet : IsUnit G.det := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det]
    change (G.map (residue A)).det ≠ 0
    simp [h1]
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h2 : Matrix.vecMul c (G.map (algebraMap A K)) = 0 := by
    ext b'
    have := congrArg (fun x => φ x b'.rep) hc
    simpa [Matrix.vecMul, dotProduct, hG, LinearMap.sum_apply] using this
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero ?_ h2)
  change ((algebraMap A K).mapMatrix G).det ≠ 0
  rw [← RingHom.map_det]
  exact (hdet.map _).ne_zero

variable (hspan : ∀ β, S.piece β ≤ Submodule.span K {x | S.IsWord β x})

include hspan in
private theorem top_le_span_rep (β : I →₀ ℕ) : ⊤ ≤ Submodule.span K (Set.range
    fun b : S.ClassIndex A β => (⟨b.rep, b.isWord.mem_piece⟩ : S.piece β)) := by
  have h : S.piece β ≤
      Submodule.span K (Set.range (ClassIndex.rep (S := S) (A := A) (β := β))) := by
    refine (hspan β).trans (Submodule.span_le.2 fun w hw => ?_)
    have h1 : w ∈ Submodule.span A (Set.range (ClassIndex.rep (S := S) (A := A) (β := β))) := by
      rw [span_range_rep]; exact IsWord.mem_lattice hw
    exact Submodule.span_le_restrictScalars A K _ h1
  rintro ⟨x, hx⟩ -
  have h1 : Submodule.map (S.piece β).subtype (Submodule.span K (Set.range
      fun b : S.ClassIndex A β => (⟨b.rep, b.isWord.mem_piece⟩ : S.piece β))) =
      Submodule.span K (Set.range (ClassIndex.rep (S := S) (A := A) (β := β))) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  obtain ⟨y, hy, hyx⟩ := h1.ge (h hx)
  rwa [show y = ⟨x, hx⟩ from Subtype.ext hyx] at hy

/-- The chosen words of degree `β` as a basis of the homogeneous part. -/
def pieceBasis (β : I →₀ ℕ) : Module.Basis (S.ClassIndex A β) K (S.piece β) :=
  Module.Basis.mk (v := fun b => ⟨b.rep, b.isWord.mem_piece⟩)
    (LinearIndependent.of_comp (S.piece β).subtype (linearIndependent_rep h0 hpA hφ hu β))
    (top_le_span_rep hspan β)

variable [DecidableEq I] (hint : DirectSum.IsInternal S.piece)

variable (A) in
/-- **The chosen words form a `K`-basis** of the space of a two-sided boson system, under the
hypotheses in the module docstring. -/
def basis : Module.Basis (Σ β, S.ClassIndex A β) K V :=
  hint.collectedBasis fun β => pieceBasis h0 hpA hφ hu hspan β

@[simp]
theorem basis_apply (b : Σ β, S.ClassIndex A β) :
    basis A h0 hpA hφ hu hspan hint b = b.2.rep := by
  simp [basis, pieceBasis]

/-- The crystal lattice is the sum of the lattices of all degrees. -/
theorem span_range_basis :
    Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) = ⨆ β, S.lattice A β := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun β => ?_)
  · rintro _ ⟨⟨β, b⟩, rfl⟩
    rw [basis_apply]
    exact Submodule.mem_iSup_of_mem β b.isWord.mem_lattice
  · rw [← span_range_rep]
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨β, b⟩, basis_apply ..⟩

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] [DecidableEq I] in
/-- The lowering operator at `i` kills the degrees without `αᵢ`. -/
theorem lower_eq_zero_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : S.E i x = 0 :=
  (S.ops i).lower_eq_zero x (by simpa [hβ] using S.removeLeft_pow (i := i) hx)

/-- Every member of the basis is a word. -/
theorem isWord_basis (n : Σ β, S.ClassIndex A β) :
    S.IsWord n.1 (basis A h0 hpA hφ hu hspan hint n) := by
  rw [basis_apply]; exact n.2.isWord

theorem smul_lattice_le (β : I →₀ ℕ) : maximalIdeal A • S.lattice A β ≤
    maximalIdeal A • Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) :=
  smul_mono_right _ (by rw [span_range_basis]; exact le_iSup _ β)

/-- **Every class contains exactly one member of the basis**. -/
theorem existsUnique_sub_basis_mem {β : I →₀ ℕ} {x : V}
    (hx : x ∈ S.classes A β) : ∃! n, x - basis A h0 hpA hφ hu hspan hint n ∈
      maximalIdeal A • Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) := by
  obtain ⟨c, hc⟩ := exists_sub_rep_mem hx
  have h : x - basis A h0 hpA hφ hu hspan hint ⟨β, c⟩ ∈
      maximalIdeal A • Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) :=
    smul_lattice_le h0 hpA hφ hu hspan hint β (by rwa [basis_apply h0 hpA hφ hu hspan hint ⟨β, c⟩])
  exact ⟨_, h, fun n hn => eq_of_sub_mem_smul_span_range_basis _
    (by simpa [-basis_apply] using sub_mem h hn)⟩

/-- **The raising operators send members to members**, never to zero. -/
theorem exists_raise_basis_sub_mem (i : I) (n : Σ β, S.ClassIndex A β) :
    ∃ c : S.ClassIndex A (n.1 + single i 1), S.F i (basis A h0 hpA hφ hu hspan hint n) -
      basis A h0 hpA hφ hu hspan hint ⟨_, c⟩ ∈ maximalIdeal A • S.lattice A (n.1 + single i 1) := by
  obtain ⟨c, hc⟩ := exists_sub_rep_mem
    (raise_mem_classes i ((isWord_basis h0 hpA hφ hu hspan hint n).mem_classes (A := A)))
  exact ⟨c, by rwa [basis_apply _ _ _ _ _ _ ⟨_, c⟩]⟩

/-- The lowering operators send a member to zero or to a member. -/
theorem lower_basis_mem_or_exists_sub_mem (i : I) (n : Σ β, S.ClassIndex A β) :
    S.E i (basis A h0 hpA hφ hu hspan hint n) ∈
        maximalIdeal A • Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) ∨
      ∃ m : Σ β, S.ClassIndex A β, S.E i (basis A h0 hpA hφ hu hspan hint n) -
        basis A h0 hpA hφ hu hspan hint m ∈ maximalIdeal A • S.lattice A m.1 ∧
          n.1 = m.1 + single i 1 := by
  have hn := isWord_basis h0 hpA hφ hu hspan hint n
  rcases Nat.eq_zero_or_pos (n.1 i) with h | h
  · rw [lower_eq_zero_of_apply_eq_zero h hn.mem_piece]
    exact Or.inl (zero_mem _)
  · have h1 : n.1 = n.1 - single i 1 + single i 1 :=
      (tsub_add_cancel_of_le (single_le_iff.2 h)).symm
    rcases (isLoopStep h0 hpA n.1).lower_classes h1 hn.mem_classes with h2 | ⟨h2, -⟩
    · exact Or.inl (smul_lattice_le h0 hpA hφ hu hspan hint _ h2)
    · obtain ⟨c, hc⟩ := exists_sub_rep_mem h2
      exact Or.inr ⟨⟨_, c⟩, by rwa [basis_apply _ _ _ _ _ _ ⟨_, c⟩], h1⟩

/-- The generator is a member of the basis. -/
theorem u_mem_range_basis : S.u ∈ Set.range (basis A h0 hpA hφ hu hspan hint) :=
  let c : S.ClassIndex A 0 := Quotient.mk (S.wordSetoid A 0) ⟨S.u, IsWord.nil⟩
  ⟨⟨0, c⟩, (isWord_basis h0 hpA hφ hu hspan hint ⟨0, c⟩).eq_u⟩

/-- **The generator is the only member of the basis that is killed by every lowering operator**
modulo the maximal ideal. -/
theorem basis_eq_u_iff (n : Σ β, S.ClassIndex A β) :
    basis A h0 hpA hφ hu hspan hint n = S.u ↔ ∀ i, S.E i (basis A h0 hpA hφ hu hspan hint n) ∈
      maximalIdeal A • Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)) := by
  have hn := isWord_basis h0 hpA hφ hu hspan hint n
  constructor
  · intro h i
    rw [h, lower_eq_zero_of_apply_eq_zero (β := 0) rfl IsWord.nil.mem_piece]
    exact zero_mem _
  · intro h
    have hu0 : S.u ≠ 0 := by rintro h; simp [h] at hu
    have h1 : n.1 = 0 := by
      refine eq_zero_of_forall_lower_mem h0 hpA hu0 (hn.mem_classes (A := A)) fun i γ hγ => ?_
      rcases (isLoopStep h0 hpA n.1).lower_classes hγ hn.mem_classes with h2 | ⟨h2, -⟩
      · exact h2
      · obtain ⟨m, hm, -⟩ := existsUnique_sub_basis_mem h0 hpA hφ hu hspan hint h2
        exact absurd (by simpa [-basis_apply] using sub_mem (h i) hm)
          (notMem_smul_span_range_basis (basis A h0 hpA hφ hu hspan hint) m)
    rw [h1] at hn
    exact hn.eq_u

/-- The members of the basis have norm one modulo the maximal ideal. -/
theorem apply_basis_self_sub_one_mem (n : Σ β, S.ClassIndex A β) :
    φ (basis A h0 hpA hφ hu hspan hint n) (basis A h0 hpA hφ hu hspan hint n) - 1 ∈
      maximalImage (K := K) A := by
  have hn := (isWord_basis h0 hpA hφ hu hspan hint n).mem_classes (A := A)
  exact (apply_classes_sub_mem h0 hpA hφ hu hn hn).1 (by simp)

/-- Two different members of the basis are orthogonal modulo the maximal ideal. -/
theorem apply_basis_mem_of_ne
    (horth : ∀ ⦃β γ⦄, β ≠ γ → ∀ x ∈ S.piece β, ∀ y ∈ S.piece γ, φ x y = 0)
    {n m : Σ β, S.ClassIndex A β} (h : n ≠ m) :
    φ (basis A h0 hpA hφ hu hspan hint n) (basis A h0 hpA hφ hu hspan hint m) ∈
      maximalImage (K := K) A := by
  obtain ⟨β, b⟩ := n
  obtain ⟨γ, c⟩ := m
  rw [basis_apply, basis_apply]
  by_cases hβ : β = γ
  · subst hβ
    exact (apply_classes_sub_mem h0 hpA hφ hu b.isWord.mem_classes c.isWord.mem_classes).2
      fun hbc => h (by rw [ClassIndex.eq_of_sub_mem hbc])
  · rw [horth hβ _ b.isWord.mem_piece _ c.isWord.mem_piece]
    exact zero_mem _

/-- **The crystal basis of a two-sided boson system**, under the hypotheses in the module docstring.
The words chosen from the classes, with their `A`-span, form a crystal basis for the raising and
lowering operators on the left. -/
theorem isCrystalBasis [IsFractionRing A K] :
    IsCrystalBasis S.F S.E S.piece ⊥
      (Submodule.span A (Set.range (basis A h0 hpA hφ hu hspan hint)))
      (Set.range (basis A h0 hpA hφ hu hspan hint)) := by
  have hu0 : S.u ≠ 0 := by rintro h; simp [h] at hu
  have hle := smul_lattice_le h0 hpA hφ hu hspan hint
  have hword := isWord_basis h0 hpA hφ hu hspan hint
  have hF := exists_raise_basis_sub_mem h0 hpA hφ hu hspan hint
  have hE := lower_basis_mem_or_exists_sub_mem h0 hpA hφ hu hspan hint
  set b := basis A h0 hpA hφ hu hspan hint
  have hclass (n : Σ β, S.ClassIndex A β) : b n ∈ S.classes A n.1 := (hword n).mem_classes
  have hiff (i : I) (x y : Σ β, S.ClassIndex A β) :
      S.F i (b x) - b y ∈ maximalIdeal A • Submodule.span A (Set.range b) ↔
        S.E i (b y) - b x ∈ maximalIdeal A • Submodule.span A (Set.range b) := by
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hF i x
      obtain rfl : (⟨_, c⟩ : Σ β, S.ClassIndex A β) = y :=
        eq_of_sub_mem_smul_span_range_basis b (by simpa [-basis_apply] using sub_mem h (hle _ hc))
      exact hle _ ((lower_sub_mem_iff_raise_sub_mem h0 hpA hu0 (hclass x) (hclass ⟨_, c⟩)).2 hc)
    · intro h
      rcases hE i y with h1 | ⟨m, hm, hy⟩
      · exact absurd (by simpa [-basis_apply] using sub_mem h1 h) (notMem_smul_span_range_basis b x)
      · obtain rfl : m = x :=
          eq_of_sub_mem_smul_span_range_basis b (by simpa [-basis_apply] using sub_mem h (hle _ hm))
        have h2 := hclass y
        rw [hy] at h2
        exact hle _ ((lower_sub_mem_iff_raise_sub_mem h0 hpA hu0 (hclass m) h2).1 hm)
  refine IsCrystalBasis.of_basis b (fun n => ⟨n.1, (hword n).mem_piece⟩)
    (fun i n => ?_) (fun i n => ?_) (fun i n n' s hs => ?_)
  · obtain ⟨c, hc⟩ := hF i n
    exact Or.inr ⟨_, 1, one_mem _, by simpa [-basis_apply] using hle _ hc⟩
  · exact (hE i n).imp_right fun ⟨m, hm, _⟩ =>
      ⟨m, 1, one_mem _, by simpa [-basis_apply] using hle _ hm⟩
  · obtain rfl := Subgroup.mem_bot.1 hs
    simpa using hiff i n n'

end BosonSystem

end TauCeti
