/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Transition
public import Mathlib.RingTheory.Nakayama

/-!
# The lattice of a primitive vector and Kashiwara's operators on its two sides

A primitive vector `c` of a two-sided boson action generates the vectors `stringVec c n s`, the
left divided powers of `κ_s`. Over a local ring `A` whose maximal ideal has the parameter in its
image, their `A`-span in one degree is `TauCeti.BosonBimodule.stringLattice`. This file shows that
the span is the same for the left and for the right strings, and computes the raising and lowering
operators of both sides on it modulo the maximal ideal.

## Main definitions

* `TauCeti.BosonBimodule.IsStringOperators`: Kashiwara's operators for the left strings.
* `TauCeti.BosonBimodule.stringLattice`: the lattice of a primitive vector.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonBimodule

open Finset IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- `F` and `E` are Kashiwara's operators for the left strings of `M`. -/
structure IsStringOperators (M : BosonBimodule p V) (F E : Module.End K V) : Prop where
  raise (n : ℕ) (x : V) : M.removeLeft x = 0 → F (M.dividedLeft n x) = M.dividedLeft (n + 1) x
  lower (n : ℕ) (x : V) : M.removeLeft x = 0 → E (M.dividedLeft (n + 1) x) = M.dividedLeft n x
  lower_eq_zero (x : V) : M.removeLeft x = 0 → E x = 0
  removeLeft_sub (x : V) : M.removeLeft (x - F (E x)) = 0

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
variable (M : BosonBimodule p V)

/-- The `A`-span of the vectors `l^(n-s) κ_s` with `s ≤ min n m`. -/
@[expose] def stringLattice (m : ℕ) (c : V) (n : ℕ) : Submodule A V :=
  Submodule.span A (M.stringVec c n '' (range (m + 1) : Set ℕ))

variable {A M} {m : ℕ} {c : V}

omit [IsLocalRing A] in
theorem stringVec_mem_stringLattice {n s : ℕ} (hs : s ≤ m) :
    M.stringVec c n s ∈ stringLattice A M m c n :=
  Submodule.subset_span ⟨s, by simpa [Nat.lt_succ_iff] using hs, rfl⟩

theorem smul_mem_maximalIdeal_smul {L : Submodule A V} {a : K} (ha : a ∈ maximalImage (K := K) A)
    {x : V} (hx : x ∈ L) : a • x ∈ maximalIdeal A • L := by
  obtain ⟨b, hb, rfl⟩ := mem_maximalImage.1 ha
  rw [algebraMap_smul]
  exact Submodule.smul_mem_smul hb hx

variable (h0 : p ≠ 0) (hpA : p ∈ maximalImage (K := K) A) (hc : M.IsPrimitive m c)
  (hm : M.adString c (m + 1) = 0)
include h0 hpA hc hm

/-- The congruence of the two families, inside the lattice. -/
theorem flip_stringVec_sub_mem {n t : ℕ} (ht : t ≤ m) (htn : t ≤ n) :
    M.flip.stringVec c n t - M.stringVec c n (min (n - t) (m - t)) ∈
      maximalIdeal A • stringLattice A M m c n := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' htn
  obtain ⟨g, hg, hδ⟩ := exists_isCoord_sub_mem_maximalImage A h0 hpA hc hm (b := b) ht
  rw [stringVec_add, Nat.add_sub_cancel, hg.eq_sum]
  have h : M.stringVec c (b + t) (min b (m - t)) = ∑ s ∈ range (m + 1),
      (if s = min b (m - t) then (1 : K) else 0) • M.stringVec c (b + t) s := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [sum_ite_eq' (range (m + 1)), ite_eq_left (mem_range.2 (by omega))]
  rw [h, ← sum_sub_distrib]
  refine sum_mem fun s hs => ?_
  rw [← sub_smul]
  exact smul_mem_maximalIdeal_smul (hδ s)
    (stringVec_mem_stringLattice (by simpa [Nat.lt_succ_iff] using hs))

theorem stringLattice_flip_le (n : ℕ) :
    stringLattice A M.flip m c n ≤ stringLattice A M m c n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ≤ m := by simpa [Nat.lt_succ_iff] using ht
  rcases le_or_gt t n with h | h
  · have h1 := Submodule.smul_le_right (flip_stringVec_sub_mem h0 hpA hc hm ht' h)
    have h2 := add_mem h1 (stringVec_mem_stringLattice (A := A) (M := M) (c := c) (n := n)
      (s := min (n - t) (m - t)) (m := m) (by omega))
    rwa [sub_add_cancel] at h2
  · simp only [SetLike.mem_coe, stringVec_of_lt h]
    exact zero_mem _

/-- **The left and the right strings span the same lattice.** -/
theorem stringLattice_flip (n : ℕ) : stringLattice A M.flip m c n = stringLattice A M m c n :=
  (stringLattice_flip_le h0 hpA hc hm n).antisymm
    (stringLattice_flip_le (M := M.flip) h0 hpA hc.flip
      (flip_adString_eq_zero hc (isGenericQuantumParameter_of_mem h0 hpA) hm) n)

/-! ### Kashiwara's operators on the lattice -/

section Operators

variable {F E F' E' : Module.End K V}

omit h0 hpA hm in
theorem IsStringOperators.raise_stringVec (hFE : M.IsStringOperators F E)
    (hp : IsGenericQuantumParameter p) {n s : ℕ} (h : s ≤ n) :
    F (M.stringVec c n s) = M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, stringVec_of_le (h.trans n.le_succ), Nat.succ_sub h]
  exact hFE.raise _ _ (removeLeft_adString hc.removeLeft_eq_zero s)

omit h0 hpA hm in
theorem IsStringOperators.lower_stringVec (hFE : M.IsStringOperators F E)
    (hp : IsGenericQuantumParameter p) (n s : ℕ) :
    E (M.stringVec c (n + 1) s) = M.stringVec c n s := by
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · have h' : s ≤ n := by omega
    rw [stringVec_of_le h.le, stringVec_of_le h', Nat.sub_add_comm h']
    exact hFE.lower _ _ (removeLeft_adString hc.removeLeft_eq_zero s)
  · rw [stringVec_of_le le_rfl, stringVec_of_lt n.lt_succ_self, Nat.sub_self, dividedLeft_zero]
    exact hFE.lower_eq_zero _ (removeLeft_adString hc.removeLeft_eq_zero _)
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega), map_zero]

omit h0 hpA hm in
theorem IsStringOperators.raise_mem_stringLattice (hFE : M.IsStringOperators F E)
    (hp : IsGenericQuantumParameter p) {n : ℕ} {x : V} (hx : x ∈ stringLattice A M m c n) :
    F x ∈ stringLattice A M m c (n + 1) := by
  refine (Submodule.span_le (p := (stringLattice A M m c (n + 1)).comap
    (F.restrictScalars A))).2 ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  change F _ ∈ stringLattice A M m c (n + 1)
  rcases le_or_gt s n with h | h
  · rw [hFE.raise_stringVec hc hp h]
    exact Submodule.subset_span ⟨s, hs, rfl⟩
  · rw [stringVec_of_lt h, map_zero]; exact zero_mem _

omit h0 hpA hm in
theorem IsStringOperators.lower_mem_stringLattice (hFE : M.IsStringOperators F E)
    (hp : IsGenericQuantumParameter p) {n : ℕ} {x : V} (hx : x ∈ stringLattice A M m c (n + 1)) :
    E x ∈ stringLattice A M m c n := by
  refine (Submodule.span_le (p := (stringLattice A M m c n).comap (E.restrictScalars A))).2 ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  change E _ ∈ stringLattice A M m c n
  rw [hFE.lower_stringVec hc hp]
  exact Submodule.subset_span ⟨s, hs, rfl⟩

omit [IsLocalRing A] h0 hpA hc hm in
/-- An `A`-linear map carrying `L` into `L'` carries `I • L` into `I • L'`. -/
theorem _root_.Submodule.map_mem_smul_of_forall_mem {I : Ideal A} {L L' : Submodule A V}
    (G : Module.End K V) (h : ∀ x ∈ L, G x ∈ L') {x : V} (hx : x ∈ I • L) : G x ∈ I • L' := by
  have h1 : (I • L).map (G.restrictScalars A) ≤ I • L' := by
    rw [Submodule.map_smul'']
    exact smul_mono_right _ (Submodule.map_le_iff_le_comap.2 h)
  exact h1 ⟨x, hx, rfl⟩

/-- **The right raising operator on the left strings**, modulo the maximal ideal: it raises `s` when
`n < m`, and keeps `s` when `n ≥ m`. -/
theorem IsStringOperators.flip_raise_stringVec_sub_mem (hFE' : M.flip.IsStringOperators F' E')
    {n s : ℕ} (hsn : s ≤ n) (hsm : s ≤ m) :
    F' (M.stringVec c n s) - M.stringVec c (n + 1) (if n < m then s + 1 else s) ∈
      maximalIdeal A • stringLattice A M m c (n + 1) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have h1 := flip_stringVec_sub_mem (M := M.flip) h0 hpA hc.flip
    (flip_adString_eq_zero hc hp hm) hsm hsn
  rw [stringLattice_flip h0 hpA hc hm] at h1
  have h2 := Submodule.map_mem_smul_of_forall_mem F' (L' := stringLattice A M m c (n + 1))
    (fun x hx => by
      rw [← stringLattice_flip h0 hpA hc hm] at hx ⊢
      exact hFE'.raise_mem_stringLattice hc.flip hp hx) h1
  rw [map_sub, hFE'.raise_stringVec hc.flip hp (by omega)] at h2
  have h3 := flip_stringVec_sub_mem h0 hpA hc hm (n := n + 1) (t := min (n - s) (m - s))
    (by omega) (by omega)
  rw [show min (n + 1 - min (n - s) (m - s)) (m - min (n - s) (m - s)) =
    if n < m then s + 1 else s by split_ifs <;> omega] at h3
  simpa using add_mem h2 h3

/-- **The right lowering operator on the left strings**, modulo the maximal ideal. -/
theorem IsStringOperators.flip_lower_stringVec_sub_mem (hFE' : M.flip.IsStringOperators F' E')
    {n s : ℕ} (hsn : s ≤ n + 1) (hsm : s ≤ m) :
    E' (M.stringVec c (n + 1) s) -
        (if n < m then if s = 0 then 0 else M.stringVec c n (s - 1) else M.stringVec c n s) ∈
      maximalIdeal A • stringLattice A M m c n := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have h1 := flip_stringVec_sub_mem (M := M.flip) h0 hpA hc.flip
    (flip_adString_eq_zero hc hp hm) hsm hsn
  rw [stringLattice_flip h0 hpA hc hm] at h1
  have h2 := Submodule.map_mem_smul_of_forall_mem E' (L' := stringLattice A M m c n)
    (fun x hx => by
      rw [← stringLattice_flip h0 hpA hc hm] at hx ⊢
      exact hFE'.lower_mem_stringLattice hc.flip hp hx) h1
  rw [map_sub, hFE'.lower_stringVec hc.flip hp] at h2
  by_cases hz : n < m ∧ s = 0
  · obtain ⟨hn, rfl⟩ := hz
    rw [stringVec_of_lt (M := M.flip) (by omega)] at h2
    simpa [hn] using h2
  · have h3 := flip_stringVec_sub_mem h0 hpA hc hm (n := n) (t := min (n + 1 - s) (m - s))
      (by omega) (by omega)
    have e : M.stringVec c n (min (n - min (n + 1 - s) (m - s)) (m - min (n + 1 - s) (m - s))) =
        if n < m then if s = 0 then 0 else M.stringVec c n (s - 1) else M.stringVec c n s := by
      split_ifs with h4 h5
      · exact absurd ⟨h4, h5⟩ hz
      · congr 1; omega
      · congr 1; omega
    rw [e] at h3
    simpa using add_mem h2 h3

/-- Each `Λ_(n+1)` is spanned by the images of `Λ_n` under the two raising operators. -/
theorem stringLattice_succ_le (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') (n : ℕ) :
    stringLattice A M m c (n + 1) ≤ (stringLattice A M m c n).map (F.restrictScalars A) ⊔
      (stringLattice A M m c n).map (F'.restrictScalars A) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hfg : (stringLattice A M m c (n + 1)).FG :=
    Submodule.fg_span ((range (m + 1)).finite_toSet.image _)
  refine Submodule.le_of_le_smul_of_le_jacobson hfg
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge (Submodule.span_le.2 ?_)
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ≤ m := by simpa [Nat.lt_succ_iff] using hs
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · rw [← hFE.raise_stringVec hc hp (Nat.lt_succ_iff.1 h)]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨_, stringVec_mem_stringLattice hs', rfl⟩)
  · have h1 := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (n := n) (s := n) le_rfl (by omega)
    rw [ite_eq_left (by omega)] at h1
    have h2 : F' (M.stringVec c n n) ∈ (stringLattice A M m c n).map (F'.restrictScalars A) :=
      ⟨_, stringVec_mem_stringLattice (by omega), rfl⟩
    have h3 := sub_mem (Submodule.mem_sup_left (T := maximalIdeal A • stringLattice A M m c (n + 1))
      (Submodule.mem_sup_right (S := (stringLattice A M m c n).map (F.restrictScalars A)) h2))
      (Submodule.mem_sup_right h1)
    simpa using h3
  · simp only [SetLike.mem_coe, stringVec_of_lt h]; exact zero_mem _

/-- **Exchanging a left and a right raising operator** on a left string, modulo the maximal ideal:
`F F' y` is congruent to `F' F y` or to `F' F' y`. -/
theorem raise_flip_raise_stringVec (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') {n s : ℕ} (hsn : s ≤ n) (hsm : s ≤ m) :
    F (F' (M.stringVec c n s)) - F' (F (M.stringVec c n s)) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) ∨
      F (F' (M.stringVec c n s)) - F' (F' (M.stringVec c n s)) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hF : ∀ {n x}, x ∈ stringLattice A M m c n → F x ∈ stringLattice A M m c (n + 1) :=
    fun hx => hFE.raise_mem_stringLattice hc hp hx
  have hF' : ∀ {n x}, x ∈ stringLattice A M m c n → F' x ∈ stringLattice A M m c (n + 1) := by
    intro n x hx
    rw [← stringLattice_flip h0 hpA hc hm] at hx ⊢
    exact hFE'.raise_mem_stringLattice hc.flip hp hx
  have hy := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm hsn hsm
  by_cases hn : n < m
  · rw [ite_eq_left hn] at hy
    have h1 := Submodule.map_mem_smul_of_forall_mem F (fun x => hF) hy
    rw [map_sub, hFE.raise_stringVec hc hp (by omega)] at h1
    by_cases hn' : n + 1 < m
    · left
      have h2 := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (hsn.trans n.le_succ) hsm
      rw [ite_eq_left hn', ← hFE.raise_stringVec hc hp hsn] at h2
      simpa using sub_mem h1 h2
    · right
      have h2 := Submodule.map_mem_smul_of_forall_mem F' (fun x => hF') hy
      have h3 := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (n := n + 1) (s := s + 1)
        (by omega) (by omega)
      rw [ite_eq_right hn'] at h3
      rw [map_sub] at h2
      simpa using sub_mem h1 (add_mem h2 h3)
  · left
    rw [ite_eq_right hn] at hy
    have h1 := Submodule.map_mem_smul_of_forall_mem F (fun x => hF) hy
    rw [map_sub, hFE.raise_stringVec hc hp (by omega)] at h1
    have h2 := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (hsn.trans n.le_succ) hsm
    rw [ite_eq_right (by omega), ← hFE.raise_stringVec hc hp hsn] at h2
    simpa using sub_mem h1 h2

/-- **Lowering on the left after raising on the right**, modulo the maximal ideal. For a left string
`y`, either `F' y ≡ F y`, or `E F' y ≡ F' E y`; in the second case either `E y = 0` or
`F F' E y ≡ F' y`. -/
theorem lower_flip_raise_stringVec (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') {n s : ℕ} (hsn : s ≤ n + 1) (hsm : s ≤ m) :
    F' (M.stringVec c (n + 1) s) - F (M.stringVec c (n + 1) s) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) ∨
      E (F' (M.stringVec c (n + 1) s)) - F' (E (M.stringVec c (n + 1) s)) ∈
          maximalIdeal A • stringLattice A M m c (n + 1) ∧
        (E (M.stringVec c (n + 1) s) = 0 ∨
          F (F' (E (M.stringVec c (n + 1) s))) - F' (M.stringVec c (n + 1) s) ∈
            maximalIdeal A • stringLattice A M m c (n + 2)) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hy := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm hsn hsm
  by_cases hn : n + 1 < m
  · right
    rw [ite_eq_left hn] at hy
    have h1 := Submodule.map_mem_smul_of_forall_mem E
      (fun x hx => hFE.lower_mem_stringLattice hc hp hx) hy
    rw [map_sub, hFE.lower_stringVec hc hp] at h1
    rw [hFE.lower_stringVec hc hp]
    rcases hsn.eq_or_lt with rfl | hlt
    · rw [stringVec_of_lt (n := n) n.lt_succ_self, map_zero]
      rw [stringVec_of_lt (n := n + 1) (n + 1).lt_succ_self] at h1
      exact ⟨h1, Or.inl rfl⟩
    · have h2 := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (Nat.lt_succ_iff.1 hlt) hsm
      rw [ite_eq_left (by omega)] at h2
      refine ⟨by simpa using sub_mem h1 h2, Or.inr ?_⟩
      have h3 := Submodule.map_mem_smul_of_forall_mem F
        (fun x hx => hFE.raise_mem_stringLattice hc hp hx) h2
      rw [map_sub, hFE.raise_stringVec hc hp (by omega)] at h3
      simpa using sub_mem h3 hy
  · left
    rw [ite_eq_right hn] at hy
    rwa [hFE.raise_stringVec hc hp hsn]

/-- The case of degree zero in `lower_flip_raise_stringVec`. -/
theorem lower_flip_raise_self (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') :
    F' c - F c ∈ maximalIdeal A • stringLattice A M m c 1 ∨
      E (F' c) ∈ maximalIdeal A • stringLattice A M m c 0 := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hy := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (Nat.zero_le 0) (Nat.zero_le m)
  have e : M.stringVec c 0 0 = c := by simp [stringVec_of_le]
  by_cases hn : 0 < m
  · right
    rw [ite_eq_left hn] at hy
    have h1 := Submodule.map_mem_smul_of_forall_mem E
      (fun x hx => hFE.lower_mem_stringLattice hc hp hx) hy
    rw [map_sub, hFE.lower_stringVec hc hp, stringVec_of_lt (n := 0) Nat.one_pos, sub_zero, e] at h1
    exact h1
  · left
    rw [ite_eq_right hn, ← hFE.raise_stringVec hc hp le_rfl, e] at hy
    exact hy

end Operators

end BosonBimodule

end TauCeti
