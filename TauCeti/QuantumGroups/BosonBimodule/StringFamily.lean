/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Decomposition

/-!
# Lattices stable under Kashiwara's operators on both sides

Let `N 0, …, N J` be lattices in consecutive degrees of a string, stable under the raising and
lowering operators of the two sides of a boson action. This file proves that every vector of such a
lattice is a combination, with coefficients in the local ring, of string vectors of primitive
vectors that lie in the lattices. It follows that modulo the maximal ideal the operators of the two
sides satisfy the relations that hold for one string.

## Main definitions

* `TauCeti.BosonBimodule.IsStringFamily`: the stability hypothesis.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonBimodule

open Finset IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}
variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]

/-- Lattices `N 0, …, N J` of weights `k, k - 2, …, k - 2J`, stable under the raising and lowering
operators of the two sides as far as these stay inside the range. -/
structure IsStringFamily (M : BosonBimodule p V) (F E F' E' : Module.End K V)
    (N : ℕ → Submodule A V) (k : ℤ) (J : ℕ) : Prop where
  scale_eq {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : M.scale x = p ^ (k - 2 * j) • x
  removeRight_pow {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : (M.removeRight ^ (j + 1)) x = 0
  raise {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F x ∈ N (j + 1)
  flip_raise {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F' x ∈ N (j + 1)
  lower {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E x ∈ N j
  flip_lower {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E' x ∈ N j
  lower_zero {x : V} (hx : x ∈ N 0) : E x = 0

variable {M : BosonBimodule p V} {F E F' E' : Module.End K V} {N : ℕ → Submodule A V} {k : ℤ}
  {J : ℕ}

namespace IsStringFamily

theorem smul (hN : IsStringFamily M F E F' E' N k J) :
    IsStringFamily M F E F' E' (fun j => maximalIdeal A • N j) k J where
  scale_eq hj _ hx := hN.scale_eq hj (Submodule.smul_le_right hx)
  removeRight_pow hj _ hx := hN.removeRight_pow hj (Submodule.smul_le_right hx)
  raise hj _ hx := Submodule.map_mem_smul_of_forall_mem F (fun _ => hN.raise hj) hx
  flip_raise hj _ hx := Submodule.map_mem_smul_of_forall_mem F' (fun _ => hN.flip_raise hj) hx
  lower hj _ hx := Submodule.map_mem_smul_of_forall_mem E (fun _ => hN.lower hj) hx
  flip_lower hj _ hx := Submodule.map_mem_smul_of_forall_mem E' (fun _ => hN.flip_lower hj) hx
  lower_zero hx := hN.lower_zero (Submodule.smul_le_right hx)

theorem raise_lower (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : F (E x) ∈ N j := by
  rcases j with _ | j
  · rw [hN.lower_zero hx, map_zero]; exact zero_mem _
  · exact hN.raise hj (hN.lower hj hx)

end IsStringFamily

omit [IsLocalRing A] in
/-- `1 - F E` maps the lattice of a primitive vector into the line of `κ_n`. -/
theorem IsStringOperators.sub_mem_span_adString (hFE : M.IsStringOperators F E)
    (hp : IsGenericQuantumParameter p) {m : ℕ} {c : V} (hc : M.IsPrimitive m c) {n : ℕ} {x : V}
    (hx : x ∈ stringLattice A M m c n) : x - F (E x) ∈ Submodule.span A {M.adString c n} := by
  have key : stringLattice A M m c n ≤ (Submodule.span A {M.adString c n}).comap
      ((1 - F * E : Module.End K V).restrictScalars A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, -, rfl⟩
    change M.stringVec c n s - F (E (M.stringVec c n s)) ∈ Submodule.span A {M.adString c n}
    rcases lt_trichotomy s n with h | rfl | h
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hFE.lower_stringVec hc hp, hFE.raise_stringVec hc hp (by omega), sub_self]
      exact zero_mem _
    · rw [stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero,
        hFE.lower_eq_zero _ (removeLeft_adString hc.removeLeft_eq_zero s), map_zero, sub_zero]
      exact Submodule.mem_span_singleton_self _
    · rw [stringVec_of_lt h]; simp
  exact key hx

omit [IsScalarTower A K V] [Algebra A K] in
/-- A vector congruent to `x` modulo `𝔪 x` is a unit multiple of `x`. -/
theorem exists_unit_smul_eq {x y : V} (h : y - x ∈ maximalIdeal A • Submodule.span A {x}) :
    ∃ u : Aˣ, y = u • x := by
  obtain ⟨a, ha, h⟩ := Submodule.mem_smul_span_singleton.1 h
  have hu := isUnit_one_add ha
  refine ⟨hu.unit, ?_⟩
  rw [Units.smul_def, IsUnit.unit_spec, add_smul, one_smul, h]
  abel

section Projection

variable (h0 : p ≠ 0) (hpA : p ∈ maximalImage (K := K) A)
  (hFE : M.IsStringOperators F E) (hFE' : M.flip.IsStringOperators F' E')
  {m : ℕ} {c : V} (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0)
include h0 hpA hFE hFE' hc hm

theorem IsStringOperators.sub_mem_smul_span_adString {n : ℕ} {x : V} (hnm : n ≤ m)
    (hx : x - M.adString c n ∈ maximalIdeal A • stringLattice A M m c n) :
    ∃ u : Aˣ, x - F (E x) = u • M.adString c n := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  refine exists_unit_smul_eq ?_
  have h := Submodule.map_mem_smul_of_forall_mem (1 - F * E : Module.End K V)
    (fun y hy => hFE.sub_mem_span_adString hp hc hy) hx
  simpa [hFE.lower_eq_zero _ (removeLeft_adString hc.removeLeft_eq_zero n), sub_right_comm] using h

/-- `(1 - F E) F' κ_s` is a unit multiple of `κ_(s+1)`. -/
theorem exists_unit_raise_adString {s : ℕ} (hs : s + 1 ≤ m) : ∃ u : Aˣ,
    F' (M.adString c s) - F (E (F' (M.adString c s))) = u • M.adString c (s + 1) := by
  refine hFE.sub_mem_smul_span_adString h0 hpA hFE' hc hm hs ?_
  have h := hFE'.flip_raise_stringVec_sub_mem h0 hpA hc hm (n := s) (s := s) le_rfl (by omega)
  rw [ite_eq_left (by omega), stringVec_of_le le_rfl, stringVec_of_le le_rfl] at h
  simpa using h

/-- `(1 - F E) E' κ_(s+1)` is a unit multiple of `κ_s`. -/
theorem exists_unit_lower_adString {s : ℕ} (hs : s + 1 ≤ m) : ∃ u : Aˣ,
    E' (M.adString c (s + 1)) - F (E (E' (M.adString c (s + 1)))) = u • M.adString c s := by
  refine hFE.sub_mem_smul_span_adString h0 hpA hFE' hc hm (by omega) ?_
  have h := hFE'.flip_lower_stringVec_sub_mem h0 hpA hc hm (n := s) (s := s + 1) le_rfl hs
  rw [ite_eq_left (by omega), ite_eq_right s.succ_ne_zero, Nat.add_sub_cancel,
    stringVec_of_le le_rfl, stringVec_of_le le_rfl] at h
  simpa using h

end Projection

/-- The strings of the primitive vectors in the lattices `N`, in degree `j`. -/
@[expose] def stringSet (M : BosonBimodule p V) (N : ℕ → Submodule A V) (j : ℕ) : Set V :=
  {x | ∃ (n s m : ℕ) (c : V), n ≤ j ∧ c ∈ N (j - n) ∧ M.IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
    x = M.stringVec c n s}

section Family

variable (h0 : p ≠ 0) (hpA : p ∈ maximalImage (K := K) A) (hnil : M.IsAdNilpotent)
  (hFE : M.IsStringOperators F E) (hFE' : M.flip.IsStringOperators F' E')
include h0 hpA hnil hFE hFE'

namespace IsStringFamily

theorem adString_mem (hN : IsStringFamily M F E F' E' N k J) {m i s : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hcN : c ∈ N i) (hs : s ≤ m) (hi : i + s ≤ J) :
    M.adString c s ∈ N (i + s) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  induction s with
  | zero => simpa using hcN
  | succ s ih =>
    obtain ⟨u, hu⟩ := exists_unit_raise_adString (A := A) h0 hpA hFE hFE' hc
      (hnil.adString_eq_zero hp hc) hs
    have h1 := hN.flip_raise (by omega) (ih (by omega) (by omega))
    have h2 := sub_mem h1 (hN.raise_lower (by omega) h1)
    rw [hu] at h2
    exact (Submodule.smul_mem_iff_of_isUnit _ u.isUnit).1 h2

/-- The lattices contain the strings of their primitive vectors. -/
theorem stringLattice_le (hN : IsStringFamily M F E F' E' N k J) {m i n : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hcN : c ∈ N i) (hi : i + n ≤ J) :
    stringLattice A M m c n ≤ N (i + n) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ≤ m := by simpa [Nat.lt_succ_iff] using hs
  rcases le_or_gt s n with h | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h
    clear h
    induction a with
    | zero =>
      rw [zero_add, stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero]
      exact hN.adString_mem h0 hpA hnil hFE hFE' hc hcN hs' (by omega)
    | succ a ih =>
      have h1 := hN.raise (by omega) (ih (by omega))
      rw [hFE.raise_stringVec hc hp (by omega)] at h1
      rwa [show a + s + 1 = a + 1 + s by omega, show i + (a + s) + 1 = i + (a + 1 + s) by omega]
        at h1
  · rw [stringVec_of_lt h]; exact zero_mem _

/-- `(1 - F E) E'` shifts the components of a vector in the kernel of `L` down by one, up to units
of `A`. -/
theorem _root_.TauCeti.BosonBimodule.exists_units_lower_sum {w : ℤ} {j : ℕ} {c : ℕ → V}
    (hc : ∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) (hc0 : ∀ s : ℕ, w + 2 * s < s → c s = 0) :
    ∃ u : ℕ → Aˣ, ((1 - F * E) * E') (∑ s ∈ range (j + 1), M.adString (c s) s) =
      ∑ s ∈ range j, M.adString (algebraMap A K (u s) • c (s + 1)) s := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hT : ∀ x, ((1 - F * E) * E' : Module.End K V) x = E' x - F (E (E' x)) := fun x => rfl
  have hunit : ∀ s : ℕ, ∃ u : Aˣ, ((1 - F * E) * E' : Module.End K V)
      (M.adString (c (s + 1)) (s + 1)) = u • M.adString (c (s + 1)) s := by
    intro s
    by_cases hw : w + 2 * (s + 1 : ℕ) < (s + 1 : ℕ)
    · exact ⟨1, by rw [hc0 _ hw]; simp⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, w + 2 * (s + 1 : ℕ) = m :=
        ⟨(w + 2 * (s + 1 : ℕ)).toNat, by omega⟩
      have hc' := hc (s + 1)
      rw [hm] at hc'
      exact exists_unit_lower_adString (A := A) h0 hpA hFE hFE' hc'
        (hnil.adString_eq_zero hp hc') (by omega)
  choose u hu using hunit
  refine ⟨u, ?_⟩
  rw [sum_range_succ', map_add, map_sum, adString_zero, hT (c 0),
    hFE'.lower_eq_zero _ (hc 0).removeRight_eq_zero]
  simp only [map_zero, sub_zero, add_zero]
  refine sum_congr rfl fun s _ => ?_
  rw [hu, adString_smul, algebraMap_smul, Units.smul_def]

/-- The step for the next two results: the components of positive depth. -/
private theorem succ_mem_of_flip_lower_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J)
    (ih : ∀ {c : ℕ → V}, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) →
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) →
      ∑ s ∈ range (j + 1), M.adString (c s) s ∈ N j → ∀ {s : ℕ}, s ≤ j → c s ∈ N (j - s))
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * (j + 1 : ℕ) + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * (j + 1 : ℕ) + 2 * s < s → c s = 0)
    (hy : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ N j) {s : ℕ} (hs : s ≤ j) :
    c (s + 1) ∈ N (j - s) := by
  obtain ⟨u, hu⟩ := exists_units_lower_sum (A := A) (j := j + 1) h0 hpA hnil hFE hFE' hc hc0
  have hTmem : ((1 - F * E) * E' : Module.End K V)
      (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ N j := sub_mem hy (hN.raise_lower hj hy)
  rw [hu] at hTmem
  have h := ih (c := fun s => algebraMap A K (u s) • c (s + 1)) (fun s => ?_) (fun s hs => ?_)
    hTmem hs
  · rw [algebraMap_smul] at h
    exact (Submodule.smul_mem_iff_of_isUnit _ (u s).isUnit).1 h
  · have h1 := hc (s + 1)
    rw [show k - 2 * ((j + 1 : ℕ) : ℤ) + 2 * ((s + 1 : ℕ) : ℤ) = k - 2 * j + 2 * s by
      push_cast; ring] at h1
    exact ⟨by rw [map_smul, h1.removeLeft_eq_zero, smul_zero],
      by rw [map_smul, h1.removeRight_eq_zero, smul_zero],
      by rw [map_smul, h1.scale_eq, smul_comm]⟩
  · rw [hc0 (s + 1) (by push_cast; omega), smul_zero]

/-- The part of positive depth lies in the lattice when the components do. -/
private theorem sum_succ_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j + 1 ≤ J)
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * (j + 1 : ℕ) + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * (j + 1 : ℕ) + 2 * s < s → c s = 0)
    (hsucc : ∀ s, s ≤ j → c (s + 1) ∈ N (j - s)) :
    ∑ s ∈ range (j + 1), M.adString (c (s + 1)) (s + 1) ∈ N (j + 1) := by
  refine sum_mem fun s hs => ?_
  have hs' : s ≤ j := by simpa [Nat.lt_succ_iff] using hs
  by_cases hw : k - 2 * (j + 1 : ℕ) + 2 * (s + 1 : ℕ) < (s + 1 : ℕ)
  · rw [hc0 _ hw, adString_zero_right]; exact zero_mem _
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 2 * (j + 1 : ℕ) + 2 * (s + 1 : ℕ) = m :=
      ⟨(k - 2 * (j + 1 : ℕ) + 2 * (s + 1 : ℕ)).toNat, by omega⟩
    have hc' := hc (s + 1)
    rw [hm] at hc'
    have h3 := hN.adString_mem h0 hpA hnil hFE hFE' hc' (hsucc s hs') (s := s + 1)
      (by omega) (by omega)
    rwa [show j - s + (s + 1) = j + 1 by omega] at h3

/-- The primitive components of a vector of `N j` in the kernel of `L` lie in the lattices. -/
theorem mem_of_sum_adString_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0)
    (hy : ∑ s ∈ range (j + 1), M.adString (c s) s ∈ N j) {s : ℕ} (hs : s ≤ j) :
    c s ∈ N (j - s) := by
  induction j generalizing c s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simpa using hy
  | succ j ih =>
    have hsucc : ∀ s, s ≤ j → c (s + 1) ∈ N (j - s) := fun s hs =>
      hN.succ_mem_of_flip_lower_mem h0 hpA hnil hFE hFE' (by omega)
        (fun hc hc0 hy _ hs => ih (by omega) hc hc0 hy hs) hc hc0 (hN.flip_lower hj hy) hs
    rcases s with _ | s
    · rw [sum_range_succ', adString_zero] at hy
      simpa using sub_mem hy (hN.sum_succ_mem h0 hpA hnil hFE hFE' hj hc hc0 hsucc)
    · rw [Nat.succ_sub_succ]
      exact hsucc s (by omega)

/-- A vector of `N j` in the kernel of `L` is a sum of vectors `κ_s` of primitive vectors in the
lattices. -/
theorem exists_eq_sum_adString (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {y : V} (hy : y ∈ N j) (hL : M.removeLeft y = 0) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) ∧
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) ∧
      y = ∑ s ∈ range (j + 1), M.adString (c s) s := by
  exact hnil.exists_eq_sum_adString (isGenericQuantumParameter_of_mem h0 hpA) (j + 1) hL
    (hN.scale_eq hj hy) (hN.removeRight_pow hj hy)

/-- **The lattices are spanned by the strings of their primitive vectors.** -/
theorem le_span_stringSet (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) :
    N j ≤ Submodule.span A (stringSet M N j) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  induction j with
  | zero =>
    intro x hx
    obtain ⟨c, hc, hc0, h⟩ := hN.exists_eq_sum_adString h0 hpA hnil hFE hFE' hj hx (by
      have := hFE.removeLeft_sub x
      rwa [hN.lower_zero hx, map_zero, sub_zero] at this)
    rw [zero_add, range_one, sum_singleton, adString_zero] at h
    by_cases hw : k - 2 * (0 : ℕ) + 2 * (0 : ℕ) < (0 : ℕ)
    · rw [h, hc0 0 hw]; exact zero_mem _
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 2 * (0 : ℕ) + 2 * (0 : ℕ) = m := ⟨k.toNat, by omega⟩
      have hc' := hc 0
      rw [hm, ← h] at hc'
      exact Submodule.subset_span ⟨0, 0, m, x, le_rfl, hx, hc', Nat.zero_le _, le_rfl,
        by simp [stringVec_of_le]⟩
  | succ j ih =>
    intro x hx
    have h1 : F (E x) ∈ Submodule.span A (stringSet M N (j + 1)) := by
      have h2 : Submodule.span A (stringSet M N j) ≤
          (Submodule.span A (stringSet M N (j + 1))).comap (F.restrictScalars A) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨n, s, m, c, hn, hcN, hc, hsm, hsn, rfl⟩
        refine Submodule.subset_span ⟨n + 1, s, m, c, by omega, ?_, hc, hsm, by omega,
          hFE.raise_stringVec hc hp hsn⟩
        rwa [Nat.succ_sub_succ]
      exact h2 (ih (by omega) (hN.lower hj hx))
    have hy := sub_mem hx (hN.raise_lower hj hx)
    obtain ⟨c, hc, hc0, h⟩ :=
      hN.exists_eq_sum_adString h0 hpA hnil hFE hFE' hj hy (hFE.removeLeft_sub x)
    have h3 : x - F (E x) ∈ Submodule.span A (stringSet M N (j + 1)) := by
      rw [h] at hy ⊢
      refine sum_mem fun s hs => ?_
      have hs' : s ≤ j + 1 := by simpa [Nat.lt_succ_iff] using hs
      by_cases hw : k - 2 * (j + 1 : ℕ) + 2 * (s : ℕ) < (s : ℕ)
      · rw [hc0 _ hw, adString_zero_right]; exact zero_mem _
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 2 * (j + 1 : ℕ) + 2 * (s : ℕ) = m :=
          ⟨(k - 2 * (j + 1 : ℕ) + 2 * (s : ℕ)).toNat, by omega⟩
        have hc' := hc s
        rw [hm] at hc'
        exact Submodule.subset_span ⟨s, s, m, c s, hs',
          hN.mem_of_sum_adString_mem h0 hpA hnil hFE hFE' hj hc hc0 hy hs', hc', by omega, le_rfl,
          by rw [stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero]⟩
    simpa using add_mem h3 h1

/-- A linear map that preserves the lattice of every primitive vector preserves the lattices. -/
theorem map_mem_of_forall_stringLattice (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J) (G : Module.End K V)
    (hG : ∀ (m n : ℕ) (c x : V), M.IsPrimitive m c → x ∈ stringLattice A M m c n →
      G x ∈ stringLattice A M m c n) {x : V} (hx : x ∈ N j) : G x ∈ N j := by
  have h : Submodule.span A (stringSet M N j) ≤ (N j).comap (G.restrictScalars A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, s, m, c, hn, hcN, hc, hsm, hsn, rfl⟩
    have h1 := hN.stringLattice_le h0 hpA hnil hFE hFE' hc hcN (n := n) (by omega)
    rw [Nat.sub_add_cancel hn] at h1
    exact h1 (hG m n c _ hc (stringVec_mem_stringLattice hsm))
  exact h (hN.le_span_stringSet h0 hpA hnil hFE hFE' hj hx)

/-- `E F = 1` on the lattices, also in the top degree. -/
theorem lower_raise (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E (F x) = x := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have h : Submodule.span A (stringSet M N j) ≤
      (LinearMap.eqLocus (E * F) 1).restrictScalars A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, s, m, c, -, -, hc, -, hsn, rfl⟩
    change E (F (M.stringVec c n s)) = M.stringVec c n s
    rw [hFE.raise_stringVec hc hp hsn, hFE.lower_stringVec hc hp]
  exact h (hN.le_span_stringSet h0 hpA hnil hFE hFE' hj hx)

/-- `E F'` preserves the lattices, also in the top degree. -/
theorem lower_flip_raise_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E (F' x) ∈ N j := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  refine hN.map_mem_of_forall_stringLattice h0 hpA hnil hFE hFE' hj (E * F') ?_ hx
  intro m n c x hc hx
  refine hFE.lower_mem_stringLattice hc hp ?_
  have hm := hnil.adString_eq_zero hp hc
  rw [← stringLattice_flip h0 hpA hc hm] at hx ⊢
  exact hFE'.raise_mem_stringLattice hc.flip hp hx

/-- `E' F` preserves the lattices, also in the top degree. -/
theorem flip_lower_raise_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E' (F x) ∈ N j := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  refine hN.map_mem_of_forall_stringLattice h0 hpA hnil hFE hFE' hj (E' * F) ?_ hx
  intro m n c x hc hx
  have hm := hnil.adString_eq_zero hp hc
  have h1 := hFE.raise_mem_stringLattice hc hp hx
  change E' (F x) ∈ _
  rw [← stringLattice_flip h0 hpA hc hm] at h1 ⊢
  exact hFE'.lower_mem_stringLattice hc.flip hp h1

/-- **Vectors killed by both lowering operators modulo the maximal ideal** are congruent to
primitive vectors in the lattice. -/
theorem exists_isPrimitive_sub_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j + 1 ≤ J) {x : V} (hx : x ∈ N (j + 1)) (hE : E x ∈ maximalIdeal A • N j)
    (hE' : E' x ∈ maximalIdeal A • N j) :
    ∃ (m : ℕ) (c : V), M.IsPrimitive m c ∧ c ∈ N (j + 1) ∧
      x - c ∈ maximalIdeal A • N (j + 1) := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have hmN := hN.smul
  have hFEx := hmN.raise hj hE
  obtain ⟨c, hc, hc0, h⟩ := hN.exists_eq_sum_adString h0 hpA hnil hFE hFE' hj
    (sub_mem hx (hN.raise_lower hj hx)) (hFE.removeLeft_sub x)
  have hyN := sub_mem hx (hN.raise_lower hj hx)
  rw [h] at hyN
  have hcN := hN.mem_of_sum_adString_mem h0 hpA hnil hFE hFE' hj hc hc0 hyN (Nat.zero_le _)
  have hy' : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ maximalIdeal A • N j := by
    rw [← h, map_sub]
    exact sub_mem hE' (hmN.flip_lower hj hFEx)
  have hsucc : ∀ s, s ≤ j → c (s + 1) ∈ maximalIdeal A • N (j - s) := fun s hs =>
    hmN.succ_mem_of_flip_lower_mem h0 hpA hnil hFE hFE' (by omega)
      (fun hc hc0 hy _ hs => hmN.mem_of_sum_adString_mem h0 hpA hnil hFE hFE' (by omega) hc hc0
        hy hs) hc hc0 hy' hs
  have hz := hmN.sum_succ_mem h0 hpA hnil hFE hFE' hj hc hc0 hsucc
  have hxc : x - c 0 ∈ maximalIdeal A • N (j + 1) := by
    rw [sum_range_succ', adString_zero] at h
    rw [show x - c 0 = F (E x) + (x - F (E x) - c 0) by abel, h, add_sub_cancel_right]
    exact add_mem hFEx hz
  by_cases hw : k - 2 * (j + 1 : ℕ) + 2 * (0 : ℕ) < (0 : ℕ)
  · rw [hc0 0 hw] at hxc
    exact ⟨0, 0, ⟨map_zero _, map_zero _, by simp⟩, zero_mem _, hxc⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 2 * (j + 1 : ℕ) + 2 * (0 : ℕ) = m :=
      ⟨(k - 2 * (j + 1 : ℕ) + 2 * (0 : ℕ)).toNat, by omega⟩
    have hc' := hc 0
    rw [hm] at hc'
    exact ⟨m, c 0, hc', hcN, hxc⟩

end IsStringFamily

end Family

end BosonBimodule

end TauCeti
