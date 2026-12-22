/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Loop

/-!
# Classes in the image of a power of a right raising operator

Let `S` be a `TauCeti.BosonSystem` whose parameters lie in the maximal ideal of a local ring `A`. A
class `x` of degree `β` is *right deep* of order `N` at the index `i` if it is congruent to
`Fᵢ'^N d` for a class `d`. In Kashiwara's notation this says `εᵢ*(x) ≥ N`. The notion is motivated
by Kashiwara's theorem, which is not proved in this file, that for the half algebra and a dominant
weight `λ` the classes that are right deep of order `⟨λ, hᵢ⟩ + 1` at some `i` are those sent to zero
in the crystal of `V(λ)`.

## Main results

* `TauCeti.BosonSystem.IsRightDeep.raise`: the raising operators on the left preserve right deep
  classes.
* `TauCeti.BosonSystem.isRightDeep_of_sub_stringVec_mem`: a lower bound for the depth of the class
  of a string vector.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonSystem

open Finset IsLocalRing Finsupp BosonBimodule

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (S : BosonSystem I K V) (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]

/-- The vector `x` of degree `β` is congruent to `Fᵢ'^N d` for a class `d`. -/
@[expose] def IsRightDeep (i : I) (N : ℕ) (β : I →₀ ℕ) (x : V) : Prop :=
  ∃ γ d, β = γ + single i N ∧ d ∈ S.classes A γ ∧
    x - (S.F' i ^ N) d ∈ maximalIdeal A • S.lattice A β

variable {S A}

omit [Algebra A K] [IsScalarTower A K V] in
theorem IsRightDeep.of_sub_mem {i : I} {N : ℕ} {β : I →₀ ℕ} {x y : V}
    (h : S.IsRightDeep A i N β x) (hxy : y - x ∈ maximalIdeal A • S.lattice A β) :
    S.IsRightDeep A i N β y := by
  obtain ⟨γ, d, hβ, hd, h⟩ := h
  exact ⟨γ, d, hβ, hd, by simpa using add_mem hxy h⟩

variable (h0 : ∀ i, S.param i ≠ 0) (hpA : ∀ i, S.param i ∈ maximalImage (K := K) A)
include h0 hpA

/-- The raising operators on the right map lattices to lattices. -/
theorem flip_raise_mem_lattice {γ : I →₀ ℕ} (i : I) {x : V} (hx : x ∈ S.lattice A γ) :
    S.F' i x ∈ S.lattice A (γ + single i 1) :=
  (isLoopStep h0 hpA _).toIsStable.flip_raise_mem rfl (isLoopStep h0 hpA γ).toIsStable hx

/-- The raising operators on the right map classes to classes. -/
theorem flip_raise_mem_classes {γ : I →₀ ℕ} (i : I) {x : V} (hx : x ∈ S.classes A γ) :
    S.F' i x ∈ S.classes A (γ + single i 1) := by
  rw [← (isLoopStep h0 hpA _).classes_flip] at hx ⊢
  exact raise_mem_classes (S := S.flip) i hx

theorem flip_raise_mem_smul_lattice {γ : I →₀ ℕ} (i : I) {x : V}
    (hx : x ∈ maximalIdeal A • S.lattice A γ) :
    S.F' i x ∈ maximalIdeal A • S.lattice A (γ + single i 1) :=
  Submodule.map_mem_smul_of_forall_mem _ (fun _ => flip_raise_mem_lattice h0 hpA i) hx

theorem flip_raise_pow_mem_classes {γ : I →₀ ℕ} (i : I) {x : V} (hx : x ∈ S.classes A γ) (N : ℕ) :
    (S.F' i ^ N) x ∈ S.classes A (γ + single i N) := by
  induction N with
  | zero => simpa
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, single_add, ← add_assoc]
    exact flip_raise_mem_classes h0 hpA i ih

/-- `Fᵢ'` raises the depth at `i` by one. -/
theorem IsRightDeep.flip_raise {i : I} {N : ℕ} {γ : I →₀ ℕ} {x : V}
    (h : S.IsRightDeep A i N γ x) : S.IsRightDeep A i (N + 1) (γ + single i 1) (S.F' i x) := by
  obtain ⟨δ, d, rfl, hd, h⟩ := h
  refine ⟨δ, d, by rw [add_assoc, ← single_add], hd, ?_⟩
  rw [pow_succ', mul_apply_eq_comp, ← map_sub]
  exact flip_raise_mem_smul_lattice h0 hpA i h

private theorem isRightDeep_raise_flip_raise_pow {γ : I →₀ ℕ} (i : I) {d : V}
    (hd : d ∈ S.classes A γ) (N : ℕ) :
    S.IsRightDeep A i N (γ + single i N + single i 1) (S.F i ((S.F' i ^ N) d)) := by
  induction N with
  | zero => exact ⟨γ + single i 1, S.F i d, by simp, raise_mem_classes i hd, by simp⟩
  | succ N ih =>
    have hs : γ + single i (N + 1) = γ + single i N + single i 1 := by
      rw [single_add, add_assoc]
    rw [hs, pow_succ', mul_apply_eq_comp]
    have h := raise_flip_raise_classes h0 hpA (fun κ _ => isLoopStep h0 hpA κ) (i := i) rfl rfl
      (flip_raise_pow_mem_classes h0 hpA i hd N)
    rw [(isLoopStep h0 hpA _).lattice_flip, sup_idem] at h
    rcases h with h | h
    · exact (ih.flip_raise h0 hpA).of_sub_mem h
    · refine IsRightDeep.of_sub_mem ?_ h
      refine ⟨γ + single i 1, S.F' i d, ?_, flip_raise_mem_classes h0 hpA i hd, ?_⟩
      · rw [single_add]; abel
      · have e : S.F' i (S.F' i ((S.F' i ^ N) d)) = (S.F' i ^ (N + 1)) (S.F' i d) := by
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ,
            mul_assoc, ← pow_succ', ← pow_succ']
        rw [e, sub_self]
        exact zero_mem _

/-- **The raising operators on the left preserve right deep classes.** -/
theorem IsRightDeep.raise {i : I} {N : ℕ} {γ : I →₀ ℕ} {x : V} (h : S.IsRightDeep A i N γ x)
    (j : I) : S.IsRightDeep A i N (γ + single j 1) (S.F j x) := by
  obtain ⟨δ, d, rfl, hd, h⟩ := h
  have h1 := raise_mem_smul_lattice j h
  rw [map_sub] at h1
  refine IsRightDeep.of_sub_mem ?_ h1
  by_cases hij : j = i
  · subst hij
    exact isRightDeep_raise_flip_raise_pow h0 hpA j hd N
  · refine ⟨δ + single j 1, S.F j d, add_right_comm _ _ _, raise_mem_classes j hd, ?_⟩
    have hc : Commute (S.F j) (S.F' i) := LinearMap.ext fun x => S.raise_flip_raise hij x
    rw [← mul_apply_eq_comp, (hc.pow_right N).eq, mul_apply_eq_comp, sub_self]
    exact zero_mem _

/-- If a class is not right deep and `Eⱼ` does not kill it, then `Eⱼ` sends it to a class that is
not right deep. -/
theorem not_isRightDeep_lower {i j : I} {N : ℕ} {β γ : I →₀ ℕ} {x : V} (hβ : β = γ + single j 1)
    (hFE : S.F j (S.E j x) - x ∈ maximalIdeal A • S.lattice A β)
    (h : ¬ S.IsRightDeep A i N β x) : ¬ S.IsRightDeep A i N γ (S.E j x) := fun hd => by
  subst hβ
  exact h ((hd.raise h0 hpA j).of_sub_mem (by simpa using neg_mem hFE))

/-- **The depth of the class of a string vector**: the class of `l^(n-s) κ_s(c)`, for `c` primitive
of weight `m`, is right deep of order `s + (n - m)`. -/
theorem isRightDeep_of_sub_stringVec_mem (hu : S.u ≠ 0) {i : I} {N n s m : ℕ} {β γ : I →₀ ℕ}
    {c x : V} (hx : x ∈ S.classes A β) (hβ : β = γ + single i n) (hc : c ∈ S.lattice A γ)
    (hprim : (S.bimod i).IsPrimitive m c) (hsm : s ≤ m) (hsn : s ≤ n)
    (hxs : x - (S.bimod i).stringVec c n s ∈ maximalIdeal A • S.lattice A β)
    (hN : N ≤ s + (n - m)) : S.IsRightDeep A i N β x := by
  induction N generalizing β n s x with
  | zero => exact ⟨β, x, by simp, hx, by simp⟩
  | succ N ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hP := fun κ => isLoopStep (S := S) (A := A) h0 hpA κ
    set δ := γ + single i n with hδ
    have hβδ : β = δ + single i 1 := by rw [hβ, hδ, single_add, add_assoc]
    -- the position before `Fᵢ'`
    obtain ⟨t, htm, htn, ht, hts⟩ : ∃ t, t ≤ m ∧ t ≤ n ∧ N ≤ t + (n - m) ∧
        (if n < m then t + 1 else t) = s := by
      by_cases h : n < m
      · exact ⟨s - 1, by omega, by omega, by omega, by rw [ite_eq_left h]; omega⟩
      · exact ⟨s, hsm, by omega, by omega, by rw [ite_eq_right h]⟩
    have hyL : (S.bimod i).stringVec c n t ∈ S.lattice A δ :=
      stringLattice_le_lattice h0 hpA (fun κ _ => (hP κ).toIsStable) hδ hc hprim
        (stringVec_mem_stringLattice htm)
    have h1 : S.F' i ((S.bimod i).stringVec c n t) - x ∈ maximalIdeal A • S.lattice A β := by
      have h := smul_mono_right (maximalIdeal A)
        (stringLattice_le_lattice h0 hpA (fun κ _ => (hP κ).toIsStable) hβ hc hprim)
        ((S.flip_ops i).flip_raise_stringVec_sub_mem (h0 i) (hpA i) hprim
          (adString_eq_zero h0 hpA hprim) htn htm)
      rw [hts] at h
      simpa using sub_mem h hxs
    -- hence `Eᵢ' x` is congruent to the string vector at that position
    have h2 : S.E' i x - (S.bimod i).stringVec c n t ∈ maximalIdeal A • S.lattice A δ := by
      have h := Submodule.map_mem_smul_of_forall_mem _
        (fun y hy => (hP β).flip_lower_mem hβδ hy) h1
      have hyL' := hyL
      rw [← (hP δ).lattice_flip] at hyL'
      have h3 := lower_raise_of_mem_lattice (S := S.flip) h0 hpA
        (fun κ _ => IsStable.flip fun κ' _ => (hP κ').toIsStable) i hyL'
      change S.E' i (S.F' i _) = _ at h3
      rw [map_sub, h3] at h
      simpa using neg_mem h
    rcases (hP β).flip_lower_classes hβδ hx with h | ⟨h, hFE⟩
    · refine absurd ?_ (notMem_smul_of_mem_classes h0 hpA hu hx)
      have h3 := flip_raise_mem_smul_lattice h0 hpA i (sub_mem h h2)
      rw [sub_sub_cancel, ← hβδ] at h3
      simpa using sub_mem h3 h1
    · rw [hβδ]
      refine ((ih h rfl htm htn h2 ht).flip_raise h0 hpA).of_sub_mem ?_
      rw [← hβδ]
      simpa using neg_mem hFE

end BosonSystem

end TauCeti
