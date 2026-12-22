/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Loop
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The classes of a two-sided boson system are orthonormal

Let `φ` be a bilinear form on a two-sided boson system for which left removal is adjoint to left
multiplication at every index, with `φ u u = 1`. Let `A` be a local ring whose maximal ideal has the
parameters of the system in its image, and let these parameters be nonzero. Then `φ` takes values in
the image of `A` on the crystal lattice, and two classes of the same degree pair to `1` modulo the
maximal ideal if they are congruent and to `0` otherwise.

## Main results

* `TauCeti.BosonSystem.apply_mem_range`: the form is integral on the lattice.
* `TauCeti.BosonSystem.apply_classes_sub_mem`: the classes are orthonormal modulo the maximal ideal.
-/

public section

noncomputable section

namespace TauCeti

open Finset IsLocalRing Finsupp BosonBimodule

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace BosonBimodule

variable {p : K} (M : BosonBimodule p V)

/-- A bilinear form for which the left removal operator is adjoint to left multiplication. -/
structure IsContravariant (φ : LinearMap.BilinForm K V) : Prop where
  mulLeft_left (x y : V) : φ (M.mulLeft x) y = φ x (M.removeLeft y)
  mulLeft_right (x y : V) : φ x (M.mulLeft y) = φ (M.removeLeft x) y

variable {M} {φ : LinearMap.BilinForm K V}

/-- The norm of `l^(n)` relative to a vector killed by `L`: the product of
`(1 - p²) / (1 - p^(2s))` over `1 ≤ s ≤ n`. -/
@[expose] def stringNorm (p : K) (n : ℕ) : K := ∏ s ∈ range n, (1 - p ^ 2) / (1 - p ^ (2 * (s + 1)))

theorem stringNorm_succ (p : K) (n : ℕ) :
    stringNorm p (n + 1) = stringNorm p n * ((1 - p ^ 2) / (1 - p ^ (2 * (n + 1)))) :=
  prod_range_succ _ _

theorem IsContravariant.apply_dividedLeft (h : M.IsContravariant φ)
    (hp : IsGenericQuantumParameter p) {x y : V} (hx : M.removeLeft x = 0)
    (hy : M.removeLeft y = 0) (a b : ℕ) :
    φ (M.dividedLeft a x) (M.dividedLeft b y) = if a = b then stringNorm p a * φ x y else 0 := by
  have h0 := hp.ne_zero
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · simp [stringNorm]
    · rw [M.dividedLeft_succ hp, map_smul, h.mulLeft_right, dividedLeft_zero, hx]
      simp
  | succ a ih =>
    rw [M.dividedLeft_succ hp, map_smul, LinearMap.smul_apply, h.mulLeft_left]
    rcases b with _ | b
    · rw [dividedLeft_zero, hy]; simp
    · rw [M.removeLeft_dividedLeft_succ hp, hy, map_zero, smul_zero, add_zero, map_smul, ih]
      by_cases hab : a = b
      · subst hab
        have h2 : 1 - p ^ (2 * (a + 1)) ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one (by omega)).symm
        have h3 : 1 - p ^ 2 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos).symm
        have e : (quantumInteger p ((a : ℤ) + 1))⁻¹ * p ^ (-a : ℤ) =
            (1 - p ^ 2) / (1 - p ^ (2 * (a + 1))) := by
          have h4 : quantumInteger p ((a : ℤ) + 1) * p ^ a * (1 - p ^ 2) =
              1 - p ^ (2 * (a + 1)) := by
            rw [quantumInteger_def]
            simp only [neg_add, zpow_add₀ h0, zpow_neg, zpow_natCast, zpow_one]
            have h5 : p ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos)
            field_simp
            ring
          have h6 : quantumInteger p ((a : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero hp (by omega)
          rw [eq_div_iff h2, ← h4, zpow_neg, zpow_natCast]
          field_simp
        rw [ite_eq_left rfl, ite_eq_left rfl, stringNorm_succ, ← e]
        simp only [smul_eq_mul]
        ring
      · rw [ite_eq_right hab, ite_eq_right (by omega)]; simp

theorem stringNorm_sub_one_mem {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
    (hp : p ∈ maximalImage (K := K) A) (n : ℕ) :
    stringNorm p n - 1 ∈ maximalImage (K := K) A := by
  induction n with
  | zero => simp [stringNorm]
  | succ n ih =>
    rw [stringNorm_succ, div_eq_mul_inv]
    have e : ∀ k : ℕ, 0 < k → (1 - p ^ k) - 1 ∈ maximalImage (K := K) A := fun k hk => by
      simpa using one_sub_zpow_mem hp (n := (k : ℤ)) (by omega)
    exact mul_sub_one_mem_maximalImage ih (mul_sub_one_mem_maximalImage (e 2 two_pos)
      (inv_sub_one_mem_maximalImage (e _ (by omega))))

end BosonBimodule

namespace BosonSystem

variable {S : BosonSystem I K V} {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  [Module A V] [IsScalarTower A K V]
variable (h0 : ∀ i, S.param i ≠ 0) (hpA : ∀ i, S.param i ∈ maximalImage (K := K) A)
include h0 hpA

/-- Every vector of a lattice is an `A`-combination of divided powers `l^(n) z` of vectors `z` of
the lattices with `L z = 0`. -/
theorem lattice_le_span_dividedLeft (i : I) (β : I →₀ ℕ) :
    S.lattice A β ≤ Submodule.span A {x | ∃ (n : ℕ) (δ : I →₀ ℕ) (z : V), β = δ + single i n ∧
      z ∈ S.lattice A δ ∧ (S.bimod i).removeLeft z = 0 ∧ x = (S.bimod i).dividedLeft n z} := by
  obtain ⟨n, hn⟩ : ∃ n, β i = n := ⟨_, rfl⟩
  induction n generalizing β with
  | zero =>
    intro x hx
    have hL := S.removeLeft_pow (i := i) (mem_piece_of_mem_lattice hx)
    rw [hn, zero_add, pow_one] at hL
    exact Submodule.subset_span ⟨0, β, x, by simp, hx, hL, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨γ, hβ⟩ : ∃ γ, β = γ + single i 1 := ⟨β - single i 1, (tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (by omega))).symm⟩
    have hE := (isLoopStep h0 hpA β).lower_mem hβ hx
    have hFE := raise_mem_lattice i hE
    rw [← hβ] at hFE
    have h1 := ih γ (by simpa [hβ] using hn) hE
    have h2 : S.F i (S.E i x) ∈ Submodule.span A {x | ∃ (n : ℕ) (δ : I →₀ ℕ) (z : V),
        β = δ + single i n ∧ z ∈ S.lattice A δ ∧ (S.bimod i).removeLeft z = 0 ∧
        x = (S.bimod i).dividedLeft n z} := by
      refine (Submodule.span_le (p := (Submodule.span A _).comap
        ((S.F i).restrictScalars A))).2 ?_ h1
      rintro _ ⟨n, δ, z, hγ, hz, hLz, rfl⟩
      exact Submodule.subset_span ⟨n + 1, δ, z, by rw [hβ, hγ, single_add, add_assoc], hz, hLz,
        (S.ops i).raise _ _ hLz⟩
    have h3 : x - S.F i (S.E i x) ∈ Submodule.span A {x | ∃ (n : ℕ) (δ : I →₀ ℕ) (z : V),
        β = δ + single i n ∧ z ∈ S.lattice A δ ∧ (S.bimod i).removeLeft z = 0 ∧
        x = (S.bimod i).dividedLeft n z} :=
      Submodule.subset_span ⟨0, β, _, by simp, sub_mem hx hFE, (S.ops i).removeLeft_sub x, by simp⟩
    simpa using add_mem h2 h3

variable {φ : LinearMap.BilinForm K V} (hφ : ∀ i, (S.bimod i).IsContravariant φ)
include hφ

/-- **`Fᵢ` and `Eᵢ` are adjoint modulo the maximal ideal**, on the lattices, as soon as the form is
integral in lower degrees. -/
theorem apply_raise_sub_mem {β γ : I →₀ ℕ} {i : I} (hβ : β = γ + single i 1)
    (hint : ∀ δ < β, ∀ x ∈ S.lattice A δ, ∀ y ∈ S.lattice A δ,
      φ x y ∈ LinearMap.range (Algebra.linearMap A K))
    {x y : V} (hx : x ∈ S.lattice A γ) (hy : y ∈ S.lattice A β) :
    φ (S.F i x) y - φ x (S.E i y) ∈ maximalImage (K := K) A := by
  have hp := isGenericQuantumParameter_of_mem (h0 i) (hpA i)
  have key : S.lattice A γ ≤ (⨅ y : S.lattice A β, (maximalImage (K := K) A).comap
      ((((φ.flip (y : V)) ∘ₗ S.F i) - φ.flip (S.E i (y : V))).restrictScalars A)) := by
    refine (lattice_le_span_dividedLeft h0 hpA i γ).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨n, δ, z, hγ, hz, hLz, rfl⟩
    simp only [Submodule.coe_iInf, Set.mem_iInter]
    rintro ⟨y, hy⟩
    have key2 : S.lattice A β ≤ (maximalImage (K := K) A).comap
        ((φ (S.F i ((S.bimod i).dividedLeft n z)) -
          φ ((S.bimod i).dividedLeft n z) ∘ₗ S.E i).restrictScalars A) := by
      refine (lattice_le_span_dividedLeft h0 hpA i β).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨k, δ', w, hβ', hw, hLw, rfl⟩
      change φ (S.F i ((S.bimod i).dividedLeft n z)) ((S.bimod i).dividedLeft k w) -
        φ ((S.bimod i).dividedLeft n z) (S.E i ((S.bimod i).dividedLeft k w)) ∈ maximalImage A
      rw [(S.ops i).raise _ _ hLz, (hφ i).apply_dividedLeft hp hLz hLw]
      rcases k with _ | k
      · rw [dividedLeft_zero, (S.ops i).lower_eq_zero _ hLw]
        simp
      · rw [(S.ops i).lower _ _ hLw, (hφ i).apply_dividedLeft hp hLz hLw]
        by_cases hnk : n = k
        · subst hnk
          rw [ite_eq_left rfl, ite_eq_left rfl, ← sub_mul]
          have hδ : δ = δ' := by
            rw [hβ, hγ, add_assoc, ← single_add] at hβ'
            exact add_right_cancel hβ'
          subst hδ
          have hδβ : δ < β := by
            refine lt_of_le_of_lt ?_ (hβ ▸ lt_add_single γ i : γ < β)
            rw [hγ]; exact le_self_add
          obtain ⟨e, he⟩ := hint δ hδβ z hz w hw
          rw [← he]
          have h1 := sub_mem (stringNorm_sub_one_mem (hpA i) (n + 1))
            (stringNorm_sub_one_mem (hpA i) n)
          rw [sub_sub_sub_cancel_right] at h1
          have h2 := Submodule.smul_mem _ e h1
          rwa [Algebra.smul_def, mul_comm] at h2
        · rw [ite_eq_right (by omega), ite_eq_right hnk, sub_self]; exact zero_mem _
    exact key2 hy
  have h1 := key hx
  rw [Submodule.mem_iInf] at h1
  exact h1 ⟨y, hy⟩

omit h0 hpA hφ [IsScalarTower A K V] in
theorem maximalImage_le_range :
    maximalImage (K := K) A ≤ LinearMap.range (Algebra.linearMap A K) := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_maximalImage.1 hx
  exact ⟨a, rfl⟩

omit [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] h0 hpA hφ in
theorem lattice_zero : S.lattice A 0 = Submodule.span A {S.u} :=
  le_antisymm (Submodule.span_mono fun _ hx => IsWord.eq_u hx)
    (Submodule.span_le.2 (by rintro _ rfl; exact IsWord.nil.mem_lattice))

/-- **The form is integral on the lattices**: `(L(∞), L(∞)) ⊂ A`. -/
theorem apply_mem_range (hu : φ S.u S.u = 1) {β : I →₀ ℕ} {x y : V} (hx : x ∈ S.lattice A β)
    (hy : y ∈ S.lattice A β) : φ x y ∈ LinearMap.range (Algebra.linearMap A K) := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing β x y with
  | _ n ih =>
    have hint : ∀ δ < β, ∀ x ∈ S.lattice A δ, ∀ y ∈ S.lattice A δ,
        φ x y ∈ LinearMap.range (Algebra.linearMap A K) := fun δ hδ x hx y hy =>
      ih δ.degree (hn ▸ Finsupp.degree_strictMono hδ) hx hy rfl
    have key : S.lattice A β ≤ (LinearMap.range (Algebra.linearMap A K)).comap
        ((φ.flip y).restrictScalars A) := by
      refine Submodule.span_le.2 fun w hw => ?_
      change φ w y ∈ LinearMap.range (Algebra.linearMap A K)
      rcases IsWord.cases_eq hw with ⟨rfl, rfl⟩ | ⟨i, γ, v, hβ, hv, rfl⟩
      · rw [lattice_zero] at hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ⟨a, by
          rw [LinearMap.map_smul_of_tower, hu, Algebra.linearMap_apply,
            Algebra.algebraMap_eq_smul_one]⟩
      · have h1 := maximalImage_le_range
          (apply_raise_sub_mem h0 hpA hφ hβ hint hv.mem_lattice hy)
        have h2 := hint γ (hβ ▸ lt_add_single γ i) v hv.mem_lattice _
          ((isLoopStep h0 hpA β).lower_mem hβ hy)
        simpa using add_mem h1 h2
    exact key hx

/-- The form maps `L × 𝔪 L` into the maximal ideal. -/
theorem apply_mem_maximalImage (hu : φ S.u S.u = 1) {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.lattice A β) (hy : y ∈ maximalIdeal A • S.lattice A β) :
    φ x y ∈ maximalImage (K := K) A := by
  refine Submodule.smul_induction_on hy (fun a ha y hy => ?_) (fun y z hy hz => ?_)
  · obtain ⟨b, hb⟩ := apply_mem_range h0 hpA hφ hu hx hy
    rw [LinearMap.map_smul_of_tower, ← hb]
    exact mem_maximalImage.2 ⟨a * b, Ideal.mul_mem_right _ _ ha, by
      rw [map_mul, Algebra.smul_def, Algebra.linearMap_apply]⟩
  · rw [map_add]; exact add_mem hy hz

/-- The form maps `𝔪 L × L` into the maximal ideal. -/
theorem apply_mem_maximalImage_left (hu : φ S.u S.u = 1) {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ maximalIdeal A • S.lattice A β) (hy : y ∈ S.lattice A β) :
    φ x y ∈ maximalImage (K := K) A := by
  refine Submodule.smul_induction_on hx (fun a ha x hx => ?_) (fun x z hx hz => ?_)
  · obtain ⟨b, hb⟩ := apply_mem_range h0 hpA hφ hu hx hy
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, ← hb]
    exact mem_maximalImage.2 ⟨a * b, Ideal.mul_mem_right _ _ ha, by
      rw [map_mul, Algebra.smul_def, Algebra.linearMap_apply]⟩
  · rw [map_add, LinearMap.add_apply]; exact add_mem hx hz

/-- **The classes are orthonormal** modulo the maximal ideal, in degree zero. -/
theorem apply_classes_zero_sub_mem (hu : φ S.u S.u = 1) {x y : V}
    (hx : x ∈ S.classes A 0) (hy : y ∈ S.classes A 0) :
    (x - y ∈ maximalIdeal A • S.lattice A 0 → φ x y - 1 ∈ maximalImage (K := K) A) ∧
      (x - y ∉ maximalIdeal A • S.lattice A 0 → φ x y ∈ maximalImage (K := K) A) := by
  have hcu : ∀ {z}, z ∈ S.classes A 0 → z - S.u ∈ maximalIdeal A • S.lattice A 0 := by
    rintro z ⟨w, hw, h⟩
    rwa [hw.eq_u] at h
  refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
  · have h1 := apply_mem_maximalImage h0 hpA hφ hu (mem_lattice_of_mem_classes hx) (hcu hy)
    have h2 := apply_mem_maximalImage_left h0 hpA hφ hu (hcu hx)
      (IsWord.nil.mem_lattice (S := S) (A := A))
    rw [map_sub, LinearMap.sub_apply, hu] at h2
    rw [map_sub] at h1
    simpa using add_mem h1 h2
  · simpa using sub_mem (hcu hx) (hcu hy)

/-- **The classes are orthonormal** modulo the maximal ideal. -/
theorem apply_classes_sub_mem (hu : φ S.u S.u = 1) {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ S.classes A β) (hy : y ∈ S.classes A β) :
    (x - y ∈ maximalIdeal A • S.lattice A β → φ x y - 1 ∈ maximalImage (K := K) A) ∧
      (x - y ∉ maximalIdeal A • S.lattice A β → φ x y ∈ maximalImage (K := K) A) := by
  have hu0 : S.u ≠ 0 := by rintro h; simp [h] at hu
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n generalizing β x y with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    exact apply_classes_zero_sub_mem h0 hpA hφ hu hx hy
  | succ n ih =>
    have hβ0 : β ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨j, γ, v, hβ, hv, hcong⟩ := exists_raise_of_mem_classes hβ0 hx
    have hγn : γ.degree = n := by
      rw [hβ, map_add, Finsupp.degree_single] at hn; omega
    have hP := fun κ => isLoopStep (S := S) (A := A) h0 hpA κ
    have hyL := mem_lattice_of_mem_classes hy
    have hvL := hv.mem_lattice (A := A)
    have hE : ∀ x ∈ S.lattice A β, S.E j x ∈ S.lattice A γ := fun x hx => (hP β).lower_mem hβ hx
    -- `φ x y ≡ φ v (E y)`
    have h1 : φ x y - φ v (S.E j y) ∈ maximalImage (K := K) A := by
      have h2 := apply_mem_maximalImage_left h0 hpA hφ hu hcong hyL
      have h3 := apply_raise_sub_mem h0 hpA hφ hβ
        (fun δ _ x hx y hy => apply_mem_range h0 hpA hφ hu hx hy) hvL hyL
      rw [map_sub, LinearMap.sub_apply] at h2
      simpa using add_mem h2 h3
    -- `E x ≡ v`
    have hEx : S.E j x - v ∈ maximalIdeal A • S.lattice A γ := by
      have h2 := Submodule.map_mem_smul_of_forall_mem _ hE hcong
      rwa [map_sub, lower_raise_of_mem_lattice h0 hpA (fun κ _ => (hP κ).toIsStable) j hvL] at h2
    have hEE : x - y ∈ maximalIdeal A • S.lattice A β →
        v - S.E j y ∈ maximalIdeal A • S.lattice A γ := fun h => by
      have h2 := Submodule.map_mem_smul_of_forall_mem _ hE h
      rw [map_sub] at h2
      simpa using sub_mem h2 hEx
    rcases (hP β).lower_classes hβ hy with h | ⟨h, hFE⟩
    · refine ⟨fun hxy => absurd ?_ (notMem_smul_of_mem_classes h0 hpA hu0 hv.mem_classes),
        fun _ => ?_⟩
      · simpa using add_mem (hEE hxy) h
      · simpa using add_mem h1 (apply_mem_maximalImage h0 hpA hφ hu hvL h)
    · obtain ⟨ih1, ih2⟩ := ih hv.mem_classes h hγn
      refine ⟨fun hxy => ?_, fun hxy => ?_⟩
      · simpa using add_mem h1 (ih1 (hEE hxy))
      · suffices hvy : v - S.E j y ∉ maximalIdeal A • S.lattice A γ by
          simpa using add_mem h1 (ih2 hvy)
        refine fun hvy => hxy ?_
        have h2 := raise_mem_smul_lattice j hvy
        rw [← hβ, map_sub] at h2
        have := add_mem (add_mem hcong h2) hFE
        convert this using 1; abel

section Orthogonal

variable (horth : ∀ ⦃β γ⦄, β ≠ γ → ∀ x ∈ S.piece β, ∀ y ∈ S.piece γ, φ x y = 0)
include horth

/-- The form is integral on the sum of the lattices of all degrees. -/
theorem apply_mem_range_of_mem_iSup (hu : φ S.u S.u = 1) {x y : V}
    (hx : x ∈ ⨆ β, S.lattice A β) (hy : y ∈ ⨆ β, S.lattice A β) :
    φ x y ∈ LinearMap.range (Algebra.linearMap A K) := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | mem β x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mem γ y hy =>
      by_cases h : β = γ
      · subst h
        exact apply_mem_range h0 hpA hφ hu hx hy
      · rw [horth h x (mem_piece_of_mem_lattice hx) y (mem_piece_of_mem_lattice hy)]
        exact zero_mem _

/-- The form of a vector of the sum of the lattices with a multiple of the maximal ideal lies in the
image of the maximal ideal. -/
theorem apply_mem_maximalImage_of_mem_iSup (hu : φ S.u S.u = 1) {x y : V}
    (hx : x ∈ ⨆ β, S.lattice A β) (hy : y ∈ maximalIdeal A • ⨆ β, S.lattice A β) :
    φ x y ∈ maximalImage (K := K) A := by
  refine Submodule.smul_induction_on hy (fun a ha y hy => ?_) (fun y z hy hz => ?_)
  · obtain ⟨b, hb⟩ := apply_mem_range_of_mem_iSup h0 hpA hφ horth hu hx hy
    rw [LinearMap.map_smul_of_tower, ← hb]
    exact mem_maximalImage.2 ⟨a * b, Ideal.mul_mem_right _ _ ha, by simp [Algebra.smul_def]⟩
  · rw [map_add]; exact add_mem hy hz

end Orthogonal

end BosonSystem

end TauCeti
