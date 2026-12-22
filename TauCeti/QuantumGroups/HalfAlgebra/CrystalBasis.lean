/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.CrystalBasis
public import TauCeti.QuantumGroups.HalfAlgebra.BosonSystem

/-!
# The crystal basis of the half algebra

Let `f` be Lusztig's half algebra of a Cartan datum at `q`, and let `A ⊆ K` be a local ring whose
maximal ideal contains every `qᵢ⁻¹`, where `qᵢ = q^(dᵢ)`. The `A`-span `L(∞)` of all vectors
`F_(i₁) ⋯ F_(iₙ) 1`, for Kashiwara's raising operators `Fᵢ`, and the set `B(∞)` of the classes of
these vectors modulo the maximal ideal form a crystal basis of `f`. For the form with
`(θᵢ, θⱼ) = δᵢⱼ`, the lattice is integral and the classes are orthonormal modulo the maximal ideal.

In Kashiwara's conventions the parameter is `q⁻¹`, so that `A` is the ring of rational functions
regular at zero. No assumption is made on the Cartan datum, on the characteristic, or on the residue
field of `A`, and `A` need not be a discrete valuation ring.

## Main definitions

* `TauCeti.halfCrystalBasis`: a `K`-basis of `f` consisting of one vector `F_(i₁) ⋯ F_(iₙ) 1` for
  every element of `B(∞)`.

## Main results

* `TauCeti.isCrystalBasis_halfCrystalBasis`: `(L(∞), B(∞))` is a crystal basis.
* `TauCeti.halfPairing_classes_sub_mem`: the classes are orthonormal modulo the maximal ideal.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), Theorem 4 and §§4-5.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp BosonBimodule IsLocalRing

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒜" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

local notation "𝒮" => halfBosonSystem (D := D) (q := q) hgen

/-- Left multiplication by `θᵢ` maps the component of multidegree `γ` into its image under
Kashiwara's raising operator. -/
private theorem halfGenerator_mul_mem_map (i : ι) {γ : ι →₀ ℕ} {x : H} (hx : x ∈ 𝒜 γ) :
    θ i * x ∈ (𝒜 γ).map (halfKashiwaraF (hgen i)) := by
  refine map_mem_of_forall_homogeneous_string (hgen i) (G := LinearMap.mulLeft K (θ i))
    (fun n δ y hδ hy h0 => ?_) hx
  rw [LinearMap.mulLeft_apply, ← mul_assoc,
    mul_quantumDividedPower_self _ (quantumFactorial_ne_zero (hgen i) _), smul_mul_assoc,
    ← halfKashiwaraF_quantumDividedPower_mul (hgen i) n h0]
  exact Submodule.smul_mem _ _ ⟨_, hδ ▸ SetLike.mul_mem_graded
    (quantumDividedPower_mem_halfGradedPiece i n) hy, rfl⟩

/-- Every component of the half algebra is spanned by the vectors `F_(i₁) ⋯ F_(iₙ) 1`. -/
theorem halfGradedPiece_le_span_isWord (β : ι →₀ ℕ) :
    𝒜 β ≤ Submodule.span K {x | (𝒮).IsWord β x} := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n generalizing β with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    rw [halfGradedPiece_zero]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 BosonSystem.IsWord.nil)
  | succ n ih =>
    rw [halfGradedPiece_eq_wordSpan, TauCeti.GradedAlgebra.wordSpan_le_iff]
    rintro (_ | ⟨i, l⟩) rfl
    · simp at hn
    set γ := (l.map fun j => single j (1 : ℕ)).sum with hγ
    have hl : (l.map θ).prod ∈ 𝒜 γ := by
      rw [halfGradedPiece_eq_wordSpan]
      exact TauCeti.GradedAlgebra.prod_mem_wordSpan _ _ l
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← hγ] at hn ⊢
    have hγn : γ.degree = n := by
      rw [map_add, Finsupp.degree_single] at hn; omega
    obtain ⟨y, hy, hyx⟩ := halfGenerator_mul_mem_map hgen i hl
    rw [← hyx, add_comm]
    have h := Submodule.mem_map_of_mem (f := halfKashiwaraF (hgen i)) (ih γ hγn hy)
    rw [Submodule.map_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span (BosonSystem.IsWord.cons (S := 𝒮) i hw)

/-- Lusztig's form with `(θᵢ, θⱼ) = δᵢⱼ` is contravariant for the left action at every index. -/
theorem isContravariant_halfPairing (i : ι) :
    (halfBoson (D := D) (q := q) i).IsContravariant (halfPairing χ hχ) where
  mulLeft_left x y := halfPairing_generator_mul_left χ hχ i x y
  mulLeft_right x y := ((isSymm_halfPairing χ hχ).eq _ _).trans
    ((halfPairing_generator_mul_left χ hχ i y x).trans ((isSymm_halfPairing χ hχ).eq _ _))

private theorem halfPairing_one_one : halfPairing χ hχ (1 : H) 1 = 1 := by
  rw [halfPairing_one_left, map_one]

section Lattice

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]
  (hA : ∀ i, (q ^ D.symmetrizer i)⁻¹ ∈ maximalImage (K := K) A)

/-- A `K`-basis of the half algebra that has one vector `F_(i₁) ⋯ F_(iₙ) 1` for every element of
`B(∞)`. -/
def halfCrystalBasis :
    Module.Basis (Σ β, (𝒮).ClassIndex A β) K H :=
  (𝒮).basis A (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜)

/-- **The crystal basis `(L(∞), B(∞))` of the half algebra**, for every Cartan datum: the members of
`halfCrystalBasis` and their `A`-span form a crystal basis for Kashiwara's operators. -/
theorem isCrystalBasis_halfCrystalBasis [FaithfulSMul A K] :
    IsCrystalBasis (fun i => halfKashiwaraF (hgen i)) (fun i => halfKashiwaraE (hgen i)) 𝒜 ⊥
      (Submodule.span A (Set.range (halfCrystalBasis hgen A hA)))
      (Set.range (halfCrystalBasis hgen A hA)) :=
  BosonSystem.isCrystalBasis (S := 𝒮) (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜)

variable {A}

include hA in
/-- **The form is integral on `L(∞)`.** -/
theorem halfPairing_mem_range {β : ι →₀ ℕ} {x y : H} (hx : x ∈ (𝒮).lattice A β)
    (hy : y ∈ (𝒮).lattice A β) :
    halfPairing χ hχ x y ∈ LinearMap.range (Algebra.linearMap A K) :=
  BosonSystem.apply_mem_range (S := 𝒮)
    (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q)) hx hy

include hA in
/-- **The elements of `B(∞)` are orthonormal** modulo the maximal ideal. -/
theorem halfPairing_classes_sub_mem {β : ι →₀ ℕ} {x y : H}
    (hx : x ∈ (𝒮).classes A β) (hy : y ∈ (𝒮).classes A β) :
    (x - y ∈ maximalIdeal A • (𝒮).lattice A β →
      halfPairing χ hχ x y - 1 ∈ maximalImage (K := K) A) ∧
    (x - y ∉ maximalIdeal A • (𝒮).lattice A β →
      halfPairing χ hχ x y ∈ maximalImage (K := K) A) :=
  BosonSystem.apply_classes_sub_mem (S := 𝒮)
    (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q)) hx hy

end Lattice

end TauCeti
