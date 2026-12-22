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

Let `f` be Lusztig's half algebra of a Cartan datum at `q ≠ 0`, and let `A` be a local ring with
fraction field `K` whose maximal ideal contains every `qᵢ⁻¹`, where `qᵢ = q^(dᵢ)`. The `A`-span
`L(∞)` of all vectors `F_(i₁) ⋯ F_(iₙ) 1`, for Kashiwara's operators `Fᵢ`, and the set `B(∞)` of the
classes of these vectors modulo the maximal ideal form a crystal basis of `f`. For the form with
`(θᵢ, θⱼ) = δᵢⱼ`, the lattice is integral and the classes are orthonormal modulo the maximal ideal.

In Kashiwara's conventions the parameter is `q⁻¹`, so that `A` is the ring of rational functions
regular at zero. The Cartan datum, the characteristic and the residue field of `A` are arbitrary,
and `A` need not be a discrete valuation ring. The statements take the hypothesis `hgen` that every
`qᵢ` is generic, which the operators need. For `q ≠ 0` it follows from the condition on `A`, by
`TauCeti.BosonBimodule.isGenericQuantumParameter_of_mem`.

## Main definitions

* `TauCeti.halfCrystalWord`: the vector `F_(i₁) ⋯ F_(iₙ) 1`.
* `TauCeti.halfCrystalLattice`: the lattice `L(∞)`, the `A`-span of all these vectors.
* `TauCeti.halfCrystalBasis`: a `K`-basis of `f` consisting of one vector `F_(i₁) ⋯ F_(iₙ) 1` for
  every element of `B(∞)`.

## Main results

* `TauCeti.isCrystalBasis_halfCrystalBasis`: `(L(∞), B(∞))` is a crystal basis.
* `TauCeti.image_mkQ_range_halfCrystalBasis`: `B(∞)` is the set of classes of the vectors
  `F_(i₁) ⋯ F_(iₙ) 1`.
* `TauCeti.exists_halfKashiwaraF_halfCrystalBasis_sub_mem`: the operators `Fᵢ` map `B(∞)` to itself.
* `TauCeti.halfCrystalBasis_eq_one_iff`: `1` is the only element of `B(∞)` that every `Eᵢ` sends to
  zero.
* `TauCeti.halfPairing_mem_range`: the form is integral on `L(∞)`.
* `TauCeti.halfPairing_halfCrystalBasis_self_sub_one_mem` and
  `TauCeti.halfPairing_halfCrystalBasis_mem`: the elements of `B(∞)` are orthonormal
  modulo the maximal ideal.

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
Kashiwara's operator `Fᵢ`. -/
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

private theorem halfPairing_orthogonal ⦃β γ : ι →₀ ℕ⦄ (h : β ≠ γ) :
    ∀ x ∈ (𝒮).piece β, ∀ y ∈ (𝒮).piece γ, halfPairing χ hχ x y = 0 :=
  fun _ hx _ hy => halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ h hx hy

/-- The vector `F_(i₁) ⋯ F_(iₙ) 1` of the half algebra, for Kashiwara's operators
`Fᵢ`. -/
@[expose] def halfCrystalWord (l : List ι) : H :=
  l.foldr (fun i => halfKashiwaraF (hgen i)) 1

@[simp]
theorem halfCrystalWord_nil : halfCrystalWord hgen [] = 1 := (rfl)

@[simp]
theorem halfCrystalWord_cons (i : ι) (l : List ι) :
    halfCrystalWord hgen (i :: l) = halfKashiwaraF (hgen i) (halfCrystalWord hgen l) := (rfl)

private theorem exists_isWord_halfCrystalWord (l : List ι) :
    ∃ β, (𝒮).IsWord β (halfCrystalWord hgen l) :=
  BosonSystem.exists_isWord_iff.2 ⟨l, rfl⟩

section Lattice

variable (A : Type*) [CommRing A] [Algebra A K]

/-- **Kashiwara's lattice `L(∞)`**: the `A`-span of all vectors `F_(i₁) ⋯ F_(iₙ) 1`. -/
@[expose] def halfCrystalLattice : Submodule A H :=
  Submodule.span A (Set.range (halfCrystalWord hgen))

variable [IsLocalRing A] (hA : ∀ i, (q ^ D.symmetrizer i)⁻¹ ∈ maximalImage (K := K) A)

omit [IsLocalRing A] in
private theorem iSup_lattice_eq : ⨆ β, (𝒮).lattice A β = halfCrystalLattice hgen A :=
  BosonSystem.iSup_lattice

/-- A `K`-basis of the half algebra that has one vector `F_(i₁) ⋯ F_(iₙ) 1` for every element of
`B(∞)`. -/
def halfCrystalBasis :
    Module.Basis (Σ β, (𝒮).ClassIndex A β) K H :=
  (𝒮).basis A (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜)

/-- Every member of `halfCrystalBasis` is a vector `F_(i₁) ⋯ F_(iₙ) 1`. -/
theorem exists_halfCrystalWord_eq (b : Σ β, (𝒮).ClassIndex A β) :
    ∃ l, halfCrystalWord hgen l = halfCrystalBasis hgen A hA b :=
  BosonSystem.exists_isWord_iff.1 ⟨b.1, BosonSystem.isWord_basis (S := 𝒮) _ _ _ _ _ _ b⟩

/-- The member of `halfCrystalBasis` of degree `β` is homogeneous of degree `β`. -/
theorem halfCrystalBasis_mem_halfGradedPiece (b : Σ β, (𝒮).ClassIndex A β) :
    halfCrystalBasis hgen A hA b ∈ 𝒜 b.1 :=
  (BosonSystem.isWord_basis (S := 𝒮) _ _ _ _ _ _ b).mem_piece

/-- `halfCrystalBasis` spans `L(∞)`. -/
theorem span_range_halfCrystalBasis :
    Submodule.span A (Set.range (halfCrystalBasis hgen A hA)) = halfCrystalLattice hgen A :=
  (BosonSystem.span_range_basis (S := 𝒮) _ _ _ _ _ _).trans (iSup_lattice_eq hgen A)

/-- **The crystal basis `(L(∞), B(∞))` of the half algebra**, for every Cartan datum: the lattice
`halfCrystalLattice` and the members of `halfCrystalBasis` form a crystal basis for Kashiwara's
operators. -/
theorem isCrystalBasis_halfCrystalBasis [IsFractionRing A K] :
    IsCrystalBasis (fun i => halfKashiwaraF (hgen i)) (fun i => halfKashiwaraE (hgen i)) 𝒜 ⊥
      (halfCrystalLattice hgen A) (Set.range (halfCrystalBasis hgen A hA)) := by
  rw [← span_range_halfCrystalBasis hgen A hA]
  exact BosonSystem.isCrystalBasis (S := 𝒮) (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜)

/-- Every vector `F_(i₁) ⋯ F_(iₙ) 1` is congruent to exactly one member of `halfCrystalBasis`. -/
theorem existsUnique_halfCrystalWord_sub_mem (l : List ι) :
    ∃! b, halfCrystalWord hgen l - halfCrystalBasis hgen A hA b ∈
      maximalIdeal A • halfCrystalLattice hgen A := by
  obtain ⟨β, h⟩ := exists_isWord_halfCrystalWord hgen l
  rw [← span_range_halfCrystalBasis hgen A hA]
  exact BosonSystem.existsUnique_sub_basis_mem (S := 𝒮) _ _ _ _ _ _ h.mem_classes

/-- **`B(∞)` is the set of classes of all vectors `F_(i₁) ⋯ F_(iₙ) 1`** modulo the maximal ideal. -/
theorem image_mkQ_range_halfCrystalBasis :
    (maximalIdeal A • halfCrystalLattice hgen A).mkQ '' Set.range (halfCrystalBasis hgen A hA) =
      (maximalIdeal A • halfCrystalLattice hgen A).mkQ '' Set.range (halfCrystalWord hgen) := by
  refine Set.Subset.antisymm (Set.image_mono ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact exists_halfCrystalWord_eq hgen A hA b
  · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    obtain ⟨b, hb, -⟩ := existsUnique_halfCrystalWord_sub_mem hgen A hA l
    exact ⟨_, ⟨b, rfl⟩, ((Submodule.Quotient.eq _).2 hb).symm⟩

/-- **The operators `Fᵢ` map `B(∞)` to itself**; in particular they send no element to zero. -/
theorem exists_halfKashiwaraF_halfCrystalBasis_sub_mem (i : ι) (b : Σ β, (𝒮).ClassIndex A β) :
    ∃ b', b'.1 = b.1 + single i 1 ∧
      halfKashiwaraF (hgen i) (halfCrystalBasis hgen A hA b) - halfCrystalBasis hgen A hA b' ∈
        maximalIdeal A • halfCrystalLattice hgen A := by
  obtain ⟨c, hc⟩ := BosonSystem.exists_raise_basis_sub_mem (S := 𝒮)
    (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜) i b
  refine ⟨⟨_, c⟩, rfl, ?_⟩
  rw [← span_range_halfCrystalBasis hgen A hA]
  exact BosonSystem.smul_lattice_le (S := 𝒮) _ _ _ _ _ _ _ hc

/-- **The element `1` is the only element of `B(∞)` that every `Eᵢ` sends to zero**: a member of
`halfCrystalBasis` is `1` if and only if every `Eᵢ` maps it into `𝔪 L(∞)`. -/
theorem halfCrystalBasis_eq_one_iff (b : Σ β, (𝒮).ClassIndex A β) :
    halfCrystalBasis hgen A hA b = 1 ↔ ∀ i, halfKashiwaraE (hgen i) (halfCrystalBasis hgen A hA b) ∈
      maximalIdeal A • halfCrystalLattice hgen A := by
  rw [← span_range_halfCrystalBasis hgen A hA]
  exact BosonSystem.basis_eq_u_iff (S := 𝒮) (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜) b

/-- The element `1` is a member of `halfCrystalBasis`. -/
theorem one_mem_range_halfCrystalBasis : 1 ∈ Set.range (halfCrystalBasis hgen A hA) :=
  BosonSystem.u_mem_range_basis (S := 𝒮) (fun i => inv_ne_zero (hgen i).ne_zero) hA
    (isContravariant_halfPairing (D := D) (q := q)) (halfPairing_one_one (D := D) (q := q))
    (halfGradedPiece_le_span_isWord hgen) (DirectSum.Decomposition.isInternal 𝒜)

/-- The members of `halfCrystalBasis` have norm one modulo the maximal ideal. -/
theorem halfPairing_halfCrystalBasis_self_sub_one_mem (b : Σ β, (𝒮).ClassIndex A β) :
    halfPairing χ hχ (halfCrystalBasis hgen A hA b) (halfCrystalBasis hgen A hA b) - 1 ∈
      maximalImage (K := K) A :=
  BosonSystem.apply_basis_self_sub_one_mem (S := 𝒮) _ _ _ _ _ _ b

/-- Different members of `halfCrystalBasis` are orthogonal modulo the maximal ideal. -/
theorem halfPairing_halfCrystalBasis_mem {b b' : Σ β, (𝒮).ClassIndex A β} (h : b ≠ b') :
    halfPairing χ hχ (halfCrystalBasis hgen A hA b) (halfCrystalBasis hgen A hA b') ∈
      maximalImage (K := K) A :=
  BosonSystem.apply_basis_mem_of_ne (S := 𝒮) _ _ _ _ _ _ (halfPairing_orthogonal hgen) h

variable {A}

include hA in
/-- **The form is integral on `L(∞)`.** -/
theorem halfPairing_mem_range {x y : H} (hx : x ∈ halfCrystalLattice hgen A)
    (hy : y ∈ halfCrystalLattice hgen A) :
    halfPairing χ hχ x y ∈ LinearMap.range (Algebra.linearMap A K) := by
  rw [← iSup_lattice_eq] at hx hy
  exact BosonSystem.apply_mem_range_of_mem_iSup (S := 𝒮)
    (fun i => inv_ne_zero (hgen i).ne_zero) hA (isContravariant_halfPairing (D := D) (q := q))
    (halfPairing_orthogonal hgen) (halfPairing_one_one (D := D) (q := q)) hx hy

include hA in
/-- The form maps `L(∞) × 𝔪 L(∞)` into the maximal ideal, so that it induces a form on
`L(∞) / 𝔪 L(∞)`. -/
theorem halfPairing_mem_maximalImage {x y : H} (hx : x ∈ halfCrystalLattice hgen A)
    (hy : y ∈ maximalIdeal A • halfCrystalLattice hgen A) :
    halfPairing χ hχ x y ∈ maximalImage (K := K) A := by
  rw [← iSup_lattice_eq] at hx hy
  exact BosonSystem.apply_mem_maximalImage_of_mem_iSup (S := 𝒮)
    (fun i => inv_ne_zero (hgen i).ne_zero) hA (isContravariant_halfPairing (D := D) (q := q))
    (halfPairing_orthogonal hgen) (halfPairing_one_one (D := D) (q := q)) hx hy

end Lattice

end TauCeti
