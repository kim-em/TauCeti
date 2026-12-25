/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.PolynomialExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Ribet's polynomial

Let $`R` be a commutative ring, $`L` a commutative $`R`-algebra, $`\Lambda` an $`R`-algebra and
$`\rho` from $`\Lambda` to $`\operatorname{Matrix}(\sigma, \sigma, L)`, an $`R`-algebra homomorphism
such that $`\Lambda` is spanned over $`R` by elements $`w` for which the characteristic polynomial
of $`\rho w` has all coefficients in the image of $`R`. Let $`\mathfrak{a}` be a two-sided ideal of
$`\Lambda` containing the kernel of $`\rho`, $`y : N \to \Lambda` a finite family spanning the left
ideal $`I`, $`\rho_0 \in \Lambda`, and $`B` a square matrix over $`\Lambda` whose rows are tied to
$`y` modulo $`\mathfrak{a}` and $`I \rho_0`: $`(B *_v y)(i) \in \mathfrak{a} + I \rho_0` for every
$`i`.

{forward}`AlgHom.exists_ribet_polynomial` produces a polynomial $`P \in R[X]` whose constant term is
the determinant of the block matrix $`(\rho (B i j))_{i,j}` and such that
$`z \cdot P(\rho_0) \in \mathfrak{a}` for every $`z \in I`; moreover the traces
$`tr(\rho, \rho_1 \cdot P(\rho_0))` lie in the image of $`R`, and if $`\rho z` is the scalar
$`\delta \in R` for some $`z \in I`, then $`\delta \cdot tr(\rho, \rho_1 \cdot P(\rho_0))` is the
trace of the image of an element of $`\mathfrak{a}`. This is the polynomial of Ribet's method for
constructing congruences between Galois representations, where $`\Lambda` is a group algebra and
$`\mathfrak{a}` an ideal of elements whose traces lie in a prescribed module.

## Implementation notes

Writing $`(B *_v y)(i) = a(i) + (B_1 *_v y)(i) \cdot \rho_0` with $`a i \in \mathfrak{a}`, the
matrix $`B - X \cdot B_1` over the polynomial ring $`\Lambda[X]`, with $`X` central, kills $`y`
modulo $`\mathfrak{a}` when $`\Lambda[X]` acts on $`\Lambda` by left multiplication on the
coefficients and right multiplication by $`\rho_0` on $`X`. Amitsur's theorem over the base ring
$`R[X]` ({name}`AlgHom.charpoly_coeff_mem_range_of_span`) and its block form
({name}`AlgHom.charpoly_comp_map_coeff_mem_range`) show that the block matrix of $`B - X \cdot B_1`
has characteristic polynomial over $`R[X]`, so the Cayley–Hamilton theorem
({name}`AlgHom.exists_mul_eq_smul_one_of_charpoly_coeff_mem_range`) gives a matrix $`V` over
$`\Lambda[X]` and $`P \in R[X]`, the determinant of that block matrix, with
$`V \cdot (B - X \cdot B_1) = P` up to the kernel of $`\rho`. Applied to $`y`, this gives
$`y(i) \cdot P(\rho_0) \in \mathfrak{a}`, and at $`X = 0` the determinant is that of the block
matrix of $`B`.

## References

* K. A. Ribet, _A modular construction of unramified p-extensions of $`\mathbb{Q}(\mu_p)`_, Invent.
  Math. *34* (1976), 151–162.
* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque *324* (2009), Chapter 1.
* S. A. Amitsur, _On the characteristic polynomial of a sum of matrices_, Linear and Multilinear
  Algebra *8* (1980), no. 3, 177–182.

## Provenance

The statement and the route through the polynomial ring $`\Lambda[X]` follow the source's theorem on
Ribet's polynomial (file
[src/New/Congruences/FirstOrder/RibetMethod.lean](https://github.com/lsernau/grh-lean/blob/main/src/New/Congruences/FirstOrder/RibetMethod.lean))
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial Matrix TauCeti

namespace AlgHom

variable {R L Λ σ N : Type*} [CommRing R] [CommRing L] [Algebra R L] [Fintype σ] [DecidableEq σ]
  [Fintype N]

section Ribet

variable [Ring Λ] [Algebra R Λ] [DecidableEq N]

attribute [local instance] Polynomial.algebra

/-- The core of Ribet's polynomial: if
$`(B *_v y)(i) - (B_1 *_v y)(i) \cdot \rho_0 \in \mathfrak{a}` for every $`i`, some $`P \in R[X]`
has constant term the determinant of the block matrix of {lean}`B` and
$`y(i) \cdot P(\rho_0) \in \mathfrak{a}` for every $`i`. -/
private theorem exists_polynomial_of_mulVec_sub_mem (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range)
    (𝔞 : TwoSidedIdeal Λ) (h𝔞 : ∀ w, ρ w = 0 → w ∈ 𝔞) (y : N → Λ) (ρ₀ : Λ)
    (B B₁ : Matrix N N Λ) (hB : ∀ i, (B *ᵥ y) i - (B₁ *ᵥ y) i * ρ₀ ∈ 𝔞) :
    ∃ P : R[X], algebraMap R L (P.eval 0) = (Matrix.comp N N σ σ L (B.map ρ)).det ∧
      ∀ i, y i * aeval ρ₀ P ∈ 𝔞 := by
  let ρX := polyToMatrix ρ
  let BX : Matrix N N Λ[X] := of fun i j ↦ C (B i j) - X * C (B₁ i j)
  let φX : Matrix N N Λ[X] →ₐ[R[X]] Matrix (N × σ) (N × σ) L[X] :=
    (Matrix.compAlgEquiv N σ L[X] R[X]).toAlgHom.comp ρX.mapMatrix
  obtain ⟨V, F, hdet, hVB, -⟩ := exists_mul_eq_smul_one_of_charpoly_coeff_mem_range φX
    (charpoly_comp_map_coeff_mem_range ρX (charpoly_polyToMatrix_coeff_mem_range ρ hρ) BX)
  refine ⟨F, ?_, fun i ↦ ?_⟩
  · -- At `X = 0` the block matrix of `B - X • B₁` is that of `B`.
    have h0 : (evalRingHom 0).mapMatrix (φX BX) = Matrix.comp N N σ σ L (B.map ρ) := by
      ext ⟨i, s⟩ ⟨j, t⟩
      simp [φX, BX, ρX, ← coeff_zero_eq_eval_zero, coeff_polyToMatrix_apply, -map_sub,
        -map_mul]
    rw [← h0, ← RingHom.map_det, hdet]
    simp [Polynomial.algebraMap_def, ← coeff_zero_eq_eval_zero, coeff_zero_eq_aeval_zero']
  · -- `V * BX` differs from the scalar `F` by a matrix whose coefficients lie in `ker ρ ⊆ 𝔞`.
    let K := V * BX - algebraMap R[X] (Matrix N N Λ[X]) F
    have hK : ∀ i j k, (K i j).coeff k ∈ 𝔞 := by
      have hφK : φX K = 0 := by
        simp [K, hVB, Algebra.algebraMap_eq_smul_one]
      intro i j k
      refine h𝔞 _ (Matrix.ext fun s t ↦ ?_)
      have := congrArg (fun M : Matrix (N × σ) (N × σ) L[X] ↦ (M (i, s) (j, t)).coeff k) hφK
      simpa [φX, ρX, coeff_polyToMatrix_apply] using this
    have hBX : ∀ i, matrixPolynomialMulRightAction R ρ₀ BX y i ∈ 𝔞 := fun i ↦ by
      convert hB i using 1
      simp [matrixPolynomialMulRightAction_apply, BX, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have hVBX : matrixPolynomialMulRightAction R ρ₀ (V * BX) y i ∈ 𝔞 := by
      rw [map_mul, mul_apply_eq_comp, matrixPolynomialMulRightAction_apply]
      exact sum_mem fun j _ ↦ 𝔞.polynomialMulRightAction_mem ρ₀ _ (hBX j)
    have hKy : matrixPolynomialMulRightAction R ρ₀ K y i ∈ 𝔞 := by
      rw [matrixPolynomialMulRightAction_apply]
      exact sum_mem fun j _ ↦ 𝔞.polynomialMulRightAction_mem_of_coeff_mem ρ₀ (hK i j) _
    have hsub : V * BX - K = algebraMap R[X] (Matrix N N Λ[X]) F := sub_sub_cancel _ _
    have h : matrixPolynomialMulRightAction R ρ₀ (V * BX - K) y i ∈ 𝔞 := by
      simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using 𝔞.sub_mem hVBX hKy
    simpa only [hsub, matrixPolynomialMulRightAction_algebraMap] using h

/-- *Ribet's polynomial.* Let {lean}`ρ : Λ →ₐ[R] Matrix σ σ L` be an {lean}`R`-algebra homomorphism
such that {lean}`Λ` is spanned over {lean}`R` by elements $`w` for which the characteristic
polynomial of $`\rho w` has all coefficients in the image of {lean}`R`. Let {lean}`𝔞` be a two-sided
ideal of {lean}`Λ` containing the kernel of {lean}`ρ`, $`y : N \to \Lambda` with left span $`I`,
$`\rho_0 \in \Lambda`, and {lean}`B` a square matrix over {lean}`Λ` with
$`(B *_v y)(i) \in \mathfrak{a} + I \rho_0` for every $`i`. Then some $`P \in R[X]` satisfies:

* its constant term is the determinant of the block matrix $`(\rho (B i j))_{i,j}`;
* $`z \cdot P(\rho_0) \in \mathfrak{a}` for every $`z \in I`;
* $`tr(\rho, \rho_1 \cdot P(\rho_0))` lies in the image of {lean}`R` for every
  $`\rho_1 \in \Lambda`;
* if $`\rho z` is the scalar $`\delta \in R` for some $`z \in I`, then for every
  $`\rho_1 \in \Lambda`, $`\delta \cdot tr(\rho, \rho_1 \cdot P(\rho_0))` is the trace of $`\rho a`
  for some $`a \in \mathfrak{a}`. -/
theorem exists_ribet_polynomial (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ : Submodule.span R {w : Λ | ∀ k, (ρ w).charpoly.coeff k ∈ (algebraMap R L).range} = ⊤)
    (𝔞 : TwoSidedIdeal Λ) (h𝔞 : ∀ w, ρ w = 0 → w ∈ 𝔞) (y : N → Λ) (ρ₀ : Λ) (B : Matrix N N Λ)
    (hB : ∀ i, ∃ a ∈ 𝔞, ∃ z ∈ Submodule.span Λ (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ P : R[X], algebraMap R L (P.eval 0) = (Matrix.comp N N σ σ L (B.map ρ)).det ∧
      (∀ z ∈ Submodule.span Λ (Set.range y), z * aeval ρ₀ P ∈ 𝔞) ∧
      (∀ ρ₁ : Λ, (ρ (ρ₁ * aeval ρ₀ P)).trace ∈ (algebraMap R L).range) ∧
      ∀ (ρ₁ : Λ) (δ : R), (∃ z ∈ Submodule.span Λ (Set.range y), ρ z = algebraMap R _ δ) →
        ∃ a ∈ 𝔞, algebraMap R L δ * (ρ (ρ₁ * aeval ρ₀ P)).trace = (ρ a).trace := by
  have hall : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range :=
    charpoly_coeff_mem_range_of_span ρ hρ fun _ hw ↦ hw
  -- Write `(B *ᵥ y) i = a i + (B₁ *ᵥ y) i * ρ₀` with `a i ∈ 𝔞`.
  choose a ha z hz hBz using hB
  choose B₁ hB₁ using fun i ↦ (Submodule.mem_span_range_iff_exists_fun Λ).1 (hz i)
  obtain ⟨P, hP0, hPy⟩ := exists_polynomial_of_mulVec_sub_mem ρ hall 𝔞 h𝔞 y ρ₀ B (of B₁)
    fun i ↦ by
      have h : (of B₁ *ᵥ y) i = z i := by simp [mulVec, dotProduct, ← hB₁]
      rw [h, hBz, add_sub_cancel_right]
      exact ha i
  have hPI : ∀ z ∈ Submodule.span Λ (Set.range y), z * aeval ρ₀ P ∈ 𝔞 := by
    intro z hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 hz
    simpa [Finset.sum_mul, mul_assoc] using sum_mem fun j _ ↦ 𝔞.mul_mem_left (c j) _ (hPy j)
  refine ⟨P, hP0, hPI, fun ρ₁ ↦ ?_, fun ρ₁ δ ⟨z, hzI, hzδ⟩ ↦ ⟨ρ₁ * (z * aeval ρ₀ P),
    𝔞.mul_mem_left _ _ (hPI z hzI), ?_⟩⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [Matrix.trace]
    · rw [trace_eq_neg_charpoly_coeff]
      exact neg_mem (hall _ _)
  · simp only [map_mul, hzδ]
    simp [Algebra.algebraMap_eq_smul_one]

end Ribet

end AlgHom
