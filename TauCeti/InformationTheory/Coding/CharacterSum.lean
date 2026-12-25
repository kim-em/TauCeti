/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.InformationTheory.Coding.EuclideanDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Character sums over linear codes

Let $`\psi` be a primitive additive character of a finite commutative ring $`R`, with values in a
domain. For a linear code $`C \le \iota \to R`, the character $`c \mapsto \psi(c \cdot y)` of $`C`
is trivial exactly when $`y` lies in the Euclidean dual of $`C`, so

  $`\sum_{c \in C} \psi(c \cdot y) = \begin{cases} \#C & \text{if } y \in C^\perp \\ 0 & \text{otherwise} \end{cases}`.

Summing this orthogonality relation against an arbitrary function $`f` on words gives the Poisson
summation formula for the finite Fourier transform
$`\mathcal{F} f(x) = \sum_{y} \psi(x \cdot y) \bullet f(y)`:

  $`\sum_{c \in C} \mathcal{F} f(c) = \#C \bullet \sum_{y \in C^\perp} f(y)`.

This is the analytic input of the MacWilliams identity; it is stated for an arbitrary $`f` with
values in a module over the target of $`\psi` so that it applies to polynomial-valued weight
monomials. Every finite field carries a primitive character with values in a field of characteristic
zero ({name}`AddChar.FiniteField.primitiveChar`), and so does every {forward_lean}`ZMod m`
({name}`AddChar.primitiveZModChar`).

## Main statements

* {forward}`Submodule.sum_addChar_dotProduct`: the orthogonality relation for a code and its dual.
* {forward}`Submodule.sum_sum_addChar_dotProduct_smul`: the Poisson summation formula.
* {forward}`AddChar.sum_apply_dotProduct`: the orthogonality relation for the full space
  $`\iota \to R`.
* {forward}`AddChar.pi_single_eq_sum_dotProduct`: finite Fourier inversion for the point masses on
  $`\iota \to R`.
* {forward}`AddChar.orthonormal_dotProduct`: for a complex-valued primitive $`\psi`, the normalised
  Fourier vectors $`\zeta \mapsto \psi(-(x \cdot \zeta)) / \sqrt{\#R^{\#\iota}}`,
  $`x : \iota \to R`, are orthonormal in $`\operatorname{EuclideanSpace}(\mathbb{C}, \iota \to R)`.

## References

F. J. MacWilliams and N. J. A. Sloane, _The Theory of Error-Correcting Codes_, North-Holland
(1977), Chapter 5, §2, Lemmas 2 and 11; W. C. Huffman and V. Pless, *Fundamentals of
Error-Correcting Codes*, Cambridge University Press (2003), §7.2.

## Provenance

{forward}`AddChar.orthonormal_dotProduct` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), file [src/New/Spanning/SecondMoment/PositiveType.lean][PositiveType],
declaration the source's orthonormality lemma for additive characters divided by a square root. Here
it is stated for a primitive character of any finite commutative ring.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PositiveType]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean
-/

public section

open Finset

namespace Submodule

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] [IsDomain S]
  {ψ : AddChar R S} {C : Submodule R (ι → R)}

/-- The orthogonality relation for a linear code and its Euclidean dual: summing a primitive
additive character over the values $`c \cdot y`, $`c \in C`, gives {forward_lean}`#C` when {lean}`y`
is dual to {lean}`C` and zero otherwise. -/
theorem sum_addChar_dotProduct [Fintype C] [DecidablePred (· ∈ euclideanDual C)]
    (hψ : ψ.IsPrimitive) (y : ι → R) :
    ∑ c : C, ψ ((c : ι → R) ⬝ᵥ y) = if y ∈ euclideanDual C then (Fintype.card C : S) else 0 := by
  split_ifs with hy
  · simp [mem_euclideanDual.mp hy _ (Subtype.prop _)]
  · obtain ⟨x, hx, hxy⟩ : ∃ x ∈ C, x ⬝ᵥ y ≠ 0 := by simpa using hy
    -- The character `c ↦ ψ (c ⬝ᵥ y)` of the finite group `C` is nontrivial.
    let φ : AddChar C S := ψ.compAddMonoidHom
      { toFun := fun c ↦ (c : ι → R) ⬝ᵥ y
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_dotProduct] }
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ hxy)
    refine AddChar.sum_eq_zero_of_ne_one (ψ := φ)
      (AddChar.ne_one_iff.mpr ⟨⟨t • x, C.smul_mem t hx⟩, ?_⟩)
    simpa [φ, smul_dotProduct, mul_comm] using ht

/-- The Poisson summation formula for a linear code: the finite Fourier transform
$`\mathcal{F} f(x) = \sum_{y} \psi(x \cdot y) \bullet f(y)` of a function on words, summed over the
code {lean}`C`, is {forward_lean}`#C` times the sum of {lean}`f` over the Euclidean dual of
{lean}`C`. -/
theorem sum_sum_addChar_dotProduct_smul [DecidableEq ι] [Fintype R] [Fintype C]
    [Fintype (euclideanDual C)] {M : Type*} [AddCommMonoid M] [Module S M] (hψ : ψ.IsPrimitive)
    (f : (ι → R) → M) :
    ∑ c : C, ∑ y, ψ ((c : ι → R) ⬝ᵥ y) • f y =
      Fintype.card C • ∑ y : euclideanDual C, f (y : ι → R) := by
  classical
  rw [sum_comm]
  simp_rw [← sum_smul, sum_addChar_dotProduct hψ, ite_smul, zero_smul, Nat.cast_smul_eq_nsmul]
  rw [← sum_filter, sum_subtype _ fun y ↦ by rw [mem_filter, and_iff_right (mem_univ y)],
    smul_sum]

end Submodule

namespace AddChar

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype R] [DecidableEq R]
  [CommRing S] [IsDomain S] {ψ : AddChar R S}

/-- The orthogonality relation for the full space $`\iota \to R`: summing a primitive additive
character over the values $`v \cdot z`, $`z : \iota \to R`, gives {forward_lean}`#R ^ #ι` when
$`v = 0` and zero otherwise. This is the case of the full code in
{name}`Submodule.sum_addChar_dotProduct`.
-/
theorem sum_apply_dotProduct (hψ : ψ.IsPrimitive) (v : ι → R) :
    ∑ z : ι → R, ψ (v ⬝ᵥ z) = if v = 0 then (Fintype.card R : S) ^ Fintype.card ι else 0 := by
  classical
  have h := Submodule.sum_addChar_dotProduct (C := ⊤) hψ v
  simp only [Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at h
  simp_rw [dotProduct_comm v]
  rw [← (Equiv.subtypeUnivEquiv (p := (· ∈ (⊤ : Submodule R (ι → R))))
    fun _ ↦ Submodule.mem_top).sum_comp]
  simp only [Equiv.subtypeUnivEquiv_apply]
  rw [h]
  simp

omit [DecidableEq R] in
/-- *Finite Fourier inversion.* For a primitive additive character {lean}`ψ` of a finite ring
{lean}`R` with values in a field of characteristic zero, the point mass at $`a : \iota \to R` is
$`y \mapsto \sum_{b} \#(\iota \to R)^{-1} \, \psi(-(a \cdot b)) \, \psi(y \cdot b)`. -/
theorem pi_single_eq_sum_dotProduct {K : Type*} [Field K] [CharZero K] [DecidableEq (ι → R)]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) (a y : ι → R) :
    (Pi.single a 1 : (ι → R) → K) y =
      ∑ b : ι → R, (Fintype.card (ι → R) : K)⁻¹ * ψ (-(a ⬝ᵥ b)) * ψ (y ⬝ᵥ b) := by
  classical
  simp_rw [mul_assoc, ← Finset.mul_sum, ← map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct,
    sum_apply_dotProduct hψ, Pi.single_apply, sub_eq_zero]
  split_ifs <;> simp_all

omit [DecidableEq R] in
/-- For a primitive additive character {lean}`ψ` of a finite ring {lean}`R` with complex values, the
functions $`\zeta \mapsto \psi(-(x \cdot \zeta)) / \sqrt{\#R^{\#\iota}}`, one for each
$`x : \iota \to R`, are orthonormal: they are the Fourier transforms of the point masses. -/
theorem orthonormal_dotProduct {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) :
    Orthonormal ℂ fun x : ι → R ↦ (WithLp.toLp 2 fun ζ : ι → R ↦
      ψ (-(x ⬝ᵥ ζ)) / √((Fintype.card R : ℝ) ^ Fintype.card ι) : EuclideanSpace ℂ (ι → R)) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  have h_mul (ζ : ι → R) :
      ψ (-(y ⬝ᵥ ζ)) * starRingEnd ℂ (ψ (-(x ⬝ᵥ ζ))) = ψ ((x - y) ⬝ᵥ ζ) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_dotProduct, neg_neg,
      neg_add_eq_sub]
  -- The character sum is `#R ^ #ι` for `x = y` and `0` otherwise.
  have h_sum : ∑ ζ : ι → R, ψ (-(y ⬝ᵥ ζ)) * starRingEnd ℂ (ψ (-(x ⬝ᵥ ζ))) =
      if x = y then (Fintype.card R : ℂ) ^ Fintype.card ι else 0 := by
    simp only [h_mul, sum_apply_dotProduct hψ, sub_eq_zero]
  have hq : (0 : ℝ) < (Fintype.card R : ℝ) ^ Fintype.card ι := by positivity
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, ← sum_div, h_sum]
  split_ifs
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq.le, Complex.ofReal_pow,
      Complex.ofReal_natCast, div_self (by exact_mod_cast hq.ne')]
  · simp

end AddChar
