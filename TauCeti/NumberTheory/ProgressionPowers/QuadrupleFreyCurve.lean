/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import TauCeti.NumberTheory.ProgressionPowers.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frey curve of an equal-sum quadruple

Write $`t_r = n + r d`. For an equal-sum quadruple $`(j_1, i_1, i_2, j_2)`, with outer product
$`A = t_{j_1} t_{j_2}`, inner product $`B = t_{i_1} t_{i_2}` (both
{forward_lean (ns := TauCeti.ProgressionPowers.PrimitiveSolution)}`progressionPairProduct`) and
$`\kappa = j_1 j_2 - i_1 i_2`, the equal-sum condition $`i_1 + i_2 = j_1 + j_2` cancels the linear
terms of the two products, so

  $`A - B = \kappa d^2`.

The Frey curve of the quadruple is $`Y^2 = X(X^2 + 2 \kappa d X + \kappa A)` over $`\mathbb{Q}`. Its
discriminant and $`c_4` are

  $`\Delta = -64 \kappa^3 A^2 B`,  $`c_4 = 16 \kappa (4 \kappa d^2 - 3 A)`,

so it is elliptic when the four terms are nonzero and $`\kappa \ne 0`, in particular for an
equal-sum quadruple of a nontrivial primitive solution of $`\prod_i (n + i d) = y^\ell`. For such a
solution, at a prime $`p` at least the length and not dividing $`\kappa`, the exponent
$`\mathcal{l}` divides the valuation of $`\Delta` at $`p`.

## Main definitions

* {forward}`TauCeti.ProgressionPowers.quadrupleFreyCurve`: the curve
  $`Y^2 = X(X^2 + 2 \kappa d X + \kappa A)`.

## Main results

* {forward (full := TauCeti.ProgressionPowers.quadrupleFreyCurve_Δ)}`quadrupleFreyCurve_Δ`,
  {forward (full := TauCeti.ProgressionPowers.quadrupleFreyCurve_c₄)}`quadrupleFreyCurve_c₄`: the
  discriminant and $`c_4`.
* {forward (full := TauCeti.ProgressionPowers.PrimitiveSolution.isElliptic_quadrupleFreyCurve)}`PrimitiveSolution.isElliptic_quadrupleFreyCurve`:
  the Frey curve of an equal-sum quadruple of a primitive solution is elliptic.
* {forward (full := TauCeti.ProgressionPowers.padicValRat_quadrupleFreyCurve_Δ)}`padicValRat_quadrupleFreyCurve_Δ`:
  at an odd prime, when $`\Delta \ne 0`, $`v_p(\Delta) = 3 v_p(\kappa) + 2 v_p(A) + v_p(B)`.
* {forward (full := TauCeti.ProgressionPowers.dvd_padicValRat_quadrupleFreyCurve_Δ)}`dvd_padicValRat_quadrupleFreyCurve_Δ`:
  at a prime at least the length and prime to $`\kappa`, $`\mathcal{l}` divides the valuation of the
  discriminant.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §3.2, equations (11)–(13), and Lemma 3.4.
-/

public section

namespace TauCeti.ProgressionPowers

open WeierstrassCurve

variable (n d : ℤ) (j₁ i₁ i₂ j₂ : ℕ)

/-- The Frey curve $`Y^2 = X(X^2 + 2 \kappa d X + \kappa A)` over $`\mathbb{Q}` of the quadruple
$`(j_1, i_1, i_2, j_2)`, where $`\kappa = j_1 j_2 - i_1 i_2` and $`A = t_{j_1} t_{j_2}` is the
product of the outer terms. -/
def quadrupleFreyCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ)
  a₃ := 0
  a₄ := ((quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂ : ℤ) : ℚ)
  a₆ := 0

@[simp] theorem quadrupleFreyCurve_a₁ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₁ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₂ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₂ =
    ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ) := (rfl)

@[simp] theorem quadrupleFreyCurve_a₃ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₃ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₄ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₄ =
    ((quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂ : ℤ) : ℚ) := (rfl)

@[simp] theorem quadrupleFreyCurve_a₆ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₆ = 0 := (rfl)

variable {n d j₁ i₁ i₂ j₂}

/-- *The discriminant of the Frey curve of an equal-sum quadruple is $`-64 \kappa^3 A^2 B`.* -/
theorem quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      ((-64 * quadrupleKappa j₁ i₁ i₂ j₂ ^ 3 * progressionPairProduct n d j₁ j₂ ^ 2 *
          progressionPairProduct n d i₁ i₂ : ℤ) : ℚ) := by
  have key := progressionPairProduct_sub_progressionPairProduct (n := n) (d := d) hs
  rw [Δ, b₂, b₄, b₆, b₈]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄, quadrupleFreyCurve_a₆]
  push_cast
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  linear_combination
    (-64 * (quadrupleKappa j₁ i₁ i₂ j₂ : ℚ) ^ 3 * (progressionPairProduct n d j₁ j₂ : ℚ) ^ 2) * key'

/-- The {name}`c₄` of the Frey curve of a quadruple is $`16 \kappa (4 \kappa d^2 - 3 A)`. -/
theorem quadrupleFreyCurve_c₄ :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).c₄ =
      ((16 * quadrupleKappa j₁ i₁ i₂ j₂ * (4 * quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 -
          3 * progressionPairProduct n d j₁ j₂) : ℤ) : ℚ) := by
  rw [c₄, b₂, b₄]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄]
  push_cast
  ring

/-- *The Frey curve of an equal-sum quadruple with nonzero outer and inner products and
$`\kappa \ne 0` is elliptic.* -/
theorem isElliptic_quadrupleFreyCurve (hs : i₁ + i₂ = j₁ + j₂)
    (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ≠ 0) (hA : progressionPairProduct n d j₁ j₂ ≠ 0)
    (hB : progressionPairProduct n d i₁ i₂ ≠ 0) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  rw [isElliptic_iff, quadrupleFreyCurve_Δ hs, isUnit_iff_ne_zero, Int.cast_ne_zero]
  simp [hκ, hA, hB]

variable {k ℓ : ℕ} {y : ℤ}

/-- *The Frey curve of an equal-sum quadruple of a primitive solution is elliptic.* -/
theorem PrimitiveSolution.isElliptic_quadrupleFreyCurve (hS : PrimitiveSolution n d k y ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  obtain ⟨hj₁, hi₁, hi₂, hj₂, -⟩ := (mem_equalSumQuadruples ..).mp hm
  exact ProgressionPowers.isElliptic_quadrupleFreyCurve (add_eq_of_mem_equalSumQuadruples hm)
    (quadrupleKappa_ne_zero hm) (hS.progressionPairProduct_ne_zero hj₁ hj₂)
    (hS.progressionPairProduct_ne_zero hi₁ hi₂)

/-! ### Valuations of the discriminant -/

/-- At an odd prime, when the discriminant of the Frey curve of an equal-sum quadruple is nonzero,
its valuation is $`3 v_p(\kappa) + 2 v_p(A) + v_p(B)`. -/
theorem padicValRat_quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hΔ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ ≠ 0) :
    padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      3 * padicValInt p (quadrupleKappa j₁ i₁ i₂ j₂) +
        2 * padicValInt p (progressionPairProduct n d j₁ j₂) +
        padicValInt p (progressionPairProduct n d i₁ i₂) := by
  rw [quadrupleFreyCurve_Δ hs] at hΔ ⊢
  generalize progressionPairProduct n d j₁ j₂ = a at hΔ ⊢
  generalize progressionPairProduct n d i₁ i₂ = b at hΔ ⊢
  generalize quadrupleKappa j₁ i₁ i₂ j₂ = κ at hΔ ⊢
  have hκ : κ ≠ 0 := by rintro rfl; simp at hΔ
  have ha : a ≠ 0 := by rintro rfl; simp at hΔ
  have hb : b ≠ 0 := by rintro rfl; simp at hΔ
  have h64 : padicValRat p 64 = 0 := by
    rw [show (64 : ℚ) = 2 ^ 6 by norm_num]
    exact_mod_cast padicValRat.prime_pow_eq_zero Nat.prime_two hp2 _
  push_cast
  simp [padicValRat.mul, h64, hκ, ha, hb]

/-- *At a prime at least the length and prime to $`\kappa`, the exponent of a primitive progression
power divides the valuation of the discriminant of the Frey curve of each equal-sum
quadruple.* -/
theorem dvd_padicValRat_quadrupleFreyCurve_Δ (hgcd : n.gcd d = 1)
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) {p : ℕ} (hp : p.Prime) (hk : k ≤ p)
    (hκ : ¬ (p : ℤ) ∣ quadrupleKappa j₁ i₁ i₂ j₂) :
    (ℓ : ℤ) ∣ padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ := by
  have := Fact.mk hp
  obtain ⟨hj₁, hi₁, hi₂, hj₂, hji, hii, hij, -⟩ := (mem_equalSumQuadruples ..).mp hm
  rcases eq_or_ne (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ 0 with h0 | h0
  · simp [h0]
  rw [padicValRat_quadrupleFreyCurve_Δ (add_eq_of_mem_equalSumQuadruples hm) (by omega) h0,
    padicValInt.eq_zero_of_not_dvd hκ, Nat.cast_zero, mul_zero, zero_add]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
    (dvd_padicValInt_progressionPairProduct hgcd hprod hp hk hj₁ hj₂)) _)
    (Int.natCast_dvd_natCast.mpr
      (dvd_padicValInt_progressionPairProduct hgcd hprod hp hk hi₁ hi₂))

end TauCeti.ProgressionPowers
