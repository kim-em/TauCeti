/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.SquareFunction
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# Rademacher sums in a C⋆-algebra: orthogonality and the fourth moment

This file proves two estimates for sums of C⋆-algebra elements weighted by Rademacher signs
$`\varepsilon : \iota \to \mathbb{Z}^x`, the expectation $`\mathbb{E}` being the average over the
finite sign cube.

*Orthogonality.* For any function $`\Phi` on the sign cube with values in a C⋆-algebra, its
Rademacher coefficients $`y_k = \mathbb{E} \varepsilon_k \Phi(\varepsilon)` satisfy

$`\sum_k y_k^\star y_k \le \mathbb{E}\, \Phi^\star \Phi` and
$`\sum_k y_k y_k^\star \le \mathbb{E}\, \Phi \Phi^\star`,

hence $`\|\operatorname{columnSquare}(\operatorname{rademacherCoeff}(\mathbb{R}, \Phi))\| \le C` and
$`\|\operatorname{rowSquare}(\operatorname{rademacherCoeff}(\mathbb{R}, \Phi))\| \le C` whenever
$`\|\Phi \varepsilon\| \le C` for all $`\varepsilon`. Indeed $`\Phi - \sum_k \varepsilon_k y_k` has
no Rademacher coefficients, so $`\mathbb{E}\, \Phi^\star \Phi` is $`\sum_k y_k^\star y_k` plus the
positive element
$`\mathbb{E}\, (\Phi - \sum_k \varepsilon_k y_k)^\star (\Phi - \sum_k \varepsilon_k y_k)`.

*The fourth moment.* For a finite family $`x` in a non-unital ring write
$`S(\varepsilon) = \sum_i \varepsilon_i x_i`. Summing the fourth power over the sign cube keeps
exactly the index patterns that match in pairs, giving the unnormalized sum identity
$`\sum_{\varepsilon} S(\varepsilon)^4 = |\iota \to \mathbb{Z}^\times| \cdot (A + B + C - 2 \cdot D)`
({name}`TauCeti.sum_sum_units_smul_mul_self_mul_mul_self` in the Signs file of the RademacherSum
directory) with

* $`A = (\sum_i x_i^2)^2`,
* $`B = \sum_i x_i (\sum_j x_j^2) x_i`,
* $`C = \sum_i \sum_j x_i x_j x_i x_j`,
* $`D = \sum_i x_i^4`.

The coefficients need not commute, so $`A`, $`B` and $`C` differ in general. When the $`x_i` are
self-adjoint elements of a C⋆-algebra, dividing by $`|\iota \to \mathbb{Z}^x|` yields the
expectation identity $`\mathbb{E} S^4 = A + B + C - 2 D` with $`D \ge 0` and
$`\mathbb{E} S^4 \ge 0`, so $`\|\mathbb{E} S^4\| \le \|A + B + C\|`. Each of $`\|A\|` and $`\|B\|`
is at most $`\|\sum_i x_i^2\|^2`, and the Cauchy–Schwarz bound for finite sums, applied to the
family $`x_i x_j` indexed by pairs, gives $`\|C\| \le \|B\|`. Hence

$`\|\mathbb{E}\, S^4\| \le 3 \|\sum_i x_i^2\|^2`.

The constant $`3` cannot be lowered: for $`n` scalar coefficients equal to $`1`,
$`\mathbb{E} S^4 = 3 n^2 - 2 n` while $`\|\sum_i x_i^2\|^2 = n^2`.

Together these are the C⋆-algebraic estimates behind the noncommutative Khintchine inequality in
the trace class with the constant $`3^{-1/2}`: one truncates $`S` at a level where the fourth moment
controls the discarded part, and orthogonality bounds the row and column norms of what the
truncation changes.

## Main declarations

* {forward}`TauCeti.sum_star_mul_le_card_inv_smul_sum_star_mul` and
  {forward}`TauCeti.sum_mul_star_le_card_inv_smul_sum_mul_star`: orthogonality of the Rademacher
  coefficients, in column and row form.
* {forward}`TauCeti.norm_sum_star_mul_le_of_norm_le` and
  {forward}`TauCeti.norm_sum_mul_star_le_of_norm_le`: their norm forms,
  $`\|\sum_k y_k^\star y_k\| \le r^2` and $`\|\sum_k y_k y_k^\star\| \le r^2` when
  $`\|\Phi \varepsilon\| \le r` for every $`\varepsilon`.
* {forward}`TauCeti.norm_columnSquare_rademacherCoeff_le` and
  {forward}`TauCeti.norm_rowSquare_rademacherCoeff_le`: Bessel square-function bounds
  $`\|\operatorname{columnSquare}(\operatorname{rademacherCoeff}(\mathbb{R}, \Phi))\| \le C` and
  $`\|\operatorname{rowSquare}(\operatorname{rademacherCoeff}(\mathbb{R}, \Phi))\| \le C`.
* {forward}`TauCeti.norm_card_inv_smul_sum_sum_units_smul_mul_self_mul_mul_self_le`: for
  self-adjoint coefficients in a non-unital C⋆-algebra,
  $`\|\mathbb{E}\, S^4\| \le 3 \|\sum_i x_i^2\|^2`.

## References

* G. Pisier, _Grothendieck's theorem, past and present_, Bull. Amer. Math. Soc. 49 (2012), §9:
  the orthogonality (9.11) in the proof of Theorem 9.1, and Lemma 9.2 for the fourth moment,
  which it credits to G. Pisier, _Grothendieck's theorem for noncommutative C⋆-algebras_,
  J. Funct. Anal. 29 (1978), and U. Haagerup, *The Grothendieck inequality for bilinear forms on
  C⋆-algebras*, Adv. Math. 56 (1985).
* U. Haagerup and M. Musat, *On the best constants in noncommutative Khintchine-type
  inequalities*, J. Funct. Anal. 250 (2007), §2.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [DecidableEq ι] in
/-- For self-adjoint $`x_i` with $`T = \sum_i x_i^2`, the three pairing terms of the fourth moment
satisfy $`\|T^2 + \sum_i x_i T x_i + \sum_i \sum_j x_i x_j x_i x_j\| \le 3 \|T\|^2`. -/
private theorem norm_pairing_add_le {x : ι → A} (hx : ∀ i, IsSelfAdjoint (x i)) :
    ‖(∑ i, x i * x i) * (∑ i, x i * x i) + ∑ i, x i * (∑ j, x j * x j) * x i +
        ∑ i, ∑ j, x i * x j * (x i * x j)‖ ≤ 3 * ‖∑ i, x i * x i‖ ^ 2 := by
  set T := ∑ i, x i * x i
  set B := ∑ i, x i * T * x i
  have hT0 : 0 ≤ T := sum_nonneg fun i _ ↦ by
    simpa [(hx i).star_eq] using star_mul_self_nonneg (x i)
  -- `0 ≤ B ≤ ‖T‖ T`, so `‖B‖ ≤ ‖T‖²`.
  have hB0 : 0 ≤ B := sum_nonneg fun i _ ↦ by
    simpa [(hx i).star_eq] using star_left_conjugate_nonneg hT0 (x i)
  have hB : ‖B‖ ≤ ‖T‖ ^ 2 := by
    have hle : B ≤ ‖T‖ • T := by
      rw [smul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      simpa [(hx i).star_eq] using CStarAlgebra.star_left_conjugate_le_norm_smul (x i) T
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hB0).trans_eq ?_
    rw [norm_smul, norm_norm, sq]
  -- Cauchy–Schwarz for the family `xᵢ xⱼ`, whose row and column squares are both `B`.
  have hC : ‖∑ i, ∑ j, x i * x j * (x i * x j)‖ ≤ ‖B‖ := by
    have hrow : ∑ p : ι × ι, x p.1 * x p.2 * star (x p.1 * x p.2) = B := by
      simp [Fintype.sum_prod_type, star_mul, (hx _).star_eq, B, T, mul_sum, sum_mul, mul_assoc]
    have hcol : ∑ p : ι × ι, star (x p.1 * x p.2) * (x p.1 * x p.2) = B := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [star_mul, (hx _).star_eq, B, T, mul_sum, sum_mul, mul_assoc]
    have h := norm_sum_mul_sq_le univ (fun p : ι × ι ↦ x p.1 * x p.2) fun p ↦ x p.1 * x p.2
    rw [hrow, hcol, Fintype.sum_prod_type, ← sq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  calc _ ≤ ‖T‖ * ‖T‖ + ‖T‖ ^ 2 + ‖T‖ ^ 2 := by
        grw [norm_add₃_le, norm_mul_le, hC, hB]
    _ = 3 * ‖T‖ ^ 2 := by ring

/-- The fourth-moment estimate for Rademacher sums with self-adjoint coefficients in a C⋆-algebra:
$`\|\mathbb{E}\, (\sum_i \varepsilon_i x_i)^4\| \le 3 \|\sum_i x_i^2\|^2`, the expectation being the
average over the sign cube. -/
theorem norm_card_inv_smul_sum_sum_units_smul_mul_self_mul_mul_self_le {x : ι → A}
    (hx : ∀ i, IsSelfAdjoint (x i)) :
    ‖(Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε : ι → ℤˣ,
        (∑ i, ε i • x i) * (∑ i, ε i • x i) * ((∑ i, ε i • x i) * (∑ i, ε i • x i))‖ ≤
      3 * ‖∑ i, x i * x i‖ ^ 2 := by
  -- `0 ≤ 𝔼 S⁴ = A + B + C - 2 D ≤ A + B + C`, since `S` and `D` are self-adjoint.
  have hD0 : 0 ≤ ∑ i, x i * x i * (x i * x i) := sum_nonneg fun i _ ↦ by
    simpa [star_mul, (hx i).star_eq] using star_mul_self_nonneg (x i * x i)
  have hE0 : 0 ≤ ∑ ε : ι → ℤˣ,
      (∑ i, ε i • x i) * (∑ i, ε i • x i) * ((∑ i, ε i • x i) * (∑ i, ε i • x i)) := by
    refine sum_nonneg fun ε _ ↦ ?_
    have hS : star (∑ i, ε i • x i) = ∑ i, ε i • x i := by
      simp [star_sum, Units.smul_def, (hx _).star_eq]
    simpa [star_mul, hS] using star_mul_self_nonneg ((∑ i, ε i • x i) * (∑ i, ε i • x i))
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ) ≠ 0 := by positivity
  rw [sum_sum_units_smul_mul_self_mul_mul_self, ← Nat.cast_smul_eq_nsmul ℝ] at hE0 ⊢
  rw [inv_smul_smul₀ hcard]
  have hY0 := smul_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (ι → ℤˣ) : ℝ)⁻¹) hE0
  rw [inv_smul_smul₀ hcard] at hY0
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self _ (nsmul_nonneg hD0 2)) hY0).trans
    (norm_pairing_add_le hx)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Expanding
$`\sum_{\varepsilon} (\Phi(\varepsilon) - \sum_k \varepsilon_k y_k)^\star (\Phi(\varepsilon) - \sum_k \varepsilon_k y_k)`
when $`y_k` is the sign-cube average of $`\varepsilon_k \Phi`: the cross terms and the square of the
Rademacher part each contribute $`N \sum_k y_k^\star y_k`, where $`N` is the number of sign
patterns. -/
private theorem sum_star_sub_mul_sub (Φ : (ι → ℤˣ) → A) (y : ι → A)
    (hy : ∀ k, y k = (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) :
    ∑ ε : ι → ℤˣ, star (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) * (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) =
      ∑ ε, star (Φ ε) * Φ ε - (Fintype.card (ι → ℤˣ) : ℝ) • ∑ k, star (y k) * y k := by
  set N : ℝ := (Fintype.card (ι → ℤˣ) : ℝ)
  have hN : N ≠ 0 := by positivity
  have h1 (k : ι) : ∑ ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) • Φ ε = N • y k := by
    simp [hy, smul_inv_smul₀ hN, Units.smul_def, Int.cast_smul_eq_zsmul]
  have h1' (k : ι) : ∑ ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) • star (Φ ε) = N • star (y k) := by
    simpa [star_sum, star_smul] using congrArg star (h1 k)
  have h2 (k l : ι) :
      ∑ ε : ι → ℤˣ, ((ε k : ℤ) : ℝ) * (ε l : ℤ) = N * if k = l then 1 else 0 := by
    rw [← expect_units_apply_mul_apply k l, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hN]
  have e1 : ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • (star (y k) * Φ ε) =
      N • ∑ k, star (y k) * y k := by
    rw [sum_comm]
    simp_rw [← mul_smul_comm, ← mul_sum, h1, mul_smul_comm, smul_sum]
  have e2 : ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • (star (Φ ε) * y k) =
      N • ∑ k, star (y k) * y k := by
    rw [sum_comm]
    simp_rw [← smul_mul_assoc, ← sum_mul, h1', smul_mul_assoc, smul_sum]
  -- Distinct signs are orthogonal, so only the diagonal of the double sum survives.
  have e3 : ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • ∑ l, ((ε l : ℤ) : ℝ) • (star (y l) * y k) =
      N • ∑ k, star (y k) * y k := by
    simp_rw [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    simp_rw [← sum_smul, h2, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq,
      mem_univ, ite_true]
  -- Expand the square into `Φ⋆Φ`, the two cross terms and the square of the Rademacher part.
  have hexp : ∑ ε : ι → ℤˣ,
      star (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) * (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) =
        ∑ ε, star (Φ ε) * Φ ε - ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • (star (Φ ε) * y k) -
          ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • (star (y k) * Φ ε) +
          ∑ ε : ι → ℤˣ, ∑ k, ((ε k : ℤ) : ℝ) • ∑ l, ((ε l : ℤ) : ℝ) • (star (y l) * y k) := by
    simp only [star_sub, star_sum, star_smul, star_trivial, sub_mul, mul_sub, sum_mul, mul_sum,
      smul_mul_assoc, mul_smul_comm, smul_sub, sum_sub_distrib]
    abel
  rw [hexp, e1, e2, e3]
  abel

/-- Orthogonality of the Rademacher coefficients of a C⋆-algebra-valued function on the sign cube:
if $`y_k = \mathbb{E} \varepsilon_k \Phi(\varepsilon)`, then
$`\sum_k y_k^\star y_k \le \mathbb{E}\, \Phi^\star \Phi`, the expectations being averages over the
sign cube. -/
theorem sum_star_mul_le_card_inv_smul_sum_star_mul (Φ : (ι → ℤˣ) → A) :
    ∑ k, star ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) *
        ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) ≤
      (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, star (Φ ε) * Φ ε := by
  obtain ⟨y, hy⟩ : ∃ y : ι → A, ∀ k, y k = (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε :=
    ⟨_, fun _ ↦ rfl⟩
  simp_rw [← hy]
  have h0 : 0 ≤ (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε : ι → ℤˣ,
      star (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) * (Φ ε - ∑ k, ((ε k : ℤ) : ℝ) • y k) :=
    smul_nonneg (by positivity) (sum_nonneg fun ε _ ↦ star_mul_self_nonneg _)
  rwa [sum_star_sub_mul_sub Φ y hy, smul_sub, inv_smul_smul₀ (by positivity), sub_nonneg] at h0

/-- The row form of {name}`sum_star_mul_le_card_inv_smul_sum_star_mul`: if
$`y_k = \mathbb{E} \varepsilon_k \Phi(\varepsilon)`, then
$`\sum_k y_k y_k^\star \le \mathbb{E}\, \Phi \Phi^\star`. -/
theorem sum_mul_star_le_card_inv_smul_sum_mul_star (Φ : (ι → ℤˣ) → A) :
    ∑ k, ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) *
        star ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) ≤
      (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, Φ ε * star (Φ ε) := by
  simpa [star_sum, star_smul, Units.smul_def] using
    sum_star_mul_le_card_inv_smul_sum_star_mul fun ε ↦ star (Φ ε)

omit [PartialOrder A] [StarOrderedRing A] in
/-- A sign-cube average of elements of norm at most {lean}`c` has norm at most {lean}`c`. -/
private theorem norm_card_inv_smul_sum_le {z : (ι → ℤˣ) → A} {c : ℝ} (h : ∀ ε, ‖z ε‖ ≤ c) :
    ‖(Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, z ε‖ ≤ c := by
  have hcard : (0 : ℝ) < Fintype.card (ι → ℤˣ) := by positivity
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hcard]
  simpa using norm_sum_le_of_le univ fun ε _ ↦ h ε

/-- The norm form of {name}`sum_star_mul_le_card_inv_smul_sum_star_mul`: if
$`\|\Phi \varepsilon\| \le r` for every sign pattern $`\varepsilon`, the Rademacher coefficients
$`y_k = \mathbb{E} \varepsilon_k \Phi(\varepsilon)` satisfy $`\|\sum_k y_k^\star y_k\| \le r^2`. -/
theorem norm_sum_star_mul_le_of_norm_le {Φ : (ι → ℤˣ) → A} {r : ℝ} (h : ∀ ε, ‖Φ ε‖ ≤ r) :
    ‖∑ k, star ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) *
        ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε)‖ ≤ r ^ 2 := by
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_star_mul_le_card_inv_smul_sum_star_mul Φ)
    (sum_nonneg fun k _ ↦ star_mul_self_nonneg _)).trans (norm_card_inv_smul_sum_le fun ε ↦ ?_)
  rw [CStarRing.norm_star_mul_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h ε) 2

/-- The norm form of {name}`sum_mul_star_le_card_inv_smul_sum_mul_star`: if
$`\|\Phi \varepsilon\| \le r` for every sign pattern $`\varepsilon`, the Rademacher coefficients
$`y_k = \mathbb{E} \varepsilon_k \Phi(\varepsilon)` satisfy $`\|\sum_k y_k y_k^\star\| \le r^2`. -/
theorem norm_sum_mul_star_le_of_norm_le {Φ : (ι → ℤˣ) → A} {r : ℝ} (h : ∀ ε, ‖Φ ε‖ ≤ r) :
    ‖∑ k, ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε) *
        star ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ • ∑ ε, ε k • Φ ε)‖ ≤ r ^ 2 := by
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_mul_star_le_card_inv_smul_sum_mul_star Φ)
    (sum_nonneg fun k _ ↦ mul_star_self_nonneg _)).trans (norm_card_inv_smul_sum_le fun ε ↦ ?_)
  rw [CStarRing.norm_self_mul_star, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h ε) 2

/-- If $`\|\Phi \varepsilon\| \le C` for all $`\varepsilon`, then
{lean}`‖columnSquare (rademacherCoeff ℝ Φ)‖ ≤ C`. -/
theorem norm_columnSquare_rademacherCoeff_le {Φ : (ι → ℤˣ) → A} {C : ℝ}
    (hΦ : ∀ ε, ‖Φ ε‖ ≤ C) : ‖columnSquare (rademacherCoeff ℝ Φ)‖ ≤ C := by
  rw [norm_columnSquare]
  simpa only [rademacherCoeff_apply, Real.sqrt_sq ((norm_nonneg (Φ 1)).trans (hΦ 1))] using
    Real.sqrt_le_sqrt (norm_sum_star_mul_le_of_norm_le hΦ)

/-- If $`\|\Phi \varepsilon\| \le C` for all $`\varepsilon`, then
{lean}`‖rowSquare (rademacherCoeff ℝ Φ)‖ ≤ C`. -/
theorem norm_rowSquare_rademacherCoeff_le {Φ : (ι → ℤˣ) → A} {C : ℝ}
    (hΦ : ∀ ε, ‖Φ ε‖ ≤ C) : ‖rowSquare (rademacherCoeff ℝ Φ)‖ ≤ C := by
  rw [norm_rowSquare]
  simpa only [rademacherCoeff_apply, Real.sqrt_sq ((norm_nonneg (Φ 1)).trans (hΦ 1))] using
    Real.sqrt_le_sqrt (norm_sum_mul_star_le_of_norm_le hΦ)

end CStarAlgebra

end TauCeti
