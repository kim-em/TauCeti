/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial
import scripts.DocRoles

set_option doc.verso true

/-!
# Factorial polynomials at $`q = z_m (1 - u)`

For $`m \ge 1` let $`A_m(R) = R[q]/(\Phi_m)` be the universal cyclotomic algebra of order $`m`, with
root $`z_m`, the class of $`q`. The polynomial Taylor expansion {forward}`TauCeti.polyTaylor` of
$`R` and $`m` sends a polynomial $`g` to $`g(z_m (1 - u))` in $`A_m(R)[u]`: it maps $`g` to
$`A_m(R)[q]` and substitutes $`q = z_m (1 - u)`. Its constant coefficient is the value $`g(z_m)`.

The factorial polynomial $`P_n = (1 - q) \cdots (1 - q^n)` becomes divisible by
$`u^{\lfloor n / m\rfloor}`: since $`z_m^m = 1`, each of its $`\lfloor n / m\rfloor` factors
$`1 - q^{m a}` becomes $`1 - (1 - u)^{m a}`, a multiple of $`u`. This is a lower bound on the
vanishing order, not its exact value.

At $`n = m l - 1` the first surviving coefficient, of $`u^{l - 1}`, is the integer
$`D_{m,l} = m^{2 l - 1} (l - 1)!`, {forward_lean}`TauCeti.leadingTaylorFactor m l`. The factors of
$`P_{m l - 1}` fall into the $`l - 1` multiples $`1 - q^{m a}`, $`1 \le a < l`, and $`l` complete
blocks of nonmultiples $`1 - q^{m b + r}`, $`0 \le b < l`, $`1 \le r < m`. The factor
$`1 - (1 - u)^{m a}` is $`u` times a polynomial with constant coefficient $`m a`, and each block has
constant coefficient $`\prod_{r = 1}^{m - 1} (1 - z_m^r) = m`. So the coefficient of $`u^{l - 1}` is
$`m^{l - 1} (l - 1)! m^l`. The computation is an identity over every ring; no factor is cancelled.

## Main definitions

* {forward}`TauCeti.polyTaylor` of $`R` and $`m`: the $`R`-algebra map $`R[q] \to A_m(R)[u]`,
  $`g \mapsto g(z_m (1 - u))`.
* {forward_lean}`TauCeti.leadingTaylorFactor m l`: the integer $`D_{m,l} = m^{2 l - 1} (l - 1)!`.

## Main results

* {forward}`TauCeti.polyTaylor_apply`: $`\operatorname{polyTaylor}(R, m, g)` is $`g` mapped to
  $`A_m(R)[q]` with $`q = z_m (1 - u)` substituted.
* {forward}`TauCeti.coeff_zero_polyTaylor`: its constant coefficient is $`g(z_m)`.
* {forward}`TauCeti.polyTaylor_map`: coefficient naturality, along the map $`A_m(R) \to A_m(S)`
  induced by a ring homomorphism from $`R` to $`S`.
* {forward}`TauCeti.X_pow_div_dvd_polyTaylor_factorialPoly`:
  $`u^{\lfloor n / m\rfloor} \mid P_n(z_m (1 - u))`.
* {forward}`TauCeti.leadingTaylorFactor_succ`, {forward}`TauCeti.leadingTaylorFactor_pos`: the
  recursion $`D_{m,l+1} = m^2 l D_{m,l}` and positivity.
* {forward}`TauCeti.leadingTaylorFactor_dvd_factorial_pow`: $`D_{m,l}` divides $`(m l)!^{2 l}`.
* {forward}`TauCeti.leadingTaylorFactor_div_dvd_factorial_pow`: $`D_{m,\lfloor N/m\rfloor}` divides
  $`N!^{2 \lfloor N/m\rfloor}`.
* {forward}`TauCeti.coeff_polyTaylor_factorialPoly_mul_sub_one`: the coefficient of $`u^{l - 1}` in
  $`P_{m l - 1}(z_m (1 - u))` is $`D_{m,l}`; the lower coefficients vanish by
  {forward}`TauCeti.coeff_polyTaylor_factorialPoly_of_lt`.
* {forward}`TauCeti.X_pow_dvd_polyTaylor_factorialPoly_sub_leadingTaylorFactor_mul`: the same
  statement as the congruence $`P_{m l - 1}(z_m (1 - u)) \equiv D_{m,l} u^{l - 1} \pmod{u^l}`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, _The Habiro ring of a number field_,
  arXiv:2412.04241v2, §5.1, (310)–(311) and the calculation following (310), p. 61.
-/

public section

open Finset Polynomial

namespace TauCeti

section PolyTaylor

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The polynomial Taylor expansion at order {lean}`m`, $`g \mapsto g(z_m (1 - u))` in $`A_m(R)[u]`,
where $`A_m(R) = R[q]/(\Phi_m)` and $`z_m` is its root. -/
noncomputable def polyTaylor : R[X] →ₐ[R] (AdjoinRoot (cyclotomic m R))[X] :=
  aeval (C (AdjoinRoot.root (cyclotomic m R)) * (1 - X))

@[simp]
theorem polyTaylor_X : polyTaylor R m X = C (AdjoinRoot.root (cyclotomic m R)) * (1 - X) :=
  aeval_X _

variable {R m}

/-- {lean}`polyTaylor R m g` maps {lean}`g` to $`A_m(R)[q]` and substitutes $`q = z_m (1 - u)`. -/
theorem polyTaylor_apply (g : R[X]) :
    polyTaylor R m g = (g.map (algebraMap R (AdjoinRoot (cyclotomic m R)))).comp
      (C (AdjoinRoot.root (cyclotomic m R)) * (1 - X)) := by
  rw [polyTaylor, comp_eq_aeval, aeval_map_algebraMap]

/-- The constant coefficient of $`g(z_m (1 - u))` is the value $`g(z_m)`, the class of {lean}`g` in
$`A_m(R)`. -/
@[simp]
theorem coeff_zero_polyTaylor (g : R[X]) :
    (polyTaylor R m g).coeff 0 = AdjoinRoot.mk (cyclotomic m R) g := by
  rw [coeff_zero_eq_eval_zero, polyTaylor_apply, eval_comp, eval_map_algebraMap]
  simp

/-- *Coefficient naturality.* For {lean}`φ : R →+* S`, the polynomial Taylor expansion over
{lean}`S` of the coefficient change of {lean}`g` is the coefficient change of that of {lean}`g`,
along the map $`A_m(R) \to A_m(S)` induced by {lean}`φ`. -/
theorem polyTaylor_map {S : Type*} [CommRing S] (φ : R →+* S) (g : R[X]) :
    polyTaylor S m (g.map φ) =
      (polyTaylor R m g).map (AdjoinRoot.map φ _ _ (map_cyclotomic m φ).symm.dvd) := by
  have h : (polyTaylor S m).toRingHom.comp (mapRingHom φ) =
      (mapRingHom (AdjoinRoot.map φ _ _ (map_cyclotomic m φ).symm.dvd)).comp
        (polyTaylor R m).toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [polyTaylor, AdjoinRoot.algebraMap_eq]
    · simp [polyTaylor]
  exact congr($h g)

/-- At $`q = z_m (1 - u)` the factor $`1 - q^{m a}` becomes $`1 - (1 - u)^{m a}`, since
$`z_m^m = 1`; it is $`u \sum_{i < m a} (1 - u)^i`. -/
theorem polyTaylor_one_sub_X_pow_mul (a : ℕ) :
    polyTaylor R m (1 - X ^ (m * a)) = X * ∑ i ∈ range (m * a), (1 - X) ^ i := by
  have hz : C (AdjoinRoot.root (cyclotomic m R)) ^ (m * a) = 1 := by
    rw [← C_pow, root_adjoinRoot_cyclotomic_pow_mul_eq_one, C_1]
  simp only [map_sub, map_one, map_pow, polyTaylor_X, mul_pow, hz, one_mul]
  rw [← mul_neg_geom_sum, sub_sub_cancel]

/-- *Vanishing order.* $`u^{\lfloor n / m\rfloor}` divides $`P_n(z_m (1 - u))`: by
{name}`X_sub_C_pow_dvd_factorialPoly`, $`(q - z_m)^{\lfloor n / m\rfloor}` divides $`P_n`, and
$`q - z_m` becomes $`-z_m u`. This is a lower bound on the vanishing order: at $`m = 1`,
$`P_2(1 - u) = 2 u^2 - u^3`, and over {lean}`ZMod 2` its leading integer $`2` vanishes, so $`u^3`
divides it. -/
theorem X_pow_div_dvd_polyTaylor_factorialPoly (n : ℕ) :
    X ^ (n / m) ∣ polyTaylor R m (factorialPoly R n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  -- Over `A_m(R)`, `P_n` is divisible by `(q - z_m) ^ ⌊n / m⌋`; substitute `q = z_m (1 - u)`.
  rw [polyTaylor_apply, map_factorialPoly, comp_eq_aeval]
  have h := map_dvd (aeval (C (AdjoinRoot.root (cyclotomic m R)) * (1 - X)))
    (X_sub_C_pow_dvd_factorialPoly hm (root_adjoinRoot_cyclotomic_pow_eq_one R m)
      (Nat.mul_div_le n m))
  rw [map_pow, map_sub, aeval_X, aeval_C, algebraMap_eq] at h
  refine (Dvd.intro_left ((-C (AdjoinRoot.root (cyclotomic m R))) ^ (n / m)) ?_).trans h
  ring

/-- The coefficients of $`u^k`, $`k < \lfloor n / m\rfloor`, of $`P_n(z_m (1 - u))` vanish. -/
theorem coeff_polyTaylor_factorialPoly_of_lt {n k : ℕ} (hk : k < n / m) :
    (polyTaylor R m (factorialPoly R n)).coeff k = 0 :=
  X_pow_dvd_iff.1 (X_pow_div_dvd_polyTaylor_factorialPoly n) k hk

end PolyTaylor

section LeadingCoefficient

/-- The leading factorial Taylor factor $`D_{m,l} = m^{2 l - 1} (l - 1)!`, for positive {lean}`m`
and {lean}`l`. At $`l = 0` the formula gives $`1` ({forward}`leadingTaylorFactor_zero`). -/
def leadingTaylorFactor (m l : ℕ) : ℕ :=
  m ^ (2 * l - 1) * (l - 1).factorial

theorem leadingTaylorFactor_def (m l : ℕ) :
    leadingTaylorFactor m l = m ^ (2 * l - 1) * (l - 1).factorial :=
  (rfl)

@[simp]
theorem leadingTaylorFactor_zero (m : ℕ) : leadingTaylorFactor m 0 = 1 := by
  simp [leadingTaylorFactor_def]

@[simp]
theorem leadingTaylorFactor_one (m : ℕ) : leadingTaylorFactor m 1 = m := by
  simp [leadingTaylorFactor_def]

/-- The recursion $`D_{m,l+1} = m^2 l D_{m,l}` for $`l \ne 0`. -/
theorem leadingTaylorFactor_succ (m : ℕ) {l : ℕ} (hl : l ≠ 0) :
    leadingTaylorFactor m (l + 1) = m ^ 2 * l * leadingTaylorFactor m l := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl
  simp only [leadingTaylorFactor_def, Nat.add_sub_cancel, Nat.factorial_succ]
  rw [show 2 * (l + 1 + 1) - 1 = 2 * (l + 1) - 1 + 2 by omega, pow_add]
  ring

theorem leadingTaylorFactor_pos {m : ℕ} (hm : 0 < m) (l : ℕ) : 0 < leadingTaylorFactor m l :=
  Nat.mul_pos (pow_pos hm _) (Nat.factorial_pos _)

/-- $`D_{m,l}` divides $`(m l)!^{2 l}`, as {lean}`m` and $`(l - 1)!` divide $`(m l)!` for
$`m \ge 1`. So $`D_{m,l}` is not a zero divisor of a ring in which $`(m l)!` is not one. -/
theorem leadingTaylorFactor_dvd_factorial_pow {m : ℕ} (hm : 0 < m) (l : ℕ) :
    leadingTaylorFactor m l ∣ (m * l).factorial ^ (2 * l) := by
  rcases l.eq_zero_or_pos with rfl | hl
  · simp
  rw [leadingTaylorFactor_def, show 2 * l = 2 * l - 1 + 1 by omega, pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.dvd_factorial hm (Nat.le_mul_of_pos_right m hl)) _)
    (Nat.factorial_dvd_factorial ((Nat.sub_le l 1).trans (Nat.le_mul_of_pos_left l hm)))

/-- $`D_{m,\lfloor N/m\rfloor}` divides $`N!^{2 \lfloor N/m\rfloor}`. -/
theorem leadingTaylorFactor_div_dvd_factorial_pow (m N : ℕ) :
    leadingTaylorFactor m (N / m) ∣ N.factorial ^ (2 * (N / m)) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  exact (leadingTaylorFactor_dvd_factorial_pow hm (N / m)).trans
    (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (Nat.mul_div_le N m)) _)

variable {R : Type*} [CommRing R]

/-- The block form of the leading coefficient: for $`m = M + 1`, $`P_{m L + M}(z_m (1 - u))` is
$`u^L` times a polynomial with constant coefficient $`D_{m,L+1}`. Passing from {lean}`L` to $`L + 1`
multiplies by the $`m` factors $`1 - q^{m (L + 1) + i}`, $`i < m`. The factor at $`i = 0` is $`u`
times a polynomial with constant coefficient $`m(L + 1)`, and the others have constant coefficients
$`1 - z_m^i`, whose product is $`m`. -/
private theorem exists_polyTaylor_factorialPoly_eq_X_pow_mul (M L : ℕ) :
    ∃ S : (AdjoinRoot (cyclotomic (M + 1) R))[X],
      polyTaylor R (M + 1) (factorialPoly R ((M + 1) * L + M)) = X ^ L * S ∧
        S.coeff 0 = leadingTaylorFactor (M + 1) (L + 1) := by
  induction L with
  | zero =>
    refine ⟨_, by rw [pow_zero, one_mul], ?_⟩
    rw [coeff_zero_polyTaylor]
    simpa [factorialPoly_def, map_prod] using prod_one_sub_root_adjoinRoot_cyclotomic_pow R (M + 1)
  | succ L ih =>
    obtain ⟨S, hS, hS0⟩ := ih
    -- The new block of `M + 1` factors, with the multiple `1 - q ^ (m (L + 1))` split off.
    have hblock : factorialPoly R ((M + 1) * (L + 1) + M) = factorialPoly R ((M + 1) * L + M) *
        ((∏ i ∈ range M, (1 - X ^ ((M + 1) * (L + 1) + (i + 1)))) *
          (1 - X ^ ((M + 1) * (L + 1)))) := by
      -- The exponent `(M + 1) L + M + j + 1` of the new block is `(M + 1) (L + 1) + j`.
      have hexp (j : ℕ) : (M + 1) * L + M + j + 1 = (M + 1) * (L + 1) + j := by ring
      have hexp₀ : (M + 1) * L + M + 1 = (M + 1) * (L + 1) := by ring
      rw [show (M + 1) * (L + 1) + M = (M + 1) * L + M + (M + 1) by ring, factorialPoly_def,
        factorialPoly_def, prod_range_add, prod_range_succ']
      simp only [hexp, hexp₀, add_zero]
    refine ⟨S * (polyTaylor R (M + 1) (∏ i ∈ range M, (1 - X ^ ((M + 1) * (L + 1) + (i + 1)))) *
      ∑ i ∈ range ((M + 1) * (L + 1)), (1 - X) ^ i), ?_, ?_⟩
    · rw [hblock, map_mul, hS, map_mul, polyTaylor_one_sub_X_pow_mul]
      ring
    · rw [mul_coeff_zero, mul_coeff_zero, hS0, coeff_zero_polyTaylor, map_prod,
        leadingTaylorFactor_succ _ L.add_one_ne_zero]
      -- The other factors of the block have constant coefficients `1 - z_m ^ (i + 1)`.
      have h : ∏ i ∈ range M, AdjoinRoot.mk (cyclotomic (M + 1) R)
          (1 - X ^ ((M + 1) * (L + 1) + (i + 1))) = (M + 1 : ℕ) := by
        simpa [map_prod] using prod_one_sub_root_adjoinRoot_cyclotomic_pow_mul_add R (M + 1) (L + 1)
      -- The factor `∑_{i < m (L + 1)} (1 - u) ^ i` has constant coefficient `m (L + 1)`.
      have hgeom : (∑ i ∈ range ((M + 1) * (L + 1)),
          (1 - X : (AdjoinRoot (cyclotomic (M + 1) R))[X]) ^ i).coeff 0 =
            ((M + 1) * (L + 1) : ℕ) := by
        simp [coeff_zero_eq_eval_zero]
      rw [h, hgeom]
      push_cast
      ring

/-- $`P_{m l - 1}(z_m (1 - u))` is $`u^{l - 1}` times a polynomial with constant coefficient
$`D_{m,l}`. For $`m = 0` the algebra $`A_0(R)` is zero, and for $`l = 0` both sides are $`1`. -/
theorem exists_polyTaylor_factorialPoly_mul_sub_one_eq_X_pow_mul (m l : ℕ) :
    ∃ S : (AdjoinRoot (cyclotomic m R))[X],
      polyTaylor R m (factorialPoly R (m * l - 1)) = X ^ (l - 1) * S ∧
        S.coeff 0 = leadingTaylorFactor m l := by
  rcases m with _ | M
  · have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rcases l with _ | L
  · exact ⟨1, by simp, by simp⟩
  rw [show (M + 1) * (L + 1) - 1 = (M + 1) * L + M by ring_nf; omega, Nat.add_sub_cancel]
  exact exists_polyTaylor_factorialPoly_eq_X_pow_mul M L

/-- *The leading factorial Taylor coefficient.* The coefficient of $`u^{l - 1}` in
$`P_{m l - 1}(z_m (1 - u))` is $`D_{m,l} = m^{2 l - 1} (l - 1)!`. The lower coefficients vanish by
{name}`coeff_polyTaylor_factorialPoly_of_lt`, since $`\lfloor(m l - 1) / m\rfloor = l - 1` for
$`m \ge 1`. -/
theorem coeff_polyTaylor_factorialPoly_mul_sub_one (m l : ℕ) :
    (polyTaylor R m (factorialPoly R (m * l - 1))).coeff (l - 1) = leadingTaylorFactor m l := by
  obtain ⟨S, hS, hS0⟩ := exists_polyTaylor_factorialPoly_mul_sub_one_eq_X_pow_mul (R := R) m l
  rw [hS, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hS0]

/-- *The leading factorial Taylor coefficient, as a congruence.*
$`P_{m l - 1}(z_m (1 - u)) \equiv D_{m,l} u^{l - 1} \pmod{u^l}`. -/
theorem X_pow_dvd_polyTaylor_factorialPoly_sub_leadingTaylorFactor_mul (m l : ℕ) :
    X ^ l ∣ polyTaylor R m (factorialPoly R (m * l - 1)) -
      (leadingTaylorFactor m l : (AdjoinRoot (cyclotomic m R))[X]) * X ^ (l - 1) := by
  obtain ⟨S, hS, hS0⟩ := exists_polyTaylor_factorialPoly_mul_sub_one_eq_X_pow_mul (R := R) m l
  rw [hS, mul_comm _ (X ^ (l - 1)), ← mul_sub]
  refine (pow_dvd_pow X (by omega : l ≤ l - 1 + 1)).trans ?_
  rw [pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp [hS0]))

end LeadingCoefficient

end TauCeti
