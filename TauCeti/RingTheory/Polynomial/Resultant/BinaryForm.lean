/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.Polynomial.Homogenize.Basic

import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The resultant of a pair of binary forms

For binary forms $`F, G \in R[X_0, X_1]` and formal degrees $`m, n`, the resultant
$`\operatorname{Res}_{m,n}(F, G)` is Mathlib's Sylvester resultant {name}`Polynomial.resultant`
applied to $`f, g, m, n` of the dehomogenisations $`f = F(X, 1)` and $`g = G(X, 1)`. The formal
degrees are part of the data. For $`F` homogeneous of degree $`m`, the coefficient of $`X_0^m` in
$`F` is $`F(1, 0)`, and it is the coefficient of $`X^m` in $`F(X, 1)`; when it vanishes, $`F` has a
zero at $`\infty = [1 : 0]` that $`F(X, 1)` does not see. The resultant with formal degrees $`m, n`
keeps track of $`\infty`: if $`F` and $`G` both vanish there, then $`\deg F(X, 1) < m` and
$`\deg G(X, 1) < n`, so $`\operatorname{Res}_{m,n}(F, G) = 0`, whereas the resultant of $`F(X, 1)`
and $`G(X, 1)` at their actual degrees can miss this common zero. With this orientation
$`\operatorname{Res}_{d,d}(X_0^d, X_1^d) = 1` and
$`\operatorname{Res}_{1,1}(a X_0 + b X_1, c X_0 + e X_1) = a e - b c`.

For a pair $`(F_0, F_1)` of forms of degree $`d` lifting a rational self-map of $`\mathbb{P}^1`, the
resultant $`\operatorname{Res}_{d,d}(F_0, F_1)` measures how far the two forms are from having a
common zero. The main result of this file makes this precise in every commutative ring: for forms
$`F, G` of degrees $`m, n` with $`m + n \ge 1` and every form $`H` of degree $`m + n - 1` there are
forms $`A, B` of degrees $`n - 1, m - 1` with $`A F + B G = \operatorname{Res}_{m,n}(F, G) \cdot H`;
in particular this holds for $`H = X_k^{m + n - 1}` for each variable $`X_k`. Evaluating this
certificate at a common zero $`x` of $`F` and $`G` gives
$`\operatorname{Res}_{m,n}(F, G) \cdot x_k^{m + n - 1} = 0`, so over a ring without zero divisors a
pair of forms of degrees $`m, n` with $`m + n \ge 1` and nonzero resultant has no common zero
besides $`0`. For two forms of the same degree $`d \ge 1` with nonzero resultant over a field with
an absolute value, upper bounds for $`|A(x)|` and $`|B(x)|` turn the same identity into a lower
bound for $`\max(|F(x)|, |G(x)|)` by a positive multiple of $`\max(|x_0|, |x_1|)^d`, the estimate
behind canonical heights and escape rates of rational maps.

Over a field $`K` the converse holds as well, once common zeros over an algebraically closed field
$`L \supseteq K` are allowed: if $`\operatorname{Res}_{m,n}(F, G) = 0`, then either both forms
vanish at $`\infty = [1 : 0]`, or one of them, say $`F`, has $`\deg F(X, 1) = m`. In the second case
the resultant is a nonzero multiple of the resultant of $`F(X, 1)` and $`G(X, 1)` at their actual
degrees, so these polynomials are not coprime and have a common root $`a \in L`, and $`[a : 1]` is a
common zero of $`F` and $`G`.

## Main definitions

* {forward}`MvPolynomial.binaryResultant` applied to $`F, G, m, n`: the resultant
  $`\operatorname{Res}_{m,n}(F, G)` of two binary forms with formal degrees $`m` and $`n`.

## Main results

* {forward}`Polynomial.binaryResultant_homogenize`: on homogenisations it is
  {name}`Polynomial.resultant`.
* {forward}`MvPolynomial.binaryResultant_zero_left_deg`,
  {forward}`MvPolynomial.binaryResultant_zero_right_deg`: the resultant with a formal degree zero,
  $`\operatorname{Res}_{0,n}(F, G) = F(0, 1)^n` and $`\operatorname{Res}_{m,0}(F, G) = G(0, 1)^m`.
* {forward}`MvPolynomial.binaryResultant_smul_left`,
  {forward}`MvPolynomial.binaryResultant_smul_right`,
  {forward}`MvPolynomial.binaryResultant_smul_smul`: behaviour under scaling of the forms.
* {forward}`MvPolynomial.binaryResultant_comm`, {forward}`MvPolynomial.binaryResultant_map`:
  symmetry and base change.
* {forward}`MvPolynomial.binaryResultant_mul_left`,
  {forward}`MvPolynomial.binaryResultant_mul_right`: bimultiplicativity, the formal degrees adding.
* {forward}`MvPolynomial.binaryResultant_X_pow_X_pow`,
  {forward}`MvPolynomial.binaryResultant_C_mul_X_add_C_mul_X`,
  {forward}`Polynomial.binaryResultant_toTupleMvPolynomial`: the resultant of $`(X_0^m, X_1^n)`, of
  two linear forms, and of the standard lift of a polynomial map.
* {forward}`Matrix.binaryResultant_toMvPolynomial`: the resultant of the two linear forms
  {name}`Matrix.toMvPolynomial` of $`M` at $`0` and at $`1` given by the rows of a $`2 \times 2`
  matrix $`M` is $`\det M`.
* {forward}`MvPolynomial.IsHomogeneous.exists_mul_add_mul_eq_C_binaryResultant_mul`: for forms of
  degrees $`m, n` with $`m + n \ge 1` and a form $`H` of degree $`m + n - 1`, the certificate
  $`A F + B G = \operatorname{Res}_{m,n}(F, G) \cdot H`.
* {forward}`MvPolynomial.IsHomogeneous.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow`: the case
  $`H = X_k^{m + n - 1}` of the certificate, for $`m + n \ge 1`.
* {forward}`MvPolynomial.IsHomogeneous.eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero`: over a
  ring without zero divisors, forms of degrees $`m, n` with $`m + n \ge 1` and nonzero resultant
  have no common nonzero zero.
* {forward}`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff`: over a field $`K`, forms of
  degrees $`m, n` with $`m + n \ge 1` have resultant zero exactly when they have a common nonzero
  zero over an algebraically closed field containing $`K`.

## References

* J. Milnor, _Geometry and dynamics of quadratic rational maps_, Experiment. Math. 2 (1993),
  Appendix A.
* J. H. Silverman, _Lecture Notes on Arithmetic Dynamics_, Arizona Winter School (2010),
  §4.1 and §6.1.
* R. Rumely, _The minimal resultant locus_, Acta Arith. 169 (2015), §1.
-/

public section

open Polynomial

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The resultant $`\operatorname{Res}_{m,n}(F, G)` of two binary forms $`F, G \in R[X_0, X_1]` with
formal degrees {lean}`m` and {lean}`n`: the Sylvester resultant of the dehomogenisations $`F(X, 1)`
and $`G(X, 1)` taken with formal degrees {lean}`m` and {lean}`n`. For forms homogeneous of degrees
{lean}`m` and {lean}`n` it is the classical resultant of binary forms, normalised by
$`\operatorname{Res}_{d,d}(X_0^d, X_1^d) = 1`. -/
noncomputable def binaryResultant (F G : MvPolynomial (Fin 2) R) (m n : ℕ) : R :=
  (aeval ![Polynomial.X, 1] F : R[X]).resultant (aeval ![Polynomial.X, 1] G) m n

/-- Unfolding {name}`MvPolynomial.binaryResultant` into Mathlib's resultant of the
dehomogenisations. -/
theorem binaryResultant_def (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    F.binaryResultant G m n =
      (aeval ![Polynomial.X, 1] F : R[X]).resultant (aeval ![Polynomial.X, 1] G) m n :=
  (rfl)

/-- Scaling the first form by {lean}`c` scales the resultant by $`c^n`. -/
@[simp]
theorem binaryResultant_smul_left (c : R) (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    (c • F).binaryResultant G m n = c ^ n * F.binaryResultant G m n := by
  simp only [binaryResultant_def]
  rw [map_smul, Polynomial.smul_eq_C_mul]
  exact resultant_C_mul_left _ _ m n c

/-- Scaling the second form by {lean}`c` scales the resultant by $`c^m`. -/
@[simp]
theorem binaryResultant_smul_right (c : R) (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    F.binaryResultant (c • G) m n = c ^ m * F.binaryResultant G m n := by
  simp only [binaryResultant_def]
  rw [map_smul, Polynomial.smul_eq_C_mul]
  exact resultant_C_mul_right _ _ m n c

/-- Scaling both forms by {lean}`c` scales the resultant by $`c^{m + n}`. For the two forms of
degree $`d` of a homogeneous lift of a rational map this is $`c^{2 d}`: two lifts that differ by a
unit $`u` of {lean}`R` have resultants differing by $`u^{2 d}`, so the resultant of the map is
defined up to $`(R^x)^{2 d}`. -/
theorem binaryResultant_smul_smul (c : R) (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    (c • F).binaryResultant (c • G) m n = c ^ (m + n) * F.binaryResultant G m n := by
  rw [binaryResultant_smul_left, binaryResultant_smul_right, ← mul_assoc, ← pow_add, add_comm]

/-- Swapping the two forms multiplies the resultant by $`(-1)^{m n}`. -/
theorem binaryResultant_comm (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    F.binaryResultant G m n = (-1) ^ (m * n) * G.binaryResultant F n m := by
  simp only [binaryResultant_def]
  exact resultant_comm _ _ m n

/-- The resultant of binary forms commutes with base change. -/
@[simp]
theorem binaryResultant_map (φ : R →+* S) (F G : MvPolynomial (Fin 2) R) (m n : ℕ) :
    (F.map φ).binaryResultant (G.map φ) m n = φ (F.binaryResultant G m n) := by
  simp only [binaryResultant_def]
  rw [aeval_X_one_map φ F, aeval_X_one_map φ G]
  exact resultant_map_map _ _ m n φ

/-- The resultant of the zero form with a form of positive formal degree vanishes. -/
@[simp]
theorem binaryResultant_zero_left (G : MvPolynomial (Fin 2) R) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (0 : MvPolynomial (Fin 2) R).binaryResultant G m n = 0 := by
  rw [binaryResultant_def, map_zero, resultant_zero_left, zero_pow hn, zero_mul]

/-- The resultant of a form of positive formal degree with the zero form vanishes. -/
@[simp]
theorem binaryResultant_zero_right (F : MvPolynomial (Fin 2) R) {m : ℕ} (n : ℕ) (hm : m ≠ 0) :
    F.binaryResultant 0 m n = 0 := by
  rw [binaryResultant_def, map_zero, resultant_zero_right, zero_pow hm, zero_mul]

/-- With first formal degree zero, the resultant is $`\operatorname{Res}_{0,n}(F, G) = F(0, 1)^n`;
in particular $`\operatorname{Res}_{0,0}(F, G) = 1`. -/
@[simp]
theorem binaryResultant_zero_left_deg (F G : MvPolynomial (Fin 2) R) (n : ℕ) :
    F.binaryResultant G 0 n = eval ![0, 1] F ^ n := by
  simp only [binaryResultant_def, resultant_zero_left_deg, coeff_zero_aeval_X_one]

/-- With second formal degree zero, the resultant is $`\operatorname{Res}_{m,0}(F, G) = G(0, 1)^m`.
-/
@[simp]
theorem binaryResultant_zero_right_deg (F G : MvPolynomial (Fin 2) R) (m : ℕ) :
    F.binaryResultant G m 0 = eval ![0, 1] G ^ m := by
  simp only [binaryResultant_def, resultant_zero_right_deg, coeff_zero_aeval_X_one]

/-- The normalisation $`\operatorname{Res}_{m,n}(X_0^m, X_1^n) = 1`; in particular
$`\operatorname{Res}_{d,d}(X_0^d, X_1^d) = 1`. -/
@[simp]
theorem binaryResultant_X_pow_X_pow (m n : ℕ) :
    (X 0 ^ m : MvPolynomial (Fin 2) R).binaryResultant (X 1 ^ n) m n = 1 := by
  have h₀ : (aeval ![Polynomial.X, 1] (X 0 ^ m : MvPolynomial (Fin 2) R) : R[X]) =
      Polynomial.X ^ m := by simp
  have h₁ : (aeval ![Polynomial.X, 1] (X 1 ^ n : MvPolynomial (Fin 2) R) : R[X]) = 1 := by simp
  rw [binaryResultant_def, h₀, h₁, resultant_one_right, coeff_X_pow_self, one_pow]

/-- $`\operatorname{Res}_{n,m}(X_1^n, X_0^m) = (-1)^{m n}`, which pins down the orientation of the
resultant; in particular $`\operatorname{Res}_{d,d}(X_1^d, X_0^d) = (-1)^{d d} = (-1)^d`. -/
@[simp]
theorem binaryResultant_X_pow_X_pow_swap (m n : ℕ) :
    (X 1 ^ n : MvPolynomial (Fin 2) R).binaryResultant (X 0 ^ m) n m = (-1) ^ (m * n) := by
  rw [binaryResultant_comm, binaryResultant_X_pow_X_pow, mul_one, mul_comm]

/-- The resultant of two linear forms is the determinant of their coefficient matrix:
$`\operatorname{Res}_{1,1}(a X_0 + b X_1, c X_0 + e X_1) = a e - b c`. -/
@[simp]
theorem binaryResultant_C_mul_X_add_C_mul_X (a b c e : R) :
    (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) R).binaryResultant (C c * X 0 + C e * X 1)
      1 1 = a * e - b * c := by
  have h₀ : (aeval ![Polynomial.X, 1] (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) R) : R[X]) =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by simp
  have h₁ : (aeval ![Polynomial.X, 1] (C c * X 0 + C e * X 1 : MvPolynomial (Fin 2) R) : R[X]) =
      Polynomial.C c * Polynomial.X + Polynomial.C e := by simp
  rw [binaryResultant_def, h₀, h₁, resultant_C_mul_X_add_C_C_mul_X_add_C]

/-- *Bimultiplicativity of the resultant*, in the first form: for binary forms $`F_1, F_2`
homogeneous of degrees $`m_1, m_2` and any {lean}`G`,
$`\operatorname{Res}_{m_1+m_2,n}(F_1 F_2, G) = \operatorname{Res}_{m_1,n}(F_1, G) \cdot \operatorname{Res}_{m_2,n}(F_2, G)`.
-/
theorem binaryResultant_mul_left {F₁ F₂ G : MvPolynomial (Fin 2) R} {m₁ m₂ n : ℕ}
    (hF₁ : F₁.IsHomogeneous m₁) (hF₂ : F₂.IsHomogeneous m₂) :
    (F₁ * F₂).binaryResultant G (m₁ + m₂) n =
      F₁.binaryResultant G m₁ n * F₂.binaryResultant G m₂ n := by
  -- The resultants only see the coefficients of `G(X, 1)` of index at most `n`, so `G(X, 1)` may
  -- be replaced by the dehomogenization `g` of its homogenization in degree `n`, of degree `≤ n`.
  set g : R[X] := aeval ![Polynomial.X, 1] ((aeval ![Polynomial.X, 1] G : R[X]).homogenize n)
  have hg (f : R[X]) (k : ℕ) : f.resultant (aeval ![Polynomial.X, 1] G) k n = f.resultant g k n :=
    resultant_congr_of_coeff_eq (fun _ _ ↦ rfl) fun _ hi ↦ (coeff_aeval_homogenize_X_one _ hi).symm
  simp only [binaryResultant_def, hg]
  rw [map_mul]
  exact resultant_mul_left_of_natDegree_le hF₁.natDegree_aeval_X_one_le
    hF₂.natDegree_aeval_X_one_le (isHomogeneous_homogenize _).natDegree_aeval_X_one_le

/-- *Bimultiplicativity of the resultant*, in the second form: for binary forms $`G_1, G_2`
homogeneous of degrees $`n_1, n_2` and any {lean}`F`,
$`\operatorname{Res}_{m,n_1+n_2}(F, G_1 G_2) = \operatorname{Res}_{m,n_1}(F, G_1) \cdot \operatorname{Res}_{m,n_2}(F, G_2)`.
-/
theorem binaryResultant_mul_right {F G₁ G₂ : MvPolynomial (Fin 2) R} {m n₁ n₂ : ℕ}
    (hG₁ : G₁.IsHomogeneous n₁) (hG₂ : G₂.IsHomogeneous n₂) :
    F.binaryResultant (G₁ * G₂) m (n₁ + n₂) =
      F.binaryResultant G₁ m n₁ * F.binaryResultant G₂ m n₂ := by
  rw [binaryResultant_comm F, binaryResultant_mul_left hG₁ hG₂, binaryResultant_comm F G₁,
    binaryResultant_comm F G₂, mul_add, pow_add]
  ring

namespace IsHomogeneous

/-- *The resultant as a Nullstellensatz certificate.* Let {lean}`F` and {lean}`G` be binary forms
over a commutative ring, homogeneous of degrees {lean}`m` and {lean}`n` with $`m + n \ge 1`. For
every binary form {lean}`H` homogeneous of degree $`m + n - 1` there are binary forms $`A` and $`B`,
homogeneous of degrees $`n - 1` and $`m - 1`, with
$`A F + B G = \operatorname{Res}_{m,n}(F, G) \cdot H`. -/
theorem exists_mul_add_mul_eq_C_binaryResultant_mul {F G H : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hH : H.IsHomogeneous (m + n - 1)) :
    ∃ A B : MvPolynomial (Fin 2) R, A.IsHomogeneous (n - 1) ∧ B.IsHomogeneous (m - 1) ∧
      A * F + B * G = C (F.binaryResultant G m n) * H := by
  -- Dehomogenise: `F = f.homogenize m`, `G = g.homogenize n` and `H = P.homogenize (m + n - 1)`
  -- with `deg f ≤ m`, `deg g ≤ n` and `deg P ≤ m + n - 1 < m + n`.
  set f : R[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
  set g : R[X] := MvPolynomial.aeval ![Polynomial.X, 1] G
  set P : R[X] := MvPolynomial.aeval ![Polynomial.X, 1] H
  have hf : f.natDegree ≤ m := hF.natDegree_aeval_X_one_le
  have hg : g.natDegree ≤ n := hG.natDegree_aeval_X_one_le
  have hPdeg : P.degree < ↑(m + n) :=
    (degree_le_of_natDegree_le hH.natDegree_aeval_X_one_le).trans_lt
      (by exact_mod_cast Nat.sub_lt (by lia) one_pos)
  obtain ⟨p, q, hp, hq, key⟩ := exists_mul_add_mul_eq_C_resultant_mul hf hg hPdeg
  refine ⟨p.homogenize (n - 1), q.homogenize (m - 1),
    isHomogeneous_homogenize _, isHomogeneous_homogenize _, ?_⟩
  -- Homogenise `f p + g q = Res · P` in degree `m + n - 1`.
  have hgq := homogenize_mul_of_degree_lt g q hg hq
  rw [add_comm n m] at hgq
  have h := congr(homogenize $key (m + n - 1))
  rw [homogenize_add, homogenize_mul_of_degree_lt f p hf hp, hgq, homogenize_C_mul,
    homogenize_eq_of_isHomogeneous hH rfl, homogenize_eq_of_isHomogeneous hF rfl,
    homogenize_eq_of_isHomogeneous hG rfl] at h
  rw [binaryResultant_def, ← h, mul_comm _ F, mul_comm _ G]

/-- *The resultant as a Nullstellensatz certificate*, for a power of a variable: for binary forms
{lean}`F` and {lean}`G` homogeneous of degrees {lean}`m` and {lean}`n` with $`m + n \ge 1` and each
variable $`X_k`, there are binary forms $`A` and $`B`, homogeneous of degrees $`n - 1` and $`m - 1`,
with $`A F + B G = \operatorname{Res}_{m,n}(F, G) \cdot X_k^{m + n - 1}`. -/
theorem exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow {F G : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (k : Fin 2) :
    ∃ A B : MvPolynomial (Fin 2) R, A.IsHomogeneous (n - 1) ∧ B.IsHomogeneous (m - 1) ∧
      A * F + B * G = C (F.binaryResultant G m n) * X k ^ (m + n - 1) :=
  hF.exists_mul_add_mul_eq_C_binaryResultant_mul hG hmn (isHomogeneous_X_pow k _)

/-- At a common zero {lean}`x` of binary forms {lean}`F` and {lean}`G` of degrees {lean}`m` and
{lean}`n` with $`m + n \ge 1`, the resultant satisfies
$`\operatorname{Res}_{m,n}(F, G) \cdot x_k^{m + n - 1} = 0` for each coordinate $`x_k`. -/
theorem binaryResultant_mul_pow_eq_zero_of_eval_eq_zero {F G : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0)
    {x : Fin 2 → R} (hFx : eval x F = 0) (hGx : eval x G = 0) (k : Fin 2) :
    F.binaryResultant G m n * x k ^ (m + n - 1) = 0 := by
  obtain ⟨A, B, -, -, h⟩ := hF.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow hG hmn k
  simpa [hFx, hGx] using congr(eval x $h).symm

/-- Over a ring without zero divisors, binary forms of degrees {lean}`m` and {lean}`n` with
$`m + n \ge 1` and nonzero resultant $`\operatorname{Res}_{m,n}(F, G)` have no common zero besides
$`0`. -/
theorem eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero [NoZeroDivisors R]
    {F G : MvPolynomial (Fin 2) R} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hmn : m ≠ 0 ∨ n ≠ 0) (hres : F.binaryResultant G m n ≠ 0) {x : Fin 2 → R}
    (hFx : eval x F = 0) (hGx : eval x G = 0) : x = 0 := by
  funext k
  exact eq_zero_of_pow_eq_zero <| (mul_eq_zero.mp <|
    hF.binaryResultant_mul_pow_eq_zero_of_eval_eq_zero hG hmn hFx hGx k).resolve_left hres

section Field

variable {K : Type*} [Field K] (L : Type*) [Field L] [IsAlgClosed L] [Algebra K L]

/-- Over a field {lean}`K`, binary forms {lean}`F` and {lean}`G` homogeneous of degrees {lean}`m`
and {lean}`n` whose resultant $`\operatorname{Res}_{m,n}(F, G)` vanishes have a common nonzero zero
in $`L^2` for every algebraically closed field {lean}`L` containing {lean}`K`. -/
theorem exists_aeval_eq_zero_of_binaryResultant_eq_zero {F G : MvPolynomial (Fin 2) K}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hres : F.binaryResultant G m n = 0) :
    ∃ x : Fin 2 → L, x ≠ 0 ∧ MvPolynomial.aeval x F = 0 ∧ MvPolynomial.aeval x G = 0 := by
  wlog hFm : (MvPolynomial.aeval ![Polynomial.X, 1] F : K[X]).coeff m ≠ 0 generalizing F G m n
  · by_cases hGn : (MvPolynomial.aeval ![Polynomial.X, 1] G : K[X]).coeff n ≠ 0
    · obtain ⟨x, hx, hGx, hFx⟩ :=
        this hG hF (by rw [binaryResultant_comm, hres, mul_zero]) hGn
      exact ⟨x, hx, hFx, hGx⟩
    · -- Both forms vanish at `∞ = [1 : 0]`.
      refine ⟨![1, 0], by simp [funext_iff], ?_, ?_⟩
      · rw [← homogenize_eq_of_isHomogeneous hF rfl, aeval_homogenize_one_zero,
          not_not.mp hFm, map_zero]
      · rw [← homogenize_eq_of_isHomogeneous hG rfl, aeval_homogenize_one_zero,
          not_not.mp hGn, map_zero]
  -- Now `f = F(X, 1)` has degree exactly `m`, so the resultant of `F` and `G` is a nonzero
  -- multiple of the resultant of `f` and `g = G(X, 1)` at their actual degrees.
  rw [binaryResultant_def] at hres
  set f : K[X] := MvPolynomial.aeval ![Polynomial.X, 1] F with hf_def
  set g : K[X] := MvPolynomial.aeval ![Polynomial.X, 1] G with hg_def
  have hf : f.natDegree = m := le_antisymm hF.natDegree_aeval_X_one_le (le_natDegree_of_ne_zero hFm)
  have hg : g.natDegree ≤ n := hG.natDegree_aeval_X_one_le
  have hfg : f.resultant g = 0 := by
    rw [← Nat.add_sub_cancel' hg, resultant_add_right_deg (hg := le_rfl)] at hres
    simpa [hf, hFm] using hres
  -- A common root `a` of `f` and `g` in `L` gives the common zero `[a : 1]`.
  obtain ⟨a, hfa, hga⟩ : ∃ a : L, Polynomial.aeval a f = 0 ∧ Polynomial.aeval a g = 0 := by
    by_contra! hne
    refine (resultant_eq_zero_iff.mp hfg).2 <|
      (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L f g).mpr fun a ↦ ?_
    exact or_iff_not_imp_left.mpr fun h ↦ hne a (not_not.mp h)
  refine ⟨![a, 1], by simp [funext_iff], ?_, ?_⟩
  · rw [← homogenize_eq_of_isHomogeneous hF hf_def.symm, aeval_homogenize hf.le _ (by simp)]
    simp [hfa]
  · rw [← homogenize_eq_of_isHomogeneous hG hg_def.symm, aeval_homogenize hg _ (by simp)]
    simp [hga]

/-- *The resultant vanishes exactly at a common zero.* Over a field {lean}`K`, binary forms
{lean}`F` and {lean}`G` homogeneous of degrees {lean}`m` and {lean}`n` with $`m + n \ge 1` have
resultant $`\operatorname{Res}_{m,n}(F, G) = 0` if and only if they have a common nonzero zero in
$`L^2`, for any algebraically closed field {lean}`L` containing {lean}`K`; that is, a common zero in
$`\mathbb{P}^1(L)`. -/
theorem binaryResultant_eq_zero_iff {F G : MvPolynomial (Fin 2) K} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0) :
    F.binaryResultant G m n = 0 ↔
      ∃ x : Fin 2 → L, x ≠ 0 ∧ MvPolynomial.aeval x F = 0 ∧ MvPolynomial.aeval x G = 0 := by
  refine ⟨hF.exists_aeval_eq_zero_of_binaryResultant_eq_zero L hG,
    fun ⟨x, hx, hFx, hGx⟩ ↦ by_contra fun hres ↦ hx ?_⟩
  refine (hF.map (algebraMap K L)).eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero
    (hG.map _) hmn ?_ (by rwa [eval_map, ← aeval_def]) (by rwa [eval_map, ← aeval_def])
  rwa [binaryResultant_map, _root_.map_ne_zero]

end Field

end IsHomogeneous

end MvPolynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- On homogenisations, the resultant of binary forms is Mathlib's resultant of the polynomials. No
degree bound is needed: homogenising in degree {lean}`m` keeps exactly the coefficients of index at
most {lean}`m`, which are the ones the resultant with formal degree {lean}`m` uses. -/
@[simp]
theorem binaryResultant_homogenize (p q : R[X]) (m n : ℕ) :
    (p.homogenize m).binaryResultant (q.homogenize n) m n = p.resultant q m n := by
  rw [MvPolynomial.binaryResultant_def]
  exact resultant_congr_of_coeff_eq (fun i hi ↦ coeff_aeval_homogenize_X_one p hi)
    (fun i hi ↦ coeff_aeval_homogenize_X_one q hi)

/-- The standard lift ({lean}`p.homogenize p.natDegree`,
{lean}`(MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ p.natDegree`) of a polynomial map has resultant
{lean}`p.leadingCoeff ^ p.natDegree`. -/
@[simp]
theorem binaryResultant_toTupleMvPolynomial (p : R[X]) :
    (p.toTupleMvPolynomial 0).binaryResultant (p.toTupleMvPolynomial 1) p.natDegree
      p.natDegree = p.leadingCoeff ^ p.natDegree := by
  have h₁ : (MvPolynomial.aeval ![X, 1] (p.toTupleMvPolynomial 1) : R[X]) = 1 := by
    simp [toTupleMvPolynomial_one_eq]
  rw [MvPolynomial.binaryResultant_def, toTupleMvPolynomial_zero_eq,
    aeval_homogenize_X_one _ le_rfl, h₁, resultant_one_right, coeff_natDegree]

end Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The resultant of the linear forms $`(M_{00} X_0 + M_{01} X_1, M_{10} X_0 + M_{11} X_1)` given by
the rows of a $`2 \times 2` matrix {lean}`M` is {lean}`det M`. -/
theorem binaryResultant_toMvPolynomial (M : Matrix (Fin 2) (Fin 2) R) :
    (M.toMvPolynomial 0).binaryResultant (M.toMvPolynomial 1) 1 1 = M.det := by
  have h (i : Fin 2) : M.toMvPolynomial i =
      .C (M i 0) * .X 0 + .C (M i 1) * .X 1 := by
    simp [toMvPolynomial, Fin.sum_univ_two, MvPolynomial.C_mul_X_eq_monomial]
  rw [h, h, MvPolynomial.binaryResultant_C_mul_X_add_C_mul_X, det_fin_two]

end Matrix
