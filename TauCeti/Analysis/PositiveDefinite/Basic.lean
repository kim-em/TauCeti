/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive-definite functions on an involutive additive monoid

A complex-valued function $`F` on an additive monoid $`M` equipped with an involution {name}`star`
(an {name}`AddMonoid` with a {name}`StarAddMonoid` structure) is *positive definite* when, for every
finite family $`(c_i, a_i)` of scalars $`c_i : \mathbb{C}` and points $`a_i : M`, the Hermitian form
$`\sum_{i,j} c_i \cdot \operatorname{conj}(c_j) \cdot F(a_i + a_j^\star)` is a nonnegative real
number. The involution $`a_j^\star` inside the argument is what makes this the right notion on an
involutive semigroup (Berg–Christensen– Ressel): on a finite-dimensional real inner-product space
with $`a^\star = -a` it specialises to the classical translation-invariant positive-definiteness
$`\sum c_i \operatorname{conj}(c_j) F(a_i - a_j) \ge 0`, and on the product monoid
$`\mathbb{R}\ge0 \times V` it produces the BCR involution $`(t, a)^\star = (t, -a)`.

This file introduces the predicate {forward}`TauCeti.IsPositiveDefinite` at this general level and
develops its basic algebraic API: the value at $`0` is real and nonnegative, the function is
conjugate symmetric in the involution, it satisfies the Cauchy–Schwarz inequality coming from the
$`2 \times 2` sub-form, and the class is closed under sums and nonnegative complex scalar multiples,
with the Schur pointwise product closure and nonnegative constants as examples.

## Main declarations

* {forward}`TauCeti.IsPositiveDefinite`: the positive-definiteness predicate for
  $`F : M \to \mathbb{C}`.
* {forward}`TauCeti.IsPositiveDefinite.sum_nonneg`: nonnegativity for arbitrary finite families.
* {forward}`TauCeti.IsPositiveDefinite.quadForm_two_nonneg`: nonnegativity of the $`2 \times 2`
  sub-form.
* {forward}`TauCeti.IsPositiveDefinite.map_zero_nonneg`: $`0 \le F 0`.
* {forward}`TauCeti.IsPositiveDefinite.map_zero_im`: $`\operatorname{Im}(F(0)) = 0`.
* {forward}`TauCeti.IsPositiveDefinite.map_zero_re_nonneg`: $`0 \le \operatorname{Re}(F(0))`.
* {forward}`TauCeti.IsPositiveDefinite.map_zero_eq_ofReal_re`: $`F(0) = \operatorname{Re}(F(0))`,
  viewed as a complex number.
* {forward}`TauCeti.IsPositiveDefinite.map_zero_re_pos_of_ne_zero`: if $`F 0 \ne 0`, then
  $`0 < \operatorname{Re}(F(0))`.
* {forward}`TauCeti.IsPositiveDefinite.conj_symm`:
  $`\operatorname{conj}(F(b + a^\star)) = F(a + b^\star)`.
* {forward}`TauCeti.IsPositiveDefinite.normSq_le`: the Cauchy–Schwarz inequality
  $`\|F(a + b^\star)\|^2 \le \operatorname{Re}(F(a + a^\star)) \cdot \operatorname{Re}(F(b + b^\star))`.
* {forward}`TauCeti.IsPositiveDefinite.norm_apply_add_star_le`: a uniform bound at the "norm points"
  $`a + \operatorname{star}(a)` bounds every value $`F(p + \operatorname{star}(q))`.
* {forward}`TauCeti.IsPositiveDefinite.norm_apply_le_map_zero_re_of_add_star_eq_zero`:
  $`\|F(a)\| \le \operatorname{Re}(F(0))` when {forward_lean}`a + star a = 0`, with the
  additive-group corollary
  {forward}`TauCeti.IsPositiveDefinite.norm_apply_le_map_zero_re_of_star_eq_neg` for
  {forward_lean}`star a = -a`.
* {forward}`TauCeti.IsPositiveDefinite.apply_eq_zero_of_map_zero_re_eq_zero`:
  $`\operatorname{Re}(F(0)) = 0` forces $`F` to vanish identically.
* {forward}`TauCeti.IsPositiveDefinite.posSemidef`: a positive-definite function gives the
  positive-definite kernel $`(a, b) \mapsto F(a + \operatorname{star}(b))`.
* {forward}`TauCeti.IsPositiveDefinite.of_posSemidef`: conversely, if the kernel
  $`(a, b) \mapsto F(a + \operatorname{star}(b))` is positive definite then $`F` is positive
  definite.
* {forward}`TauCeti.IsPositiveDefinite.add`, {forward}`TauCeti.IsPositiveDefinite.sum`,
  {forward}`TauCeti.IsPositiveDefinite.const_mul`, {forward}`TauCeti.IsPositiveDefinite.mul`,
  {forward}`TauCeti.IsPositiveDefinite.prod`, {forward}`TauCeti.isPositiveDefinite_const`: closure
  properties and examples.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, _Harmonic Analysis on Semigroups_ (GTM 100, 1984),
  Chapter 3.
-/

public section

open ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

variable {M : Type*} [AddMonoid M] [StarAddMonoid M] {F G : M → ℂ}

/-- A function $`F : M \to \mathbb{C}` on an involutive additive monoid is *positive definite* when,
for every finite family of scalars $`c : \operatorname{Fin}(n) \to \mathbb{C}` and points
$`v : \operatorname{Fin}(n) \to M`, the Hermitian form
$`\sum_{i,j} c(i) \cdot \operatorname{conj}(c(j)) \cdot F(v(i) + \operatorname{star}(v(j)))` is a
nonnegative real number (using the order on $`\mathbb{C}` for which $`0 \le z` means $`z` is real
and nonnegative). -/
@[expose] def IsPositiveDefinite (F : M → ℂ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ) (v : Fin n → M),
    0 ≤ ∑ i, ∑ j, c i * conj (c j) * F (v i + star (v j))

namespace IsPositiveDefinite

/-- Positive-definiteness holds for an arbitrary finite index type, not just {forward_lean}`Fin n`:
for every finite family of scalars $`c : \iota \to \mathbb{C}` and points $`v : \iota \to M`, the
Hermitian form
$`\sum_{i,j} c(i) \cdot \operatorname{conj}(c(j)) \cdot F(v(i) + \operatorname{star}(v(j)))` is a
nonnegative real number. -/
theorem sum_nonneg (hF : IsPositiveDefinite F) {ι : Type*} [Fintype ι] (c : ι → ℂ) (v : ι → M) :
    0 ≤ ∑ i, ∑ j, c i * conj (c j) * F (v i + star (v j)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := hF (Fintype.card ι) (fun i => c (e i)) (fun i => v (e i))
  refine le_of_le_of_eq h ?_
  exact Fintype.sum_equiv e _ _ fun i =>
    Fintype.sum_equiv e _ _ fun j => rfl

/-- The $`2 \times 2` Hermitian sub-form of a positive-definite function at the points $`a, b` with
coefficients $`c_0, c_1` is nonnegative. -/
theorem quadForm_two_nonneg (hF : IsPositiveDefinite F) (a b : M) (c₀ c₁ : ℂ) :
    0 ≤ c₀ * conj c₀ * F (a + star a) + c₀ * conj c₁ * F (a + star b)
      + c₁ * conj c₀ * F (b + star a) + c₁ * conj c₁ * F (b + star b) := by
  have h := hF 2 ![c₀, c₁] ![a, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact le_of_le_of_eq h (by ring)

/-- A positive-definite function takes a real, nonnegative value at every "norm point"
{lean}`a + star a`. -/
theorem add_star_self_nonneg (hF : IsPositiveDefinite F) (a : M) : 0 ≤ F (a + star a) := by
  have h := hF 1 ![1] ![a]
  simpa [Fin.sum_univ_one] using h

/-- The value of a positive-definite function at a "norm point" {lean}`a + star a` has zero
imaginary part. -/
theorem add_star_self_im (hF : IsPositiveDefinite F) (a : M) : (F (a + star a)).im = 0 :=
  ((Complex.nonneg_iff.mp (hF.add_star_self_nonneg a)).2).symm

/-- The value of a positive-definite function at a "norm point" {lean}`a + star a` has nonnegative
real part. -/
theorem add_star_self_re_nonneg (hF : IsPositiveDefinite F) (a : M) : 0 ≤ (F (a + star a)).re :=
  (Complex.nonneg_iff.mp (hF.add_star_self_nonneg a)).1

/-- The value of a positive-definite function at $`0` is real and nonnegative. -/
theorem map_zero_nonneg (hF : IsPositiveDefinite F) : 0 ≤ F 0 := by
  simpa [star_zero] using hF.add_star_self_nonneg 0

/-- The value of a positive-definite function at $`0` has zero imaginary part. -/
@[simp]
theorem map_zero_im (hF : IsPositiveDefinite F) : (F 0).im = 0 :=
  ((Complex.nonneg_iff.mp hF.map_zero_nonneg).2).symm

/-- The real part of the value of a positive-definite function at $`0` is nonnegative. -/
theorem map_zero_re_nonneg (hF : IsPositiveDefinite F) : 0 ≤ (F 0).re :=
  (Complex.nonneg_iff.mp hF.map_zero_nonneg).1

/-- The value at the origin of a positive-definite function is equal to the real number
{lean}`(F 0).re`, viewed as a complex number. -/
theorem map_zero_eq_ofReal_re (hF : IsPositiveDefinite F) : F 0 = ((F 0).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hF.map_zero_im

/-- If a positive-definite function is nonzero at the origin, then the real part of that value is
strictly positive. -/
theorem map_zero_re_pos_of_ne_zero (hF : IsPositiveDefinite F) (h0 : F 0 ≠ 0) :
    0 < (F 0).re := by
  refine lt_of_le_of_ne hF.map_zero_re_nonneg ?_
  intro hre
  apply h0
  apply Complex.ext
  · exact hre.symm
  · simpa using hF.map_zero_im

/-- A positive-definite function is conjugate symmetric in the involution:
{lean}`conj (F (b + star a)) = F (a + star b)`. -/
@[simp]
theorem conj_symm (hF : IsPositiveDefinite F) (a b : M) :
    conj (F (b + star a)) = F (a + star b) := by
  -- The diagonal entries `F (a + star a)`, `F (b + star b)` are real.
  have hp := hF.add_star_self_im a
  have hq := hF.add_star_self_im b
  -- Coefficients `(1, 1)` force the imaginary parts of the off-diagonal entries to be opposite.
  have him : (F (b + star a)).im + (F (a + star b)).im = 0 := by
    have h := (Complex.nonneg_iff.mp (hF.quadForm_two_nonneg a b 1 1)).2
    simp [Complex.add_im, hp, hq] at h
    linarith
  -- Coefficients `(1, I)` force the real parts of the off-diagonal entries to be equal.
  have hre : (F (b + star a)).re = (F (a + star b)).re := by
    have h := (Complex.nonneg_iff.mp (hF.quadForm_two_nonneg a b 1 Complex.I)).2
    simp [Complex.add_im, Complex.mul_im, hp, hq] at h
    linarith
  apply Complex.ext
  · rw [Complex.conj_re]; exact hre
  · rw [Complex.conj_im]; linarith

/-- A positive-definite function {lean}`F` induces the positive-definite kernel
$`K(a, b) = F(a + b^\star)`. This is the forward half of the function ↔ kernel correspondence. -/
theorem posSemidef (hF : IsPositiveDefinite F) :
    Matrix.PosSemidef (fun a b => F (a + star b)) :=
  posSemidef_iff_finite_sum.mpr
    ⟨fun a b => by simpa only [RCLike.star_def] using hF.conj_symm b a,
      fun {_ι : Type} _ v x => by
      have h := hF.sum_nonneg (fun i => conj (x i)) v
      refine le_of_le_of_eq h ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, Complex.conj_conj]
      ring⟩

/-- If the kernel $`K(a, b) = F(a + b^\star)` is positive definite, then so is the function
{lean}`F`. This is the reverse half of the function ↔ kernel correspondence. -/
theorem of_posSemidef
    (hK : Matrix.PosSemidef (fun a b => F (a + star b))) : IsPositiveDefinite F := by
  obtain ⟨_, hpos⟩ := posSemidef_iff_finite_sum.mp hK
  intro n c v
  have h := hpos v (fun i => conj (c i))
  refine le_of_le_of_eq h ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.conj_conj]
  ring

/-- The Cauchy–Schwarz inequality for a positive-definite function: the squared norm of an
off-diagonal value is bounded by the product of the two diagonal values. -/
theorem normSq_le (hF : IsPositiveDefinite F) (a b : M) :
    Complex.normSq (F (a + star b))
      ≤ (F (a + star a)).re * (F (b + star b)).re :=
  hF.posSemidef.normSq_le a b

/-- A positive-definite function bounded at the "norm points" $`a + \operatorname{star}(a)` is
bounded at every point of the form {lean}`p + star q`, by Cauchy--Schwarz for its kernel. -/
theorem norm_apply_add_star_le {C : ℝ} (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (p q : M) : ‖F (p + star q)‖ ≤ C :=
  hF.posSemidef.norm_le_of_norm_apply_self_le hbdd p q

/-- If {lean}`a + star a = 0`, then a positive-definite function is bounded at {lean}`a` by its
value at zero. -/
theorem norm_apply_le_map_zero_re_of_add_star_eq_zero (hF : IsPositiveDefinite F)
    (a : M) (ha : a + star a = 0) : ‖F a‖ ≤ (F 0).re := by
  refine le_of_sq_le_sq ?_ hF.map_zero_re_nonneg
  simpa [Complex.normSq_eq_norm_sq, pow_two, ha, star_zero] using hF.normSq_le a 0

-- Not a `simp` lemma: the conclusion is `F a = 0` with `F` a variable, so the left-hand side has
-- a variable head symbol. Lean rejects the tag outright ("the theorem will be tried on every simp
-- step"), and `warningAsError` makes that a build failure. The sibling bound
-- `norm_apply_le_map_zero_re_of_add_star_eq_zero` is untagged for the same reason.
/-- *A positive-definite function with {lean}`(F 0).re = 0` vanishes identically.*

No hypothesis on the point is required, and none on the ambient structure beyond an
involutive additive monoid ({name}`AddMonoid` and {name}`StarAddMonoid`). -/
theorem apply_eq_zero_of_map_zero_re_eq_zero (hF : IsPositiveDefinite F)
    (h0 : (F 0).re = 0) (a : M) : F a = 0 := by
  have hzero : F (0 + star 0) = 0 := by simpa [h0] using hF.map_zero_eq_ofReal_re
  simpa using hF.posSemidef.eq_zero_of_apply_self_eq_zero_right
    (a := a) (b := 0) hzero

section Group

variable {N : Type*} [AddGroup N] [StarAddMonoid N] {H : N → ℂ}

/-- If the involution negates the point {lean}`a`, then a positive-definite function is bounded at
{lean}`a` by its value at zero. In particular this applies on an additive group whose involution is
negation. -/
theorem norm_apply_le_map_zero_re_of_star_eq_neg (hH : IsPositiveDefinite H)
    (a : N) (hstar_a : star a = -a) : ‖H a‖ ≤ (H 0).re :=
  hH.norm_apply_le_map_zero_re_of_add_star_eq_zero a (by rw [hstar_a, add_neg_cancel])

end Group

/-- Positive-definite functions are closed under addition. -/
theorem add (hF : IsPositiveDefinite F) (hG : IsPositiveDefinite G) :
    IsPositiveDefinite (fun x => F x + G x) :=
  of_posSemidef <|
    hF.posSemidef.add hG.posSemidef

/-- Positive-definite functions are closed under multiplication by a nonnegative complex scalar. -/
theorem const_mul {k : ℂ} (hk : 0 ≤ k) (hF : IsPositiveDefinite F) :
    IsPositiveDefinite (fun x => k * F x) :=
  of_posSemidef <|
    hF.posSemidef.smul hk

/-- Positive-definite functions are closed under pointwise multiplication (Schur product). -/
theorem mul (hF : IsPositiveDefinite F) (hG : IsPositiveDefinite G) :
    IsPositiveDefinite (fun x => F x * G x) :=
  of_posSemidef <|
    hF.posSemidef.hadamard hG.posSemidef

end IsPositiveDefinite

/-- A nonnegative real constant is a positive-definite function. -/
theorem isPositiveDefinite_const {k : ℂ} (hk : 0 ≤ k) :
    IsPositiveDefinite (fun _ : M => k) :=
  IsPositiveDefinite.of_posSemidef <|
    posSemidef_const_of_nonneg hk

/-- The zero function is positive definite. -/
theorem isPositiveDefinite_zero : IsPositiveDefinite (fun _ : M => (0 : ℂ)) :=
  isPositiveDefinite_const le_rfl

namespace IsPositiveDefinite

/-- Positive-definite functions are closed under finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {F : ι → M → ℂ} (hF : ∀ i ∈ s, IsPositiveDefinite (F i)) :
    IsPositiveDefinite (fun x => ∑ i ∈ s, F i x) := by
  apply of_posSemidef
  have heq : (∑ i ∈ s, fun a b : M => F i (a + star b)) =
      (fun a b : M => ∑ i ∈ s, F i (a + star b)) := by ext; simp
  exact heq ▸ Matrix.posSemidef_sum s (fun i hi => (hF i hi).posSemidef)

/-- Positive-definite functions are closed under finite products (Schur product). -/
theorem prod {ι : Type*} {s : Finset ι} {F : ι → M → ℂ} (hF : ∀ i ∈ s, IsPositiveDefinite (F i)) :
    IsPositiveDefinite (fun x => ∏ i ∈ s, F i x) :=
  of_posSemidef <|
    posSemidef_schur_finset_prod fun i hi => (hF i hi).posSemidef

end IsPositiveDefinite

end TauCeti
