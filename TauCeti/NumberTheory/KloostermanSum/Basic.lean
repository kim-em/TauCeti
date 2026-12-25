/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.HyperKloosterman.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kloosterman sums over a finite commutative ring

For a finite commutative ring $`R`, a multiplicative character $`\chi` (a {name}`MulChar` from $`R`
to $`R'`), an additive character $`\psi` (an {name}`AddChar` from $`R` to $`R'`) and $`a, b \in R`,
the Kloosterman sum is

  $`K(\chi, \psi; a, b) = \sum_{x \in R^x} \chi(x) \psi(a x + b x^{-1})`.

The sum runs over the units of $`R`. On a finite field with $`q` elements, for complex-valued
characters with $`\psi \ne 1` and for $`(a, b) \ne (0, 0)`, it is the Kloosterman sum of Weil's
bound $`|K(\chi; a, b)| \le 2 \sqrt{q}`. On {forward_lean}`ZMod c` with
{name (scope := "Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar")}`ZMod.stdAddChar` it is
the sum $`S_\chi(a, b; c)`.

This file proves the elementary identities. With $`b = 0` the sum is the Gauss sum of $`\chi` and
$`x \mapsto \psi(a x)`, since $`\chi` vanishes off the units. The substitution $`x \mapsto x^{-1}`
exchanges $`a` and $`b` and inverts $`\chi`, and the substitution $`x \mapsto u^{-1} x` for a unit
$`u` gives $`K(\chi; u a, u^{-1} b) = \chi^{-1}(u) K(\chi; a, b)`. Over $`\mathbb{C}`, conjugation
inverts both characters, so the sum with $`\chi = 1` is real, and the sum with a quadratic $`\chi`
is real or purely imaginary according as $`\chi(-1) = 1` or $`\chi(-1) = -1`. For units $`a, b` the
sum with $`\chi = 1` is the rank-two hyper-Kloosterman sum
$`\operatorname{hyperKloosterman}(R, 2, \psi, a b)`, through the bijection
$`x \mapsto (a x, b x^{-1})` from $`R^x` onto the pairs of units with product $`a b`.

Summed against a multiplicative character $`\theta` in the second frequency, the Kloosterman sum is
a product of two Gauss sums,
$`\sum_{b \in R^x} \theta(b) K(\chi, \psi; a, b) = g(\theta, \psi) g(\chi \theta, \psi_a)` with
$`\psi_a` defined as {name}`AddChar.mulShift` $`\psi` $`a`. For a unit $`x`, the sum over $`b` is
$`K(\theta, \psi; x^{-1}, 0) = \theta(x) g(\theta, \psi)`, the evaluation of
{forward}`TauCeti.kloostermanSum_unit_zero`: it is the shifted Gauss sum
$`g(\theta, \psi_{x^{-1}})`, and Mathlib's {name}`gaussSum_mulShift_eq` removes the shift. Fourier
inversion of this transform on $`R^x` expresses the Kloosterman sum through Gauss sums
({module -checked}`TauCeti.NumberTheory.KloostermanSum.GaussExpansion`).

## Main definitions

* $`\operatorname{kloostermanSum}(\chi, \psi, a, b)`: the Kloosterman sum
  $`\sum_{x \in R^x} \chi(x) \psi(a x + b x^{-1})`.

## Main results

* {forward}`TauCeti.kloostermanSum_zero_right`: $`K(\chi, \psi; a, 0)` is the Gauss sum of $`\chi`
  and $`x \mapsto \psi(a x)`.
* {forward}`TauCeti.kloostermanSum_unit_zero`, {forward}`TauCeti.kloostermanSum_zero_unit`: for a
  unit $`u`, $`K(\chi; u, 0) = \chi^{-1}(u) g(\chi, \psi)` and
  $`K(\chi; 0, u) = \chi(u) g(\chi^{-1}, \psi)`.
* {forward}`TauCeti.sum_mulChar_mul_kloostermanSum`: the multiplicative transform in the second
  frequency,
  $`\sum_{b \in R^x} \theta(b) K(\chi, \psi; a, b) = g(\theta, \psi) g(\chi \theta, \psi_a)`.
* {forward}`TauCeti.kloostermanSum_one_zero_right`: over a finite field, with values in a domain,
  $`K(1; a, 0) = -1` for $`a \ne 0` and $`\psi \ne 1`.
* {forward}`TauCeti.kloostermanSum_inv_comm`: $`K(\chi^{-1}; b, a) = K(\chi; a, b)`.
* {forward}`TauCeti.kloostermanSum_mul_mul_inv`:
  $`K(\chi; u a, u^{-1} b) = \chi^{-1}(u) K(\chi; a, b)` for a unit $`u`.
* {forward}`TauCeti.kloostermanSum_unit_left`: $`K(\chi; u, b) = \chi^{-1}(u) K(\chi; 1, u b)` for a
  unit $`u`.
* {forward}`TauCeti.kloostermanSum_neg_neg`, {forward}`TauCeti.kloostermanSum_inv_addChar`:
  $`K(\chi; -a, -b) = \chi(-1) K(\chi; a, b)`, and $`\psi^{-1}` in place of $`\psi` replaces
  $`(a, b)` by $`(-a, -b)`.
* {forward}`TauCeti.star_kloostermanSum_eq`, {forward}`TauCeti.kloostermanSum_inv_eq_conj`: over
  $`\mathbb{C}`, $`\operatorname{conj} K(\chi, \psi; a, b) = K(\chi^{-1}, \psi^{-1}; a, b)` and
  $`K(\chi^{-1}, \psi; a, b) = \chi(-1) \operatorname{conj} K(\chi, \psi; a, b)`, as Mathlib's
  {name}`star_gaussSum_eq` and {name}`gaussSum_inv_eq_conj` for Gauss sums.
* {forward}`TauCeti.star_kloostermanSum_one`, {forward}`TauCeti.star_kloostermanSum_of_isQuadratic`:
  $`K(1; a, b)` is real, and $`\operatorname{conj} K(\chi; a, b) = \chi(-1) K(\chi; a, b)` for a
  quadratic $`\chi`.
* {forward}`TauCeti.kloostermanSum_one_eq_hyperKloosterman`: for units $`a, b`, $`K(1, \psi; a, b)`
  is the rank-two hyper-Kloosterman sum at $`a b`.
* {forward}`TauCeti.kloostermanSum_zero_zero`, {forward}`TauCeti.kloostermanSum_addChar_one`: the
  degenerate parameters. $`K(\chi, \psi; 0, 0)` and $`K(\chi, 1; a, b)` are
  $`\sum_{x \in R^x} \chi(x)`, with values in any commutative semiring.
* {forward}`TauCeti.kloostermanSum_one_zero_zero`,
  {forward}`TauCeti.kloostermanSum_zero_zero_eq_zero`,
  {forward}`TauCeti.kloostermanSum_one_addChar_one`,
  {forward}`TauCeti.kloostermanSum_addChar_one_eq_zero`: these sums are $`\# R^x` for $`\chi = 1`,
  and $`0` otherwise when the values lie in a domain.

## References

* H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloquium Publications 53, 2004,
  §11.7.
* R. Lidl and H. Niederreiter, _Finite Fields_, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §5.5.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [Finite R]

section Semiring

variable {R' : Type*} [CommSemiring R']

/-- The Kloosterman sum $`K(\chi, \psi; a, b) = \sum_{x \in R^x} \chi(x) \psi(a x + b x^{-1})` over
the units of a finite commutative ring {lean}`R`. -/
noncomputable def kloostermanSum (χ : MulChar R R') (ψ : AddChar R R') (a b : R) : R' := by
  classical
  letI := Fintype.ofFinite R
  exact ∑ x : Rˣ, χ x * ψ (a * x + b * ↑x⁻¹)

/-- The defining sum of {name}`kloostermanSum`, for any {name}`Fintype` instance on $`R^x`. -/
theorem kloostermanSum_def [Fintype Rˣ] (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ a b = ∑ x : Rˣ, χ x * ψ (a * x + b * ↑x⁻¹) := by
  unfold kloostermanSum
  congr!

/-- Shifting the additive character by {lean}`u` multiplies both frequencies by {lean}`u`. -/
theorem kloostermanSum_mulShift (χ : MulChar R R') (ψ : AddChar R R') (u a b : R) :
    kloostermanSum χ (ψ.mulShift u) a b = kloostermanSum χ ψ (u * a) (u * b) := by
  classical
  let := Fintype.ofFinite R
  simp only [kloostermanSum_def, AddChar.mulShift_apply, mul_add, mul_assoc]

/-- *Symmetry.* The substitution $`x \mapsto x^{-1}` gives $`K(\chi^{-1}; b, a) = K(\chi; a, b)`. -/
theorem kloostermanSum_inv_comm (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ⁻¹ ψ b a = kloostermanSum χ ψ a b := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_def, kloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, MulChar.inv_apply_coe, inv_inv, add_comm]

/-- *Scaling.* For a unit {lean}`u`, the substitution $`x \mapsto u^{-1} x` gives
$`K(\chi; u a, u^{-1} b) = \chi^{-1}(u) K(\chi; a, b)`. -/
theorem kloostermanSum_mul_mul_inv (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) (a b : R) :
    kloostermanSum χ ψ (u * a) (↑u⁻¹ * b) = χ⁻¹ u * kloostermanSum χ ψ a b := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_def, kloostermanSum_def, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  have hχ : χ⁻¹ u * χ ↑(u * x) = χ x := by
    rw [MulChar.inv_apply_coe, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
  have harg : a * ↑(u * x) + b * ↑(u * x)⁻¹ = u * a * x + ↑u⁻¹ * b * ↑x⁻¹ := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    ring
  rw [Equiv.coe_mulLeft, ← mul_assoc, hχ, harg]

/-- For a unit {lean}`u` in the first frequency, $`K(\chi; u, b) = \chi^{-1}(u) K(\chi; 1, u b)`:
the sum depends on $`u b` and on $`\chi(u)`. -/
theorem kloostermanSum_unit_left (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) (b : R) :
    kloostermanSum χ ψ u b = χ⁻¹ u * kloostermanSum χ ψ 1 (u * b) := by
  rw [← kloostermanSum_mul_mul_inv, mul_one, ← mul_assoc, Units.inv_mul, one_mul]

/-- The substitution $`x \mapsto -x` gives $`K(\chi; -a, -b) = \chi(-1) K(\chi; a, b)`. -/
theorem kloostermanSum_neg_neg (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ (-a) (-b) = χ (-1) * kloostermanSum χ ψ a b := by
  have h := kloostermanSum_mul_mul_inv χ ψ (-1) a b
  rw [MulChar.inv_apply_coe] at h
  simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul] using h

/-- Replacing {lean}`ψ` by $`\psi^{-1}` replaces $`(a, b)` by $`(-a, -b)`. -/
theorem kloostermanSum_inv_addChar (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ⁻¹ a b = kloostermanSum χ ψ (-a) (-b) := by
  classical
  have := Fintype.ofFinite R
  simp only [kloostermanSum_def, AddChar.inv_apply, neg_add, neg_mul]

/-- For units $`a, b`, the Kloosterman sum with the trivial multiplicative character is the rank-two
hyper-Kloosterman sum at $`a b`: $`x \mapsto (a x, b x^{-1})` maps $`R^x` onto the pairs of units
with product $`a b`. -/
theorem kloostermanSum_one_eq_hyperKloosterman (ψ : AddChar R R') (a b : Rˣ) :
    kloostermanSum 1 ψ a b = hyperKloosterman R 2 ψ (a * b) := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_unit_left, inv_one, MulChar.one_apply_coe, one_mul, kloostermanSum_def,
    ← sum_add_mul_prod_inv_eq_hyperKloosterman]
  -- A tuple `y` of length one is the unit `y₀`.
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Rˣ) _ _ fun y ↦ ?_).symm
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.sum_univ_one, Fin.prod_univ_one,
    MulChar.one_apply_coe, one_mul, Units.val_mul]

/-- With both frequencies zero, $`K(\chi, \psi; 0, 0) = \sum_{x \in R^x} \chi(x)`. -/
theorem kloostermanSum_zero_zero [Fintype Rˣ] (χ : MulChar R R') (ψ : AddChar R R') :
    kloostermanSum χ ψ 0 0 = ∑ x : Rˣ, χ x := by
  simp [kloostermanSum_def]

/-- With the trivial additive character, $`K(\chi, 1; a, b) = \sum_{x \in R^x} \chi(x)`. -/
theorem kloostermanSum_addChar_one [Fintype Rˣ] (χ : MulChar R R') (a b : R) :
    kloostermanSum χ (1 : AddChar R R') a b = ∑ x : Rˣ, χ x := by
  simp [kloostermanSum_def]

/-- $`K(1; 0, 0) = \# R^x`. -/
@[simp]
theorem kloostermanSum_one_zero_zero (ψ : AddChar R R') :
    kloostermanSum (1 : MulChar R R') ψ 0 0 = Nat.card Rˣ := by
  classical
  have := Fintype.ofFinite R
  simp [kloostermanSum_zero_zero, Nat.card_eq_fintype_card]

/-- With the trivial additive character, $`K(1, 1; a, b) = \# R^x`. -/
@[simp]
theorem kloostermanSum_one_addChar_one (a b : R) :
    kloostermanSum (1 : MulChar R R') (1 : AddChar R R') a b = Nat.card Rˣ := by
  classical
  have := Fintype.ofFinite R
  simp [kloostermanSum_addChar_one, Nat.card_eq_fintype_card]

/-- For $`\chi \ne 1` with values in a domain, $`K(\chi; 0, 0) = 0`. -/
@[simp]
theorem kloostermanSum_zero_zero_eq_zero [IsDomain R'] {χ : MulChar R R'} (hχ : χ ≠ 1)
    (ψ : AddChar R R') : kloostermanSum χ ψ 0 0 = 0 := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  rw [kloostermanSum_zero_zero]
  refine eq_zero_of_mul_eq_self_left hu ?_
  simpa only [mul_sum, Equiv.coe_mulLeft, Units.val_mul, map_mul] using
    Equiv.sum_comp (Equiv.mulLeft u) fun x : Rˣ ↦ χ x

/-- For $`\chi \ne 1` with values in a domain, the Kloosterman sum with the trivial additive
character vanishes. -/
@[simp]
theorem kloostermanSum_addChar_one_eq_zero [IsDomain R'] {χ : MulChar R R'} (hχ : χ ≠ 1)
    (a b : R) : kloostermanSum χ (1 : AddChar R R') a b = 0 := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_addChar_one, ← kloostermanSum_zero_zero χ 1,
    kloostermanSum_zero_zero_eq_zero hχ]

end Semiring

section Ring

variable {R' : Type*} [CommRing R']

/-- With $`b = 0` the Kloosterman sum is the Gauss sum of {lean}`χ` and $`x \mapsto \psi(a x)`: the
terms off the units vanish because {lean}`χ` does. -/
theorem kloostermanSum_zero_right [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (a : R) :
    kloostermanSum χ ψ a 0 = gaussSum χ (ψ.mulShift a) := by
  classical
  rw [kloostermanSum_def, MulChar.gaussSum_eq_sum_units]
  simp [AddChar.mulShift_apply]

/-- For a unit {lean}`u`, $`K(\chi; u, 0) = \chi^{-1}(u) g(\chi, \psi)`. -/
theorem kloostermanSum_unit_zero [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) :
    kloostermanSum χ ψ u 0 = χ⁻¹ u * gaussSum χ ψ := by
  rw [kloostermanSum_zero_right, gaussSum_mulShift_eq]

/-- For a unit {lean}`u`, $`K(\chi; 0, u) = \chi(u) g(\chi^{-1}, \psi)`. -/
theorem kloostermanSum_zero_unit [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) :
    kloostermanSum χ ψ 0 u = χ u * gaussSum χ⁻¹ ψ := by
  calc kloostermanSum χ ψ 0 u
      = kloostermanSum χ⁻¹ ψ u 0 := (kloostermanSum_inv_comm χ ψ 0 u).symm
    _ = χ u * gaussSum χ⁻¹ ψ := by simpa only [inv_inv] using kloostermanSum_unit_zero χ⁻¹ ψ u

/-- *The multiplicative transform in the second frequency.* For characters {lean}`χ`, {lean}`θ` and
{lean}`ψ`,
$`\sum_{b \in R^x} \theta(b) K(\chi, \psi; a, b) = g(\theta, \psi) g(\chi \theta, \psi_a)`, where
$`\psi_a` defined as {name}`AddChar.mulShift` $`\psi` $`a`. -/
theorem sum_mulChar_mul_kloostermanSum [Fintype R] [Fintype Rˣ] (χ θ : MulChar R R')
    (ψ : AddChar R R') (a : R) :
    ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
  -- Exchange the two sums: for a unit `x`, the sum over `b` is the Gauss sum `g(θ, ψ_{x⁻¹})`.
  calc ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b
      = ∑ x : Rˣ, χ x * ψ (a * x) * gaussSum θ (ψ.mulShift ↑x⁻¹) := by
        simp_rw [MulChar.gaussSum_eq_sum_units, AddChar.mulShift_apply, kloostermanSum_def,
          mul_sum, AddChar.map_add_eq_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦ by rw [mul_comm (b : R)]; ring
    -- Removing the shift, `g(θ, ψ_{x⁻¹}) = θ(x) g(θ, ψ)`.
    _ = ∑ x : Rˣ, (χ * θ) x * ψ.mulShift a x * gaussSum θ ψ := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [gaussSum_mulShift_eq, MulChar.inv_apply_coe, inv_inv, MulChar.mul_apply,
          AddChar.mulShift_apply]
        ring
    _ = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
        rw [← sum_mul, mul_comm, MulChar.gaussSum_eq_sum_units (χ * θ)]

/-- Over a finite field, with values in a domain, $`K(1; a, 0) = -1` for $`a \ne 0` and a nontrivial
{lean}`ψ`. -/
@[simp]
theorem kloostermanSum_one_zero_right {F : Type*} [Field F] [Finite F] [IsDomain R']
    {ψ : AddChar F R'} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    kloostermanSum (1 : MulChar F R') ψ a 0 = -1 := by
  have := Fintype.ofFinite F
  rw [kloostermanSum_zero_right, gaussSum_one_left (AddChar.IsPrimitive.of_ne_one hψ ha)]

end Ring

section Complex

/-- *Conjugation.* Over $`\mathbb{C}`, conjugation inverts both characters:
$`\operatorname{conj} K(\chi, \psi; a, b) = K(\chi^{-1}, \psi^{-1}; a, b)`. -/
theorem star_kloostermanSum_eq (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum χ ψ a b) = kloostermanSum χ⁻¹ ψ⁻¹ a b := by
  classical
  have := Fintype.ofFinite R
  simp only [kloostermanSum_def, star_sum, star_mul', MulChar.star_apply', AddChar.inv_apply,
    AddChar.map_neg_eq_conj, RCLike.star_def]

/-- Over $`\mathbb{C}`,
$`K(\chi^{-1}, \psi; a, b) = \chi(-1) \operatorname{conj} K(\chi, \psi; a, b)`. -/
theorem kloostermanSum_inv_eq_conj (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (a b : R) :
    kloostermanSum χ⁻¹ ψ a b = χ (-1) * starRingEnd ℂ (kloostermanSum χ ψ a b) := by
  rw [starRingEnd_apply, star_kloostermanSum_eq, kloostermanSum_inv_addChar,
    kloostermanSum_neg_neg, ← mul_assoc, ← MulChar.mul_apply]
  simp [MulChar.one_apply isUnit_neg_one]

/-- Over $`\mathbb{C}`, the Kloosterman sum with the trivial multiplicative character is real. -/
@[simp]
theorem star_kloostermanSum_one (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum 1 ψ a b) = kloostermanSum 1 ψ a b := by
  have h := kloostermanSum_inv_eq_conj (1 : MulChar R ℂ) ψ a b
  rw [inv_one, MulChar.one_apply isUnit_neg_one, one_mul, starRingEnd_apply] at h
  exact h.symm

/-- Over $`\mathbb{C}`, for a quadratic {lean}`χ`,
$`\operatorname{conj} K(\chi; a, b) = \chi(-1) K(\chi; a, b)`: the sum is real if $`\chi(-1) = 1`
and purely imaginary if $`\chi(-1) = -1`. -/
theorem star_kloostermanSum_of_isQuadratic {χ : MulChar R ℂ} (hχ : χ.IsQuadratic)
    (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum χ ψ a b) = χ (-1) * kloostermanSum χ ψ a b := by
  have h := kloostermanSum_inv_eq_conj χ ψ a b
  rw [hχ.inv, starRingEnd_apply] at h
  calc star (kloostermanSum χ ψ a b)
      = χ (-1) * (χ (-1) * star (kloostermanSum χ ψ a b)) := by
        rw [← mul_assoc, χ.apply_neg_one_mul_self, one_mul]
    _ = χ (-1) * kloostermanSum χ ψ a b := by rw [← h]

end Complex

end TauCeti
