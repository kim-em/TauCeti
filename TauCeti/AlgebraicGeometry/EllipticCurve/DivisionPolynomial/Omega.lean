/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Invariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NormEDS
public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant
import scripts.DocRoles

set_option doc.verso true

/-!
# The omega family of division polynomials

$`\omega n` is the bivariate polynomial that the scalar-multiplication development identifies as the
second (Jacobian) coordinate of multiplication by $`n` on a Weierstrass curve — that identification
belongs there, not here, and is not yet in the library. This file supplies the polynomial itself,
completing the $`(\varphi, \psi)` pair of Mathlib's division-polynomial API: it defines
{forward (full := WeierstrassCurve.ω)}`ω` and the 2-complement
{forward (full := WeierstrassCurve.ψc)}`ψc` of $`\psi`, and proves the defining identity

$`2 \omega(n) + a_1 \varphi(n) \psi(n) + a_3 \psi(n)^3 = \operatorname{\psi c}(n)`,

which pins down $`2 \omega n` in general and {forward (full := WeierstrassCurve.ω)}`ω` itself
wherever $`2` is a nonzerodivisor — the equation lemma
{forward (full := WeierstrassCurve.ω_def)}`ω_def` is the unconditional handle. Alongside: the value
lemmas {forward (full := WeierstrassCurve.ω_zero)}`ω_zero` and
{forward (full := WeierstrassCurve.ω_one)}`ω_one`, the parity rules
{forward (full := WeierstrassCurve.ω_neg)}`ω_neg` and
{forward (full := WeierstrassCurve.ψc_neg)}`ψc_neg`, the complement identity
$`\psi(n) \cdot \operatorname{\psi c}(n) = \psi(2n)`, and naturality in the coefficient ring for
both families.

## Main definitions

* {forward}`WeierstrassCurve.ψc`: the complement of $`\psi n` in $`\psi (2n)`.
* {forward}`WeierstrassCurve.ω`: the {forward (full := WeierstrassCurve.ω)}`ω` family of division
  polynomials.

## Main results

* {forward}`WeierstrassCurve.ω_spec`:
  $`2 \omega(n) + a_1 \varphi(n) \psi(n) + a_3 \psi(n)^3 = \operatorname{\psi c}(n)`.
* {forward}`WeierstrassCurve.ω_def`: the defining formula, as an equation lemma — the unexposed
  body's handle for consumers, and the only one that determines
  {forward (full := WeierstrassCurve.ω)}`ω` where $`2` is a zero divisor.
* {forward}`WeierstrassCurve.ψ_mul_ψc`: $`\psi(n) \cdot \operatorname{\psi c}(n) = \psi(2n)`.
* {forward}`WeierstrassCurve.ω_neg`:
  $`\omega(-n) = \omega(n) + a_1 \varphi(n) \psi(n) + a_3 \psi(n)^3`, proved over the universal
  curve — where $`2` is a nonzerodivisor — and specialised.
* {forward}`WeierstrassCurve.map_ψc`, {forward}`WeierstrassCurve.map_ω`,
  {forward}`WeierstrassCurve.baseChange_ψc`, {forward}`WeierstrassCurve.baseChange_ω`: naturality in
  the coefficient ring, in both the ring-hom and the algebra-tower form of the $`\psi`/$`\varphi`
  siblings.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Exercise 3.7, which
  defines the $`(\psi, \varphi, \omega)` triple for a general Weierstrass equation
  $`y^2 + a_1xy + a_3y = x^3 + a_2x^2 + a_4x + a_6` (the short form is offered there only as an
  optional simplification), and whose part (d), $`[m]P = (\varphi_m/\psi_m^2, \omega_m/\psi_m^3)`,
  is what makes {forward (full := WeierstrassCurve.ω)}`ω` a $`Y`-coordinate numerator and fixes the
  normalisation of {forward (full := WeierstrassCurve.ω)}`ω` taken here. Part (d) has no Lean
  statement anywhere in this library yet:
  {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul` defines
  $`\operatorname{smulY}(n)` as $`\omega_n/\psi_n^3`, but identifying that rational function with
  the $`Y`-coordinate of $`n \cdot P` remains to be proved.

  The exercise's own recurrence fixes a different normalisation, and the two part company off the
  short form. Its printed $`4y \omega_m = \psi_{m-1}^2 \psi_{m+2} + \psi_{m-2} \psi_{m+1}^2` is
  corrected by Silverman's errata (the entry “Pages 105-106, Exercise 3.7” of
  [math.brown.edu/johsilve/AEC/AECErrata2013.pdf](https://math.brown.edu/johsilve/AEC/AECErrata2013.pdf))
  to $`2 (2y + a_1x + a_3) \omega_m = \psi_{m-1}^2 \psi_{m+2} - \psi_{m-2} \psi_{m+1}^2`; as
  {forward (full := WeierstrassCurve.ψ_mul_ψc)}`ψ_mul_ψc` reads that right-hand side as
  $`\psi_2 \operatorname{\psi c}_m`, and $`\psi_2 = 2y + a_1x + a_3`, the corrected recurrence says
  $`2 \omega_m = \operatorname{\psi c}_m`, so $`\omega_1` is $`(2y + a_1x + a_3)/2`. Part (d)
  instead forces $`\omega_1 = y`, which is what {forward (full := WeierstrassCurve.ω_one)}`ω_one`
  records; the two normalisations agree exactly when $`a_1 = a_3 = 0`.
  {forward (full := WeierstrassCurve.ω_spec)}`ω_spec` below is the part-(d) one, its extra
  $`a_1 \varphi_m \psi_m + a_3 \psi_m^3` being precisely that discrepancy.

## Provenance

Ported from J. Xu and D. K. Angdinata's
[LutzNagell/DivisionPolynomialOmega.lean][DivisionPolynomialOmega] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations
{forward (full := WeierstrassCurve.ψc)}`ψc`, {forward (full := WeierstrassCurve.ω)}`ω`,
{forward (full := WeierstrassCurve.ω_spec)}`ω_spec`,
{forward (full := WeierstrassCurve.two_mul_ω)}`two_mul_ω`, the source's complement specification
lemma (here {forward (full := WeierstrassCurve.ψ_mul_ψc)}`ψ_mul_ψc`, naming its left-hand side),
{forward (full := WeierstrassCurve.ω_zero)}`ω_zero`,
{forward (full := WeierstrassCurve.ω_one)}`ω_one`,
{forward (full := WeierstrassCurve.ψc_neg)}`ψc_neg`,
{forward (full := WeierstrassCurve.map_ω)}`map_ω`, {forward}`WeierstrassCurve.universal_ω_neg` and
{forward (full := WeierstrassCurve.ω_neg)}`ω_neg`. That file's header reads “Authors: Junyan Xu,
David Kurniadi Angdinata”; following this repository's convention for adapted material the upstream
authorship is credited here rather than in the copyright header. The invariant-polynomial half of
that source file is already in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Invariant`; this file is the
{forward (full := WeierstrassCurve.ω)}`ω` half, unblocked by
{name}`reducedInvarNum_eq_reducedInvarDenom_mul`
({module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant`), the port of the
source's lemma on the reduced invariant of the normalised elliptic divisibility sequence. Its
[isEllSequence\_ψ][DivisionPolynomialOmega-53] is ported separately, in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NormEDS`, which needs none of
the reduced-invariant theory.

The specification realised here and the well-definedness argument behind
{forward (full := WeierstrassCurve.ω_neg)}`ω_neg` are both stated in the module docstring of pinned
Mathlib's {module}`Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic` (D. K.
Angdinata): $`\omega_n := (\psi_{2n} / \psi_n - \psi_n(a_1\varphi_n + a_3\psi_n^2)) / 2`, with $`2`
dividing that difference in the characteristic-zero universal ring and $`\omega_n` its image under
the universal morphism. This file discharges that docstring's TODO on the bivariate polynomials
$`\omega_n`. The remaining declarations with no source counterpart are the equation lemmas
{forward (full := WeierstrassCurve.ψc_def)}`ψc_def` and
{forward (full := WeierstrassCurve.ω_def)}`ω_def` (the module system keeps both bodies unexposed, so
each needs a named handle), the value lemmas {forward (full := WeierstrassCurve.ψc_zero)}`ψc_zero`,
{forward (full := WeierstrassCurve.ψc_one)}`ψc_one` and
{forward (full := WeierstrassCurve.ψc_two)}`ψc_two` (the {name}`complEDS₂` values read at the
curve's parameters), {forward (full := WeierstrassCurve.map_ψc)}`map_ψc`, and the two base-change
forms {forward (full := WeierstrassCurve.baseChange_ψc)}`baseChange_ψc` and
{forward (full := WeierstrassCurve.baseChange_ω)}`baseChange_ω`, which follow Mathlib's sibling
{name (full := WeierstrassCurve.baseChange_ψ)}`baseChange_ψ` and
{name (full := WeierstrassCurve.baseChange_φ)}`baseChange_φ`.

[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
[DivisionPolynomialOmega-53]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean#L53
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)

public section

noncomputable section

open Affine (polynomial polynomialX polynomialY negPolynomial)

/-- The complement of $`\psi n` in $`\psi (2n)`: the parameter-level {name}`complEDS₂` at the
curve's division-polynomial parameters. {forward}`ψ_mul_ψc` below is the identity it is named for.
-/
protected def ψc : ℤ → R[X][Y] := complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

/-- The defining formula for {name (full := WeierstrassCurve.ψc)}`ψc`, at the level of functions.
The definition body is not exposed, so this equation lemma is how a consumer in another module
computes with it. -/
theorem ψc_def : W.ψc = complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := (rfl)

/-- {name (full := WeierstrassCurve.ψc)}`ψc` at $`0` is $`2`. -/
@[simp] theorem ψc_zero : W.ψc 0 = 2 := by rw [ψc_def, complEDS₂_zero]

/-- {name (full := WeierstrassCurve.ψc)}`ψc` at $`1` is {name}`ψ₂`, matching
{lean}`W.ψ 1 * W.ψc 1 = W.ψ 2`. -/
@[simp] theorem ψc_one : W.ψc 1 = W.ψ₂ := by rw [ψc_def, complEDS₂_one]

/-- {name (full := WeierstrassCurve.ψc)}`ψc` at $`2` is {name}`preΨ₄`, matching
{lean}`W.ψ 2 * W.ψc 2 = W.ψ 4`.
-/
@[simp] theorem ψc_two : W.ψc 2 = C W.preΨ₄ := by rw [ψc_def, complEDS₂_two]

/-- The {name (full := WeierstrassCurve.ω)}`ω` family of division polynomials: $`\omega n` gives the
second coordinate in Jacobian coordinates of scalar multiplication by {lean}`n`. -/
protected def ω (n : ℤ) : R[X][Y] :=
  reducedInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - complEDS₂Aux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

/-- The defining formula for {name (full := WeierstrassCurve.ω)}`ω`. The definition body is not
exposed, so this equation lemma is how a consumer in another module computes with it:
{forward}`ω_spec` fixes only {lean}`2 * W.ω n`, which determines nothing where $`2` is a zero
divisor. Deliberately not {attr}`@[simp]`, for {name}`ψc_def`'s reason. -/
theorem ω_def (n : ℤ) : W.ω n =
    reducedInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
      ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
        + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
    - complEDS₂Aux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3 := (rfl)

/-- *The defining identity of {name (full := WeierstrassCurve.ω)}`ω`*:
$`2 \omega(n) + a_1 \varphi(n) \psi(n) + a_3 \psi(n)^3 = \operatorname{\psi c}(n)`. -/
theorem ω_spec (n : ℤ) :
    2 * W.ω n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψc n := by
  -- The directed steps: reindex `ψc` through the reduced invariant, cancel, and open `ω`.
  rw [ψc_def, complEDS₂_eq_reducedInvarNum_sub, reducedInvarNum_eq_reducedInvarDenom_mul,
    preΨ₄_add_ψ₂_pow_four, mul_assoc (C _), φ_mul_ψ, ψ_eq_normEDS,
    IsEllipticNet.invarDenom_normEDS_one_eq_reducedInvarDenom_mul, WeierstrassCurve.ω,
    ← ψ_eq_normEDS]
  -- The rest is undirected normalisation: unfold the curve constants and push `C` through.
  simp only [invar_def, b₂, b₄, ψ₂, polynomialY, polynomialX, negPolynomial, map_ofNat, C_add,
    C_mul, C_pow]
  ring1

/-- {name}`ω_spec` solved for $`2 \omega n`. -/
theorem two_mul_ω (n : ℤ) :
    2 * W.ω n = W.ψc n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ω_spec]; abel

/-- $`\psi(n) \cdot \operatorname{\psi c}(n) = \psi(2n)`: the complement identity
{name (full := WeierstrassCurve.ψc)}`ψc` is named for. -/
theorem ψ_mul_ψc (n : ℤ) : W.ψ n * W.ψc n = W.ψ (2 * n) :=
  normEDS_mul_complEDS₂ _ _ _ _

/-- {name (full := WeierstrassCurve.ω)}`ω` at $`0` is $`1`, matching $`\psi 0 = 0` and
$`\varphi 0 = 1`. -/
@[simp] theorem ω_zero : W.ω 0 = 1 := by
  rw [ω_def, reducedInvarDenom_zero, complEDS₂Aux_zero, ψ_zero]
  ring

/-- {name (full := WeierstrassCurve.ω)}`ω` at $`1` is $`Y`, matching $`\psi 1 = 1` and
$`\varphi 1 = X`: the point $`1 \cdot (X, Y)` is $`(X, Y)` itself. -/
@[simp] theorem ω_one : W.ω 1 = Y := by
  rw [ω_def, reducedInvarDenom_one, complEDS₂Aux_one, ψ_one, ψ₂, ← Affine.Y_sub_polynomialY]
  ring1

/-- {name (full := WeierstrassCurve.ψc)}`ψc` is an even family. -/
@[simp] theorem ψc_neg (n : ℤ) : W.ψc (-n) = W.ψc n := by simp only [ψc_def, complEDS₂_neg]

end

section Map

/-- {name (full := WeierstrassCurve.ψc)}`ψc` is natural in the coefficient ring. -/
@[simp]
theorem map_ψc (f : R →+* S) (n : ℤ) : (W.map f).ψc n = (W.ψc n).map (mapRingHom f) := by
  simp_rw [ψc_def, ← coe_mapRingHom, map_complEDS₂, map_ψ₂, map_Ψ₃, map_preΨ₄]
  simp

open Affine in
/-- {name (full := WeierstrassCurve.ω)}`ω` is natural in the coefficient ring. -/
@[simp]
theorem map_ω (f : R →+* S) (n : ℤ) : (W.map f).ω n = (W.ω n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ω, ← coe_mapRingHom, map_add, map_sub, map_mul,
    map_reducedInvarDenom, map_complEDS₂Aux, map_polynomial, map_polynomialX, map_polynomialY,
    map_negPolynomial, map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]
  simp

open Universal in
/-- {forward}`ω_neg` over the universal curve. -/
private theorem universal_ω_neg (n : ℤ) :
    curve.ω (-n) = curve.ω n + CC curve.a₁ * curve.φ n * curve.ψ n
      + CC curve.a₃ * curve.ψ n ^ 3 := by
  -- Double both sides — `2` is a nonzerodivisor here — and read the identity off `two_mul_ω`.
  rw [← mul_cancel_left_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero (α := Universal.Poly)))]
  simp_rw [left_distrib, two_mul_ω, ψc_neg, ψ_neg, φ_neg]
  ring1

open Universal in
/-- The parity rule for {name (full := WeierstrassCurve.ω)}`ω`, {attr}`@[simp]` like its
$`\psi`/$`\varphi`/{name (full := WeierstrassCurve.ψc)}`ψc` counterparts: without it the negative
index has no elimination route at all. -/
@[simp]
theorem ω_neg (n : ℤ) :
    W.ω (-n) = W.ω n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 := by
  rw [← W.map_specialize, map_ω, universal_ω_neg, map_φ, map_ω, map_ψ]
  simp

end Map

section BaseChange

variable {S : Type*} [CommRing S] [Algebra R S] {A : Type*} [CommRing A] [Algebra R A]
  [Algebra S A] [IsScalarTower R S A] {B : Type*} [CommRing B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] (f : A →ₐ[S] B)

/-- {name (full := WeierstrassCurve.ψc)}`ψc` commutes with base change across an algebra
homomorphism, in the form of Mathlib's {name}`baseChange_ψ`. -/
lemma baseChange_ψc (n : ℤ) : (W⁄B).ψc n = ((W⁄A).ψc n).map (mapRingHom f) := by
  rw [← map_ψc, map_baseChange]

/-- {name (full := WeierstrassCurve.ω)}`ω` commutes with base change across an algebra homomorphism,
in the form of Mathlib's {name}`baseChange_φ`. -/
lemma baseChange_ω (n : ℤ) : (W⁄B).ω n = ((W⁄A).ω n).map (mapRingHom f) := by
  rw [← map_ω, map_baseChange]

end BaseChange

end

end WeierstrassCurve
