/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Coprimality of the division polynomials $`\Phi_n` and $`\Psi\mathrm{Sq}_n`

Over a field, the $`x`-coordinate of $`n \cdot (x, y)` is the rational function
$`\Phi_n / \Psi\mathrm{Sq}_n`. This file proves that numerator and denominator are *coprime* as soon
as the curve is nonsingular, so that quotient is already in lowest terms and its degree is visible
from the two degrees separately.

The argument is the geometric one (Sutherland Lemma 6.8, Silverman Exercise III.3.7). A common
factor of $`\Phi_n` and $`\Psi\mathrm{Sq}_n` survives to the algebraic closure, where it has a root
$`a`; that $`a` is the $`x`-coordinate of an actual point $`(a, b)` of the curve, and
$`\Phi_n(a) = \Psi\mathrm{Sq}_n(a) = 0` makes both the $`X` and the $`Z` Jacobian coordinate of
$`n \cdot (a, b)` vanish. No point of a nonsingular curve has $`X = Z = 0`, so there was no common
factor.

## Main results

* {forward}`WeierstrassCurve.isCoprime_Φ_ΨSq`:
  $`\operatorname{IsCoprime}(\Phi_n, \Psi\mathrm{Sq}_n)` whenever $`\Delta_W \ne 0`.
* {forward}`WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero`: $`\Psi\mathrm{Sq}_n \ne 0` for $`n \ne 0`,
  with *no* hypothesis on the characteristic.
* {forward}`WeierstrassCurve.eval_ΨSq_ne_zero_of_zsmul_ne_zero`: the pointwise companion —
  $`\Psi\mathrm{Sq}_n` does not vanish at the $`x`-coordinate of a point that $`[n]` does not kill.
* {forward}`WeierstrassCurve.evalEval_ψ_ne_zero_of_zsmul_ne_zero`: its bivariate form, for
  $`\psi_n`.
* {forward}`WeierstrassCurve.eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero`:
  {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` and $`\Psi_3` have no common root, in every
  characteristic.
* {forward}`WeierstrassCurve.isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero`: its form over a commutative
  ring — on an elliptic curve, $`\psi_2(x, y)` is a unit at every point $`(x, y)` with
  $`\Psi_3(x) = 0`.

## Implementation notes

*Coprimality needs no hypothesis on $`n`.* The statement holds at $`n = 0` as well, where it reads
{lean}`IsCoprime 1 0` — true because {name (full := WeierstrassCurve.Φ_zero)}`Φ_zero` makes the
first argument a unit — and the proof below never splits on $`n`. Since no hypothesis mentions $`n`
it is an explicit argument, while
{forward (full := WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero)}`ΨSq_ne_zero_of_Δ_ne_zero` does need
$`n \ne 0` and reads $`n` off that hypothesis instead — the split Mathlib's own
{name (full := WeierstrassCurve.Φ_ne_zero)}`Φ_ne_zero` and
{name (full := WeierstrassCurve.ΨSq_ne_zero)}`ΨSq_ne_zero` make in this same family.

*$`\Delta_W \ne 0` is necessary, not an artefact of the proof.* On the cusp curve $`Y^2 = X^3` every
coefficient vanishes and {name (full := WeierstrassCurve.cusp_Ψ₂Sq)}`cusp_Ψ₂Sq` computes
$`\Psi_2\mathrm{Sq} = 4X^3`, while $`\Phi_2` is $`X^4`; the two share the factor $`X^3`. So no
version of this statement survives dropping nonsingularity, and the hypothesis is stated as
$`\Delta_W \ne 0` rather than the instance {name (full := WeierstrassCurve.IsElliptic)}`IsElliptic`
on $`W` because that is all the proof consumes.

*{forward (full := WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero)}`ΨSq_ne_zero_of_Δ_ne_zero` trades a
characteristic hypothesis for nonsingularity.* Mathlib's
{name (full := WeierstrassCurve.ΨSq_ne_zero)}`ΨSq_ne_zero` concludes the same thing from
$`(n : F) \ne 0`, which fails exactly when the characteristic divides $`n`. Coprimality removes that
restriction: were $`\Psi\mathrm{Sq}_n` zero, $`\Phi_n` would have to be a unit, and
{name (full := WeierstrassCurve.natDegree_Φ_pos)}`natDegree_Φ_pos` says it has positive degree.
Neither statement subsumes the other — Mathlib's holds on singular curves, this one in every
characteristic — so both are useful.

*Why lowest terms.* For $`n \ne 0`, multiplication-by-$`n` is an isogeny of degree $`n^2`, pinned by
the division-polynomial multiplication formula. Reading that degree off
$`\Phi_n / \Psi\mathrm{Sq}_n` requires knowing the fraction is in lowest terms, which is what this
file supplies;
{forward (full := WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero)}`ΨSq_ne_zero_of_Δ_ne_zero` is the
accompanying statement that the denominator is not the zero polynomial in any characteristic.

## Provenance

Ported, with the authors' proofs, from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0), the HasseWeil project at [dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838], as distinct
from the restructured
[projects/HasseWeil](https://github.com/CBirkbeck/AINTLIB/tree/dev/modular-curves/projects/HasseWeil)
copy carried at [dev/modular-curves](https://github.com/CBirkbeck/AINTLIB/tree/dev/modular-curves).
Source file [projects/HasseWeil/HasseWeil/Auxiliary/DivisionPolynomial.lean][DivisionPolynomial],
section Coprimality, declaration
{forward (full := WeierstrassCurve.isCoprime_Φ_ΨSq)}`isCoprime_Φ_ΨSq`. The section's
{name (full := WeierstrassCurve.Affine.exists_point_on_curve)}`exists_point_on_curve`, which the
proof below calls, is ported in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed`
instead, since it is about {name (full := WeierstrassCurve.Affine.Equation)}`Affine.Equation` and
mentions no division polynomial. That file's header names David Kurniadi Angdinata and Junyan Xu
as its authors; following this repository's convention for adapted
material the upstream authorship is credited here rather than in the copyright header.

Three of the source's calls are spelled differently here, because the corresponding lemmas already
exist under this repository's or Mathlib's names: the source's lemma evaluating $`\psi_n^2` and
lemma evaluating $`\phi_n` as $`\Phi_n` are
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval`'s
{name (full := WeierstrassCurve.evalEval_Ψ_sq_eq_eval_ΨSq)}`evalEval_Ψ_sq_eq_eval_ΨSq` (composed
with {name (full := WeierstrassCurve.evalEval_ψ_eq_evalEval_Ψ)}`evalEval_ψ_eq_evalEval_Ψ`, since
Mathlib states the square for $`\Psi` rather than $`\psi`) and
{name (full := WeierstrassCurve.evalEval_φ_eq_eval_Φ)}`evalEval_φ_eq_eval_Φ`; the source's lemma
identifying $`n \cdot P` with the evaluated multiplication formula is
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`'s
{name (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval`. The source's
{name (full := WeierstrassCurve.evalEval_eq_of_mk_eq)}`evalEval_eq_of_mk_eq` is not ported:
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval` already has it. The degree
computation for the quadratic is {name}`Polynomial.degree_quadratic` here in place of the source's
explicit {name}`Polynomial.natDegree` bound, and the unused $`n \ne 0` argument of the source's
{forward (full := WeierstrassCurve.isCoprime_Φ_ΨSq)}`isCoprime_Φ_ΨSq` is dropped.
{forward (full := WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero)}`ΨSq_ne_zero_of_Δ_ne_zero` has no
counterpart in the source.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[DivisionPolynomial]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Auxiliary/DivisionPolynomial.lean
-/

public section

open Polynomial

namespace WeierstrassCurve

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- *The division polynomials $`\Phi_n` and $`\Psi\mathrm{Sq}_n` of a nonsingular curve are
coprime*, so the $`x`-coordinate $`\Phi_n / \Psi\mathrm{Sq}_n` of $`n \cdot (x, y)` is in lowest
terms (Sutherland Lemma 6.8, Silverman Exercise III.3.7). Nonsingularity is necessary and no
hypothesis on {lean}`n` is needed; see the module docstring for both. -/
theorem isCoprime_Φ_ΨSq (n : ℤ) (hΔ : W.Δ ≠ 0) : IsCoprime (W.Φ n) (W.ΨSq n) := by
  let f := algebraMap F (AlgebraicClosure F)
  rw [← Polynomial.isCoprime_map f, ← map_Φ, ← map_ΨSq]
  set W' := W.map f with hW'
  rw [@Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ _
    (AlgebraicClosure F) _ _ (Algebra.id _)]
  intro a
  by_contra h
  push Not at h
  obtain ⟨hΦ, hΨ⟩ := h
  simp only [Polynomial.coe_aeval_eq_eval] at hΦ hΨ
  -- a common root of `Φₙ` and `ΨSqₙ` is the `x`-coordinate of a point of the curve
  obtain ⟨b, hb⟩ := W'.toAffine.exists_point_on_curve a
  have hΔ' : W'.Δ ≠ 0 := by rw [hW', map_Δ]; exact (map_ne_zero_iff f f.injective).mpr hΔ
  have hns : W'.toAffine.Nonsingular a b :=
    (W'.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp hb
  -- at that point both the `Z` and the `X` Jacobian coordinate of `n • (a, b)` vanish
  have hψ : (W'.ψ n).evalEval a b = 0 := by
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    rw [evalEval_ψ_eq_evalEval_Ψ W' hb n, evalEval_Ψ_sq_eq_eval_ΨSq W' hb n]
    exact hΨ
  have hφ : (W'.φ n).evalEval a b = 0 := by rwa [evalEval_φ_eq_eval_Φ W' hb n]
  have hZ : smulEval W' a b n 2 = 0 := by simp [smulEval, hψ]
  have hX : smulEval W' a b n 0 = 0 := by simp [smulEval, hφ]
  -- but `n • (a, b)` is a nonsingular Jacobian point, and those never have `X = Z = 0`
  have hns_smul : Jacobian.Nonsingular W' (smulEval W' a b n) := nonsingular_smulEval W' hns n
  exact Jacobian.X_ne_zero_of_Z_eq_zero hns_smul hZ hX

/-- *$`\Psi\mathrm{Sq}_n` does not vanish at a point that $`[n]` does not kill.* The pointwise
companion of {forward}`ΨSq_ne_zero_of_Δ_ne_zero`, which says the polynomial itself is nonzero. -/
theorem eval_ΨSq_ne_zero_of_zsmul_ne_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) {n : ℤ}
    (hP : n • (Affine.Point.some _ _ hns) ≠ 0) : (W.ΨSq n).eval x ≠ 0 := by
  intro hsq
  refine hP ?_
  have hψ : (W.ψ n).evalEval x y = 0 := by
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    rw [evalEval_ψ_eq_evalEval_Ψ W hns.1 n, evalEval_Ψ_sq_eq_eval_ΨSq W hns.1 n]
    exact hsq
  have hjac := zsmul_eq_zero_of_evalEval_ψ_eq_zero W hns n hψ
  rw [← Jacobian.Point.toAffineAddEquiv_symm_apply, ← map_zsmul] at hjac
  exact (AddEquiv.map_eq_zero_iff _).1 hjac

/-- *$`\psi_n` does not vanish at a point that $`[n]` does not kill*, the bivariate form of
{name}`eval_ΨSq_ne_zero_of_zsmul_ne_zero`: $`\psi_n(P)^2 = \Psi\mathrm{Sq}_n(x)`. -/
theorem evalEval_ψ_ne_zero_of_zsmul_ne_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) {n : ℤ}
    (hP : n • (Affine.Point.some _ _ hns) ≠ 0) : (W.ψ n).evalEval x y ≠ 0 := by
  intro h0
  refine eval_ΨSq_ne_zero_of_zsmul_ne_zero W hns hP ?_
  rw [← evalEval_Ψ_sq_eq_eval_ΨSq W hns.1 n, ← evalEval_ψ_eq_evalEval_Ψ W hns.1 n, h0]
  ring

/-- *$`\Psi\mathrm{Sq}_n` is nonzero on a nonsingular curve, in every characteristic.* Mathlib's
{name}`ΨSq_ne_zero` assumes $`(n : F) \ne 0` instead; see the module docstring on why neither
statement subsumes the other. -/
theorem ΨSq_ne_zero_of_Δ_ne_zero {n : ℤ} (hΔ : W.Δ ≠ 0) (hn : n ≠ 0) : W.ΨSq n ≠ 0 := fun h ↦
  (W.natDegree_Φ_pos hn).ne'
    (natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp (h ▸ W.isCoprime_Φ_ΨSq n hΔ)))

/-- *{name}`Ψ₂Sq` and {name}`Ψ₃` have no common root on a nonsingular curve, in every
characteristic*: if $`\Delta \ne 0` and $`\Psi_3(x) = 0`, then {lean}`W.Ψ₂Sq.eval x ≠ 0`.
Geometrically, a point of order $`3` is not a point of order $`2`. -/
theorem eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero (hΔ : W.Δ ≠ 0) {x : F} (h : W.Ψ₃.eval x = 0) :
    W.Ψ₂Sq.eval x ≠ 0 := by
  -- a common root would be a root of the coprime `Φ₂ = X Ψ₂Sq - Ψ₃` and `ΨSq₂ = Ψ₂Sq`
  intro h₂
  obtain ⟨a, b, hab⟩ := W.isCoprime_Φ_ΨSq 2 hΔ
  have := congrArg (eval x) hab
  rw [ΨSq_two, Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃] at this
  simp [h, h₂] at this

section CommRing

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} [W.IsElliptic]

/-- *A root of {name}`Ψ₃` is nowhere a root of {name}`ψ₂`, over a ring.* Let $`(x, y)` be a point of
an elliptic curve {lean}`W` over a commutative ring {lean}`R` with $`\Psi_3(x) = 0`. Then
$`\psi_2(x, y) = 2y + a_1x + a_3` is a unit of {lean}`R`. This is the form over a ring of
{name}`eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero`; geometrically, a point killed by $`3` in every fibre
is nowhere killed by $`2`. -/
theorem isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero {x y : R} (h : W.toAffine.Equation x y)
    (hx : W.Ψ₃.eval x = 0) : IsUnit (W.ψ₂.evalEval x y) := by
  -- otherwise `ψ₂(x, y)` lies in a maximal ideal `m`, and modulo `m` the point is a common root
  -- of `Ψ₃` and of `Ψ₂Sq`, which agrees with `ψ₂²` on the curve
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  let π := Ideal.Quotient.mk m
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hΔ : (W.map π).Δ ≠ 0 := by
    rw [map_Δ]
    exact (W.isUnit_Δ.map π).ne_zero
  have h₃ : (W.map π).Ψ₃.eval (π x) = 0 := by
    rw [map_Ψ₃, eval_map_apply, hx, map_zero]
  apply (W.map π).eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero hΔ h₃
  rw [map_Ψ₂Sq, eval_map_apply, ← evalEval_ψ₂_sq W h, map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  simp

end CommRing

end WeierstrassCurve
