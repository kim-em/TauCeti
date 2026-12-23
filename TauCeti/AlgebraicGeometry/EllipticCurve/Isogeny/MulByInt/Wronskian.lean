/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
-- Proof-only: the universal curve, which carries the elliptic hypothesis so the final statement
-- need not.
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import scripts.DocRoles

set_option doc.verso true

/-!
# The division-polynomial Wronskian at the generic point

Multiplication by $`n` scales the invariant differential, $`[n]\cdot\omega = n(\omega)` (Silverman
III.5.3). Read through $`\omega = dx / u` with $`u = 2y + a_1x + a_3`, and through
$`[n]\cdot x = \Phi_n / \Psi\mathrm{Sq}_n`, that single differential identity becomes an identity
between division polynomials: the quotient rule turns $`d([n]\cdot x)` into the *Wronskian*
$`\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n'` over $`\Psi\mathrm{Sq}_n^2`, and comparing
coefficients of $`dx` gives

$`(\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n')\, u = n\, \Psi\mathrm{Sq}_n^2\, ([n]\cdot u)`

at the generic point. The other half rewrites $`\Psi\mathrm{Sq}_n^2\, ([n]\cdot u)` as
$`\operatorname{pre\Psi}_{2n}\, u`, through the two identities {name}`WeierstrassCurve.ψc` is
defined by, and the two together give the classical polynomial identity

$`\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n' = n \cdot \operatorname{pre\Psi}_{2n}` in
$`F[X]`,

by cancelling $`u` and descending along the injective {name}`algebraMap` $`F[X] \to F(W)`.

The identity is an _input_ to the multiplicity-one step in the unramifiedness of $`[n]` (Silverman
III.4.10(c)), not that step itself. There the fibre polynomial
$`\Phi_n - x_Q \cdot \Psi\mathrm{Sq}_n` is differentiated at the $`x`-coordinate of a preimage $`P`,
and the identity evaluates that derivative as
$`n \cdot \operatorname{pre\Psi}_{2n}(x_P) / \Psi\mathrm{Sq}_n(x_P)`. Concluding a _simple_ root
needs that quantity to be nonzero, which the identity alone does not give. It requires
$`(n : F) \ne 0` — so the characteristic must not divide $`n` — together with the numerator
condition $`\operatorname{pre\Psi}_{2n}(x_P) \ne 0` and the denominator condition
$`\Psi\mathrm{Sq}_n(x_P) \ne 0`. Those two are *not* the same as $`P \notin \ker [2n]`: since
$`\psi_{2n} = \operatorname{pre\Psi}_{2n} \psi_2`, a $`2`-torsion $`P`, where $`\psi_2(P) = 0`, can
lie in $`\ker [2n]` with both of the factors above nonzero.

## Main results

* {forward}`TauCeti.Isogeny.wronskian_Φ_ΨSq_mul_invariantDifferentialDenom`: the identity above.
* {forward}`TauCeti.Isogeny.two_mul_omega_add_eq_psic` and {forward}`TauCeti.Isogeny.psi_mul_psic`:
  the two identities characterising {name}`TauCeti.Isogeny.psicFunctionField` —
  $`2 \omega_n + a_1 \phi_n \psi_n + a_3 \psi_n^3 = \psi\mathrm{c}_n` and
  $`\psi_n \psi\mathrm{c}_n = \psi_{2n}` — at the generic point.
* {forward}`TauCeti.Isogeny.psiFunctionField_cube_mul_fieldPullback_invariantDifferentialDenom`:
  $`\psi_n^3\, ([n]\cdot u) = \psi\mathrm{c}_n`, the first half of the {name}`WeierstrassCurve.preΨ`
  bridge, and {forward}`TauCeti.Isogeny.aeval_ΨSq_sq_mul_fieldPullback_invariantDifferentialDenom`:
  $`\Psi\mathrm{Sq}_n^2\, ([n]\cdot u) = \operatorname{pre\Psi}_{2n}\, u`, the bridge itself.
* {forward}`TauCeti.Isogeny.wronskian_Φ_ΨSq`: *the classical polynomial identity*
  $`\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n' = n \cdot \operatorname{pre\Psi}_{2n}`,
  for every Weierstrass curve over every commutative ring and every integer $`n` — the
  function-field proof needs a field and an elliptic curve, but the statement does not, and the
  universal curve discharges both once and for all.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.5.3.

## Provenance

AINTLIB (Chris Birkbeck), Apache-2.0, at commit a302aeacd86053f9d5f991fbbf664e1cc1051d08, proves the
same identity as the source's Wronskian lemma, at line 776 of the source file
projects/HasseWeil/HasseWeil/Foundation/OmegaPullbackCoeff.lean. There it is stated over a packaging
of the scaling factor as the source's omega pullback coefficient, and takes $`a_{[n]} = n` as a
hypothesis; TauCeti already proves the scaling identity itself
({name (full := TauCeti.Isogeny.pullbackDifferential_mulByIntIsogeny_invariantDifferential)}`pullbackDifferential_mulByIntIsogeny_invariantDifferential`),
so no packaging is needed and the hypothesis is discharged. Only the quotient-rule computation is
carried over.
-/

public section

open Polynomial

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- *The division-polynomial Wronskian at the generic point*:

$`(\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n')\, u = n\, \Psi\mathrm{Sq}_n^2\, ([n]\cdot u)`,

where $`u = 2y + a_1x + a_3` is the denominator of the invariant differential. This is the
function-field form of the Wronskian; the polynomial identity {forward}`wronskian_Φ_ΨSq` follows
from it and the {name (full := WeierstrassCurve.preΨ)}`preΨ` bridge below. -/
-- Proof: `[n]*ω = n ω` with `ω = dx/u` unfolded on both sides, the quotient rule applied to
-- `[n]*x = Φₙ/ΨSqₙ`, and the common factor `dx` cancelled.
theorem wronskian_Φ_ΨSq_mul_invariantDifferentialDenom [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (aeval (genericX W) (derivative (W.Φ n)) * aeval (genericX W) (W.ΨSq n) -
          aeval (genericX W) (W.Φ n) * aeval (genericX W) (derivative (W.ΨSq n))) *
        invariantDifferentialDenom W =
      n * aeval (genericX W) (W.ΨSq n) ^ 2 *
        (mulByIntIsogeny W hn).fieldPullback (invariantDifferentialDenom W) := by
  have hΨ : aeval (genericX W) (W.ΨSq n) ≠ 0 := by
    rw [aeval_genericX_ΨSq]
    exact pow_ne_zero 2 hn
  have hu : invariantDifferentialDenom W ≠ 0 := invariantDifferentialDenom_ne_zero W
  have hpu : (mulByIntIsogeny W hn).fieldPullback (invariantDifferentialDenom W) ≠ 0 := fun h ↦
    hu ((mulByIntIsogeny W hn).fieldPullback.toRingHom.injective (by rw [map_zero]; exact h))
  have hDx : KaehlerDifferential.D F W.FunctionField (genericX W) ≠ 0 :=
    TauCeti.D_ne_zero_of_separating (transcendental_genericX W)
  have hdiv : mulByIntX W n =
      aeval (genericX W) (W.Φ n) / aeval (genericX W) (W.ΨSq n) := by
    rw [aeval_genericX_Φ, aeval_genericX_ΨSq, mulByIntX_def]
  have hω := pullbackDifferential_mulByIntIsogeny_invariantDifferential W hn
  rw [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D, map_inv₀,
    fieldPullback_mulByIntIsogeny_genericX W hn, hdiv, Derivation.leibniz_div,
    Derivation.map_aeval, Derivation.map_aeval] at hω
  -- both sides are now scalar multiples of `dx`; cancel it and clear the denominators
  simp only [smul_smul] at hω
  rw [← sub_smul, smul_smul, ← Int.cast_smul_eq_zsmul W.FunctionField n, smul_smul] at hω
  have hscal := smul_left_injective W.FunctionField hDx hω
  field_simp at hscal
  linear_combination hscal

/-! ### The {name}`WeierstrassCurve.ψc` bridge

$`[n]\cdot u` is $`u` read at the image point $`(\Phi_n/\Psi\mathrm{Sq}_n, \omega_n/\psi_n^3)`, so
clearing $`\psi_n^3` turns it into the left-hand side of
{name (full := WeierstrassCurve.ω_spec)}`ω_spec`, the identity {name}`WeierstrassCurve.ψc` is
defined by. -/

/-- *The defining identity for {name}`WeierstrassCurve.ψc` at the generic point*:
$`2 \omega_n + a_1 \phi_n \psi_n + a_3 \psi_n^3 = \psi\mathrm{c}_n`. -/
theorem two_mul_omega_add_eq_psic (n : ℤ) :
    2 * omegaFunctionField W n +
        algebraMap F W.FunctionField W.a₁ * phiFunctionField W n * psiFunctionField W n +
        algebraMap F W.FunctionField W.a₃ * psiFunctionField W n ^ 3 =
      psicFunctionField W n := by
  have hC : ∀ a : F, algebraMap F[X] W.FunctionField (C a) = algebraMap F W.FunctionField a :=
    fun a ↦ by rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have h := congrArg (fun p ↦ algebraMap W.CoordinateRing W.FunctionField
    (CoordinateRing.mk W p)) (W.ω_spec n)
  simpa only [map_add, map_mul, map_pow, map_ofNat,
    CoordinateRing.mk_C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, hC,
    omegaFunctionField_def, phiFunctionField_def, psiFunctionField_def,
    psicFunctionField_def] using h

/-- *$`\psi_n^3 \cdot ([n]\cdot u) = \psi\mathrm{c}_n`*, where $`u = 2y + a_1x + a_3`.

The first half of the bridge from $`[n]\cdot u` to the division polynomials; with
{forward}`psi_mul_psic` it gives
{forward}`aeval_ΨSq_sq_mul_fieldPullback_invariantDifferentialDenom`. -/
-- Proof: the pullback of `u` along `[n]` is `u` read at `(Φₙ/ΨSqₙ, ωₙ/ψₙ³)`, so clearing `ψₙ³`
-- turns it into `2 ωₙ + a₁ φₙ ψₙ + a₃ ψₙ³`, the left-hand side of `ω_spec`.
theorem psiFunctionField_cube_mul_fieldPullback_invariantDifferentialDenom [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    psiFunctionField W n ^ 3 *
        (mulByIntIsogeny W hn).fieldPullback (invariantDifferentialDenom W) =
      psicFunctionField W n := by
  simp only [invariantDifferentialDenom_def, map_add, map_mul, map_ofNat, AlgHom.commutes]
  rw [fieldPullback_mulByIntIsogeny_genericX W hn, fieldPullback_mulByIntIsogeny_genericY W hn,
    mulByIntX_def, mulByIntY_def, ← two_mul_omega_add_eq_psic]
  field_simp

/-- *$`\psi_n \psi\mathrm{c}_n = \psi_{2n}` at the generic point*, the complement identity
{name}`WeierstrassCurve.ψc` is named for. -/
theorem psi_mul_psic (n : ℤ) :
    psiFunctionField W n * psicFunctionField W n = psiFunctionField W (2 * n) := by
  have h := congrArg (fun p ↦ algebraMap W.CoordinateRing W.FunctionField
    (CoordinateRing.mk W p)) (W.ψ_mul_ψc n)
  simpa only [map_mul, psiFunctionField_def, psicFunctionField_def] using h

/-- *$`\psi_2` at the generic point is $`u`.* Mathlib defines $`\psi_2` as {name}`polynomialY`,
whose value at the generic point is $`2y + a_1x + a_3`. -/
private theorem algebraMap_mk_psi_two :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W W.ψ₂) =
      invariantDifferentialDenom W := by
  have hC : ∀ a : F, algebraMap F[X] W.FunctionField (C a) = algebraMap F W.FunctionField a :=
    fun a ↦ by rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [invariantDifferentialDenom_def, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY,
    genericX_def, genericY_def]
  simp only [map_add, map_mul, map_ofNat, CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, hC]
  ring

/-- *$`\psi_{2n}` at the generic point is $`\operatorname{pre\Psi}_{2n} \cdot u`*, the $`u`-shaped
reading of {name}`psiFunctionField_two_mul` that the bridge below consumes. -/
private theorem psiFunctionField_two_mul_invariantDifferentialDenom (n : ℤ) :
    psiFunctionField W (2 * n) =
      algebraMap F[X] W.FunctionField (W.preΨ (2 * n)) * invariantDifferentialDenom W := by
  rw [psiFunctionField_two_mul, psiFunctionField_def, WeierstrassCurve.ψ_two,
    algebraMap_mk_psi_two]

/-- *The {name (full := WeierstrassCurve.preΨ)}`preΨ` bridge*:
$`\Psi\mathrm{Sq}_n^2\, ([n]\cdot u) = \operatorname{pre\Psi}_{2n}\, u`.

With the Wronskian at the generic point this gives the polynomial identity
{forward}`wronskian_Φ_ΨSq`. -/
-- Proof: `ΨSqₙ² = ψₙ⁴`, so the left-hand side is `ψₙ · (ψₙ³ ([n]*u)) = ψₙ ψcₙ = ψ_{2n}`, and
-- `ψ_{2n} = preΨ_{2n} · ψ₂ = preΨ_{2n} · u`.
theorem aeval_ΨSq_sq_mul_fieldPullback_invariantDifferentialDenom [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    aeval (genericX W) (W.ΨSq n) ^ 2 *
        (mulByIntIsogeny W hn).fieldPullback (invariantDifferentialDenom W) =
      algebraMap F[X] W.FunctionField (W.preΨ (2 * n)) * invariantDifferentialDenom W := by
  rw [← psiFunctionField_two_mul_invariantDifferentialDenom, ← psi_mul_psic,
    ← psiFunctionField_cube_mul_fieldPullback_invariantDifferentialDenom W hn,
    aeval_genericX_ΨSq]
  ring

/-- The Wronskian over an elliptic curve, the case the function-field argument proves directly.
Private: {forward}`wronskian_Φ_ΨSq` below has no hypotheses at all and subsumes it. -/
-- Proof: on an elliptic curve `ψₙ` vanishes at the generic point only for `n = 0`
-- (`psiFunctionField_ne_zero_of_Δ_ne_zero`), and at `n = 0` both sides are `0` because
-- `ΨSq₀ = 0` and `preΨ₀ = 0`. Away from `0` the two halves above give the identity over `F(W)`
-- after cancelling `u`, and `algebraMap F[X] → F(W)` is injective because the generic coordinate
-- is transcendental.
private theorem wronskian_Φ_ΨSq_of_isElliptic [W.IsElliptic] (n : ℤ) :
    derivative (W.Φ n) * W.ΨSq n - W.Φ n * derivative (W.ΨSq n) =
      C ((n : ℤ) : F) * W.preΨ (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : psiFunctionField W n ≠ 0 :=
    psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn0
  refine FaithfulSMul.algebraMap_injective F[X] W.FunctionField ?_
  have hu : invariantDifferentialDenom W ≠ 0 := invariantDifferentialDenom_ne_zero W
  have hA := wronskian_Φ_ΨSq_mul_invariantDifferentialDenom W hn
  rw [mul_assoc, aeval_ΨSq_sq_mul_fieldPullback_invariantDifferentialDenom W hn,
    ← mul_assoc] at hA
  have hcancel := mul_right_cancel₀ hu hA
  simpa only [map_sub, map_mul, W.algebraMap_eq_aeval_genericX, Polynomial.aeval_C,
    map_intCast] using hcancel

/-! ### Off the elliptic hypothesis, by the universal curve -/

section Universal

open WeierstrassCurve WeierstrassCurve.Universal

/-- The Wronskian for the universal curve over $`\mathbb{Z}[A_1,\cdots,A_6]`. The universal curve
becomes elliptic over {name}`Universal.Field`, where the function-field argument applies, and
$`\mathbb{Z}[A_1,\cdots,A_6]` embeds there. -/
private theorem universal_wronskian_Φ_ΨSq (n : ℤ) :
    derivative (curve.Φ n) * curve.ΨSq n - curve.Φ n * derivative (curve.ΨSq n) =
      C ((n : ℤ) : MvPolynomial Coeff ℤ) * curve.preΨ (2 * n) := by
  have h := wronskian_Φ_ΨSq_of_isElliptic pointedCurve.toAffine n
  simp only [pointedCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_Φ,
    WeierstrassCurve.map_ΨSq, WeierstrassCurve.map_preΨ] at h
  refine Polynomial.map_injective (algebraMap (MvPolynomial Coeff ℤ) Universal.Field)
    (FaithfulSMul.algebraMap_injective _ _) ?_
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.map_C,
    map_intCast, Polynomial.map_intCast] using h

/-- *The division-polynomial Wronskian*, in its classical polynomial form:

$`\Phi_n' \Psi\mathrm{Sq}_n - \Phi_n \Psi\mathrm{Sq}_n' = n \cdot \operatorname{pre\Psi}_{2n}` in
$`R[X]`,

for *every* Weierstrass curve over *every* commutative ring and every integer {lean}`n`. It is a
polynomial identity in the coefficients, so neither a field nor nonsingularity is needed: those
are hypotheses of the _proof_, discharged once over the universal curve. -/
theorem wronskian_Φ_ΨSq {R : Type*} [CommRing R] (W : WeierstrassCurve R) (n : ℤ) :
    derivative (W.Φ n) * W.ΨSq n - W.Φ n * derivative (W.ΨSq n) =
      C ((n : ℤ) : R) * W.preΨ (2 * n) := by
  have h := congrArg (Polynomial.map W.specialize) (universal_wronskian_Φ_ΨSq n)
  rw [← W.map_specialize]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map,
    Polynomial.map_C, map_intCast, Polynomial.map_intCast, WeierstrassCurve.map_Φ,
    WeierstrassCurve.map_ΨSq, WeierstrassCurve.map_preΨ] using h

end Universal

end TauCeti.Isogeny

end
