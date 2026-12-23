/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The chord construction along an arbitrary pair of parameters

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord` builds the chord data — the
slope $`\lambda`, the intercept $`\nu`, the third root $`z_3` and the addition series $`F` — as
two-variable series in {forward_lean}`MvPowerSeries (Unit ⊕ Unit) O`, and states their defining
identities in the two variables themselves. This file substitutes an *arbitrary pair* $`(q_1, q_2)`
of series with vanishing constant coefficient for those variables, and carries each identity across.

{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse` already does this
for the one pair $`(z, \iota(z))`. Its versions are this file's, specialized; see the Provenance
note there.

## Main results

* {forward}`WeierstrassCurve.subst_pair_toMvPowerSeries_inl`,
  {forward}`WeierstrassCurve.subst_pair_toMvPowerSeries_inr`: the one-variable $`w`-expansion,
  embedded in either variable, becomes $`w(q_1)` respectively $`w(q_2)`.
* {forward}`WeierstrassCurve.subst_pair_formalSlope_mul`:
  $`\lambda(q_1, q_2) \cdot (q_2 - q_1) = w(q_2) - w(q_1)`.
* {forward}`WeierstrassCurve.subst_pair_formalThirdRoot_formalW`: the $`w`-expansion at the third
  root is the chord line read there.
* {forward}`WeierstrassCurve.subst_pair_thirdRootDenom_mul`: Vieta's denominator stays a unit at the
  pair, and {forward}`WeierstrassCurve.subst_pair_thirdRootDenom_ne_zero`: in particular it is
  nonzero.
* {forward}`WeierstrassCurve.subst_pair_formalThirdRoot_relation`: the defining relation of $`z_3`
  at the pair, with that inverse cleared.
* {forward}`WeierstrassCurve.constantCoeff_subst_pair_formalThirdRoot`: the third root at the pair
  again vanishes at the origin, so it is itself a legitimate parameter.
* {forward}`WeierstrassCurve.subst_pair_formalAdd`: the addition series at the pair is the formal
  inverse read at $`z_3`.
* {forward}`WeierstrassCurve.subst_pair_formalW_formalAdd`: the $`w`-expansion at the addition
  series, $`w(F(q_1, q_2)) = -(w(z_3) \cdot u(z_3)^{-1})`.
* {forward}`WeierstrassCurve.subst_pair_formalInverseDenom_mul`,
  {forward}`WeierstrassCurve.subst_pair_formalInverseDenom_eq`: the denominator of the formal
  inverse, read at $`z_3`, is a unit and equals $`1 - a_1 z_3 - a_3 w(z_3)`.
* {forward}`WeierstrassCurve.subst_pair_formalAdd_eq`: the addition series written out,
  $`F(q_1, q_2) = -(z_3 \cdot u(z_3)^{-1})`.
* {forward}`WeierstrassCurve.subst_pair_formalIntercept_eq_inl`,
  {forward}`WeierstrassCurve.subst_pair_formalIntercept_eq_inr`: the chord's intercept at the pair,
  read from either of the two points.
* {forward}`WeierstrassCurve.subst_pair_formalIntercept_mul_sub`: the cross combination
  $`q_1 w(q_2) - q_2 w(q_1) = \nu(q_1, q_2) \cdot (q_1 - q_2)`, which is what the two readings buy.
* {forward}`WeierstrassCurve.subst_pair_formalThirdRoot_ne_zero`: a nonzero intercept forces a
  nonzero third root.

## Implementation notes

The pair is the family {forward_lean}`MvPowerSeries.pairSubstitution q₁ q₂` on {lean}`Unit ⊕ Unit`.
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse` keeps its own
spelling of the pair $`(z, \iota(z))` and reaches these lemmas through its private
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse")}`WeierstrassCurve.invPair_eq`
bridge.

Two of Stoll's helpers in this range are not ported, because this repository already has them in a
more general form. His lemma pushing the pair substitution through renaming, which pushes the
substitution through the one-variable-into-two-variable embedding, is Mathlib's
{name}`PowerSeries.subst_toMvPowerSeries` composed with {name}`Sum.elim_inl`/{name}`Sum.elim_inr` —
this repository builds the two-variable series with {name}`PowerSeries.toMvPowerSeries` where the
source uses {name}`MvPowerSeries.rename`. His $`w`-series fixed-point lemma, that $`w` composed with
any parameter solves the $`w`-equation, is {name}`WeierstrassCurve.subst_formalW_wEquation` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion`, stated there over an
arbitrary algebra.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0) at commit
[66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e][EllipticCurves-66889ea],
[EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean][ThirdPoint], declarations
{name (full := MvPowerSeries.hasSubst_pair)}`hasSubst_pair`, the pair slope identity, the pair
$`A`-multiplication lemma and the pair $`T_3` relation, together with the pair on-line lemma from
[EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean][GroupLaw].

The source's slope series, intercept series and $`w`-series are
{name (full := WeierstrassCurve.formalSlope)}`formalSlope`,
{name (full := WeierstrassCurve.formalIntercept)}`formalIntercept` and
{name (full := WeierstrassCurve.formalW)}`formalW` here, continuing the renaming this repository
applies to that development, so the pair slope identity and the pair on-line lemma are
{forward (full := WeierstrassCurve.subst_pair_formalSlope_mul)}`subst_pair_formalSlope_mul` and
{forward (full := WeierstrassCurve.subst_pair_formalThirdRoot_formalW)}`subst_pair_formalThirdRoot_formalW`.
Stoll's $`A` for Vieta's denominator is the third-root denominator series here, so the pair
$`A`-multiplication lemma and the pair $`T_3` relation are
{forward (full := WeierstrassCurve.subst_pair_thirdRootDenom_mul)}`subst_pair_thirdRootDenom_mul`
and
{forward (full := WeierstrassCurve.subst_pair_formalThirdRoot_relation)}`subst_pair_formalThirdRoot_relation`.

Also from that file, the pair third-root constant-coefficient lemma is
{forward (full := WeierstrassCurve.constantCoeff_subst_pair_formalThirdRoot)}`constantCoeff_subst_pair_formalThirdRoot`
and the pair $`w(F)` lemma is
{forward (full := WeierstrassCurve.subst_pair_formalW_formalAdd)}`subst_pair_formalW_formalAdd`. The
source's pair $`F`-composition lemma needs no counterpart of its own: it says the addition series at
the pair is the inverse series read at the third root, which here is
{name (full := WeierstrassCurve.formalAdd)}`formalAdd`'s _definition_
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series`) pushed through the
substitution, and that is
{forward (full := WeierstrassCurve.subst_pair_formalAdd)}`subst_pair_formalAdd`.

*A naming trap worth recording, since the rename map above invites the wrong reading.* Stoll's
$`u`-series ([Chord.lean:351][Chord-351], $`1 - a_1 z - a_3 w`) is
{name (full := WeierstrassCurve.formalInverseDenom)}`formalInverseDenom` here
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse`), *not*
{name (full := WeierstrassCurve.formalU)}`formalU`. This repository's
{name (full := WeierstrassCurve.formalU)}`formalU` is a different series — the unit part of the
$`w`-expansion, $`w = z^3 u`. Anything ported from the source's $`u` lemmas must target
{name (full := WeierstrassCurve.formalInverseDenom)}`formalInverseDenom`.

The source's first pair intercept identity and second pair intercept identity are
{forward (full := WeierstrassCurve.subst_pair_formalIntercept_eq_inl)}`subst_pair_formalIntercept_eq_inl`
and
{forward (full := WeierstrassCurve.subst_pair_formalIntercept_eq_inr)}`subst_pair_formalIntercept_eq_inr`
here.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[ThirdPoint]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean
[GroupLaw]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean
[Chord-351]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L351
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
variable {σ : Type*} {q₁ q₂ : MvPowerSeries σ O}

/-- The $`w`-expansion in the first parameter becomes $`w(q_1)`. -/
@[simp]
theorem subst_pair_toMvPowerSeries_inl (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = PowerSeries.subst q₁ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inl]

/-- The $`w`-expansion in the second parameter becomes $`w(q_2)`. -/
@[simp]
theorem subst_pair_toMvPowerSeries_inr (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = PowerSeries.subst q₂ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inr]

/-! ### The chord through the two parametrized points -/

/-- The defining property of the slope, read at the pair $`(q_1, q_2)`:
$`\lambda(q_1, q_2) \cdot (q_2 - q_1) = w(q_2) - w(q_1)`. -/
theorem subst_pair_formalSlope_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalSlope W) * (q₂ - q₁) =
      PowerSeries.subst q₂ (formalW W) - PowerSeries.subst q₁ (formalW W) := by
  have h := congrArg (subst (pairSubstitution q₁ q₂)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_pair_toMvPowerSeries_inl W h₁ h₂,
    subst_pair_toMvPowerSeries_inr W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)] at h
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at h
  linear_combination h

/-! ### The third point of the chord lies on the curve -/

/-- The on-line identity at the pair $`(q_1, q_2)`: reading the $`w`-expansion at the third root
gives the chord line read there. -/
theorem subst_pair_formalThirdRoot_formalW (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) =
      subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
        subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) +
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (subst_formalThirdRoot_formalW W)
  simp only [map_add, map_mul] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)] at h

/-! ### Vieta's denominator and the third-root relation -/

/-- Vieta's denominator, read at the pair $`(q_1, q_2)`, is still a unit: it times its
{name}`invOfUnit` is $`1`. -/
theorem subst_pair_thirdRootDenom_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      subst (pairSubstitution q₁ q₂)
        (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂))
    (mul_invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1 (constantCoeff_formalThirdRootDenom W))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_C] at h
  exact h

/-- Vieta's denominator at the pair is nonzero, because it has an explicit inverse. Over a
nontrivial base this is immediate from {name}`subst_pair_thirdRootDenom_mul`; no coefficient
computation is needed. -/
theorem subst_pair_thirdRootDenom_ne_zero [Nontrivial O] (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) ≠ 0 := by
  intro h
  have hmul := subst_pair_thirdRootDenom_mul W h₁ h₂
  rw [h, zero_mul] at hmul
  exact zero_ne_one hmul

/-- The defining relation of the third root at the pair $`(q_1, q_2)`, with the inverse of Vieta's
denominator eliminated. -/
theorem subst_pair_formalThirdRoot_relation (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      (subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) + q₁ + q₂) =
      -(C W.a₁ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) +
        C W.a₃ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        2 * C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W) +
        3 * C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W)) := by
  have hexp := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (formalThirdRoot_def W)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_X (hasSubst_pair h₁ h₂),
    subst_C] at hexp
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hexp
  have hAd := subst_pair_thirdRootDenom_mul W h₁ h₂
  set Lp :=
    subst (pairSubstitution q₁ q₂)
      (formalSlope W)
  set Np :=
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W)
  set Tp :=
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)
  set dp :=
    subst (pairSubstitution q₁ q₂)
      (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1)
  clear_value Lp Np Tp dp
  linear_combination (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * hexp -
    (C W.a₁ * Lp + C W.a₂ * Np + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * Np +
      3 * C W.a₆ * Lp ^ 2 * Np) * hAd

/-! ### The third root as a parameter in its own right -/

/-- The third root, read at the pair $`(q_1, q_2)`, again has vanishing constant coefficient, so it
is itself a legitimate parameter to substitute into a one-variable series. -/
@[simp]
theorem constantCoeff_subst_pair_formalThirdRoot (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalThirdRoot W)

/-- The addition series, read at the pair $`(q_1, q_2)`, again has vanishing constant coefficient,
so a bracketed sum is itself a legitimate parameter — which is what lets an associativity argument
feed one bracketed sum into another. -/
@[simp]
theorem constantCoeff_subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalAdd W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalAdd W)

/-- The addition series at the pair $`(q_1, q_2)` is the formal inverse read at the third root
$`z_3(q_1, q_2)`.

This is {name}`formalAdd_def` pushed through the pair substitution, and it is the bridge that turns
any one-variable identity about {name}`formalInverse` into a statement about the group law at the
pair. -/
theorem subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)]

/-- The $`w`-expansion at the addition series, read at the pair $`(q_1, q_2)`:
$`w(F(q_1, q_2)) = -(w(z_3) \cdot u(z_3)^{-1})`, where $`z_3 = z_3(q_1, q_2)` is the third root and
$`u` is {name}`formalInverseDenom`, the denominator of the formal inverse.

This is the one-variable {name}`subst_formalInverse_formalW` carried across by
{name}`subst_pair_formalAdd`, so the group law's $`w` at a pair is never recomputed. The third root
is spelled as a {name}`Unit`-family substitution, matching
{name}`subst_pair_formalThirdRoot_formalW`, so the two rewrite against each other. -/
theorem subst_pair_formalW_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W) =
      -(subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hfam : (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) =
      fun _ : Unit ↦ subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) :=
    funext fun _ ↦ subst_pair_formalAdd W h₁ h₂
  -- `PowerSeries.subst` *is* the `Unit`-indexed `MvPowerSeries.subst` by definition, so the
  -- middle step is `rfl`; it is needed because `subst_formalInverse_formalW` is stated in the
  -- univariate spelling while `subst_comp_subst_apply` produces the multivariable one.
  rw [hfam, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
    fun _ ↦ constantCoeff_formalInverse W) hT,
    show subst (fun _ : Unit ↦ formalInverse W) (formalW W) =
      PowerSeries.subst (formalInverse W) (formalW W) from rfl,
    subst_formalInverse_formalW, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]

/-- The denominator of the formal inverse, read at the third root $`z_3(q_1, q_2)`, is still a unit:
it times its {name}`invOfUnit` is $`1`. -/
theorem subst_pair_formalInverseDenom_mul (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have h := congrArg (substAlgHom hT) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [coe_substAlgHom hT] using h

/-- The denominator of the formal inverse, read at the third root, written out:
$`u(z_3) = 1 - a_1 z_3 - a_3 w(z_3)`. -/
theorem subst_pair_formalInverseDenom_eq (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) =
      1 - C W.a₁ * subst (pairSubstitution q₁ q₂) (formalThirdRoot W) -
        C W.a₃ * subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
            (formalW W) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [formalInverseDenom_def, ← coe_substAlgHom hT]
  simp only [map_sub, map_one, map_mul]
  rw [coe_substAlgHom hT]
  -- `PowerSeries O` *is* `MvPowerSeries Unit O`, but the two namespaces name the constant and the
  -- variable differently, and `subst_C`/`subst_X` are stated in the multivariable spelling. The
  -- two identifications are `rfl`; there is no rewrite that reaches them, because the goal is
  -- already syntactically in the univariate spelling.
  simp only [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_C, subst_X hT]

/-- The addition series at the pair, written out: $`F(q_1, q_2) = -(z_3 \cdot u(z_3)^{-1})`. -/
theorem subst_pair_formalAdd_eq (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      -(subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [subst_pair_formalAdd W h₁ h₂, formalInverse_def, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]
  -- as above: `PowerSeries.X` and `MvPowerSeries.X ()` are the same term, and `subst_X` is
  -- stated for the latter.
  rw [coe_substAlgHom hT,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_X hT]

/-! ### The chord data at the pair, read from either point -/

/-- The intercept of the chord through the two parametrized points, read at the pair $`(q_1, q_2)`
from the first point: $`\nu(q_1, q_2) = w(q_1) - \lambda(q_1, q_2) \cdot q_1`.

{forward}`subst_pair_formalIntercept_eq_inr` is the same intercept read from the second point; the
two statements differ only in which parameter appears on the right, and rewriting with either one
clears the intercept but leaves the slope behind. Combining the two readings is what cancels the
slope, and that combination is already packaged as {forward}`subst_pair_formalIntercept_mul_sub`, so
a consumer that wants the slope gone should reach for it rather than for these two. -/
theorem subst_pair_formalIntercept_eq_inl (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₁ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₁ := by
  simp [formalIntercept_def, subst_sub (hasSubst_pair h₁ h₂), subst_mul (hasSubst_pair h₁ h₂),
    subst_pair_toMvPowerSeries_inl W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)]

/-- The same intercept read from the second point:
$`\nu(q_1, q_2) = w(q_2) - \lambda(q_1, q_2) \cdot q_2`. Together with
{name}`subst_pair_formalIntercept_eq_inl` this is what expresses
$`q_1 \cdot w(q_2) - q_2 \cdot w(q_1)` through the intercept alone.

The two readings differ only in which parameter appears on the right, and rewriting with either one
clears the intercept but leaves the slope behind; a consumer that wants the slope gone should reach
for {forward}`subst_pair_formalIntercept_mul_sub`, which packages the combination that cancels it.
-/
theorem subst_pair_formalIntercept_eq_inr (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₂ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₂ := by
  linear_combination subst_pair_formalIntercept_eq_inl W h₁ h₂ + subst_pair_formalSlope_mul W h₁ h₂

/-- The cross combination $`q_1 w(q_2) - q_2 w(q_1)` is expressed through the intercept alone:
$`q_1 w(q_2) - q_2 w(q_1) = \nu(q_1, q_2) \cdot (q_1 - q_2)`.

Reading the intercept from _both_ points is what makes the slope cancel, so this is the one
intercept identity with no $`\lambda` in it: {name}`subst_pair_formalIntercept_eq_inl` and
{name}`subst_pair_formalIntercept_eq_inr` each clear the intercept but leave the slope behind. The
factored $`(q_1 - q_2)` on the right is what the associativity assembly needs in order to know that
the chord's $`x`-coordinates are distinct; reach for it there as a single rewrite rather than
recombining the two readings by hand. -/
theorem subst_pair_formalIntercept_mul_sub (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) =
      subst (pairSubstitution q₁ q₂)
        (formalIntercept W) * (q₁ - q₂) := by
  -- weighting the two readings by `q₂` and `q₁` makes the `λ` terms coincide and cancel
  linear_combination q₂ * subst_pair_formalIntercept_eq_inl W h₁ h₂ -
    q₁ * subst_pair_formalIntercept_eq_inr W h₁ h₂

/-- A nonzero intercept forces a nonzero third root: at $`z_3 = 0` the on-line identity
$`w(z_3) = \lambda z_3 + \nu` collapses to $`0 = \nu`, since $`w` has no constant term. -/
theorem subst_pair_formalThirdRoot_ne_zero (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0) :
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W) ≠ 0 := by
  intro h
  refine hN ?_
  have honline := subst_pair_formalThirdRoot_formalW W h₁ h₂
  -- `rw [h]` leaves the substitution family as the literal `fun _ ↦ 0`, which is the zero
  -- function only definitionally, so it must be folded before
  -- `subst_zero_of_constantCoeff_zero` will match.
  rw [h, show (fun _ : Unit ↦ (0 : MvPowerSeries σ O)) = 0 from rfl,
    subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)] at honline
  linear_combination -honline

end WeierstrassCurve
