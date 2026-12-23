/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic
-- Proof-only: `chord_point_add` is used inside a private helper's proof.
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The parametrisation carries the group law: the chord case

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic` sends a parameter $`t` of
an adic ideal to a point of $`W/K`, and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval` gives the group law
$`F(t_1, t_2)` on parameters. This file joins them in the case where the chord through the two
points is not vertical: the point of the parameter $`F(t_1, t_2)` is the sum of the points of $`t_1`
and $`t_2`.

This is one case of the additivity of {name (full := WeierstrassCurve.formalPoint)}`formalPoint`,
not the whole of it. The doubling case $`t_1 = t_2` and the inverse case $`t_2 = \iota(t_1)` — the
two ways the points can share an $`x`-coordinate — each need a different argument and are not
treated here. A vanishing parameter is treated, by the unit laws. Only with the two remaining cases
does {name (full := WeierstrassCurve.formalPoint)}`formalPoint` become a homomorphism, and only then
are the parameters of an adic ideal a subgroup of the points of $`W/K` rather than an indexed family
of them.

## The hypotheses

$`t_1 \cdot w(t_2) \ne t_2 \cdot w(t_1)` is the chord condition: over a field, where a nonzero
parameter $`t` carries the coordinates $`x = t / w(t)` and $`y = -1 / w(t)`, it says the two points
have distinct $`x`-coordinates, so the line through them is not vertical. It is what excludes the
doubling and inverse cases, which need a different argument and are not treated here.

Nothing further is asked of the parameters. $`w` vanishes at $`0`, so the chord condition already
excludes the zero parameter on either side; the sum is nonzero for the same reason, since
{name (full := WeierstrassCurve.formalAddEval_eq)}`formalAddEval_eq` writes it as the formal inverse
of the third root,
{name (full := WeierstrassCurve.formalThirdRootEval_ne_zero)}`formalThirdRootEval_ne_zero` gives the
third root's nonvanishing from the chord condition, and
{name (full := WeierstrassCurve.formalInverseEval_ne_zero)}`formalInverseEval_ne_zero` carries it
across; and {name (full := WeierstrassCurve.formalAddEval_mem)}`formalAddEval_mem` supplies the
membership {name (full := WeierstrassCurve.formalPoint)}`formalPoint` needs of its argument, which
is why the conclusion names that term rather than a hypothesis.

{name (full := WeierstrassCurve.mul_formalWEval_eq_mul_formalWEval_iff)}`mul_formalWEval_eq_mul_formalWEval_iff`
in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic` characterises the
cross-product: it holds exactly when a parameter vanishes, or the two are equal, or they are
exchanged by $`\iota`. So for two nonzero parameters those two exclusions already give the chord
condition. A vanishing parameter is the unit law $`F(0, t) = t` or $`F(t, 0) = t`. That is the
second form of the theorem below, and the one a caller can discharge without computing $`w`.

## Main results

* {forward}`WeierstrassCurve.add_eq_formalPoint_formalAddEval_of_X_ne`: the point of $`F(t_1, t_2)`
  is the sum of the points of $`t_1` and $`t_2`, for parameters whose points have distinct
  $`x`-coordinates.
* {forward}`WeierstrassCurve.add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval`: the
  same conclusion, asked of the parameters themselves — two nonzero parameters must be distinct and
  not exchanged by $`\iota`, while a vanishing parameter is asked nothing, being a unit law.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves] @
[66889eada51a][EllipticCurves-66889ea], Apache-2.0),
[EllipticCurves/WeierstrassFormalGroup/Filtration.lean][Filtration], declarations
[paramPoint\_add][Filtration-179] (the chord case) and
[formalPoint\_add\_of\_ne][Filtration-303] (the theorem below). The dichotomy the latter rests on
is that source's lemma that a shared $`x`-coordinate forces equal or opposite points, ported as an
iff alongside {name (full := WeierstrassCurve.formalPoint)}`formalPoint` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic`.

The argument here is a transposition of this repository's own
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc`, whose private
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc")}`WeierstrassCurve.thetaPoint_add`
runs the same chord computation one level up — over a fraction field of the power-series ring rather
than at a parameter — for the associativity of
{name (full := WeierstrassCurve.formalAdd)}`formalAdd`. The scalar inputs come from the
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval` and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval` layers instead of that file's
substitution layer, and {name (full := WeierstrassCurve.formalPoint)}`formalPoint` replaces its
{name (full := WeierstrassCurve.thetaPoint)}`thetaPoint`.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Filtration]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Filtration.lean
[Filtration-179]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Filtration.lean#L179
[Filtration-303]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Filtration.lean#L303
-/

open Polynomial

public section

namespace WeierstrassCurve

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] (W : WeierstrassCurve O)
variable {K : Type*} [Field K] [Algebra O K]

/-! ### The points

{name}`formalPoint` needs the base-changed curve to be elliptic and the structure map to be
injective. The group law on points needs decidable equality on $`K`, which the declarations that add
points supply locally by classical reasoning rather than asking it of callers. The first below adds
nothing, so it needs neither.

The argument runs in two steps: the chord construction identifies the sum with the third point of
the line, and the formal inverse identifies that point's negation with the point of $`F(t_1, t_2)`.
-/

/-- *The chord's third point, negated, is the point at the sum's parameter.* The formal inverse
$`F(t_1, t_2) = i(T(t_1, t_2))` is what turns the chord construction into the group law; this is
that step read off on coordinates. Both nonsingularity proofs are taken rather than built, so the
statement says exactly which witnesses the dependent equality is between. -/
private theorem some_formalThirdRootEval_eq_some_formalAddEval {I : Ideal O} (hI : IsAdic I)
    {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (h₃ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalThirdRootEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂)))
      ((1 - (W.baseChange K).a₁ * algebraMap O K (W.formalThirdRootEval t₁ t₂) -
          (W.baseChange K).a₃ * algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ h₃ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hET : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) :=
    W.hasEval_formalThirdRootEval hE₁ hE₂
  -- the addition series is the formal inverse of the third root, so the two coordinate identities
  -- of the inverse law are exactly what distinguishes the two points
  rw [Affine.Point.some.injEq, W.formalAddEval_eq hE₁ hE₂]
  exact ⟨(W.algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval hET).symm,
    (W.neg_one_div_algebraMap_formalWEval_formalInverseEval hET).symm⟩

variable [FaithfulSMul O K] in
open scoped Classical in
/-- The group law of {lean}`W⁄K` at the two parametrised points, each written as an
{name}`Affine.Point.some` at the coordinates $`x = t / w(t)` and $`y = -1 / w(t)`. The three
nonsingularity proofs are taken rather than built, so the statement says exactly which witnesses the
dependent equality is between. -/
private theorem some_add_some_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁)
    (hn₁ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₁ / algebraMap O K (W.formalWEval t₁))
      (-1 / algebraMap O K (W.formalWEval t₁)))
    (hn₂ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₂ / algebraMap O K (W.formalWEval t₂))
      (-1 / algebraMap O K (W.formalWEval t₂)))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ hn₁ + Affine.Point.some _ _ hn₂ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hwT0 := W.algebraMap_formalWEval_ne_zero (S := K)
    (W.hasEval_formalThirdRootEval hE₁ hE₂)
    (hne (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx))
  -- the chord data, read in `K`: each is the image under `algebraMap O K` of an identity of the
  -- `Eval` and `PairEval` layers, pushed through the ring hom into the shape `chord_point_add` and
  -- the coordinate comparison consume
  have hq₁ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₁)
  have hq₂ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₂)
  have hslope := congrArg (algebraMap O K) (W.formalSlopeEval_mul_sub hE₁ hE₂)
  have hint := congrArg (algebraMap O K) (W.formalInterceptEval_eq hE₁ hE₂)
  have hrel := congrArg (algebraMap O K) (W.formalThirdRootEval_relation hE₁ hE₂)
  have hwT := congrArg (algebraMap O K) (W.formalWEval_formalThirdRootEval hE₁ hE₂)
  rw [wEquationRHS_def] at hq₁ hq₂
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one,
    map_ofNat] at hq₁ hq₂ hslope hint hrel hwT
  -- the group law of `W⁄K`, applied to the two parametrised points
  -- the chord cubic's leading coefficient is a unit in `O`, so nonzero in `K`
  have hA := ((W.isUnit_thirdRootDenom (hI.isTopologicallyNilpotent_of_mem (by
    simpa using W.formalSlopeEval_mem hI (k := 1) (by simpa using h₁)
      (by simpa using h₂)))).map (algebraMap O K)).ne_zero
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_one] at hA
  -- the numerator of the difference of the two `x`-coordinates
  have hxK := hne (sub_ne_zero.2 hx)
  rw [map_sub, map_mul, map_mul] at hxK
  obtain ⟨h₃, hadd⟩ := chord_point_add (W.baseChange K) hq₁ hq₂ hslope hint hrel hwT hA
    hwT0 hxK hn₁ hn₂
  exact hadd.trans (W.some_formalThirdRootEval_eq_some_formalAddEval hI h₁ h₂ h₃ hnF)

variable [(W.baseChange K).IsElliptic] [FaithfulSMul O K]

open scoped Classical in
/-- *The parametrisation carries the group law*, for two nonzero parameters whose points have
distinct $`x`-coordinates: the point of $`F(t_1, t_2)` is the sum of the points of {lean}`t₁` and
{lean}`t₂`.

The chord through the two points meets the curve again at the parameter $`t_3(t_1, t_2)`, and the
addition series is the formal inverse of that third root, so the group law of {lean}`W⁄K` applied to
the two points computes $`F(t_1, t_2)`. -/
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  -- the chord condition already excludes the zero parameter, `w` vanishing there
  have h₁0 : t₁ ≠ 0 := by rintro rfl; simp at hx
  have h₂0 : t₂ ≠ 0 := by rintro rfl; simp at hx
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  -- the sum is nonzero because the third root is, the formal inverse preserving nonvanishing
  have hF0 : W.formalAddEval t₁ t₂ ≠ 0 :=
    (W.formalAddEval_eq hE₁ hE₂).trans_ne <| W.formalInverseEval_ne_zero
      (W.hasEval_formalThirdRootEval hE₁ hE₂) (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx)
  have hF : W.formalAddEval t₁ t₂ ∈ I :=
    pow_one I ▸ W.formalAddEval_mem hI (k := 1) ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  -- `equation_iff_nonsingular` states the `y`-coordinate as `-(w(t))⁻¹`, the chord lemmas as
  -- `-1 / w(t)`; `neg_div` and `one_div` bridge the two
  have hn : ∀ {s : O} (hs : s ∈ I), s ≠ 0 → (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K s / algebraMap O K (W.formalWEval s))
      (-1 / algebraMap O K (W.formalWEval s)) := fun hs hs0 ↦ by
    simpa only [neg_div, one_div] using Affine.equation_iff_nonsingular.mp
      (W.equation_formalPoint (hI.isTopologicallyNilpotent_of_mem hs)
        (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem hs) (hne hs0)))
  rw [W.formalPoint_of_param_ne_zero hI h₁ h₁0, W.formalPoint_of_param_ne_zero hI h₂ h₂0,
    W.formalPoint_of_param_ne_zero hI _ hF0]
  -- `Affine.Point.mk` is the `some` constructor at `-(w(t))⁻¹`
  simpa only [Affine.Point.mk, neg_div, one_div] using
    W.some_add_some_formalAddEval_of_X_ne hI h₁ h₂ hx (hn h₁ h₁0) (hn h₂ h₂0) (hn hF hF0)

open scoped Classical in
/-- *The parametrisation carries the group law*, for two parameters that are not equal and not
exchanged by the formal inverse — conditions asked only of a pair that is nowhere zero.

{name}`add_eq_formalPoint_formalAddEval_of_X_ne` asks instead that the chord through the two points
be non-vertical, a condition on the product $`t_1 \cdot w(t_2)`. For two nonzero parameters the two
requests agree, by {name}`mul_formalWEval_eq_mul_formalWEval_iff`. The exclusions are guarded on
both parameters being nonzero because a vanishing one is a unit law and needs no exclusion at all:
$`t_1 = 0` and $`t_2 = 0` are both cases of this theorem, $`t_1 = t_2 = 0` among them.

Tagged {attr}`@[simp]` like the sibling, whose left-hand side it shares. Both carry side conditions
{tactic}`simp` cannot invent, so reaching either needs the hypotheses passed in, as
{tactic}`simp [*]` does; the gain here is that they are inequalities of parameters rather than of
products of $`w`-values. -/
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval {I : Ideal O}
    (hI : IsAdic I) {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (hne : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ t₁)
    (hnι : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ W.formalInverseEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  rcases eq_or_ne t₁ 0 with rfl | h₁0
  · rw [W.formalPoint_of_param_eq_zero hI h₁ rfl, zero_add]
    congr 1
    exact (W.formalAddEval_zero_left (hI.isTopologicallyNilpotent_of_mem h₂)).symm
  rcases eq_or_ne t₂ 0 with rfl | h₂0
  · rw [W.formalPoint_of_param_eq_zero hI h₂ rfl, add_zero]
    congr 1
    exact (W.formalAddEval_zero_right (hI.isTopologicallyNilpotent_of_mem h₁)).symm
  exact W.add_eq_formalPoint_formalAddEval_of_X_ne hI h₁ h₂ fun hx ↦
    ((((W.mul_formalWEval_eq_mul_formalWEval_iff K hI h₁ h₂).mp hx).resolve_left h₁0).resolve_left
      h₂0).elim (hne h₁0 h₂0) (hnι h₁0 h₂0)

end WeierstrassCurve
