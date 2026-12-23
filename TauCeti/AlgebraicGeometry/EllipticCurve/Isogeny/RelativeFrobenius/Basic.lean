/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.RelativeFrobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Frobenius isogeny

When $`p > 1` (equivalently, when $`F` has positive characteristic), raising to the $`p`-th power is
a ring endomorphism of $`F` but not an $`F`-algebra map, so it does not turn a Weierstrass curve
into an endomorphism of itself unless $`F` is a prime field. When $`p = 1`, the characteristic-zero
case, this map is the identity. In either case it gives a map to the *Frobenius twist* $`W^{(p)}`,
whose $`a`-invariants are the $`p`-th powers of those of $`W`: Mathlib's
{name}`WeierstrassCurve.map` of $`W` along {name}`frobenius` of $`F` at $`p`, with
{name}`WeierstrassCurve.map_a₁` and its siblings for the coefficient description and
{name}`WeierstrassCurve.map_map` for iteration. The *relative Frobenius* $`F_{W/F} : W \to W^{(p)}`
is then an honest $`F`-morphism, the one that reads $`(x, y) \mapsto (x^p, y^p)` on points.

Contravariantly, that is the $`F`-algebra map out of the coordinate ring of the twist sending the
two coordinates of $`W^{(p)}` to the $`p`-th powers of the coordinates of $`W`. It is well defined
because the Weierstrass polynomial of the twist is the image of that of $`W` under the coefficient
Frobenius, so substituting $`p`-th powers into it produces the $`p`-th power of the Weierstrass
polynomial of $`W`, which vanishes on the coordinate ring. The resulting map lands in
{name}`WeierstrassCurve.Affine.CoordinateRing` of $`W`, not merely in
{name}`WeierstrassCurve.Affine.FunctionField` of $`W`: relative Frobenius is a morphism of affine
curves.

Over a finite field the $`q`-power map is already an $`F`-algebra map, and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.frobeniusIsogeny`
is the resulting self-isogeny. The construction here is the one that survives over an arbitrary — in
particular imperfect — base, at the cost of a moving target.

That coordinate-ring map is an input from
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.RelativeFrobenius`, which declares it as
{name (full := WeierstrassCurve.Affine.CoordinateRing.relativeFrobenius)}`CoordinateRing.relativeFrobenius`
together with its factorisation
{name (full := WeierstrassCurve.Affine.CoordinateRing.relativeFrobenius_comp_map)}`relativeFrobenius_comp_map`
of the $`p`-power map of the coordinate ring
{name (full := WeierstrassCurve.Affine.CoordinateRing)}`CoordinateRing` of $`W` into Mathlib's
semilinear base-change map followed by an $`F`-linear one; the pointedness of the isogeny below and
its pure inseparability are both read off that factorisation.

## Main definitions

* {forward}`TauCeti.Isogeny.relativeFrobeniusPullback`: the coordinate-ring map read into
  {name}`WeierstrassCurve.Affine.FunctionField` of $`W`, a {name}`TauCeti.CoordinatePullback`.
* {forward}`TauCeti.Isogeny.relativeFrobeniusIsogeny`: the relative Frobenius isogeny
  $`W \to W^{(p)}`.
* {forward}`TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny`: the $`n`-fold relative Frobenius from
  $`W` to the {name}`WeierstrassCurve.map` of $`W` along {name}`iterateFrobenius` of $`F` at $`p`
  and $`n`.

## Main results

* {forward}`TauCeti.Isogeny.isPurelyInseparable_relativeFrobeniusIsogeny`: the relative Frobenius is
  purely inseparable (Silverman II.2.11(b)); every element of $`F(W)` has its $`p`-th power in the
  pulled-back copy of $`F(W^{(p)})`.
* {forward}`TauCeti.Isogeny.degree_relativeFrobeniusIsogeny`: its degree is $`p` (Silverman
  II.2.11(c)), with {forward}`TauCeti.Isogeny.separableDegree_relativeFrobeniusIsogeny` and
  {forward}`TauCeti.Isogeny.inseparableDegree_relativeFrobeniusIsogeny` splitting that as
  $`1 \cdot p`.
* {forward}`TauCeti.Isogeny.degree_iterateRelativeFrobeniusIsogeny`: the $`n`-fold iterate has
  degree $`p^n` and is purely inseparable.
* {forward}`TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_map` and
  {forward}`TauCeti.Isogeny.fieldPullback_relativeFrobeniusIsogeny_map`: coefficient Frobenius
  followed by the relative pullback is the power map on the whole function field.
* {forward}`TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny` and
  {forward}`TauCeti.Isogeny.fieldRange_iterateRelativeFrobeniusIsogeny`: the pulled-back copy of
  $`F(W^{(p)})` is $`F(F(W)^p)`, the subfield generated over the constants by the $`p`-th powers,
  and likewise with $`p^n` for the iterate; with
  {forward (full := TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny_le_iff)}`fieldRange_relativeFrobeniusIsogeny_le_iff`
  and
  {forward (full := TauCeti.Isogeny.fieldRange_iterateRelativeFrobeniusIsogeny_le_iff)}`fieldRange_iterateRelativeFrobeniusIsogeny_le_iff`
  as the universal properties,
  {forward (full := TauCeti.Isogeny.fieldRange_iterateRelativeFrobeniusIsogeny_antitone)}`fieldRange_iterateRelativeFrobeniusIsogeny_antitone`
  for the resulting tower, and
  {forward (full := TauCeti.Isogeny.fieldPullback_relativeFrobeniusIsogeny_genericX)}`fieldPullback_relativeFrobeniusIsogeny_genericX`,
  {forward (full := TauCeti.Isogeny.fieldPullback_relativeFrobeniusIsogeny_genericY)}`fieldPullback_relativeFrobeniusIsogeny_genericY`
  and their iterates for the values at the generic point.

The degree is the shared tower comparison
{name}`WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow`, applied to the pullback: over
the copy of $`F(x^p)` inside $`F(W)`, that copy sits below $`F(x)` with relative degree $`p` and
below the pulled-back $`F(W^{(p)})` with relative degree $`2`, while $`[F(W) : F(x)] = 2`. The
finite-field
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FrobeniusTower")}`WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom`
is the same lemma applied to the $`q`-power map. Likewise the pulled-back function field is the
shared {name}`WeierstrassCurve.Affine.fieldRange_eq_adjoin_range_pow`, applied to the one-step and
the iterated pullback at their values $`x^p`, $`y^p` and $`x^{p^n}`, $`y^{p^n}` at the generic
point.

No result here needs $`W` to be elliptic, matching the isogeny API it extends; Mathlib's
{name}`WeierstrassCurve.instIsEllipticMap` supplies ellipticity of the twist $`W^{(p)}` for a
consumer that does want it.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.11, whose N.B. is
  the reason this file exists: over an imperfect $`F`, parts (b) and (c) (pure inseparability and
  degree $`p`) survive unchanged, but part (a), the identification $`\varphi^* F(W^{(p)}) = F(W)^p`,
  does not: the pulled-back copy also contains the constants, which need not be $`p`-th powers. The
  form valid over every base is $`\varphi^* F(W^{(p)}) = F(F(W)^p)`, proved here as
  {forward}`TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny`; the containment
  $`F(W)^p \subseteq \varphi^* F(W^{(p)})`
  ({forward}`TauCeti.Isogeny.pow_mem_fieldRange_relativeFrobeniusIsogeny`) is all pure
  inseparability needs. Over a finite, hence perfect, base there is no gap, and
  {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic` identifies the
  pullback with the $`q`-power map outright
  ({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.fieldPullback_frobeniusIsogeny`).

## Provenance

Not a port. The external sources this library draws on build only the *absolute* $`q`-power
Frobenius of a curve over a finite field (AINTLIB's Frobenius isogeny file in its Hasse–Weil
development, already migrated as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.frobeniusIsogeny`
and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FrobeniusTower")}`WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom`);
the relative Frobenius over an arbitrary base, and the twist it maps to, appear in none of them. The
degree computation reuses the migrated tower argument of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower`, which carries the
AINTLIB credit for it, and whose {name}`WeierstrassCurve.Affine.ratFuncAdjoinXPowRange` API rests on
{name}`TauCeti.RatFunc.finrank_adjoin_X_pow` from {module}`TauCeti.FieldTheory.RatFunc.PowerTower`.
-/

public section

open Polynomial WeierstrassCurve

namespace TauCeti

open _root_.WeierstrassCurve.Affine

namespace Isogeny

/-! ### The relative Frobenius isogeny -/

variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F)

/-- *The relative Frobenius pullback*: {name}`CoordinateRing.relativeFrobenius` read into the
function field of {lean}`W`. -/
noncomputable def relativeFrobeniusPullback :
    CoordinatePullback W (W.map (frobenius F p)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.relativeFrobenius p W)

/-- The relative Frobenius pullback is the coordinate-ring map followed by the embedding of
{lean}`W.CoordinateRing` in its fraction field. -/
@[simp]
theorem relativeFrobeniusPullback_apply (z : (W.map (frobenius F p)).CoordinateRing) :
    relativeFrobeniusPullback p W z =
      algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.relativeFrobenius p W z) := by
  rw [relativeFrobeniusPullback, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]

/-- *The relative Frobenius maps the point at infinity to the point at infinity.* Every element of
{lean}`W.CoordinateRing` is a {lean}`p`-th root of an element pulled back from the twist, hence
integral over the pulled-back coordinate ring. -/
theorem mapsInfinity_relativeFrobeniusPullback :
    (relativeFrobeniusPullback p W).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (relativeFrobeniusPullback p W)
    (expChar_pos F p) fun z ↦ ?_
  exact ⟨_root_.WeierstrassCurve.Affine.CoordinateRing.map W (frobenius F p) z, by
    rw [relativeFrobeniusPullback_apply,
      CoordinateRing.relativeFrobenius_map, map_pow]⟩

/-- *The relative Frobenius isogeny* $`F_{W/F} : W \to W^{(p)}`. -/
noncomputable def relativeFrobeniusIsogeny : Isogeny W (W.map (frobenius F p)) where
  pullback := relativeFrobeniusPullback p W
  mapsInfinity := mapsInfinity_relativeFrobeniusPullback p W

/-- The relative Frobenius isogeny's pullback is {name}`relativeFrobeniusPullback`. -/
@[simp]
theorem relativeFrobeniusIsogeny_pullback :
    (relativeFrobeniusIsogeny p W).pullback = relativeFrobeniusPullback p W := (rfl)

/-- The function-field pullback of a base-changed coordinate function is its {lean}`p`-th power.

*Deliberately not {attr}`@[simp]`.* Its left-hand side is already dismantled by the {attr}`@[simp]`
chain {name}`Isogeny.fieldPullback_algebraMap`, {name}`relativeFrobeniusIsogeny_pullback`,
{name}`relativeFrobeniusPullback_apply` and {name}`CoordinateRing.relativeFrobenius_map`, so tagging
it fails the simpNF linter; it is stated because it is the field-level form the pure-inseparability
argument below quotes. -/
theorem fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap (z : W.CoordinateRing) :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (algebraMap (W.map (frobenius F p)).CoordinateRing
          (W.map (frobenius F p)).FunctionField
          (_root_.WeierstrassCurve.Affine.CoordinateRing.map W (frobenius F p) z)) =
      algebraMap W.CoordinateRing W.FunctionField z ^ p := by
  rw [Isogeny.fieldPullback_algebraMap, relativeFrobeniusIsogeny_pullback,
    relativeFrobeniusPullback_apply, CoordinateRing.relativeFrobenius_map,
    map_pow]

/-- *$`F(W)^p` lies in the pulled-back copy of $`F(W^{(p)})`.* A quotient of two coordinate
functions has its {lean}`p`-th power the quotient of two pullbacks. -/
theorem pow_mem_fieldRange_relativeFrobeniusIsogeny (z : W.FunctionField) :
    z ^ p ∈ (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  rw [div_pow]
  exact div_mem ⟨_, fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap p W a⟩
    ⟨_, fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap p W b⟩

/-- *The relative Frobenius isogeny is purely inseparable* (Silverman II.2.11(b)). -/
instance isPurelyInseparable_relativeFrobeniusIsogeny :
    IsPurelyInseparable (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange
      W.FunctionField := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  exact fun z ↦ ⟨1, by simpa using pow_mem_fieldRange_relativeFrobeniusIsogeny p W z⟩

/-! ### The degree -/

section Degree

/-- *The relative Frobenius pullback sends the affine coordinate of the twist to $`x^p`.* -/
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_X :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (algebraMap F[X] (W.map (frobenius F p)).FunctionField X) =
      algebraMap F[X] W.FunctionField X ^ p := by
  rw [IsScalarTower.algebraMap_apply F[X] (W.map (frobenius F p)).CoordinateRing
      (W.map (frobenius F p)).FunctionField,
    Isogeny.fieldPullback_algebraMap]
  simp [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing]

/-- *The relative Frobenius isogeny has degree {lean}`p`* (Silverman II.2.11(c)). This is the tower
comparison {name}`WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow`, whose only input is
the value of the pullback at the affine coordinate: both $`F(x)` and the pulled-back $`F(W^{(p)})`
sit between $`F(x^p)` and $`F(W)`, of relative degrees {lean}`p` and $`2` over it, and
$`[F(W) : F(x)] = 2` as well, so the two towers give $`2 \cdot \deg = p \cdot 2`. -/
@[simp]
theorem degree_relativeFrobeniusIsogeny : (relativeFrobeniusIsogeny p W).degree = p := by
  rw [Isogeny.degree_def]
  exact _root_.WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow W _
    (fieldPullback_relativeFrobeniusIsogeny_X p W)

end Degree

/-- *The relative Frobenius isogeny has separable degree one*, as pure inseparability requires:
{name}`separableDegree_eq_one_of_isPurelyInseparable` specialised along the
{name}`isPurelyInseparable_relativeFrobeniusIsogeny` instance, exactly as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.separableDegree_frobeniusIsogeny`
is for the absolute Frobenius. -/
@[simp]
theorem separableDegree_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).separableDegree = 1 :=
  separableDegree_eq_one_of_isPurelyInseparable (relativeFrobeniusIsogeny p W)

/-- *The relative Frobenius isogeny carries its whole degree {lean}`p` in the inseparable part.* -/
@[simp]
theorem inseparableDegree_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).inseparableDegree = p := by
  rw [inseparableDegree_eq_degree_of_isPurelyInseparable, degree_relativeFrobeniusIsogeny]

/-! ### The image of the pullback -/

/-- *The relative Frobenius pullback sends the generic $`x`-coordinate of the twist to $`x^p`.* -/
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_genericX :
    (relativeFrobeniusIsogeny p W).fieldPullback (W.map (frobenius F p)).genericX =
      W.genericX ^ p := by
  rw [genericX_eq_algebraMap, genericX_eq_algebraMap, fieldPullback_relativeFrobeniusIsogeny_X]

/-- *The relative Frobenius pullback sends the generic $`y`-coordinate of the twist to $`y^p`.* -/
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_genericY :
    (relativeFrobeniusIsogeny p W).fieldPullback (W.map (frobenius F p)).genericY =
      W.genericY ^ p := by
  -- `y` is the class of the root adjoined by the Weierstrass polynomial
  rw [genericY_def, genericY_def, AdjoinRoot.mk_X, AdjoinRoot.mk_X, ← CoordinateRing.map_root,
    fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap]

/-- *The pulled-back copy of $`F(W^{(p)})` is $`F(F(W)^p)`*, the subfield generated over the
constants by the {lean}`p`-th powers (Silverman II.2.11(a), in the form valid over every base field:
over a perfect {lean}`F` the constants are themselves {lean}`p`-th powers and this is $`F(W)^p`).
This is {name}`WeierstrassCurve.Affine.fieldRange_eq_adjoin_range_pow` at the values $`x^p`, $`y^p`
of the pullback at the generic point. -/
theorem fieldRange_relativeFrobeniusIsogeny :
    (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange =
      IntermediateField.adjoin F (Set.range fun z : W.FunctionField ↦ z ^ p) :=
  fieldRange_eq_adjoin_range_pow W _ (fieldPullback_relativeFrobeniusIsogeny_genericX p W)
    (fieldPullback_relativeFrobeniusIsogeny_genericY p W)
    (pow_mem_fieldRange_relativeFrobeniusIsogeny p W)

/-- *The universal property of the pulled-back $`F(W^{(p)})`*: it lies inside an intermediate field
exactly when every {lean}`p`-th power does. -/
@[simp]
theorem fieldRange_relativeFrobeniusIsogeny_le_iff {N : IntermediateField F W.FunctionField} :
    (relativeFrobeniusIsogeny p W).fieldPullback.fieldRange ≤ N ↔
      ∀ z : W.FunctionField, z ^ p ∈ N := by
  simp only [fieldRange_relativeFrobeniusIsogeny, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, SetLike.mem_coe]

/-! ### Iterated relative Frobenius -/

/-- *The iterated relative Frobenius pullback.* It reads the coordinate-ring map
{name}`CoordinateRing.iterateRelativeFrobenius` into {lean}`W.FunctionField`. -/
noncomputable def iterateRelativeFrobeniusPullback (n : ℕ) :
    CoordinatePullback W (W.map (iterateFrobenius F p n)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.iterateRelativeFrobenius p W n)

/-- The iterated relative Frobenius pullback is the coordinate-ring map followed by the
canonical embedding into the function field. -/
@[simp]
theorem iterateRelativeFrobeniusPullback_apply (n : ℕ)
    (z : (W.map (iterateFrobenius F p n)).CoordinateRing) :
    iterateRelativeFrobeniusPullback p W n z =
      algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.iterateRelativeFrobenius p W n z) := by
  rw [iterateRelativeFrobeniusPullback, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply]

/-- *The iterated relative Frobenius maps infinity to infinity.* Every element of
{lean}`W.CoordinateRing` has its $`p^n`-th power in the pulled-back coordinate ring and is therefore
integral over that ring. -/
theorem mapsInfinity_iterateRelativeFrobeniusPullback (n : ℕ) :
    (iterateRelativeFrobeniusPullback p W n).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (iterateRelativeFrobeniusPullback p W n)
    (expChar_pow_pos F p n) fun z ↦ ?_
  exact ⟨_root_.WeierstrassCurve.Affine.CoordinateRing.map W
    (iterateFrobenius F p n) z, by
      rw [iterateRelativeFrobeniusPullback_apply,
        CoordinateRing.iterateRelativeFrobenius_map, map_pow]⟩

/-- *The {lean}`n`-fold relative Frobenius isogeny* from $`W` to the {name}`WeierstrassCurve.map` of
$`W` along {name}`iterateFrobenius` of $`F` at $`p` and $`n`. -/
noncomputable def iterateRelativeFrobeniusIsogeny (n : ℕ) :
    Isogeny W (W.map (iterateFrobenius F p n)) where
  pullback := iterateRelativeFrobeniusPullback p W n
  mapsInfinity := mapsInfinity_iterateRelativeFrobeniusPullback p W n

/-- The iterated relative Frobenius isogeny's pullback is
{name}`iterateRelativeFrobeniusPullback`. -/
@[simp]
theorem iterateRelativeFrobeniusIsogeny_pullback (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).pullback =
      iterateRelativeFrobeniusPullback p W n := (rfl)

/-- The first iterated relative Frobenius is the one-step relative Frobenius, after
identifying their target curves via {name}`iterateFrobenius_one`. -/
@[simp]
theorem iterateRelativeFrobeniusIsogeny_one :
    iterateRelativeFrobeniusIsogeny p W 1 =
      (congrArg W.map (iterateFrobenius_one (R := F) p).symm ▸
        relativeFrobeniusIsogeny p W) := by
  symm
  apply eq_of_pullback_coords
  · simp [iterateRelativeFrobeniusPullback_apply, relativeFrobeniusPullback_apply,
      CoordinateRing.iterateRelativeFrobenius_of, CoordinateRing.relativeFrobenius_of]
  · simp [iterateRelativeFrobeniusPullback_apply, relativeFrobeniusPullback_apply]

/-- The function-field pullback of a base-changed coordinate function is its
$`p^n`-th power. -/
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap (n : ℕ)
    (z : W.CoordinateRing) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap (W.map (iterateFrobenius F p n)).CoordinateRing
          (W.map (iterateFrobenius F p n)).FunctionField
          (_root_.WeierstrassCurve.Affine.CoordinateRing.map W
            (iterateFrobenius F p n) z)) =
      algebraMap W.CoordinateRing W.FunctionField z ^ p ^ n := by
  rw [Isogeny.fieldPullback_algebraMap, iterateRelativeFrobeniusIsogeny_pullback,
    iterateRelativeFrobeniusPullback_apply,
    CoordinateRing.iterateRelativeFrobenius_map, map_pow]

/-- The coefficient Frobenius followed by the iterated relative Frobenius pullback is
iterated Frobenius on the function field, as an equality of ring homomorphisms. -/
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_comp_map
    (W : WeierstrassCurve.Affine F) (n : ℕ) :
    let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.toRingHom.comp
        (FunctionField.map W (iterateFrobenius F p n)) =
      iterateFrobenius W.FunctionField p n := by
  let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  apply IsFractionRing.ringHom_ext (A := W.CoordinateRing)
  intro z
  simp [iterateFrobenius_def]

/-- The coefficient Frobenius followed by the iterated relative Frobenius pullback is
the $`p^n`-power map on the function field, including its rational functions. -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_map
    (W : WeierstrassCurve.Affine F) (n : ℕ) (z : W.FunctionField) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (FunctionField.map W (iterateFrobenius F p n) z) = z ^ p ^ n :=
  RingHom.congr_fun (fieldPullback_iterateRelativeFrobeniusIsogeny_comp_map p W n) z

/-- The coefficient Frobenius followed by relative Frobenius is Frobenius on the
function field, as an equality of ring homomorphisms. -/
theorem fieldPullback_relativeFrobeniusIsogeny_comp_map
    (W : WeierstrassCurve.Affine F) :
    let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
    (relativeFrobeniusIsogeny p W).fieldPullback.toRingHom.comp
        (FunctionField.map W (frobenius F p)) = frobenius W.FunctionField p := by
  let := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  apply IsFractionRing.ringHom_ext (A := W.CoordinateRing)
  intro z
  simp [frobenius_def]

/-- The coefficient Frobenius followed by relative Frobenius is the {lean}`p`-power map on
the function field. -/
@[simp]
theorem fieldPullback_relativeFrobeniusIsogeny_map
    (W : WeierstrassCurve.Affine F) (z : W.FunctionField) :
    (relativeFrobeniusIsogeny p W).fieldPullback
        (FunctionField.map W (frobenius F p) z) = z ^ p :=
  RingHom.congr_fun (fieldPullback_relativeFrobeniusIsogeny_comp_map p W) z

/-- *Every $`p^n`-th power in $`F(W)` lies in the pulled-back function field of the {lean}`n`-th
Frobenius twist.* -/
theorem pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ)
    (z : W.FunctionField) :
    z ^ p ^ n ∈ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  rw [div_pow]
  exact div_mem
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n a⟩
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n b⟩

/-- *Every iterated relative Frobenius is purely inseparable.* -/
instance isPurelyInseparable_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    IsPurelyInseparable
      (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange W.FunctionField := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  exact fun z ↦ ⟨n, by
    simpa using pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n z⟩

/-- The iterated relative Frobenius pullback sends the affine coordinate of the twist to
$`x^{p^n}`. -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_X (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap F[X] (W.map (iterateFrobenius F p n)).FunctionField X) =
      algebraMap F[X] W.FunctionField X ^ p ^ n := by
  rw [IsScalarTower.algebraMap_apply F[X]
      (W.map (iterateFrobenius F p n)).CoordinateRing
      (W.map (iterateFrobenius F p n)).FunctionField,
    Isogeny.fieldPullback_algebraMap]
  simp [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing]

/-- *The {lean}`n`-fold relative Frobenius has degree $`p^n`.* -/
@[simp]
theorem degree_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).degree = p ^ n := by
  rw [Isogeny.degree_def]
  exact _root_.WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_X p W n)

/-- *The iterated relative Frobenius pullback sends the generic $`x`-coordinate of the twist to
$`x^{p^n}`.* -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericX (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericX =
      W.genericX ^ p ^ n := by
  rw [genericX_eq_algebraMap, genericX_eq_algebraMap,
    fieldPullback_iterateRelativeFrobeniusIsogeny_X]

/-- *The iterated relative Frobenius pullback sends the generic $`y`-coordinate of the twist to
$`y^{p^n}`.* -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericY (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericY =
      W.genericY ^ p ^ n := by
  -- `y` is the class of the root adjoined by the Weierstrass polynomial
  rw [genericY_def, genericY_def, AdjoinRoot.mk_X, AdjoinRoot.mk_X, ← CoordinateRing.map_root,
    fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap]

/-- *The pulled-back copy of $`F(W^{(pn)})` is $`F(F(W)^{p^n})`*, the subfield generated over the
constants by the $`p^n`-th powers: the iterate of {name}`fieldRange_relativeFrobeniusIsogeny`, read
off {name}`WeierstrassCurve.Affine.fieldRange_eq_adjoin_range_pow` in the same way. -/
theorem fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange =
      IntermediateField.adjoin F (Set.range fun z : W.FunctionField ↦ z ^ p ^ n) :=
  fieldRange_eq_adjoin_range_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericX p W n)
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericY p W n)
    (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n)

/-- *The universal property of the pulled-back $`F(W^{(pn)})`*: it lies inside an intermediate
field exactly when every $`p^n`-th power does. -/
@[simp]
theorem fieldRange_iterateRelativeFrobeniusIsogeny_le_iff (n : ℕ)
    {N : IntermediateField F W.FunctionField} :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange ≤ N ↔
      ∀ z : W.FunctionField, z ^ p ^ n ∈ N := by
  simp only [fieldRange_iterateRelativeFrobeniusIsogeny, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, SetLike.mem_coe]

/-- *The pulled-back copies of the twists decrease along the Frobenius tower*: for $`m \le n`, the
pulled-back $`F(W^{(pn)})` lies inside the pulled-back $`F(W^{(pm)})`, as every $`p^n`-th power is a
$`p^m`-th power. -/
theorem fieldRange_iterateRelativeFrobeniusIsogeny_antitone :
    Antitone fun n ↦ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  intro m n h
  rw [fieldRange_iterateRelativeFrobeniusIsogeny_le_iff]
  intro z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul]
  exact pow_mem (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W m z) _

end Isogeny

end TauCeti

end
