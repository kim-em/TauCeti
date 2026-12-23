/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.RingTheory.AdjoinRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate-ring map: surjectivity, the generators of
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal)}`XYIdeal`, and the Galois action

Mathlib's {name}`WeierstrassCurve.Affine.CoordinateRing.map` sends a ring homomorphism
$`f \colon R \to S` to a ring homomorphism $`R[W] \to S[\operatorname{map}(W, f)]`. Around it
Mathlib proves {name (full := WeierstrassCurve.Affine.CoordinateRing.map_mk)}`map_mk`,
{name}`map_smul` and injectivity
({name (full := WeierstrassCurve.Affine.CoordinateRing.map_injective)}`CoordinateRing.map_injective`),
and it separately defines the classes
{name (full := WeierstrassCurve.Affine.CoordinateRing.XClass)}`XClass`,
{name (full := WeierstrassCurve.Affine.CoordinateRing.YClass)}`YClass` and the ideal
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal)}`XYIdeal` they span. This file fills
the two gaps between those: {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map` is also
surjective when $`f` is, and {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map`
commutes with all three of those constructions.

Neither gap is deep. Since $`R[W]` is {name}`AdjoinRoot` applied to
{name}`WeierstrassCurve.Affine.polynomial`, the surjectivity argument lives at the
{name}`AdjoinRoot` level in {module}`TauCeti.RingTheory.AdjoinRoot.Basic` and the
coordinate-ring statement follows in a line; the commutation statements unfold the classes and push
{name (full := WeierstrassCurve.Affine.CoordinateRing.map_mk)}`map_mk` through.

## Main results

* {forward}`WeierstrassCurve.Affine.CoordinateRing.map_surjective` and
  {forward}`WeierstrassCurve.Affine.CoordinateRing.map_bijective`: the coordinate-ring
  specialisations, stated like Mathlib's
  {name (full := WeierstrassCurve.Affine.CoordinateRing.map_injective)}`CoordinateRing.map_injective`
  for an arbitrary $`f` from $`R` to $`S`.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.map_XClass` and
  {forward}`WeierstrassCurve.Affine.CoordinateRing.map_YClass`:
  {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map` $`W` $`f` sends the class
  of $`X - x` to the class of $`X - f(x)`, and the class of $`Y - y(X)` to the class of
  $`Y - y'(X)`, where $`y'` is {name}`Polynomial.map` $`f` $`y`.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.map_XYIdeal`:
  {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map` (for $`W` and $`f`) carries
  $`\operatorname{XYIdeal}(W, x, y) = \langle \operatorname{XClass}(W, x), \operatorname{YClass}(W, y) \rangle`
  to $`\operatorname{XYIdeal}(\operatorname{map}(W, f), f(x), \operatorname{map}(f, y))`.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.map_of_X`,
  {forward}`WeierstrassCurve.Affine.CoordinateRing.map_root` and
  {forward}`WeierstrassCurve.Affine.CoordinateRing.map_algebraMap`:
  {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map` $`W` $`f` fixes the two
  coordinates and is compatible with the scalars — it is a map of $`R`-algebras up to $`f` itself.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.map_id`,
  {forward}`WeierstrassCurve.Affine.CoordinateRing.map_map`, and its homomorphism-level companion
  {forward (full := WeierstrassCurve.Affine.CoordinateRing.map_comp_map)}`map_comp_map`:
  {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map` is a functor in $`f`. The curve
  equalities {lean}`∀ {R : Type} [CommRing R] (W : WeierstrassCurve R), W.map (RingHom.id R) = W`
  and
  {lean}`∀ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (W : WeierstrassCurve R) (f : R →+* S) (g : S →+* T), (W.map f).map g = W.map (g.comp f)`
  hold definitionally, so neither statement carries a transport.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.ringHom_ext`: ring homomorphisms out of the
  coordinate ring are determined by the constants and the classes of $`x` and $`y`.
* {forward}`WeierstrassCurve.coordinateRingGaloisAction` and
  {forward}`WeierstrassCurve.coordinateRingGaloisAction_mk`: for $`W` over $`R` and an $`R`-algebra
  $`A`, the action of the $`R`-algebra automorphisms of $`A` on the coordinate ring of $`W/A`,
  applying an automorphism to the coefficients.

For a base _equivalence_ $`e` the first two give the equivalence built by
{name}`RingEquiv.ofBijective` from {name (full := WeierstrassCurve.Affine.CoordinateRing.map)}`map`
$`W` $`e` and {forward}`WeierstrassCurve.Affine.CoordinateRing.map_bijective` applied to the
bijectivity of $`e` in one line at the use site, so no equivalence is defined here; Mathlib's
generic {name}`AdjoinRoot.mapRingEquiv` is the other route to the same object. The Galois action is
the one case built here, because its target is the coordinate ring of $`W/A` itself rather than of
$`\operatorname{map}(W/A, \sigma)`: it is {name}`AdjoinRoot.mapRingEquiv` along the coefficientwise
automorphism, which fixes the Weierstrass polynomial of a curve defined over $`R`, so no transport
along $`\operatorname{map}(W/A, \sigma) = W/A` is needed.

$`\operatorname{XYIdeal}(W, x, y)` is the ideal generated by $`\operatorname{XClass}(W, x)` and
$`\operatorname{YClass}(W, y)` for an arbitrary $`x : R` and $`y : R[X]`, and that is all
{forward (full := WeierstrassCurve.Affine.CoordinateRing.map_XYIdeal)}`map_XYIdeal` uses. Reading it
as "the ideal of a point" needs hypotheses stated nowhere here — that $`(x, y)` satisfy the curve
equation — and reading it as a _maximal_ ideal needs a field as well; Mathlib's
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal')}`XYIdeal'` and
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_eq₂)}`XYIdeal_eq₂` are the statements
that carry those. So this is a result about the generators, not about points.

Stated over arbitrary commutative rings; the curve need not be elliptic.

The commutation results are the base-change compatibility of the coordinate ring and of the
distinguished elements Mathlib singles out in it. They do not on their own give the induced map on
points, which needs the curve equation these statements do not assume.

The surjectivity results serve the Frobenius: the arithmetic Frobenius of the function field over a
finite field is obtained by transporting the $`q`-power map of the base to the coordinate ring,
which needs exactly this bijectivity. This complements Mathlib's
{name (full := WeierstrassCurve.Affine.CoordinateRing)}`Affine.CoordinateRing` API rather than
reimplementing it.

## Provenance

The need for these statements is from the AINTLIB HasseWeil project
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, at [dev/hasse-weil @
513e83879e2f][AINTLIB-513e838]),
[HasseWeil/WeilPairing/FrobeniusFunctionFieldEquiv.lean][FrobeniusFunctionFieldEquiv], declaration
the source's coordinate-ring bijectivity lemma. There they are bundled as bijectivity of one map,
for a ring _equivalence_ only — surjectivity being obtained by lifting along {name}`RingEquiv.symm`
of $`e` — inside a 267-line file that also constructs the function-field Frobenius. Here there is no
inverse to lift along: the statement is for an arbitrary surjective $`f` from $`R` to $`S`, matching
the generality of Mathlib's
{name (full := WeierstrassCurve.Affine.CoordinateRing.map_injective)}`CoordinateRing.map_injective`,
and preimages come from {name}`Polynomial.map_surjective`. The argument itself lives one level down,
in {module}`TauCeti.RingTheory.AdjoinRoot.Basic`; the equivalence the source bundled it for is left
to the use site.

{forward (full := WeierstrassCurve.Affine.CoordinateRing.map_XClass)}`map_XClass`,
{forward (full := WeierstrassCurve.Affine.CoordinateRing.map_YClass)}`map_YClass` and
{forward (full := WeierstrassCurve.Affine.CoordinateRing.map_XYIdeal)}`map_XYIdeal` are adapted from
the same project's [HasseWeil/WeilPairing/DivisorGalois.lean][DivisorGalois] (declarations of the
same names), where they are stated for a {name}`WeierstrassCurve.Affine` and its image under a ring
homomorphism. The proofs are that file's.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[FrobeniusFunctionFieldEquiv]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/FrobeniusFunctionFieldEquiv.lean
[DivisorGalois]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/DivisorGalois.lean
-/

public section

open Polynomial

open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine.CoordinateRing

variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Affine R)

/-- *Ring homomorphisms out of the coordinate ring are determined by the constants and the
classes of $`x` and $`y`.* -/
theorem ringHom_ext {T : Type*} [Semiring T] {f g : W.CoordinateRing →+* T}
    (hc : ∀ a : R, f (algebraMap R W.CoordinateRing a) = g (algebraMap R W.CoordinateRing a))
    (hx : f (AdjoinRoot.of W.polynomial X) = g (AdjoinRoot.of W.polynomial X))
    (hy : f (AdjoinRoot.root W.polynomial) = g (AdjoinRoot.root W.polynomial)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      simpa only [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq] using
        hc a
    · exact hx
  · exact hy

/-- *{name}`CoordinateRing.map` is surjective when the base map is*, the companion of Mathlib's
{name}`CoordinateRing.map_injective`. -/
lemma map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map W f) :=
  AdjoinRoot.map_surjective (Polynomial.map_surjective f hf)
    (dvd_of_eq (WeierstrassCurve.Affine.map_polynomial (W := W) (f := f)))

/-- *{name}`CoordinateRing.map` is bijective when the base map is.* -/
lemma map_bijective {f : R →+* S} (hf : Function.Bijective f) :
    Function.Bijective (map W f) :=
  ⟨map_injective hf.1, map_surjective W hf.2⟩

/-- *{lean}`CoordinateRing.map W f` commutes with {name}`XClass`*: the class of $`X - x` goes to the
class of $`X - f(x)` on the mapped curve. -/
@[simp]
lemma map_XClass (f : R →+* S) (x : R) :
    map W f (XClass W x) = XClass (W.map f) (f x) := by
  rw [XClass, map_mk]
  congr 1
  simp [Polynomial.map_C, Polynomial.map_sub]

/-- *{lean}`CoordinateRing.map W f` commutes with {name}`YClass`*: the class of $`Y - y(X)` goes to
the class of $`Y - y'(X)`, where $`y'` is {name}`Polynomial.map` $`f` $`y` on the mapped curve. -/
@[simp]
lemma map_YClass (f : R →+* S) (y : R[X]) :
    map W f (YClass W y) = YClass (W.map f) (y.map f) := by
  rw [YClass, map_mk]
  congr 1
  simp [Polynomial.map_sub]

/-- *{lean}`CoordinateRing.map W f` commutes with {name}`XYIdeal`*: the ideal generated by
{lean}`XClass W x` and {lean}`YClass W y` pushes forward to the one generated by
{lean}`XClass (W.map f) (f x)` and {lean}`YClass (W.map f) (y.map f)`. No curve equation on
$`(x, y)` is assumed. -/
@[simp]
lemma map_XYIdeal (f : R →+* S) (x : R) (y : R[X]) :
    Ideal.map (map W f) (XYIdeal W x y) = XYIdeal (W.map f) (f x) (y.map f) := by
  rw [XYIdeal, XYIdeal, Ideal.map_span]
  congr 1
  rw [Set.image_insert_eq, Set.image_singleton, map_XClass, map_YClass]

private theorem map_eq_adjoinRootMap (f : R →+* S) :
    map W f = AdjoinRoot.map (mapRingHom f) W.polynomial (W.map f).polynomial
      (dvd_of_eq (_root_.WeierstrassCurve.Affine.map_polynomial W f)) :=
  rfl

/-- *{name}`CoordinateRing.map` sends the class of {name}`X` to the class of {name}`X`.* -/
@[simp]
lemma map_of_X (f : R →+* S) :
    map W f (AdjoinRoot.of W.polynomial X) = AdjoinRoot.of (W.map f).polynomial X := by
  rw [map_eq_adjoinRootMap, AdjoinRoot.map_of]
  simp

/-- *{name}`CoordinateRing.map` sends the class of $`Y` to the class of $`Y`.* -/
@[simp]
lemma map_root (f : R →+* S) :
    map W f (AdjoinRoot.root W.polynomial) = AdjoinRoot.root (W.map f).polynomial := by
  rw [map_eq_adjoinRootMap, AdjoinRoot.map_root]

/-- *{name}`CoordinateRing.map` commutes with the scalars*: it is a map of {lean}`R`-algebras up to
the base change {lean}`f` itself. -/
@[simp]
lemma map_algebraMap (f : R →+* S) (r : R) :
    map W f (algebraMap R W.CoordinateRing r) = algebraMap S (W.map f).CoordinateRing (f r) := by
  rw [IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing,
    IsScalarTower.algebraMap_apply S S[X] (W.map f).CoordinateRing,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, map, AdjoinRoot.lift_of]
  simp

/-- *{name}`CoordinateRing.map` along the identity is the identity.* -/
@[simp]
lemma map_id : map W (RingHom.id R) = RingHom.id W.CoordinateRing :=
  RingHom.ext fun z ↦ by
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      have h : p.map (mapRingHom (RingHom.id R)) = p := by simp
      rw [map_mk, h]
      rfl

/-- *{name}`CoordinateRing.map` is functorial.* The curve equality
{lean}`(W.map f).map g = W.map (g.comp f)` holds definitionally, so the statement needs no
transport. -/
lemma map_comp_map {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (map (W.map f) g).comp (map W f) = map W (g.comp f) :=
  by
    rw [map_eq_adjoinRootMap, map_eq_adjoinRootMap, map_eq_adjoinRootMap]
    simpa only [Polynomial.mapRingHom_comp, _root_.WeierstrassCurve.map_map] using
      AdjoinRoot.map_comp_map (mapRingHom f) (mapRingHom g) W.polynomial
        (W.map f).polynomial ((W.map f).map g).polynomial
        (dvd_of_eq (_root_.WeierstrassCurve.Affine.map_polynomial W f))
        (dvd_of_eq (_root_.WeierstrassCurve.Affine.map_polynomial (W.map f) g))

/-- *Pointwise functoriality of {name}`CoordinateRing.map`.* -/
@[simp]
lemma map_map {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T)
    (z : W.CoordinateRing) :
    map (W.map f) g (map W f z) = map W (g.comp f) z :=
  RingHom.congr_fun (map_comp_map W f g) z

end WeierstrassCurve.Affine.CoordinateRing

namespace WeierstrassCurve

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R)

/-- *The Galois action on the coordinate ring of a base-changed Weierstrass curve.* An
{lean}`R`-automorphism $`\sigma` of {lean}`A` acts on $`A[W]` by applying $`\sigma` to the
coefficients and fixing the classes of $`x` and $`y`: it is {name}`AdjoinRoot.mapRingEquiv` along
the coefficientwise $`\sigma`, which fixes the Weierstrass polynomial because {lean}`W` is defined
over {lean}`R`. -/
noncomputable def coordinateRingGaloisAction :
    (A ≃ₐ[R] A) →* ((W⁄A).toAffine.CoordinateRing ≃+* (W⁄A).toAffine.CoordinateRing) where
  toFun σ := AdjoinRoot.mapRingEquiv (mapEquiv σ.toRingEquiv) (W⁄A).toAffine.polynomial
    (W⁄A).toAffine.polynomial
    (.of_eq (Affine.baseChange_polynomial (W := W) σ.toAlgHom).symm)
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply Affine.CoordinateRing.ringHom_ext
    · intro a
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      simp [mapEquiv]
    · simp [mapEquiv]
    · simp
  map_mul' σ τ := by
    apply RingEquiv.toRingHom_injective
    apply Affine.CoordinateRing.ringHom_ext
    · intro a
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      simp [mapEquiv]
    · simp [mapEquiv]
    · simp

/-- *The coordinate-ring Galois action on the class of a polynomial*: it applies the automorphism to
the coefficients, as Mathlib's
{name (full := WeierstrassCurve.Affine.CoordinateRing.map_mk)}`CoordinateRing.map_mk` does for
{name}`map`. -/
@[simp]
theorem coordinateRingGaloisAction_mk (σ : A ≃ₐ[R] A) (p : A[X][Y]) :
    coordinateRingGaloisAction W σ (Affine.CoordinateRing.mk _ p) =
      Affine.CoordinateRing.mk _ (p.map (mapRingHom σ)) := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk, AdjoinRoot.coe_mapRingEquiv,
    AdjoinRoot.map_mk]
  rfl

/-- On the polynomial subring, the coordinate-ring Galois action maps coefficients and fixes $`x`.
-/
@[simp]
theorem coordinateRingGaloisAction_of (σ : A ≃ₐ[R] A) (p : A[X]) :
    coordinateRingGaloisAction W σ (AdjoinRoot.of (W⁄A).toAffine.polynomial p) =
      AdjoinRoot.of (W⁄A).toAffine.polynomial (p.map σ) := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

/-- The coordinate-ring Galois action fixes the class of $`y`. -/
@[simp]
theorem coordinateRingGaloisAction_root (σ : A ≃ₐ[R] A) :
    coordinateRingGaloisAction W σ (AdjoinRoot.root (W⁄A).toAffine.polynomial) =
      AdjoinRoot.root (W⁄A).toAffine.polynomial := by
  rw [coordinateRingGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]

/-- The coordinate-ring Galois action applies the automorphism to constants. -/
@[simp]
theorem coordinateRingGaloisAction_algebraMap (σ : A ≃ₐ[R] A) (a : A) :
    coordinateRingGaloisAction W σ (algebraMap A (W⁄A).toAffine.CoordinateRing a) =
      algebraMap A (W⁄A).toAffine.CoordinateRing (σ a) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, RingHom.comp_apply,
    coordinateRingGaloisAction_of, Polynomial.algebraMap_eq, Polynomial.map_C, RingHom.coe_coe]

end WeierstrassCurve

end
