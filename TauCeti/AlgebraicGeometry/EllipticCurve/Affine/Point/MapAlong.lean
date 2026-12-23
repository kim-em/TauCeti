/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The point map induced by a ring homomorphism

Mathlib's {name}`WeierstrassCurve.Affine.Point.map` moves the points of a _fixed_ curve between two
*field* extensions of a base, along an {name}`AlgHom` in a scalar tower — which covers the
$`q`-power Frobenius, Mathlib bundling that as
{name (scope := "Mathlib.FieldTheory.Finite.Basic")}`FiniteField.frobeniusAlgHom`. This file
supplies the other functoriality: an injective ring homomorphism $`f` from $`R` to $`S` carries the
points of $`W` over $`R` to the points of the curve {name}`WeierstrassCurve.map` of $`W` along $`f`
over $`S`, with no fields and no tower involved.

## Main definitions and results

* {forward}`WeierstrassCurve.Affine.Point.mapAlong`: the map from the points of $`W` to the points
  of {name}`WeierstrassCurve.map` of $`W` along $`f`, over arbitrary commutative rings.
* {forward}`WeierstrassCurve.Affine.Point.xCoord_mapAlong`: the x-coordinate commutes with point
  transport.
* {forward}`WeierstrassCurve.Affine.Point.mapAlong_neg`,
  {forward (full := WeierstrassCurve.Affine.Point.mapAlong_id)}`mapAlong_id`,
  {forward (full := WeierstrassCurve.Affine.Point.mapAlong_mapAlong)}`mapAlong_mapAlong`,
  {forward (full := WeierstrassCurve.Affine.Point.mapAlong_injective)}`mapAlong_injective` and
  {forward (full := WeierstrassCurve.Affine.Point.mapAlong_surjective)}`mapAlong_surjective` (for
  bijective $`f`): the functorial API, over arbitrary commutative rings, mirroring Mathlib's
  {name (full := WeierstrassCurve.Affine.Point.map_id)}`Affine.Point.map_id`,
  {name (full := WeierstrassCurve.Affine.Point.map_map)}`map_map` and
  {name (full := WeierstrassCurve.Affine.Point.map_injective)}`map_injective` for the {name}`AlgHom`
  version. Both curve equalities — {name}`WeierstrassCurve.map` of $`W` along {name}`RingHom.id`
  $`R` is $`W` and
  $`\operatorname{map}_g(\operatorname{map}_f W) = \operatorname{map}_{g \circ f} W`
  ({name}`WeierstrassCurve.map_map`) — hold by definition, so the identity and composition laws
  are stated with no transport.
* {forward}`WeierstrassCurve.Affine.Point.mapAlong_eq_map`: over a field, when $`K` is an
  $`F`-algebra, the transport along {name}`algebraMap` from $`F` to $`K` _is_ Mathlib's
  {name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map`. A user holding only a ring
  homomorphism $`f` from $`F` to $`K` writes {tactic}`letI := f.toAlgebra` and gets the same
  statement for $`f`.
* {forward}`WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong`: more generally, Mathlib's
  {name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map` along an $`F`-algebra
  homomorphism $`\sigma` from $`L` to $`M` of fields, for any commutative ring $`F`, is the
  transport along $`\sigma`, followed by the identification of the curve $`W/L` mapped along
  $`\sigma` with $`W/M`.
* {forward}`WeierstrassCurve.Affine.Point.mapAlong_iterateFrobenius_some`: iterated Frobenius
  sends $`(x, y)` to $`(x^{p^n}, y^{p^n})`.
* {forward}`WeierstrassCurve.Affine.Point.mapAlong_add` and
  {forward (full := WeierstrassCurve.Affine.Point.mapAlong_zsmul)}`mapAlong_zsmul`: over fields the
  transport is additive and commutes with integer multiples.
* {forward}`WeierstrassCurve.Affine.Point.mapAlongHom`: over fields, the transport as a group
  homomorphism, injective by
  {forward (full := WeierstrassCurve.Affine.Point.mapAlongHom_injective)}`mapAlongHom_injective`.
* {forward}`WeierstrassCurve.Affine.Point.mapAlongAddEquiv`: over a bijective homomorphism of
  fields, the transport as a group isomorphism.
* {forward}`WeierstrassCurve.torsionMapAlong`: over fields, its restriction
  $`E[N] \to (\operatorname{map}_f W)[N]` to the $`N`-torsion, injective by
  {forward}`WeierstrassCurve.torsionMapAlong_injective`.

{name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map` is already an
{name}`AddMonoidHom`, so installing {name}`RingHom.toAlgebra` of $`f` locally and rewriting with
{forward (full := WeierstrassCurve.Affine.Point.mapAlong_eq_map)}`mapAlong_eq_map` gives
{name}`map_add`, {name}`map_zero` and {name}`map_zsmul` from Mathlib directly, including when $`f`
is a field endomorphism.

What Mathlib lacks, and what this file adds, is the transport over arbitrary commutative rings,
where the type {name}`WeierstrassCurve.Affine.Point` of $`W` has no group law to speak of.

The definition needs only injectivity, since that is what
{name (full := WeierstrassCurve.Affine.map_nonsingular)}`Affine.map_nonsingular` needs to carry
nonsingularity across. Negation and the functorial laws hold over any commutative ring and are
proved here at that generality.

For finite-field point counts, the $`q`-power ring homomorphism acts on points as Frobenius. Its
compatibility with the group law and integer multiples connects its fixed points with the kernel of
$`1 - \operatorname{Frobenius}`, as in Silverman, _The Arithmetic of Elliptic Curves_, V.1.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0,
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/EC/AffinePointMap.lean][AffinePointMap], declarations map, {name}`map_zero`, map\_some
and {name}`map_neg`.

The source's mapAddMonoidHom and {name}`map_zsmul` are *not* ported:
{forward (full := WeierstrassCurve.Affine.Point.mapAlongHom)}`mapAlongHom` and
{forward (full := WeierstrassCurve.Affine.Point.mapAlong_zsmul)}`mapAlong_zsmul` are built here from
{forward (full := WeierstrassCurve.Affine.Point.mapAlong_add)}`mapAlong_add`, which corresponds to
the source's {name}`map_add` and is proved through Mathlib's
{name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map` under {name}`RingHom.toAlgebra`
of $`f`.

Changes from the source. The names take an {lit}`Along` suffix
({forward (full := WeierstrassCurve.Affine.Point.mapAlong)}`mapAlong`), Mathlib having taken
{name (full := WeierstrassCurve.Affine.Point.map)}`Point.map` for the {name}`AlgHom` version. The
computation rules are stated in simp-normal form, and negation and the functorial laws are stated
over an arbitrary commutative ring rather than a field. The identity, composition and injectivity
laws have no counterpart in the source.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[AffinePointMap]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/EC/AffinePointMap.lean
-/

public section

open WeierstrassCurve

namespace TauCeti

section

variable {R S : Type*} [CommRing R] [CommRing S] {W : _root_.WeierstrassCurve R} (f : R →+* S)
  (hf : Function.Injective f)

/-- *The points of {lean}`W` map to the points of {lean}`W.map f` along an injective ring
homomorphism.* Nonsingularity transports by Mathlib's {name}`Affine.map_nonsingular`, which is what
injectivity is for. -/
def _root_.WeierstrassCurve.Affine.Point.mapAlong
    : W.toAffine.Point → (W.map f).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (f x) (f y) ((Affine.map_nonsingular W.toAffine hf x y).mpr h)

/-- The point map sends the point at infinity to the point at infinity. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_zero
    : WeierstrassCurve.Affine.Point.mapAlong f hf (0 : W.toAffine.Point) = 0 := by
  rfl

/-- The point map sends an affine point to the point with image coordinates. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_some
    {x y : R} (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (.some x y h)
      = .some (f x) (f y) ((Affine.map_nonsingular W.toAffine hf x y).mpr h) := by
  simp [WeierstrassCurve.Affine.Point.mapAlong]

/-- The x-coordinate commutes with point transport, including at infinity. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.xCoord_mapAlong (P : W.toAffine.Point) :
    (P.mapAlong f hf).xCoord = f P.xCoord := by
  cases P with
  | zero => simp only [← Affine.Point.zero_def, Affine.Point.mapAlong_zero,
      Affine.Point.xCoord_zero, map_zero]
  | some x y h => simp only [Affine.Point.mapAlong_some, Affine.Point.xCoord_some]

/-- *The point map preserves negation*, over any commutative ring. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_neg (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (-P) = -WeierstrassCurve.Affine.Point.mapAlong f hf
        P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [Affine.Point.neg_some, WeierstrassCurve.Affine.Point.mapAlong_some,
      Affine.map_negY]

/-- *The point map along the identity is the identity.* {lean}`W.map (RingHom.id R)` is {lean}`W` by
definition, so no transport is needed. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_id (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong (RingHom.id R) (fun _ _ h => h) P = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> simp [WeierstrassCurve.Affine.Point.mapAlong]

/-- *The point map is functorial in the ring homomorphism.* {lean}`(W.map f).map g` is
{lean}`W.map (g.comp f)` by definition, so no transport is needed. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_mapAlong
    {T : Type*} [CommRing T] (g : S →+* T) (hg : Function.Injective g)
    (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong g hg (WeierstrassCurve.Affine.Point.mapAlong f hf P) =
        WeierstrassCurve.Affine.Point.mapAlong (g.comp f) (hg.comp hf) P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- *The point map is injective.* -/
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_injective
    : Function.Injective (WeierstrassCurve.Affine.Point.mapAlong f hf (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hP <;> simp only
      [WeierstrassCurve.Affine.Point.mapAlong] at hP
  · rfl
  · exact absurd hP (by simp)
  · exact absurd hP (by simp)
  · obtain ⟨hx, hy⟩ := Affine.Point.some.inj hP
    simp only [hf hx, hf hy]

/-- *The point map along a bijective ring homomorphism is surjective*: the coordinates of a
point of {lean}`W.map f` have preimages under {lean}`f`, and nonsingularity transports back along
{name}`Affine.map_nonsingular`. Over a perfect field this applies to the iterated Frobenius. -/
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_surjective (hf' : Function.Surjective f) :
    Function.Surjective (WeierstrassCurve.Affine.Point.mapAlong f hf (W := W)) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨x, rfl⟩ := hf' x
    obtain ⟨y, rfl⟩ := hf' y
    exact ⟨.some x y ((Affine.map_nonsingular W.toAffine hf x y).mp h), rfl⟩

section Field

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
  {W : _root_.WeierstrassCurve F}

/-- *Over a field the transport is Mathlib's {name}`Affine.Point.map`.* For a ring homomorphism
$`f` from $`F` to $`K` that is not an ambient {name}`algebraMap`, apply this under
{tactic}`letI := f.toAlgebra`, where {lean}`algebraMap F K` is $`f` by definition. -/
@[simp]
lemma _root_.WeierstrassCurve.Affine.Point.mapAlong_eq_map (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong (algebraMap F K) (algebraMap F K).injective P
      = Affine.Point.map (W' := W) (Algebra.ofId F K) P := by
  -- The statement typechecks on two curve identifications: `W⁄F` is `W`, since `algebraMap F F`
  -- is `RingHom.id F`, and `W⁄K` is `W.map (algebraMap F K)`, which is `baseChange` unfolded.
  -- `map_some` is applied with `W'`, `F` and `K` given explicitly: left to unification those
  -- identifications are solved by `whnf` and exceed the elaboration budget.
  rcases P with _ | ⟨x, y, h⟩
  · exact (Affine.Point.map_zero (Algebra.ofId F K)).symm
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some]
    exact (Affine.Point.map_some (W' := W) (F := F) (K := K) (Algebra.ofId F K) h).symm

end Field

section AlgHom

variable {F : Type*} [CommRing F] {W : _root_.WeierstrassCurve F}

/-- *Mathlib's {name}`Affine.Point.map` along an algebra homomorphism is the transport along it.*
For an {lean}`F`-algebra homomorphism {lean}`σ : L →ₐ[F] M` of fields, over any commutative ring
{lean}`F`, the point map $`W(L) \to W(M)` is the transport
{lean}`WeierstrassCurve.Affine.Point.mapAlong (σ : L →+* M)` into the points of
{lean}`(W⁄L).map (σ : L →+* M)`, followed by the identification of that curve with {lean}`W⁄M`
({name}`WeierstrassCurve.map_baseChange`). It carries statements about the transport, such as the
base change of a morphism, to Galois actions on points.
-/
lemma _root_.WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong {L M : Type*} [Field L] [Field M]
    [Algebra F L] [Algebra F M] [DecidableEq L] [DecidableEq M] (σ : L →ₐ[F] M)
    (P : (W⁄L).toAffine.Point) :
    Affine.Point.map σ P = cast (congrArg (fun V : _root_.WeierstrassCurve M ↦ V.toAffine.Point)
      (W.map_baseChange σ)) (P.mapAlong (σ : L →+* M) (σ : L →+* M).injective) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, WeierstrassCurve.Affine.Point.mapAlong_zero,
      Affine.Point.cast_zero (W.map_baseChange σ)]
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some, Affine.Point.cast_some (W.map_baseChange σ),
      Affine.Point.map_some]
    simp only [AlgHom.coe_toRingHom]

end AlgHom

section FieldHom

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  {W : _root_.WeierstrassCurve F} (f : F →+* K) (hf : Function.Injective f)

/-- *Over fields the point map is additive*, by identifying it with Mathlib's additive
{name}`Affine.Point.map` after installing the algebra structure induced by {lean}`f`. -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.Point.mapAlong_add (P Q : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (P + Q) =
      WeierstrassCurve.Affine.Point.mapAlong f hf P +
        WeierstrassCurve.Affine.Point.mapAlong f hf Q := by
  let _ : Algebra F K := f.toAlgebra
  have hmap (R : W.toAffine.Point) :
      WeierstrassCurve.Affine.Point.mapAlong f hf R =
        Affine.Point.map (W' := W) (Algebra.ofId F K) R := by
    simpa only [f.algebraMap_toAlgebra] using
      WeierstrassCurve.Affine.Point.mapAlong_eq_map (F := F) (K := K) R
  rw [hmap, hmap, hmap]
  simpa only using!
    (Affine.Point.map (W' := W) (Algebra.ofId F K)).map_add P Q

/-- *Over fields the point map is a group homomorphism*
{lean}`W.toAffine.Point →+ (W.map f).toAffine.Point`. -/
noncomputable def _root_.WeierstrassCurve.Affine.Point.mapAlongHom :
    W.toAffine.Point →+ (W.map f).toAffine.Point :=
  AddMonoidHom.mk' (WeierstrassCurve.Affine.Point.mapAlong f hf)
    (WeierstrassCurve.Affine.Point.mapAlong_add f hf)

/-- The group homomorphism sends a point to its transport along {lean}`f`. -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.Point.mapAlongHom_apply (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlongHom f hf P =
      WeierstrassCurve.Affine.Point.mapAlong f hf P :=
  (rfl)

/-- *The group homomorphism is injective*, since the point map is. -/
theorem _root_.WeierstrassCurve.Affine.Point.mapAlongHom_injective :
    Function.Injective (WeierstrassCurve.Affine.Point.mapAlongHom f hf (W := W)) :=
  WeierstrassCurve.Affine.Point.mapAlong_injective f hf

/-- *Over fields the point map commutes with integer multiples.* -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.Point.mapAlong_zsmul (n : ℤ) (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlong f hf (n • P) =
      n • WeierstrassCurve.Affine.Point.mapAlong f hf P :=
  map_zsmul (WeierstrassCurve.Affine.Point.mapAlongHom f hf) n P

/-- *Over a bijective homomorphism of fields the point map is a group isomorphism*
{lean}`W.toAffine.Point ≃+ (W.map f).toAffine.Point`. -/
noncomputable def _root_.WeierstrassCurve.Affine.Point.mapAlongAddEquiv
    (hb : Function.Bijective f) : W.toAffine.Point ≃+ (W.map f).toAffine.Point :=
  AddEquiv.ofBijective (WeierstrassCurve.Affine.Point.mapAlongHom f hb.1)
    ⟨WeierstrassCurve.Affine.Point.mapAlong_injective f hb.1,
      WeierstrassCurve.Affine.Point.mapAlong_surjective f hb.1 hb.2⟩

/-- The group isomorphism sends a point to its transport along {lean}`f`. -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.Point.mapAlongAddEquiv_apply (hb : Function.Bijective f)
    (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.mapAlongAddEquiv f hb P =
      WeierstrassCurve.Affine.Point.mapAlong f hb.1 P :=
  (rfl)

variable (W) in
/-- *The {lean}`N`-torsion carried along a homomorphism of fields*: the point map $`P \mapsto f P`
of {name}`WeierstrassCurve.Affine.Point.mapAlong`, restricted to $`E[N]`. -/
noncomputable def _root_.WeierstrassCurve.torsionMapAlong (N : ℤ) :
    Submodule.torsionBy ℤ W.toAffine.Point N →+ Submodule.torsionBy ℤ (W.map f).toAffine.Point N :=
  (torsionByMap N
    (WeierstrassCurve.Affine.Point.mapAlongHom f f.injective).toIntLinearMap).toAddMonoidHom

variable (W) in
/-- The point underlying the image of an {lean}`N`-torsion point is its image under the point map.
-/
@[simp]
theorem _root_.WeierstrassCurve.coe_torsionMapAlong_apply (N : ℤ)
    (S : Submodule.torsionBy ℤ W.toAffine.Point N) :
    (W.torsionMapAlong f N S : (W.map f).toAffine.Point) =
      (S : W.toAffine.Point).mapAlong f f.injective := by
  simp [WeierstrassCurve.torsionMapAlong]

variable (W) in
/-- *The torsion map is injective*, since the point map is. -/
theorem _root_.WeierstrassCurve.torsionMapAlong_injective (N : ℤ) :
    Function.Injective (W.torsionMapAlong f N) :=
  injective_torsionByMap (WeierstrassCurve.Affine.Point.mapAlong_injective f f.injective)

end FieldHom

section IterateFrobenius

variable (p : ℕ) [ExpChar R p]

/-- The iterated Frobenius sends an affine point $`(x, y)` to
$`(x^{p^n}, y^{p^n})`.

Not a {tactic}`simp` lemma:
{name (full := WeierstrassCurve.Affine.Point.mapAlong_some)}`mapAlong_some` already rewrites the
left-hand side to coordinates expressed using {name}`iterateFrobenius`; this theorem records their
$`p^n`-power form. -/
theorem _root_.WeierstrassCurve.Affine.Point.mapAlong_iterateFrobenius_some (n : ℕ)
    (hinj : Function.Injective (iterateFrobenius R p n)) {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.mapAlong (iterateFrobenius R p n) hinj (.some x y h) =
      .some (x ^ p ^ n) (y ^ p ^ n)
        ((Affine.map_nonsingular W.toAffine hinj x y).mpr h) := by
  simp [iterateFrobenius_def]

end IterateFrobenius

end

end TauCeti

end
