/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Field points of the elliptic curve of a Weierstrass equation

Let $`W` be an elliptic Weierstrass curve over a field $`K` and let
$`E = \operatorname{toEllipticCurveGeom}(W)` be the elliptic curve over $`\operatorname{Spec} K`
given by its projective model, with its scheme-theoretic group law
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.grpObj)}`EllipticCurveGeom.grpObj`).
This file identifies the group of points of $`E` with values in the base $`\operatorname{Spec} K`
with Mathlib's group {name}`WeierstrassCurve.Affine.Point` of $`W`, and reads multiplication by an
integer $`[n] : E \longrightarrow E`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy)}`EllipticCurveGeom.mulBy`) on
these points: it is $`P \mapsto n \cdot P`.

Through this dictionary the equation-level theory of torsion points applies to the scheme morphism
$`[n]`. The points of $`E` killed by $`[n]` are the $`n`-torsion points of $`W`, so there are
finitely many of them for $`n \ne 0`, and exactly $`|n|^2` of them over a separably closed
field in which $`n` is invertible. When $`W` has infinitely many points over $`K`, as over a
separably closed field, $`[n]` is not the zero endomorphism for $`n \ne 0`, since the $`n`-torsion
is finite.

The same dictionary identifies the field points of the scheme-theoretic $`n`-torsion $`E[n]`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsion)}`EllipticCurveGeom.torsion`)
with the $`n`-torsion subgroup of
{name}`WeierstrassCurve.Affine.Point` of $`W`. Over a separably closed field in which $`N`
is invertible, the group of field points of $`E[N]` is therefore isomorphic to
$`(\mathbb{Z}/N\mathbb{Z})^2`.

Every elliptic curve over $`\operatorname{Spec} K` is the curve of a Weierstrass equation
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_iso_toEllipticCurveGeom)}`EllipticCurveGeom.exists_iso_toEllipticCurveGeom`),
so the finiteness of its $`n`-torsion points holds for every elliptic curve over a field, and so
does the count of $`n^2` field points of $`E[n]` over a separably closed field in which $`n` is
invertible.

## Main definitions

* {forward}`WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv` $`W`: the isomorphism between the
  group of points of $`\operatorname{toEllipticCurveGeom}(W)` with values in
  $`\operatorname{Spec} K` and
  {name}`Multiplicative` applied to {name}`WeierstrassCurve.Affine.Point` of $`W`.
* {forward}`WeierstrassCurve.toEllipticCurveGeomTorsionPointsMulEquiv` $`W` $`n`: the isomorphism
  between the group of points of the $`n`-torsion of $`\operatorname{toEllipticCurveGeom}(W)` with
  values in $`\operatorname{Spec} K` and the $`n`-torsion subgroup of
  {name}`WeierstrassCurve.Affine.Point` of $`W`.

## Main results

* {forward}`WeierstrassCurve.toAdd_toEllipticCurveGeomPointsMulEquiv` and
  {forward}`WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left`: the isomorphism is
  the dictionary {name (full := WeierstrassCurve.projModelPointsEquiv)}`projModelPointsEquiv` of
  sections of the projective model.
* {forward}`WeierstrassCurve.toAdd_toEllipticCurveGeomPointsMulEquiv_comp_mulBy`: multiplication by
  $`n` on points of $`\operatorname{toEllipticCurveGeom}(W)` is multiplication by $`n` on
  {name}`WeierstrassCurve.Affine.Point` of the affine model {name}`WeierstrassCurve.toAffine` of
  $`W`.
* {forward}`WeierstrassCurve.comp_mulBy_eq_one_iff`: a point is killed by $`[n]` exactly when the
  corresponding point of $`W` is $`n`-torsion.
* {forward}`WeierstrassCurve.finite_comp_mulBy_eq_one`: for $`n \ne 0`, finitely many points are
  killed by $`[n]`.
* {forward}`WeierstrassCurve.natCard_comp_mulBy_eq_one`: over a separably closed field in which $`n`
  is invertible, $`|n|^2` points are killed by $`[n]`.
* {forward}`WeierstrassCurve.toEllipticCurveGeom_mulBy_ne_one`: when $`W` has infinitely many points
  over $`K`, for instance over a separably closed field, $`[n]` is not the zero endomorphism for
  $`n \ne 0`.
* {forward}`WeierstrassCurve.natCard_toEllipticCurveGeom_torsion`: over a separably closed field in
  which $`n` is invertible, $`E[n]` has $`|n|^2` points with values in
  $`\operatorname{Spec} K`.
* {forward}`WeierstrassCurve.nonempty_toEllipticCurveGeom_torsion_mulEquiv_prod`: over a separably
  closed field in which $`N` is invertible, the group of points of $`E[N]` with values in
  $`\operatorname{Spec} K` is isomorphic to $`(\mathbb{Z}/N\mathbb{Z})^2`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.eq_one_iff_left_apply_eq_zero`: a point of
  an elliptic curve over $`\operatorname{Spec} K` is zero exactly when it meets the zero section.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finite_comp_mulBy_eq_one`: for $`n \ne 0`,
  finitely many points of any elliptic curve over $`\operatorname{Spec} K` are killed by $`[n]`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_natCard_torsion_eq`: the field points
  of the $`n`-torsion of any elliptic curve over $`\operatorname{Spec} K` are counted by the
  $`n`-torsion of a Weierstrass equation of the curve.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCard_torsion`: over a separably closed
  field in which $`n` is invertible, the $`n`-torsion of any elliptic curve has $`|n|^2`
  points with values in $`\operatorname{Spec} K`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.3.1.
* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.6.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

section Points

variable [DecidableEq K]

/-- *The group of points of the elliptic curve of {lean}`W` over a field.* For an elliptic
Weierstrass curve {lean}`W` over a field {lean}`K`, the points of the elliptic curve
{lean}`toEllipticCurveGeom W` with values in the base $`\operatorname{Spec} K`, with its group law
{name}`EllipticCurveGeom.grpObj`, form a group isomorphic to the group {lean}`W.toAffine.Point` of
Mathlib. It is the isomorphism {name}`projModelPointsMulEquiv` of the group of points of the
projective model, transported along the identification {name}`toEllipticCurveGeomOverIso` of group
schemes. -/
noncomputable def toEllipticCurveGeomPointsMulEquiv :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) ≃*
      Multiplicative W.toAffine.Point :=
  (Hom.mulEquivCongrRight (toEllipticCurveGeomOverIso W) _).trans W.projModelPointsMulEquiv

/-- The point of {lean}`W` corresponding to a point {lean}`x` of {lean}`toEllipticCurveGeom W` over
$`\operatorname{Spec} K` is the point corresponding under {name}`projModelPointsEquiv` to the
section {lean}`x.left` of the projective model, read through {name}`toEllipticCurveGeomIso`. -/
@[simp]
theorem toAdd_toEllipticCurveGeomPointsMulEquiv
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) :
    (W.toEllipticCurveGeomPointsMulEquiv x).toAdd =
      W.projModelPointsEquiv ⟨x.left ≫ (toEllipticCurveGeomIso W).hom, by simpa using x.w⟩ := by
  -- `Hom.mulEquivCongrRight` is composition with `(toEllipticCurveGeomOverIso W).hom`; its `simps`
  -- lemma is stated on the carrier of a `MonCat` object, so it does not rewrite a morphism
  have h : Hom.mulEquivCongrRight (toEllipticCurveGeomOverIso W) _ x =
      x ≫ (toEllipticCurveGeomOverIso W).hom :=
    rfl
  rw [toEllipticCurveGeomPointsMulEquiv, MulEquiv.trans_apply, h, toAdd_projModelPointsMulEquiv]
  simp

/-- The point of {lean}`toEllipticCurveGeom W` over $`\operatorname{Spec} K` corresponding to a
point {lean}`P` of {lean}`W` is the section of the projective model corresponding to {lean}`P` under
{name}`projModelPointsEquiv`, read through {name}`toEllipticCurveGeomIso`. -/
@[simp]
theorem toEllipticCurveGeomPointsMulEquiv_symm_apply_left (P : Multiplicative W.toAffine.Point) :
    (W.toEllipticCurveGeomPointsMulEquiv.symm P).left =
      (W.projModelPointsEquiv.symm P.toAdd).val ≫ (toEllipticCurveGeomIso W).inv := by
  -- the inverse of `Hom.mulEquivCongrRight` is composition with
  -- `(toEllipticCurveGeomOverIso W).inv`; its `simps` lemma is stated on the carrier of a `MonCat`
  -- object, so it does not rewrite a morphism
  have h : (Hom.mulEquivCongrRight (toEllipticCurveGeomOverIso W) _).symm
      (W.projModelPointsMulEquiv.symm P) =
        W.projModelPointsMulEquiv.symm P ≫ (toEllipticCurveGeomOverIso W).inv :=
    rfl
  rw [toEllipticCurveGeomPointsMulEquiv, MulEquiv.symm_trans_apply, h, Over.comp_left,
    projModelPointsMulEquiv_symm_apply_left, toEllipticCurveGeomOverIso_inv_left]

/-- *Multiplication by {lean}`n` on field points.* Through
{name}`toEllipticCurveGeomPointsMulEquiv`, multiplication by an integer {lean}`n` on the elliptic
curve {lean}`toEllipticCurveGeom W` sends the point corresponding to $`P` to the point corresponding
to $`n \cdot P`. -/
theorem toAdd_toEllipticCurveGeomPointsMulEquiv_comp_mulBy
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) (n : ℤ) :
    (W.toEllipticCurveGeomPointsMulEquiv (x ≫ (toEllipticCurveGeom W).mulBy n)).toAdd =
      n • (W.toEllipticCurveGeomPointsMulEquiv x).toAdd := by
  rw [EllipticCurveGeom.comp_mulBy, map_zpow, toAdd_zpow]

/-- A point of {lean}`toEllipticCurveGeom W` with values in $`\operatorname{Spec} K` is killed by
multiplication by {lean}`n` exactly when the corresponding point of {lean}`W` is an
{lean}`n`-torsion point. -/
theorem comp_mulBy_eq_one_iff
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) (n : ℤ) :
    x ≫ (toEllipticCurveGeom W).mulBy n = 1 ↔
      n • (W.toEllipticCurveGeomPointsMulEquiv x).toAdd = 0 := by
  rw [← toAdd_toEllipticCurveGeomPointsMulEquiv_comp_mulBy, toAdd_eq_zero,
    MulEquiv.map_eq_one_iff]

end Points

-- The points of `toEllipticCurveGeom W` killed by `[n]` correspond to the `n`-torsion points of
-- `W`.
private noncomputable def killedByMulByEquiv [DecidableEq K] (n : ℤ) :
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap //
      x ≫ (toEllipticCurveGeom W).mulBy n = 1} ≃ {P : W.toAffine.Point | n • P = 0} :=
  (W.toEllipticCurveGeomPointsMulEquiv.toEquiv.trans Multiplicative.toAdd).subtypeEquiv fun x ↦
    W.comp_mulBy_eq_one_iff x n

/-- For a nonzero integer {lean}`n`, only finitely many points of {lean}`toEllipticCurveGeom W` with
values in $`\operatorname{Spec} K` are killed by multiplication by {lean}`n`. -/
theorem finite_comp_mulBy_eq_one {n : ℤ} (hn : n ≠ 0) :
    Finite {x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap //
      x ≫ (toEllipticCurveGeom W).mulBy n = 1} := by
  classical
  have := W.finite_torsionBy hn
  exact .of_equiv _ ((W.killedByMulByEquiv n).trans
    (Equiv.subtypeEquivRight fun P ↦ (Submodule.mem_torsionBy_iff _ _).symm)).symm

/-- *The field points of $`E[n]`.* Over a separably closed field {lean}`K` in which the integer
{lean}`n` is invertible, exactly {lean}`n.natAbs ^ 2` points of {lean}`toEllipticCurveGeom W` with
values in $`\operatorname{Spec} K` are killed by multiplication by {lean}`n`. -/
theorem natCard_comp_mulBy_eq_one [IsSepClosed K] {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card {x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap //
      x ≫ (toEllipticCurveGeom W).mulBy n = 1} = n.natAbs ^ 2 := by
  classical
  rw [Nat.card_congr (W.killedByMulByEquiv n), W.toAffine.natCard_setOf_zsmul_eq_zero hn]

/-- *Multiplication by a nonzero integer is not the zero endomorphism* of the elliptic curve
{lean}`toEllipticCurveGeom W`, when {lean}`W` has infinitely many points over {lean}`K`: only
finitely many of them are {lean}`n`-torsion. This holds over every separably closed field
({name}`WeierstrassCurve.Affine.infinite_point`). -/
theorem toEllipticCurveGeom_mulBy_ne_one [Infinite W.toAffine.Point] {n : ℤ} (hn : n ≠ 0) :
    (toEllipticCurveGeom W).mulBy n ≠ 1 := by
  classical
  intro h
  have := W.finite_comp_mulBy_eq_one hn
  -- every point is killed by `[n]`, so `W` has finitely many points
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) :=
    .of_injective (fun x ↦ (⟨x, by rw [h, MonObj.comp_one]⟩ :
      {x // x ≫ (toEllipticCurveGeom W).mulBy n = 1})) fun _ _ ↦ congrArg Subtype.val
  have : Finite W.toAffine.Point :=
    .of_equiv _ (W.toEllipticCurveGeomPointsMulEquiv.toEquiv.trans Multiplicative.toAdd)
  exact not_finite W.toAffine.Point

/-! ### The field points of $`E[n]` -/

/-- *The field points of $`E[n]`.* For an elliptic Weierstrass curve {lean}`W` over a field
{lean}`K`, the points of the {lean}`n`-torsion $`E[n]` of {lean}`toEllipticCurveGeom W` with values
in the base $`\operatorname{Spec} K` form a group isomorphic to the {lean}`n`-torsion subgroup of
{lean}`W.toAffine.Point`. A point $`y` of $`E[n]` is sent to the point of {lean}`W` corresponding to
its image in {lean}`toEllipticCurveGeom W`
({forward}`toAdd_toEllipticCurveGeomTorsionPointsMulEquiv`). -/
noncomputable def toEllipticCurveGeomTorsionPointsMulEquiv [DecidableEq K] (n : ℤ) :
    (𝟙_ (Over (Spec (.of K))) ⟶ ((toEllipticCurveGeom W).torsion n).X) ≃*
      Multiplicative (AddSubgroup.torsionBy W.toAffine.Point n) where
  toFun y := .ofAdd ⟨(W.toEllipticCurveGeomPointsMulEquiv
    (y ≫ (toEllipticCurveGeom W).torsionι n)).toAdd, (W.comp_mulBy_eq_one_iff _ n).1 (by simp)⟩
  invFun P := EllipticCurveGeom.torsionLift
    (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P.toAdd.val))
    ((W.comp_mulBy_eq_one_iff _ n).2 (by simp))
  left_inv y := EllipticCurveGeom.torsion_hom_ext <|
    (EllipticCurveGeom.torsionLift_torsionι _ _).trans <| by
      simp only [toAdd_ofAdd, ofAdd_toAdd, MulEquiv.symm_apply_apply]
  right_inv P := by simp
  map_mul' y y' := Multiplicative.toAdd.injective (Subtype.ext (by simp [MonObj.mul_comp]))

/-- The point of {lean}`W` corresponding to a point {lean}`y` of $`E[n]` over
$`\operatorname{Spec} K` is the point corresponding to its image in {lean}`toEllipticCurveGeom W`.
-/
@[simp]
theorem toAdd_toEllipticCurveGeomTorsionPointsMulEquiv [DecidableEq K] (n : ℤ)
    (y : 𝟙_ (Over (Spec (.of K))) ⟶ ((toEllipticCurveGeom W).torsion n).X) :
    ((W.toEllipticCurveGeomTorsionPointsMulEquiv n y).toAdd : W.toAffine.Point) =
      (W.toEllipticCurveGeomPointsMulEquiv (y ≫ (toEllipticCurveGeom W).torsionι n)).toAdd :=
  (rfl)

/-- *The number of field points of $`E[n]`.* Over a separably closed field {lean}`K` in which the
integer {lean}`n` is invertible, the {lean}`n`-torsion $`E[n]` of {lean}`toEllipticCurveGeom W` has
exactly {lean}`n.natAbs ^ 2` points with values in $`\operatorname{Spec} K`. -/
theorem natCard_toEllipticCurveGeom_torsion [IsSepClosed K] {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ ((toEllipticCurveGeom W).torsion n).X) =
      n.natAbs ^ 2 := by
  rw [← W.natCard_comp_mulBy_eq_one hn]
  exact Nat.card_congr (((toEllipticCurveGeom W).torsionPointsMulEquiv n _).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ MonoidHom.mem_ker))

/-- *$`E[N](K) \cong (\mathbb{Z}/N\mathbb{Z})^2`.* Over a separably closed field {lean}`K` in which
the natural number {lean}`N` is invertible, the group of points of the {lean}`N`-torsion $`E[N]` of
{lean}`toEllipticCurveGeom W` with values in $`\operatorname{Spec} K` is isomorphic to
$`(\mathbb{Z}/N\mathbb{Z})^2`. The isomorphism is noncanonical, so the result asserts its existence.
-/
theorem nonempty_toEllipticCurveGeom_torsion_mulEquiv_prod [IsSepClosed K] (N : ℕ)
    (hN : (N : K) ≠ 0) :
    Nonempty ((𝟙_ (Over (Spec (.of K))) ⟶ ((toEllipticCurveGeom W).torsion N).X) ≃*
      Multiplicative (ZMod N × ZMod N)) := by
  classical
  obtain ⟨e⟩ := W.torsion_addEquiv_prod N hN
  exact ⟨(W.toEllipticCurveGeomTorsionPointsMulEquiv N).trans (AddEquiv.toMultiplicative e)⟩

end WeierstrassCurve

/-! ### Elliptic curves over a field -/

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))

/-- A point of an elliptic curve over a field {lean}`K` with values in $`\operatorname{Spec} K` is
the zero point exactly when it meets the zero section at the point {lean}`p` of
$`\operatorname{Spec} K`. -/
theorem eq_one_iff_left_apply_eq_zero (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)
    (p : Spec (.of K)) : x = 1 ↔ x.left p = E.zero p := by
  refine Iff.trans ?_
    (comp_eq_comp_iff_of_section (by simpa using Over.w x) E.zero_comp (𝟙 _) p)
  simp only [Category.id_comp]
  refine ⟨fun hx ↦ by simp [hx], fun hx ↦ ?_⟩
  ext1
  simpa using hx

/-- *An elliptic curve over a field has finitely many {lean}`n`-torsion points.* For an elliptic
curve {lean}`E` over $`\operatorname{Spec} K` and a nonzero integer {lean}`n`, only finitely many
points of {lean}`E` with values in $`\operatorname{Spec} K` are killed by multiplication by
{lean}`n`. -/
theorem finite_comp_mulBy_eq_one {n : ℤ} (hn : n ≠ 0) :
    Finite {x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap // x ≫ E.mulBy n = 1} := by
  -- `E` is the curve of a Weierstrass equation `W`, through an isomorphism `e` over `Spec K`
  obtain ⟨W, _, e, he, h0⟩ := E.exists_iso_toEllipticCurveGeom
  have := W.finite_comp_mulBy_eq_one hn
  have hmul : (W.toEllipticCurveGeom.mulBy n).left ≫ e.hom = e.hom ≫ (E.mulBy n).left :=
    mulBy_left_comp_of_isPullback (f := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp [he]⟩)
      (by simp [h0]) n
  let e' : Over.mk E.structureMap ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    Over.homMk e.inv (by simp [Iso.inv_comp_eq, he])
  -- composing with `e⁻¹` sends the points of `E` killed by `[n]` injectively to those of `W`
  refine .of_injective (β := {x : 𝟙_ (Over (Spec (.of K))) ⟶
    Over.mk W.toEllipticCurveGeom.structureMap // x ≫ W.toEllipticCurveGeom.mulBy n = 1})
    (fun x ↦ ⟨x.val ≫ e', ?_⟩) fun x y hxy ↦ ?_
  · ext1
    have hx := congrArg CommaMorphism.left x.property
    simp only [Over.comp_left, hom_one_left] at hx ⊢
    have hmul' : e.inv ≫ (W.toEllipticCurveGeom.mulBy n).left = (E.mulBy n).left ≫ e.inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% hmul, Iso.hom_inv_id, Category.comp_id]
    have h0' : E.zero ≫ e.inv = W.toEllipticCurveGeom.zero := by
      rw [← h0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp [e', hmul', reassoc_of% hx, h0']
  · exact Subtype.ext ((cancel_mono e').mp (congrArg Subtype.val hxy))

open scoped Classical in
/-- *The field points of $`E[n]` are the $`n`-torsion of a Weierstrass equation.* An elliptic curve
{lean}`E` over $`\operatorname{Spec} K` is the curve of an elliptic Weierstrass equation $`W`, and
for every integer $`n` the points of $`E[n]` with values in $`\operatorname{Spec} K` are as many as
the $`n`-torsion points of {name}`WeierstrassCurve.Affine.Point` of $`W`. -/
theorem exists_natCard_torsion_eq : ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), ∀ n : ℤ,
    Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion n).X) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) := by
  -- `E` is the curve of a Weierstrass equation `W`, through an isomorphism `e` over `Spec K`
  obtain ⟨W, _, e, he, h0⟩ := E.exists_iso_toEllipticCurveGeom
  refine ⟨W, inferInstance, fun n ↦ ?_⟩
  have hg : IsPullback e.hom W.toEllipticCurveGeom.structureMap E.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by simp [he]⟩
  have h0' : W.toEllipticCurveGeom.zero ≫ e.hom = 𝟙 _ ≫ E.zero := by simp [h0]
  -- `e` restricts to an isomorphism of the `n`-torsion over `Spec K`
  have := (isPullback_torsionMap n hg h0').isIso_fst_of_isIso
  let eT : (W.toEllipticCurveGeom.torsion n).X ≅ (E.torsion n).X :=
    Over.isoMk (asIso (torsionMap n hg h0')) (by rw [asIso_hom, torsionMap_hom, Category.comp_id])
  exact Nat.card_congr (((Iso.refl _).homCongr eT).symm.trans
    ((W.toEllipticCurveGeomTorsionPointsMulEquiv n).toEquiv.trans Multiplicative.toAdd))

/-- *The number of field points of $`E[n]`.* For an elliptic curve {lean}`E` over a separably closed
field {lean}`K` in which the integer {lean}`n` is invertible, the {lean}`n`-torsion $`E[n]` has
exactly {lean}`n.natAbs ^ 2` points with values in $`\operatorname{Spec} K`. -/
theorem natCard_torsion [IsSepClosed K] {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ (E.torsion n).X) = n.natAbs ^ 2 := by
  classical
  obtain ⟨W, _, hW⟩ := E.exists_natCard_torsion_eq
  rw [hW, ← W.natCard_toEllipticCurveGeom_torsion hn]
  exact Nat.card_congr ((W.toEllipticCurveGeomTorsionPointsMulEquiv n).toEquiv.trans
    Multiplicative.toAdd).symm

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
