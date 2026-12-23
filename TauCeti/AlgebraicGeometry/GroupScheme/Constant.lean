/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
public import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant finite group schemes over a base

For a finite group $`G` and a scheme $`S`, the constant group scheme $`G_S` is, classically, the
disjoint union of copies of $`S` indexed by $`G`, the relative spectrum of
$`\prod_{g \in G} \mathcal{O}_S`. It is defined here as the base change along
$`S \longrightarrow \operatorname{Spec} \mathbb{Z}` of the constant group scheme
$`\operatorname{Spec} (G \to \mathbb{Z})` of {name}`TauCeti.ConstantGroup.groupScheme`, exactly as
the diagonalizable group schemes $`D_S(M)` of
{name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable")}`TauCeti.GroupScheme.diagonalizable`
are, and it inherits the comparisons of {name}`TauCeti.GroupScheme.ofSpecZBaseChangeIso` and
{name}`TauCeti.GroupScheme.ofSpecZSpecIso`. A group homomorphism $`\varphi` from $`G` to $`H`
induces $`\varphi_S : G_S \longrightarrow H_S`, covariantly.

The structure morphism of $`G_S` is finite and étale, hence flat and locally of finite presentation:
each property is stable under base change and holds over $`\operatorname{Spec} \mathbb{Z}`, where
$`G \to \mathbb{Z}` is a finite product of copies of $`\mathbb{Z}`. When $`G` is commutative, so is
$`G_S`, and $`G_S` is a finite locally free commutative group scheme
({forward}`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`); for instance
$`(\mathbb{Z}/N\mathbb{Z})_S` is the constant group scheme of
{forward_lean}`Multiplicative (ZMod N)`.

The formation of $`G_S` commutes with base change, and over an affine base $`\operatorname{Spec} R`
it is $`\operatorname{Spec} (G \to R)`, so that its fibre at a point $`s` is
$`\operatorname{Spec} (G \to \kappa(s))`; these identifications are natural in $`G`. Over
$`\operatorname{Spec} R`, the comparison identifies the bundled
{forward (full := TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant)}`FiniteFlatCommGroupScheme.constant`
with the finite locally free affine group scheme
{name}`TauCeti.ConstantGroup.finiteLocallyFreeGroupScheme` of $`R` and $`G` on which Tau Ceti's
affine Cartier duality acts.

## Main declarations

* {forward}`TauCeti.GroupScheme.constant`: the constant group scheme $`G_S` over $`S`.
* {forward}`TauCeti.GroupScheme.constantMap`: the homomorphism $`G_S \longrightarrow H_S` induced by
  a group homomorphism from $`G` to $`H`, with
  {forward (full := TauCeti.GroupScheme.constantMap_id)}`constantMap_id` and
  {forward (full := TauCeti.GroupScheme.constantMap_comp)}`constantMap_comp`.
* {forward}`TauCeti.GroupScheme.isFinite_constant`,
  {forward (full := TauCeti.GroupScheme.etale_constant)}`etale_constant`: $`G_S` is finite and étale
  over $`S`. It is commutative when $`G` is, by {name}`TauCeti.GroupScheme.isCommMonObj_ofSpecZ` and
  {name}`TauCeti.ConstantGroup.isCommMonObj_groupScheme`.
* {forward}`TauCeti.GroupScheme.constantBaseChangeIso`: the base change of $`G_S` along
  $`S' \longrightarrow S` is $`G_{S'}`.
* {forward}`TauCeti.GroupScheme.constantSpecIso`: $`G_{\operatorname{Spec} R}` is
  {name}`TauCeti.ConstantGroup.groupScheme` of $`R` and $`G`, the spectrum of $`G \to R`.
* {forward}`TauCeti.GroupScheme.constantFiberIso`: the fibre of $`G_S` at $`s` is the spectrum of
  $`G \to \kappa(s)`.
* {forward}`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`: $`G_S` as a finite
  locally free commutative group scheme, with its base change
  {forward_lean (ns := TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme)}`constantBaseChangeIso`
  and its comparison
  {forward_lean (ns := TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme)}`constantSpecIso` with
  the affine
  {name (full := TauCeti.ConstantGroup.finiteLocallyFreeGroupScheme)}`ConstantGroup.finiteLocallyFreeGroupScheme`.

## Implementation notes

The comparison over $`\operatorname{Spec} R` is {name}`TauCeti.GroupScheme.ofSpecZSpecIso` applied
to the coordinate base change $`R \otimes_{\mathbb{Z}} (G \to \mathbb{Z}) \cong (G \to R)` of
{name}`TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso`.

## References

* M. Demazure, A. Grothendieck et al., _Schémas en groupes_ (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.12: the constant groups
  $`(\mathbb{Z}/N\mathbb{Z})_S` and their Cartier duals $`\mu_N`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (G H K : Type u) [Group G] [Finite G] [Group H] [Finite H]
  [Group K] [Finite K]

/-- The constant group scheme $`G_S` of a finite group {lean}`G`: the base change along
$`S \longrightarrow \operatorname{Spec} \mathbb{Z}` of the constant group scheme
$`\operatorname{Spec} (G \to \mathbb{Z})`. It is a reducible abbreviation so that the base-change
API of {name}`Over.pullback` applies to it directly. -/
noncomputable abbrev constant : Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (ConstantGroup.groupScheme (ULift.{u} ℤ) G)

variable {G H K} in
/-- The homomorphism $`\varphi_S : G_S \longrightarrow H_S` induced by {lean}`φ : G →* H`: the base
change of the homomorphism of constant group schemes over $`\operatorname{Spec} \mathbb{Z}` induced
by {lean}`φ`. -/
noncomputable def constantMap (φ : G →* H) : constant S G ⟶ constant S H :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
    (ConstantGroup.groupSchemeMap (ULift.{u} ℤ) φ)

variable {G H K} in
/-- {name}`constantMap` is the base change of the corresponding morphism over
$`\operatorname{Spec} \mathbb{Z}`. -/
theorem constantMap_def (φ : G →* H) :
    constantMap S φ =
      (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
        (ConstantGroup.groupSchemeMap (ULift.{u} ℤ) φ) :=
  (rfl)

/-- The identity of {lean}`G` induces the identity of $`G_S`. -/
@[simp]
theorem constantMap_id : constantMap S (MonoidHom.id G) = 𝟙 _ := by
  rw [constantMap_def, ConstantGroup.groupSchemeMap_id, CategoryTheory.Functor.map_id]

variable {G H K} in
/-- $`(\psi \circ \varphi)_S = \varphi_S \gg \psi_S`: the assignment $`\varphi \mapsto \varphi_S` is
covariant. -/
@[simp]
theorem constantMap_comp (φ : G →* H) (ψ : H →* K) :
    constantMap S (ψ.comp φ) = constantMap S φ ≫ constantMap S ψ := by
  rw [constantMap_def, constantMap_def, constantMap_def, ConstantGroup.groupSchemeMap_comp,
    CategoryTheory.Functor.map_comp]

/-- $`G_S` is finite over {lean}`S`. -/
instance isFinite_constant : IsFinite (constant S G).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange S inferInstance

/-- $`G_S` is étale over {lean}`S`; in particular it is flat and locally of finite presentation. -/
instance etale_constant : Etale (constant S G).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange S inferInstance

section BaseChange

variable {S} {S' : Scheme.{u}} (f : S' ⟶ S)

/-- The formation of $`G_S` commutes with base change: pulling $`G_S` back along
$`f : S' \longrightarrow S` gives $`G_{S'}`. It is a reducible abbreviation of a component of
{name}`ofSpecZBaseChangeIso`, whose simp lemmas describe it. -/
noncomputable abbrev constantBaseChangeIso :
    (Over.pullback f).mapGrp.obj (constant S G) ≅ constant S' G :=
  (ofSpecZBaseChangeIso f).app _

variable {G H} in
/-- The base-change isomorphism {name}`constantBaseChangeIso` is natural in the group. -/
@[reassoc]
theorem constantBaseChangeIso_hom_naturality (φ : G →* H) :
    (Over.pullback f).mapGrp.map (constantMap S φ) ≫ (constantBaseChangeIso H f).hom =
      (constantBaseChangeIso G f).hom ≫ constantMap S' φ :=
  (ofSpecZBaseChangeIso f).hom.naturality _

end BaseChange

section Spec

variable (R : Type u) [CommRing R] (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]

/-- Over an affine base $`\operatorname{Spec} R`, the constant group scheme of a finite group
{lean}`G` is the constant group scheme $`\operatorname{Spec} (G \to R)` of
{name}`TauCeti.ConstantGroup.groupScheme`. -/
noncomputable def constantSpecIso :
    constant (Spec (CommRingCat.of R)) G ≅ ConstantGroup.groupScheme R G :=
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  eqToIso (by rw [constant, ConstantGroup.groupScheme_def]) ≪≫
    ofSpecZSpecIso R
      (CommHopfAlgCat.of (ULift.{u} ℤ) (ConstantGroup.coordinateRing (ULift.{u} ℤ) G))
      (ConstantGroup.baseChangeCoordinateHopfAlgebraIso (ULift.{u} ℤ) R G) ≪≫
    eqToIso (ConstantGroup.groupScheme_def R G).symm

variable {G H} in
/-- The comparison {name}`constantSpecIso` with $`\operatorname{Spec} (G \to R)` is natural in the
group. -/
@[reassoc]
theorem constantSpecIso_hom_naturality (φ : G →* H) :
    constantMap (Spec (CommRingCat.of R)) φ ≫ (constantSpecIso R H).hom =
      (constantSpecIso R G).hom ≫ ConstantGroup.groupSchemeMap R φ := by
  let : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  rw [constantSpecIso, constantSpecIso, constantMap_def]
  simp only [Iso.trans_hom, eqToIso.hom, ConstantGroup.groupSchemeMap_def, Functor.map_comp,
    Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact ofSpecZSpecIso_hom_naturality_assoc _ _ _ _ _
    (ConstantGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality (ULift.{u} ℤ) R φ) _

end Spec

section Fiber

variable {S} (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]

/-- The fibre of the constant group scheme $`G_S` at a point $`s : S` is the constant group scheme
$`\operatorname{Spec} (G \to \kappa(s))` over the residue field. -/
noncomputable def constantFiberIso (s : S) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (constant S G) ≅
      ConstantGroup.groupScheme (S.residueField s) G :=
  constantBaseChangeIso G (S.fromSpecResidueField s) ≪≫ constantSpecIso (S.residueField s) G

variable {G H} in
/-- The fibre comparison {name}`constantFiberIso` is natural in the group. -/
@[reassoc]
theorem constantFiberIso_hom_naturality (s : S) (φ : G →* H) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.map (constantMap S φ) ≫
        (constantFiberIso H s).hom =
      (constantFiberIso G s).hom ≫ ConstantGroup.groupSchemeMap (S.residueField s) φ := by
  rw [constantFiberIso, constantFiberIso, Iso.trans_hom, Iso.trans_hom,
    constantBaseChangeIso_hom_naturality_assoc, constantSpecIso_hom_naturality, Category.assoc]

end Fiber

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

universe u

variable (S : Scheme.{u}) (G : Type u) [CommGroup G] [Finite G]

/-- The constant group scheme $`G_S` of a finite commutative group {lean}`G`, as a finite locally
free commutative group scheme over {lean}`S`. For {forward_lean}`G = Multiplicative (ZMod N)` with
$`N \ne 0` this is $`(\mathbb{Z}/N\mathbb{Z})_S`. The definition is exposed so that its group object
is {lean}`GroupScheme.constant S G` without transport ({forward}`grpMk_constant`). -/
@[expose]
noncomputable def constant : FiniteFlatCommGroupScheme S :=
  ofGrp (GroupScheme.constant S G)

/-- The scheme underlying {lean}`FiniteFlatCommGroupScheme.constant S G` is that of $`G_S`. -/
@[simp]
theorem constant_carrier : (constant S G).carrier = (GroupScheme.constant S G).X.left :=
  (rfl)

/-- The structure morphism of {lean}`FiniteFlatCommGroupScheme.constant S G` is that of $`G_S`. -/
@[simp]
theorem constant_structureMap : (constant S G).structureMap = (GroupScheme.constant S G).X.hom :=
  (rfl)

/-- The object of {lean}`Over S` underlying {lean}`FiniteFlatCommGroupScheme.constant S G` is that
of $`G_S`. -/
@[simp↓]
theorem constant_toOver : (constant S G).toOver = (GroupScheme.constant S G).X :=
  (rfl)

/-- The group object underlying {lean}`FiniteFlatCommGroupScheme.constant S G` is $`G_S`. -/
@[simp]
theorem grpMk_constant : Grp.mk (constant S G).toOver = GroupScheme.constant S G :=
  (rfl)

variable {S} in
/-- The base change of $`G_S` along $`f : S' \longrightarrow S` is $`G_{S'}`, as finite locally free
commutative group schemes. -/
noncomputable def constantBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (constant S G).baseChange f ≅ constant S' G :=
  isoMk (eqToIso ((constant S G).grpMk_baseChange f) ≪≫ GroupScheme.constantBaseChangeIso G f)

variable {S} in
/-- The group-object morphism underlying {name}`constantBaseChangeIso` is
{name}`GroupScheme.constantBaseChangeIso`. -/
@[simp]
theorem constantBaseChangeIso_hom_hom {S' : Scheme.{u}} (f : S' ⟶ S) :
    (constantBaseChangeIso G f).hom.hom =
      eqToHom ((constant S G).grpMk_baseChange f) ≫
        (GroupScheme.constantBaseChangeIso G f).hom := by
  rw [constantBaseChangeIso, isoMk_hom, homMk_hom]
  exact Iso.trans_hom _ _

variable (R : Type u) [CommRing R]

/-- Over an affine base $`\operatorname{Spec} R`, the finite locally free constant group scheme of
{lean}`G` is the finite locally free commutative affine group scheme
{name}`ConstantGroup.finiteLocallyFreeGroupScheme`, the one on which Cartier duality over {lean}`R`
acts. -/
noncomputable def constantSpecIso :
    constant (Spec (CommRingCat.of R)) G ≅
      (fromAffine (CommRingCat.of R)).obj (ConstantGroup.finiteLocallyFreeGroupScheme R G) :=
  isoMk (GroupScheme.constantSpecIso R G ≪≫ eqToIso (by
    rw [grpMk_fromAffine_obj, ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj]))

/-- The group-object morphism underlying {name}`constantSpecIso` is
{name}`GroupScheme.constantSpecIso`. -/
@[simp]
theorem constantSpecIso_hom_hom :
    (constantSpecIso G R).hom.hom =
      (GroupScheme.constantSpecIso R G).hom ≫ eqToHom (by
        rw [grpMk_fromAffine_obj, ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj]) := by
  rw [constantSpecIso, isoMk_hom, homMk_hom]
  exact Iso.trans_hom _ _

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
