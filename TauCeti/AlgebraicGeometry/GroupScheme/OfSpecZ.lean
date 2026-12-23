/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Group schemes base changed from $`\operatorname{Spec} \mathbb{Z}`

Several group schemes over an arbitrary base scheme $`S` are defined as the base change, along the
unique morphism $`S \longrightarrow \operatorname{Spec} \mathbb{Z}`, of a group scheme over
$`\operatorname{Spec} \mathbb{Z}`: for instance the diagonalizable group schemes $`D_S(M)` of
{name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable")}`TauCeti.GroupScheme.diagonalizable`
and the constant group schemes $`G_S` of
{name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.Constant")}`TauCeti.GroupScheme.constant`.
This file records the structure that every such construction inherits, so that each of them only
supplies its group scheme over $`\operatorname{Spec} \mathbb{Z}` and its coordinate base change.

## Main declarations

* {forward}`TauCeti.GroupScheme.ofSpecZ_X_hom_of_isStableUnderBaseChange`: a property of morphisms
  stable under base change passes from a group scheme over $`\operatorname{Spec} \mathbb{Z}` to its
  base change.
* {forward}`TauCeti.GroupScheme.isCommMonObj_ofSpecZ`: the base change of a commutative group scheme
  over $`\operatorname{Spec} \mathbb{Z}` is commutative.
* {forward}`TauCeti.GroupScheme.ofSpecZBaseChangeIso`: base change from
  $`\operatorname{Spec} \mathbb{Z}` to $`S` followed by base change along $`S' \longrightarrow S` is
  base change from $`\operatorname{Spec} \mathbb{Z}` to $`S'`, naturally in the group scheme.
* {forward}`TauCeti.GroupScheme.ofSpecZSpecIso`: over an affine base $`\operatorname{Spec} R`, the
  base change of $`\operatorname{Spec} H` is $`\operatorname{Spec} A` for any identification
  $`R \otimes_{\mathbb{Z}} H \cong A` of Hopf algebras, and
  {forward (full := TauCeti.GroupScheme.ofSpecZSpecIso_hom_naturality)}`ofSpecZSpecIso_hom_naturality`
  makes it natural in the pair $`(H, A)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

/-- A property of morphisms stable under base change holds for the structure morphism of the base
change from $`\operatorname{Spec} \mathbb{Z}` of a group scheme as soon as it holds over
$`\operatorname{Spec} \mathbb{Z}`. -/
theorem ofSpecZ_X_hom_of_isStableUnderBaseChange {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (S : Scheme.{u})
    {X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))} (h : P X.X.hom) :
    P ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj X).X.hom :=
  P.pullback_snd _ _ h

/-- The base change from $`\operatorname{Spec} \mathbb{Z}` of a commutative group scheme is
commutative. -/
instance isCommMonObj_ofSpecZ (S : Scheme.{u})
    (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) [IsCommMonObj X.X] :
    IsCommMonObj ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj X).X :=
  -- `mapGrp` equips `F.obj X` with the group structure `Functor.obj.instGrpObj`, whose monoid
  -- structure is the one `Functor.isCommMonObj_obj` shows commutative for a braided `F`.
  Functor.isCommMonObj_obj (F := Over.pullback (specULiftZIsTerminal.from S)) (M := X.X)

/-- Base change of group schemes from $`\operatorname{Spec} \mathbb{Z}` to {lean}`S`, followed by
base change along $`f : S' \longrightarrow S`, is base change from $`\operatorname{Spec} \mathbb{Z}`
to {lean}`S'`, naturally in the group scheme over $`\operatorname{Spec} \mathbb{Z}`. It is a
reducible abbreviation of {name}`Over.mapGrpPullbackCompOfEq`, so that the simp lemmas
{name}`Over.mapGrpPullbackCompOfEq_hom_app_hom_hom` and
{name}`Over.mapGrpPullbackCompOfEq_inv_app_hom_hom` describe its components. -/
noncomputable abbrev ofSpecZBaseChangeIso {S S' : Scheme.{u}} (f : S' ⟶ S) :
    (Over.pullback (specULiftZIsTerminal.from S)).mapGrp ⋙ (Over.pullback f).mapGrp ≅
      (Over.pullback (specULiftZIsTerminal.from S')).mapGrp :=
  Over.mapGrpPullbackCompOfEq f (specULiftZIsTerminal.hom_ext _ _)

section Spec

variable (R : Type u) [CommRing R] [Algebra (ULift.{u} ℤ) R]

/-- Over an affine base $`\operatorname{Spec} R`, the base change from
$`\operatorname{Spec} \mathbb{Z}` of the Hopf spectrum $`\operatorname{Spec} H` is
$`\operatorname{Spec} A`, for an identification $`e : R \otimes_{\mathbb{Z}} H \cong A` of
commutative Hopf algebras over {lean}`R`. Over $`\operatorname{Spec} R`, base change from
$`\operatorname{Spec} \mathbb{Z}` is base change along {name}`Spec` of the ring map
$`\mathbb{Z} \to R`, by terminality of $`\operatorname{Spec} \mathbb{Z}`; the Hopf spectra are then
compared through {lean}`e`. -/
noncomputable def ofSpecZSpecIso (H : CommHopfAlgCat.{u} (ULift.{u} ℤ))
    {A : CommHopfAlgCat.{u} R} (e : CommHopfAlgCat.baseChange (K := R) H ≅ A) :
    (Over.pullback (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))).mapGrp.obj
        ((hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj (op H)) ≅
      (hopfSpec (CommRingCat.of R)).obj (op A) :=
  (Functor.mapGrpNatIso (eqToIso (congrArg (fun g ↦ Over.pullback g)
      (specULiftZIsTerminal.hom_ext _ (Spec.map (CommRingCat.ofHom (algebraMap _ R))))))).app _ ≪≫
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso H ≪≫
    (hopfSpec (CommRingCat.of R)).mapIso e.symm.op

/-- *A coordinate square gives a square of base changes from $`\operatorname{Spec} \mathbb{Z}`.* If
the identifications $`b : R \otimes_{\mathbb{Z}} H \cong A` and
$`b' : R \otimes_{\mathbb{Z}} H' \cong A'` intertwine $`R \otimes f` with {lean}`g`, then
{name}`ofSpecZSpecIso` intertwines the base change of $`\operatorname{Spec} f` with
$`\operatorname{Spec} g`. -/
@[reassoc]
theorem ofSpecZSpecIso_hom_naturality {H H' : CommHopfAlgCat.{u} (ULift.{u} ℤ)}
    {A A' : CommHopfAlgCat.{u} R} (f : H' ⟶ H) (g : A' ⟶ A)
    (b : CommHopfAlgCat.baseChange (K := R) H ≅ A)
    (b' : CommHopfAlgCat.baseChange (K := R) H' ≅ A')
    (h : CommHopfAlgCat.baseChangeMap (K := R) f ≫ b.hom = b'.hom ≫ g) :
    (Over.pullback (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))).mapGrp.map
          ((hopfSpec (CommRingCat.of (ULift.{u} ℤ))).map f.op) ≫
        (ofSpecZSpecIso R H' b').hom =
      (ofSpecZSpecIso R H b).hom ≫ (hopfSpec (CommRingCat.of R)).map g.op := by
  rw [ofSpecZSpecIso, ofSpecZSpecIso]
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  -- First the change of the structure morphism `Spec R ⟶ Spec ℤ`, then the coordinate square.
  rw [NatTrans.naturality_assoc]
  congr 1
  have h' := AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _ h
  simp only [Iso.trans_hom, Category.assoc] at h'
  exact h'

end Spec

end TauCeti.GroupScheme
