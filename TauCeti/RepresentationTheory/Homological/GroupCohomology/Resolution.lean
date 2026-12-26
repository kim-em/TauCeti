/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Ext.Projective.Resolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Group cohomology from a projective resolution, through a comparison map

For a projective resolution $`P` of the trivial representation $`k` of $`G`, Mathlib's
$`\operatorname{groupCohomologyIso}(A, n, P) : H^n(G, A) \cong H^n(\operatorname{Hom}(P, A))` is
defined through {name (full := CategoryTheory.Abelian.Ext)}`Ext`. This file makes its inverse
explicit: given a chain map $`\varphi` from the bar resolution of $`G` to $`P` lying over the
identity of $`k`, it is the map induced on cohomology by

$`\operatorname{Hom}(P, A) \longrightarrow \operatorname{Hom}(\operatorname{bar}, A) \cong \operatorname{Fun}(G^n, A)`,

precomposition with $`\varphi` followed by the identification of
$`\operatorname{Hom}(\operatorname{bar}, A)` with the inhomogeneous cochains. This is how an
explicit comparison map computes a cohomology isomorphism that Mathlib constructs abstractly, such
as Shapiro's isomorphism or the periodicity isomorphism of a finite cyclic group.

The explicit form also shows that $`\operatorname{groupCohomologyIso}(A, n, P)` is natural in the
coefficients $`A`: it carries Mathlib's map {name}`groupCohomology.map` along the identity of $`G`
in degree $`n`, induced by $`\varphi : A \longrightarrow B`, to the map on the cohomology of
$`\operatorname{Hom}(P, -)` given by postcomposition with $`\varphi`. The comparison is natural
already on cochains, so it is a morphism between the short exact sequences of cochain complexes
that a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations induces on $`\operatorname{Hom}(P, -)` and on the inhomogeneous cochains. Hence
{name}`groupCohomologyIso` also carries Mathlib's connecting map
$`\delta : H^i(G, X_3) \longrightarrow H^j(G, X_1)`, that is {name}`groupCohomology.δ` to the
connecting map of the long exact cohomology sequence of $`\operatorname{Hom}(P, -)`: the
identification respects the long exact sequences.

## Main results

* {forward}`TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap`: the inverse of
  $`\operatorname{groupCohomologyIso}(A, n, P)` is the map on cohomology induced by a comparison map
  from the bar resolution to $`P`.
* {forward}`Rep.groupCohomologyIso_barResolution_inv`: for the bar resolution, the inverse is
  induced by the inhomogeneous cochain comparison.
* {forward}`TauCeti.Rep.inhomogeneousCochainsIso_inv_naturality`: the identification of
  $`\operatorname{Hom}(\operatorname{bar}, A)` with the inhomogeneous cochains is natural in $`A`.
* {forward}`TauCeti.Rep.groupCohomologyIso_hom_naturality`,
  {forward}`TauCeti.Rep.groupCohomologyIso_inv_naturality`:
  $`\operatorname{groupCohomologyIso}(A, n, P)` is natural in $`A`.
* {forward}`TauCeti.Rep.δ_comp_groupCohomologyIso_inv`,
  {forward}`TauCeti.Rep.groupCohomology_δ_comp_groupCohomologyIso_hom`: {name}`groupCohomologyIso`
  intertwines the connecting maps of the two long exact cohomology sequences.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter I, §7 (comparison of projective resolutions).
-/

public section

open CategoryTheory

namespace TauCeti.Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- *Group cohomology from a projective resolution, through a comparison map.* For a projective
resolution {lean}`P` of the trivial representation {lean}`k` and a chain map {lean}`φ` from the bar
resolution to {lean}`P` lying over the identity of {lean}`k`, the inverse of
{lean}`groupCohomologyIso A n P` is the map on cohomology induced by precomposition with {lean}`φ`,
followed by the identification of $`\operatorname{Hom}(\operatorname{bar}, A)` with the
inhomogeneous cochains. -/
theorem groupCohomologyIso_inv_eq_homologyMap (P : ProjectiveResolution (Rep.trivial k G k))
    (φ : (Rep.barResolution k G).complex ⟶ P.complex)
    (comm : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0) (n : ℕ) :
    (groupCohomologyIso A n P).inv = HomologicalComplex.homologyMap
      ((HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda k (Rep k G)).obj A).rightOp.mapHomologicalComplex _).map φ).op ≫
        (groupCohomology.inhomogeneousCochainsIso A).inv) n := by
  have hext := ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_comp_homologyMap (k := k)
    (Rep.barResolution k G) P φ comm n (Y := A)
  have hinhom : (isoOfQuasiIsoAt
      (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n :=
    Iso.inv_ext ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · n)
        (groupCohomology.inhomogeneousCochainsIso A).hom_inv_id).trans
        (HomologicalComplex.homologyMap_id _ n)))
  -- `groupCohomologyIso` is `groupCohomologyIsoExt` followed by the `Ext` computation from `P`,
  -- and the inverse of `groupCohomologyIsoExt` is the `Ext` computation from the bar resolution
  -- followed by the inverse of the inhomogeneous cochain isomorphism.
  have h₁ : (groupCohomologyIso A n P).inv = _ := Iso.trans_inv _ _
  have h₂ : (groupCohomologyIsoExt A n).inv =
      ((Rep.barResolution k G).extIsoHomologyLinearYonedaObj (R := k) A n).hom ≫
        (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv :=
    (rfl)
  rw [h₁, h₂, hinhom, ← hext]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans
    (HomologicalComplex.homologyMap_comp _ _ n).symm)

/-- For the bar resolution, the inverse group cohomology isomorphism is induced by the inverse
of the inhomogeneous cochain isomorphism. -/
theorem _root_.Rep.groupCohomologyIso_barResolution_inv (n : ℕ) :
    (groupCohomologyIso A n (Rep.barResolution k G)).inv =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n := by
  let X : ChainComplex (Rep.{u} k G) ℕ := Rep.barComplex k G
  let e := (groupCohomology.inhomogeneousCochainsIso A).inv
  have h₀ : HomologicalComplex.Hom.f (𝟙 X) 0 ≫ (Rep.barResolution k G).π.f 0 =
      (Rep.barResolution k G).π.f 0 := Category.id_comp _
  have hid := ChainComplex.homologyMap_linearYonedaFunctor_map_id k A X n
  exact (groupCohomologyIso_inv_eq_homologyMap A (Rep.barResolution k G) (𝟙 X) h₀ n).trans
    ((HomologicalComplex.homologyMap_comp _ e n).trans
      ((congrArg (· ≫ HomologicalComplex.homologyMap e n) hid).trans (Category.id_comp _)))

variable {A} in
/-- The identification of the inhomogeneous cochains with
$`\operatorname{Hom}(\operatorname{bar}, -)` is natural in the coefficients: postcomposing a cochain
on the bar resolution with $`\varphi : A \longrightarrow B` corresponds to applying {lean}`φ` to the
values of an inhomogeneous cochain, Mathlib's
{lean}`groupCohomology.cochainsMap (MonoidHom.id G) φ`. -/
@[reassoc]
theorem inhomogeneousCochainsIso_inv_naturality {B : Rep.{u} k G} (φ : A ⟶ B) :
    (groupCohomology.inhomogeneousCochainsIso A).inv ≫
        groupCohomology.cochainsMap (MonoidHom.id G) φ =
      (Rep.barComplex k G).linearYonedaObjMap k φ ≫
        (groupCohomology.inhomogeneousCochainsIso B).inv := by
  ext i (g : (Rep.barComplex k G).X i ⟶ A) x
  -- The inverse of `inhomogeneousCochainsIso` is `Rep.freeLiftLEquiv`, evaluation on basis
  -- elements, and Mathlib's `cochainsMap` applies `φ` to values, so both sides evaluate `g ≫ φ`
  -- on the basis element of `x`; the left side does so by definition. The isomorphism is built by
  -- `isoOfComponents` between complexes whose shapes `up ℕ` and `(down ℕ).symm` agree only by
  -- unfolding, so its simp lemmas do not fire on these components.
  exact congrArg (fun c ↦ ((groupCohomology.inhomogeneousCochainsIso B).inv.f i).hom c x)
    ((Rep.barComplex k G).linearYonedaObjMap_f_hom_apply k φ i g).symm

variable {A} in
/-- The comparison
$`\operatorname{Hom}(P, -) \longrightarrow \operatorname{Hom}(\operatorname{bar}, -) \cong \operatorname{Fun}(G^\bullet, -)`
of cochain complexes, precomposition with the comparison map {name}`ProjectiveResolution.lift` from
the bar resolution to {lean}`P` followed by the identification with the inhomogeneous cochains, is
natural in the coefficients: it commutes with postcomposition by $`\varphi : A \longrightarrow B`
and with Mathlib's {lean}`groupCohomology.cochainsMap (MonoidHom.id G) φ`.
-/
@[reassoc]
theorem linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality
    {B : Rep.{u} k G} (φ : A ⟶ B) (P : ProjectiveResolution (Rep.trivial k G k)) :
    P.complex.linearYonedaObjMap k φ ≫
        (TauCeti.ChainComplex.linearYonedaFunctor k B).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso B).inv =
      ((TauCeti.ChainComplex.linearYonedaFunctor k A).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso A).inv) ≫
        groupCohomology.cochainsMap (MonoidHom.id G) φ :=
  -- Postcomposition with `φ` commutes with precomposition with the comparison map from the bar
  -- resolution to `P`, and then with the identification of `Hom(bar, -)` with the inhomogeneous
  -- cochains.
  (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map_assoc k
    (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P) φ
    (groupCohomology.inhomogeneousCochainsIso B).inv).trans <|
  (congrArg (_ ≫ ·) (inhomogeneousCochainsIso_inv_naturality φ).symm).trans
    (Category.assoc _ _ _).symm

variable {A} in
/-- *Group cohomology from a projective resolution is natural in the coefficients*, inverse form:
for a morphism $`\varphi : A \longrightarrow B` of representations and a projective resolution
{lean}`P` of the trivial representation {lean}`k`, the inverses of the identifications
{name}`groupCohomologyIso` carry the map on the cohomology of $`\operatorname{Hom}(P, -)` given by
postcomposition with {lean}`φ` to Mathlib's map {lean}`groupCohomology.map (MonoidHom.id G) φ n`. -/
@[reassoc]
theorem groupCohomologyIso_inv_naturality {B : Rep.{u} k G} (φ : A ⟶ B)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    HomologicalComplex.homologyMap (P.complex.linearYonedaObjMap k φ) n ≫
        (groupCohomologyIso B n P).inv =
      (groupCohomologyIso A n P).inv ≫ groupCohomology.map (MonoidHom.id G) φ n := by
  have hβ := (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) P).trans
    (Category.comp_id _)
  rw [groupCohomologyIso_inv_eq_homologyMap A P _ hβ,
    groupCohomologyIso_inv_eq_homologyMap B P _ hβ]
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality φ P)).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

variable {A} in
/-- *Group cohomology from a projective resolution is natural in the coefficients*: for a morphism
$`\varphi : A \longrightarrow B` of representations and a projective resolution {lean}`P` of the
trivial representation {lean}`k`, the identifications {name}`groupCohomologyIso` carry Mathlib's map
{lean}`groupCohomology.map (MonoidHom.id G) φ n`, from $`H^n(G, A)` to $`H^n(G, B)`, to the map on
the cohomology of $`\operatorname{Hom}(P, -)` given by postcomposition with {lean}`φ`. -/
@[reassoc]
theorem groupCohomologyIso_hom_naturality {B : Rep.{u} k G} (φ : A ⟶ B)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ (groupCohomologyIso B n P).hom =
      (groupCohomologyIso A n P).hom ≫
        HomologicalComplex.homologyMap (P.complex.linearYonedaObjMap k φ) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    groupCohomologyIso_inv_naturality]

section LongExactSequence

variable {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
  (P : ProjectiveResolution (Rep.trivial k G k))

/-- *Group cohomology from a projective resolution respects the long exact sequences*, inverse form:
for a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations and a projective resolution {lean}`P` of the trivial representation {lean}`k`, the
inverses of the identifications {name}`groupCohomologyIso` carry the connecting map
$`H^i(\operatorname{Hom}(P, X_3)) \longrightarrow H^j(\operatorname{Hom}(P, X_1))` of the short
exact sequence of cochain complexes
$`\operatorname{Hom}(P, X_1) \longrightarrow \operatorname{Hom}(P, X_2) \longrightarrow \operatorname{Hom}(P, X_3)`
to Mathlib's connecting map {lean}`groupCohomology.δ hX i j hij`. -/
@[reassoc]
theorem δ_comp_groupCohomologyIso_inv (i j : ℕ) (hij : i + 1 = j) :
    (P.complex.shortExact_map_linearYonedaObjFunctor k hX).δ i j hij ≫
        (groupCohomologyIso X.X₁ j P).inv =
      (groupCohomologyIso X.X₃ i P).inv ≫ groupCohomology.δ hX i j hij := by
  have hβ := (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) P).trans
    (Category.comp_id _)
  -- The comparison maps of cochains form a morphism from the short exact sequence of the
  -- `Hom(P, Xᵢ)` to that of the inhomogeneous cochains of the `Xᵢ`, and Mathlib's
  -- `groupCohomology.δ` is the connecting map of the latter. The components of `ψ` are the
  -- cochain maps of `groupCohomologyIso_inv_eq_homologyMap`, written with `linearYonedaFunctor`.
  let ψ : X.map (P.complex.linearYonedaObjFunctor k) ⟶
      X.map (groupCohomology.cochainsFunctor k G) :=
    { τ₁ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₁).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₁).inv
      τ₂ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₂).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₂).inv
      τ₃ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₃).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₃).inv
      comm₁₂ :=
        (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality X.f P).symm
      comm₂₃ :=
        (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality X.g P).symm }
  rw [groupCohomologyIso_inv_eq_homologyMap X.X₁ P _ hβ,
    groupCohomologyIso_inv_eq_homologyMap X.X₃ P _ hβ]
  exact HomologicalComplex.HomologySequence.δ_naturality ψ _ _ i j hij

/-- *Group cohomology from a projective resolution respects the long exact sequences*: for a short
exact sequence $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations and a projective resolution {lean}`P` of the trivial representation {lean}`k`, the
identifications {name}`groupCohomologyIso` carry Mathlib's connecting map
{lean}`groupCohomology.δ hX i j hij` to the connecting map
$`H^i(\operatorname{Hom}(P, X_3)) \longrightarrow H^j(\operatorname{Hom}(P, X_1))` of the short
exact sequence of cochain complexes
$`\operatorname{Hom}(P, X_1) \longrightarrow \operatorname{Hom}(P, X_2) \longrightarrow \operatorname{Hom}(P, X_3)`.
-/
@[reassoc]
theorem groupCohomology_δ_comp_groupCohomologyIso_hom (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ hX i j hij ≫ (groupCohomologyIso X.X₁ j P).hom =
      (groupCohomologyIso X.X₃ i P).hom ≫
        (P.complex.shortExact_map_linearYonedaObjFunctor k hX).δ i j hij :=
  -- Proved in term mode: `rw` cannot rewrite the goal, in which the hypothesis `i + 1 = j` is the
  -- relation `(ComplexShape.up ℕ).Rel i j` of the cochain complexes only by unfolding.
  (Iso.inv_comp_eq _).1 <|
    (((Iso.comp_inv_eq _).1 (δ_comp_groupCohomologyIso_inv hX P i j hij)).trans
      (Category.assoc _ _ _)).symm

end LongExactSequence

end TauCeti.Rep
