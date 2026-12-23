/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Picard group of an affine scheme

For a commutative ring $`R`, passing to isomorphism classes across the monoidal equivalence
{name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.invertibleModuleEquiv)}`InvertibleSheaf.invertibleModuleEquiv`
identifies the Picard group $`\operatorname{LineBundleClass}(\operatorname{Spec} R)` of line bundles
on $`\operatorname{Spec} R` with Mathlib's algebraic Picard group {name}`CommRing.Pic` $`R` by a
multiplicative equivalence
{forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic)}`LineBundleClass.specEquivPic`.
It sends the class of an invertible sheaf $`L` to
$`\operatorname{CommRing.Pic.mk}(R, \Gamma(L))`, and sends a Picard class $`P` to the class of
$`\widetilde{P}`, so
$`\operatorname{specEquivPic}(R, \operatorname{mk}(L)) = P` holds precisely when
$`L \cong \widetilde{P}`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_mk_eq_iff)}`LineBundleClass.specEquivPic_mk_eq_iff`).

Pullback of line-bundle classes along
$`\operatorname{Spec} \varphi : \operatorname{Spec} S \longrightarrow \operatorname{Spec} R`
corresponds under
{forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic)}`LineBundleClass.specEquivPic`
to extension of scalars {name}`CommRing.Pic.mapRingHom` φ
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_pullback)}`LineBundleClass.specEquivPic_pullback`).
For an arbitrary affine scheme $`X`, composing with pullback along
{name}`AlgebraicGeometry.Scheme.isoSpec` $`X \cong \operatorname{Spec} \Gamma(X, \top)` yields a
canonical group isomorphism
{forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.equivPicOfIsAffine)}`LineBundleClass.equivPicOfIsAffine`
$`\operatorname{LineBundleClass}(X) \simeq_{*} \operatorname{Pic} \Gamma(X, \top)` natural in
morphisms of affine schemes
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.equivPicOfIsAffine_pullback)}`LineBundleClass.equivPicOfIsAffine_pullback`).

As consequences, {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass)}`LineBundleClass X`
is {forward_lean}`Small.{u}` for any affine scheme
{forward_lean (ns := AlgebraicGeometry)}`(X : Scheme.{u})`, and
{forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass)}`LineBundleClass X` is trivial
whenever {name}`CommRing.Pic` $`\Gamma(X, \top)` is a subsingleton (in particular over local rings,
semilocal rings, and GCD/factorial domains).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic`: the multiplicative equivalence
  $`\operatorname{LineBundleClass}(\operatorname{Spec} R) \simeq_{*} \operatorname{Pic}(R)`;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_mk`,
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_tilde`,
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_symm_mk`,
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_mk_eq_iff`, and
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff_free`: action of
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic)}`specEquivPic` and its
  inverse on line bundles and invertible modules, and characterization of trivial line-bundle
  classes;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.skeletonMulEquiv_trans_specEquivPic`:
  agreement of
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic)}`specEquivPic` with the
  categorical equivalence {name (full := CategoryTheory.Skeleton.mulEquiv)}`Skeleton.mulEquiv`
  applied to
  {name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.invertibleModuleEquiv)}`InvertibleSheaf.invertibleModuleEquiv`;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_pullback` and
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic_comp_pullbackHom`: compatibility
  of {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.specEquivPic)}`specEquivPic` with
  pullback along {name}`AlgebraicGeometry.Spec.map` and {name}`CommRing.Pic.mapRingHom`;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.equivPicOfIsAffine` and
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.equivPicOfIsAffine_pullback`: the isomorphism
  $`\operatorname{LineBundleClass}(X) \simeq_{*} \operatorname{Pic} \Gamma(X, \top)` for any affine
  scheme $`X` and its naturality;
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.small_spec`,
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.small_of_isAffine`,
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec`, and
  {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine`: smallness and
  vanishing of Picard groups of affine schemes.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter II, Proposition 6.2 and Exercise 6.2
* [The Stacks Project, Tag 0AFW](https://stacks.math.columbia.edu/tag/0AFW)
* [The Stacks Project, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

section Spec

variable (R : Type u) [CommRing R]

/-- *The Picard group of $`\operatorname{Spec} R` is canonically isomorphic to
{lean}`CommRing.Pic R`.* It sends the class of a line bundle $`L` on $`\operatorname{Spec} R` to the
Picard class of its invertible {lean}`R`-module of global sections, with inverse
$`P \mapsto [\widetilde{P}]`. -/
def specEquivPic : LineBundleClass (Spec (.of R)) ≃* CommRing.Pic R :=
  ((skeletonMulEquiv (Spec (.of R))).symm.trans
    (Skeleton.mulEquiv (InvertibleSheaf.invertibleModuleEquiv (.of R))).symm).trans
    (InvertibleModules.skeletonEquivPic R)

/-- {lean}`specEquivPic R` sends the class of a line bundle {lean}`L` on $`\operatorname{Spec} R` to
the Picard class of its module of global sections. -/
@[simp]
theorem specEquivPic_mk (L : InvertibleSheaf (Spec (.of R))) :
    specEquivPic R (mk L) = CommRing.Pic.mk R ((moduleSpecΓFunctor (R := .of R)).obj L.obj) := by
  -- `(Skeleton.mulEquiv e).symm` acts on objects as `e.inverse.mapSkeleton.obj`.
  have hinv : (Skeleton.mulEquiv (InvertibleSheaf.invertibleModuleEquiv (.of R))).symm
      (toSkeleton L) =
      toSkeleton ((InvertibleSheaf.invertibleModuleEquiv (.of R)).inverse.obj L) :=
    (InvertibleSheaf.invertibleModuleEquiv (.of R)).inverse.mapSkeleton_obj_toSkeleton L
  simp only [specEquivPic, MulEquiv.trans_apply, skeletonMulEquiv_symm_mk, hinv,
    InvertibleModules.skeletonEquivPic_toSkeleton]
  -- `((invertibleModuleEquiv (.of R)).inverse.obj L).obj` reduces definitionally to
  -- `moduleSpecΓFunctor.obj L.obj` (see `invertibleModuleEquiv_inverse_obj_obj`).
  rfl

/-- {lean}`specEquivPic R` sends the class of $`\widetilde{M}` for an invertible {lean}`R`-module
{lean}`M` to {lean}`CommRing.Pic.mk R M`. -/
theorem specEquivPic_tilde (M : ModuleCat.{u} R) [Module.Invertible R M] :
    specEquivPic R (mk ⟨tilde (R := .of R) M, isInvertible_tilde (R := .of R) M⟩) =
      CommRing.Pic.mk R M := by
  let L : InvertibleSheaf (Spec (.of R)) :=
    ⟨tilde (R := .of R) M, isInvertible_tilde (R := .of R) M⟩
  have : Module.Invertible R ((moduleSpecΓFunctor (R := .of R)).obj (tilde (R := .of R) M)) :=
    InvertibleSheaf.invertible_moduleSpecΓ_of L
  rw [specEquivPic_mk]
  exact CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨((tilde.toTildeΓNatIso (R := .of R)).app M).symm.toLinearEquiv⟩

/-- The inverse of {lean}`specEquivPic R` sends {lean}`P : CommRing.Pic R` to the class of
$`\widetilde{\operatorname{ofPic}(R, P)}`. -/
theorem specEquivPic_symm_apply (P : CommRing.Pic R) :
    (specEquivPic R).symm P =
      mk ((InvertibleSheaf.invertibleModuleEquiv (.of R)).functor.obj
        (InvertibleModules.ofPic R P)) := by
  -- `Skeleton.mulEquiv e` acts on objects as `e.functor.mapSkeleton.obj`.
  have hfwd : (Skeleton.mulEquiv (InvertibleSheaf.invertibleModuleEquiv (.of R)))
      (toSkeleton (InvertibleModules.ofPic R P)) =
      toSkeleton ((InvertibleSheaf.invertibleModuleEquiv (.of R)).functor.obj
        (InvertibleModules.ofPic R P)) :=
    (InvertibleSheaf.invertibleModuleEquiv (.of R)).functor.mapSkeleton_obj_toSkeleton
      (InvertibleModules.ofPic R P)
  simp only [specEquivPic, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    InvertibleModules.skeletonEquivPic_symm_apply, hfwd, skeletonMulEquiv_toSkeleton]

/-- The inverse of {lean}`specEquivPic R` sends {lean}`CommRing.Pic.mk R M` to the class of
$`\widetilde{M}`. -/
@[simp]
theorem specEquivPic_symm_mk (M : Type u) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    (specEquivPic R).symm (CommRing.Pic.mk R M) =
      mk ⟨tilde (R := .of R) (ModuleCat.of R M),
        isInvertible_tilde (R := .of R) (ModuleCat.of R M)⟩ :=
  (specEquivPic R).symm_apply_eq.mpr (specEquivPic_tilde R (ModuleCat.of R M)).symm

/-- {lean}`specEquivPic R` sends the class of {lean}`L` to {lean}`P` if and only if {lean}`L` is
isomorphic to $`\widetilde{P}`. -/
theorem specEquivPic_mk_eq_iff (L : InvertibleSheaf (Spec (.of R))) (P : CommRing.Pic R) :
    specEquivPic R (mk L) = P ↔
      Nonempty (L.obj ≅ tilde (R := .of R) (ModuleCat.of R P)) := by
  rw [← (specEquivPic R).eq_symm_apply, specEquivPic_symm_apply, mk_eq_mk_iff]
  have hP : (InvertibleModules.ofPic R P).obj = ModuleCat.of R P :=
    InvertibleModules.ofPic_obj R P
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ (tilde.functor (.of R)).mapIso (eqToIso hP)⟩,
    fun ⟨e⟩ ↦ ⟨e ≪≫ (tilde.functor (.of R)).mapIso (eqToIso hP.symm)⟩⟩

/-- The class of a line bundle {lean}`L` on {lean}`Spec (.of R)` is trivial in
{lean}`LineBundleClass (Spec (.of R))` if and only if its {lean}`R`-module of global sections is
free. -/
theorem mk_eq_one_iff_free (L : InvertibleSheaf (Spec (.of R))) :
    mk L = 1 ↔ Module.Free R ((moduleSpecΓFunctor (R := .of R)).obj L.obj) := by
  rw [← (specEquivPic R).map_eq_one_iff, specEquivPic_mk, CommRing.Pic.mk_eq_one_iff_free]

/-- Composing {name}`LineBundleClass.skeletonMulEquiv` with {lean}`specEquivPic R` agrees with the
categorical monoid equivalence {name}`Skeleton.mulEquiv` induced by
{name}`InvertibleSheaf.invertibleModuleEquiv` followed by
{lean}`InvertibleModules.skeletonEquivPic R`. -/
theorem skeletonMulEquiv_trans_specEquivPic :
    (skeletonMulEquiv (Spec (.of R))).trans (specEquivPic R) =
      (Skeleton.mulEquiv (InvertibleSheaf.invertibleModuleEquiv (.of R))).symm.trans
        (InvertibleModules.skeletonEquivPic R) := by
  ext x
  simp only [specEquivPic, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Pullback of line-bundle classes along $`\operatorname{Spec} f` corresponds under
{name}`specEquivPic` to {lean}`CommRing.Pic.mapRingHom f`. -/
@[simp]
theorem specEquivPic_pullback {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a : LineBundleClass (Spec (.of R))) :
    specEquivPic S (pullback (Spec.map (CommRingCat.ofHom f)) a) =
      CommRing.Pic.mapRingHom f (specEquivPic R a) := by
  obtain ⟨P, rfl⟩ := (specEquivPic R).symm.surjective a
  rw [MulEquiv.apply_symm_apply, specEquivPic_symm_apply, pullback_mk]
  let M := InvertibleModules.ofPic R P
  let MS := (InvertibleModules.extendScalars f).obj M
  have : Module.Invertible S MS.obj := InvertibleModules.invertible_obj MS
  have hiso : mk ((InvertibleSheaf.pullback (Spec.map (CommRingCat.ofHom f))).obj
      ((InvertibleSheaf.invertibleModuleEquiv (.of R)).functor.obj M)) =
      mk ((InvertibleSheaf.invertibleModuleEquiv (.of S)).functor.obj MS) :=
    mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible (Spec (.of S))).ι.mapIso
      ((InvertibleSheaf.invertibleModuleEquivCompPullbackIso (CommRingCat.ofHom f)).app M)⟩
  rw [hiso]
  have htilde : specEquivPic S
      (mk ((InvertibleSheaf.invertibleModuleEquiv (.of S)).functor.obj MS)) =
      InvertibleModules.skeletonEquivPic S
        ((InvertibleModules.extendScalars f).mapSkeleton.obj (toSkeleton M)) := by
    rw [Functor.mapSkeleton_obj_toSkeleton, InvertibleModules.skeletonEquivPic_toSkeleton]
    exact specEquivPic_tilde S MS.obj
  rw [htilde, InvertibleModules.skeletonEquivPic_extendScalars_mapSkeleton,
    ← InvertibleModules.skeletonEquivPic_symm_apply, MulEquiv.apply_symm_apply]

/-- As group homomorphisms, {name}`specEquivPic` intertwines
{lean}`pullbackHom (Spec.map (CommRingCat.ofHom f))` with {lean}`CommRing.Pic.mapRingHom f`. -/
theorem specEquivPic_comp_pullbackHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (specEquivPic S : LineBundleClass (Spec (.of S)) →* CommRing.Pic S).comp
      (pullbackHom (Spec.map (CommRingCat.ofHom f))) =
      (CommRing.Pic.mapRingHom f).comp (specEquivPic R) := by
  ext a
  simp [specEquivPic_pullback]

/-- {lean}`LineBundleClass (Spec (.of R))` is $`u`-small, since {lean}`specEquivPic R` embeds it
into {lean}`CommRing.Pic R : Type u`. -/
instance small_spec : Small.{u} (LineBundleClass (Spec (.of R))) :=
  small_of_injective (specEquivPic R).injective

/-- If {lean}`CommRing.Pic R` is trivial (for instance when {lean}`R` is local, semilocal, or a GCD
domain), then every line bundle on $`\operatorname{Spec} R` is trivial up to isomorphism. -/
instance subsingleton_spec [Subsingleton (CommRing.Pic R)] :
    Subsingleton (LineBundleClass (Spec (.of R))) :=
  (specEquivPic R).toEquiv.subsingleton

end Spec

section IsAffine

variable (X : Scheme.{u}) [IsAffine X]

/-- *The Picard group of an affine scheme {lean}`X` is canonically isomorphic to
{lean}`CommRing.Pic Γ(X, ⊤)`.* It pulls back line-bundle classes along
{lean}`X.isoSpec.inv : Spec Γ(X, ⊤) ⟶ X` and applies {lean}`specEquivPic Γ(X, ⊤)`. -/
def equivPicOfIsAffine : LineBundleClass X ≃* CommRing.Pic Γ(X, ⊤) :=
  (pullbackEquiv X.isoSpec.symm).trans (specEquivPic Γ(X, ⊤))

/-- {lean}`equivPicOfIsAffine X` pulls back along {lean}`X.isoSpec.inv` and applies
{lean}`specEquivPic Γ(X, ⊤)`. -/
theorem equivPicOfIsAffine_apply (a : LineBundleClass X) :
    equivPicOfIsAffine X a = specEquivPic Γ(X, ⊤) (pullback X.isoSpec.inv a) := by
  simp [equivPicOfIsAffine]

/-- The inverse of {lean}`equivPicOfIsAffine X` pulls back the class on {lean}`Spec Γ(X, ⊤)` along
{lean}`X.isoSpec.hom`. -/
theorem equivPicOfIsAffine_symm_apply (P : CommRing.Pic Γ(X, ⊤)) :
    (equivPicOfIsAffine X).symm P = pullback X.isoSpec.hom ((specEquivPic Γ(X, ⊤)).symm P) := by
  simp only [equivPicOfIsAffine, MulEquiv.symm_trans_apply, pullbackEquiv_symm, Iso.symm_symm_eq,
    pullbackEquiv_apply]

/-- On {lean}`Spec (.of R)`, {name}`equivPicOfIsAffine` differs from {lean}`specEquivPic R` by the
canonical ring isomorphism {lean}`(Scheme.ΓSpecIso (.of R)).inv : R ⟶ Γ(Spec (.of R), ⊤)`. -/
theorem equivPicOfIsAffine_spec (R : Type u) [CommRing R]
    (a : LineBundleClass (Spec (.of R))) :
    equivPicOfIsAffine (Spec (.of R)) a =
      CommRing.Pic.mapRingHom (Scheme.ΓSpecIso (.of R)).inv.hom (specEquivPic R a) := by
  rw [equivPicOfIsAffine_apply, Scheme.isoSpec_Spec_inv]
  exact specEquivPic_pullback (Scheme.ΓSpecIso (.of R)).inv.hom a

/-- {name}`equivPicOfIsAffine` is natural with respect to morphisms between affine schemes: pullback
along $`f : X \longrightarrow Y` corresponds to extension of scalars along
{lean}`f.appTop : Γ(Y, ⊤) ⟶ Γ(X, ⊤)`. -/
@[simp]
theorem equivPicOfIsAffine_pullback {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (a : LineBundleClass Y) :
    equivPicOfIsAffine X (pullback f a) =
      CommRing.Pic.mapRingHom f.appTop.hom (equivPicOfIsAffine Y a) := by
  rw [equivPicOfIsAffine_apply, equivPicOfIsAffine_apply, pullback_comp,
    ← Scheme.isoSpec_inv_naturality f, ← pullback_comp]
  exact specEquivPic_pullback f.appTop.hom (pullback Y.isoSpec.inv a)

/-- {lean}`LineBundleClass X` is $`u`-small for any affine scheme {lean}`X : Scheme.{u}`. -/
instance small_of_isAffine : Small.{u} (LineBundleClass X) :=
  small_of_injective (equivPicOfIsAffine X).injective

/-- For an affine scheme {lean}`X` whose coordinate ring has trivial Picard group,
{lean}`LineBundleClass X` is trivial. -/
instance subsingleton_of_isAffine [Subsingleton (CommRing.Pic Γ(X, ⊤))] :
    Subsingleton (LineBundleClass X) :=
  (equivPicOfIsAffine X).toEquiv.subsingleton

end IsAffine

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
