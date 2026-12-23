/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Basic
public import TauCeti.CategoryTheory.Core
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of roots of a line bundle

For a morphism of schemes $`f : X \longrightarrow Y` and a line bundle $`L` on $`Y`, pullback
carries an $`n`-th root $`(M, \varphi : M^{\otimes n} \cong L)` of $`L` to the root of $`f^*L` given
by $`f^*M` and the isomorphism $`(f^*M)^{\otimes n} \cong f^*(M^{\otimes n}) \cong f^*L`, for every
natural number $`n`. The first comparison is the inverse of
{forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundle.Root)}`(InvertibleSheaf.pullback f).mapTensorPowIso`.
These functors are the restriction maps between the groupoids of $`n`-th roots over varying schemes.

All comparisons below are isomorphisms of roots whose underlying isomorphism of line bundles is the
corresponding comparison for pullback of line bundles.

## Main declarations

All names are in {name}`TauCeti.AlgebraicGeometry.LineBundle.Root`.

* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.pullback)}`pullback` $`f, L, n`, a
  functor $`\operatorname{Root}(L, n) \to \operatorname{Root}(f^*L, n)`: pullback of roots;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.pullbackId)}`pullbackId` and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.pullbackComp)}`pullbackComp`: its
  comparisons for the identity and for a composite;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.mapIsoCompPullback)}`mapIsoCompPullback`:
  pullback commutes with the equivalences
  {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundle.Root)}`mapIso e n` induced by an
  isomorphism $`e : L \cong K`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.pullbackTrivialIso)}`pullbackTrivialIso`:
  pullback preserves the trivial root of the structure sheaf;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restriction)}`restriction` $`w, L, n`,
  a functor $`\operatorname{Root}(g^*L, n) \to \operatorname{Root}(h^*L, n)`: restriction of roots
  along a commutative triangle $`w : f \gg g = h`, with
  {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restrictionId)}`restrictionId` and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restrictionComp)}`restrictionComp`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restrictionComp_assoc)}`restrictionComp_assoc`,
  {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restrictionComp_comp_id)}`restrictionComp_comp_id`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundle.Root.restrictionComp_id_comp)}`restrictionComp_id_comp`:
  the coherence of these comparisons;
* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundle.Root)}`pseudofunctor L n`: the groupoids
  of $`n`-th roots of the pullbacks of $`L`, an invertible sheaf on $`X`, as a pseudofunctor on the
  schemes over $`X`.

## References

* E. Andreini, Y. Jiang and H.-H. Tseng, *Gromov–Witten theory of root gerbes I:
  structure of genus 0 moduli spaces*, §2.2, Definition 2.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite Bicategory
open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle

universe u

noncomputable section

variable {V W X Y Z : Scheme.{u}}

namespace Root

/-- Pullback of {lean}`n`-th roots along $`f : X \longrightarrow Y`: the root $`(M, \varphi)` of
{lean}`L` goes to $`f^*M` with the isomorphism
$`(f^*M)^{\otimes n} \cong f^*(M^{\otimes n}) \cong f^*L`, and an arrow $`\rho` goes to $`f^*\rho`.
-/
-- The body is exposed since the line bundle of a pulled-back root occurs in the types of all later
-- statements about its power isomorphism and its arrows.
@[expose]
def pullback (f : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    Root L n ⥤ Root ((InvertibleSheaf.pullback f).obj L) n :=
  CostructuredArrow.map₂ (F := (InvertibleSheaf.pullback f).core)
    (G := (InvertibleSheaf.pullback f).core) (pullbackCompPowerFunctorIso f n).hom (𝟙 _)

@[simp]
lemma pullback_obj_lineBundle (f : X ⟶ Y) {L : InvertibleSheaf Y} {n : ℕ} (R : Root L n) :
    ((pullback f L n).obj R).lineBundle = (InvertibleSheaf.pullback f).obj R.lineBundle := rfl

@[simp]
lemma pullback_obj_powerIso (f : X ⟶ Y) {L : InvertibleSheaf Y} {n : ℕ} (R : Root L n) :
    ((pullback f L n).obj R).powerIso =
      ((InvertibleSheaf.pullback f).mapTensorPowIso R.lineBundle n).symm ≪≫
        (InvertibleSheaf.pullback f).mapIso R.powerIso := by
  refine (congrArg CoreHom.iso (CostructuredArrow.map₂_obj_hom ..)).trans ?_
  rw [Category.comp_id, coreCategory_comp_iso, pullbackCompPowerFunctorIso_hom_app_iso]
  -- The core of a functor acts on arrows by `Functor.mapIso`.
  rfl

@[simp]
lemma pullback_map_left_iso (f : X ⟶ Y) {L : InvertibleSheaf Y} {n : ℕ} {R S : Root L n}
    (a : R ⟶ S) :
    ((pullback f L n).map a).left.iso = (InvertibleSheaf.pullback f).mapIso a.left.iso := (rfl)

/-- The comparison $`(\mathbb{1}_X)^*M \cong M` carries the power isomorphism of a root to that of
its pullback along the identity. -/
private lemma tensorPowMapIso_pullbackId {L : InvertibleSheaf X} {n : ℕ} (R : Root L n) :
    TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackId X).app R.lineBundle) n ≪≫ R.powerIso =
      ((pullback (𝟙 X) L n).obj R).powerIso ≪≫ (InvertibleSheaf.pullbackId X).app L := by
  have h := NatIso.tensorPowMapIso_app_trans_mapIso (InvertibleSheaf.pullbackId X) R.powerIso
  simp only [pullback_obj_powerIso, pullback_obj_lineBundle]
  ext1
  simpa using congrArg Iso.hom h

/-- Pullback of roots along the identity morphism is the identity functor, after identifying the
target $`(\mathbb{1}_X)^*L` with {lean}`L`. -/
def pullbackId (L : InvertibleSheaf X) (n : ℕ) :
    pullback (𝟙 X) L n ⋙ (mapIso ((InvertibleSheaf.pullbackId X).app L) n).functor ≅
      𝟭 (Root L n) :=
  natIsoMk (fun R ↦ (InvertibleSheaf.pullbackId X).app R.lineBundle)
    (fun R ↦ tensorPowMapIso_pullbackId R)
    (fun _ _ a ↦ Iso.ext ((InvertibleSheaf.pullbackId X).hom.naturality a.left.iso.hom))

@[simp]
lemma pullbackId_hom_app_left_iso (L : InvertibleSheaf X) (n : ℕ) (R : Root L n) :
    ((pullbackId L n).hom.app R).left.iso =
      (InvertibleSheaf.pullbackId X).app R.lineBundle :=
  natIsoMk_hom_app_left_iso ..

@[simp]
lemma pullbackId_inv_app_left_iso (L : InvertibleSheaf X) (n : ℕ) (R : Root L n) :
    ((pullbackId L n).inv.app R).left.iso =
      ((InvertibleSheaf.pullbackId X).app R.lineBundle).symm :=
  natIsoMk_inv_app_left_iso ..

/-- The comparison $`f^*g^*M \cong (f \gg g)^*M` identifies the power isomorphisms of the two-step
pullback of a root and of its pullback along $`f \gg g`. -/
private lemma tensorPowMapIso_pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) {L : InvertibleSheaf Z} {n : ℕ}
    (R : Root L n) :
    TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp f g).app R.lineBundle) n ≪≫
        ((pullback (f ≫ g) L n).obj R).powerIso =
      ((pullback f _ n).obj ((pullback g L n).obj R)).powerIso ≪≫
        (InvertibleSheaf.pullbackComp f g).app L := by
  simp only [pullback_obj_powerIso, pullback_obj_lineBundle,
    NatIso.tensorPowMapIso_app_trans_mapIso, Functor.mapTensorPowIso_comp]
  ext1
  simp

/-- Successive pullbacks of roots along {lean}`g` and {lean}`f` are the pullback along $`f \gg g`,
after identifying the target $`f^*g^*L` with $`(f \gg g)^*L`. -/
def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) (L : InvertibleSheaf Z) (n : ℕ) :
    pullback g L n ⋙ pullback f _ n ⋙
        (mapIso ((InvertibleSheaf.pullbackComp f g).app L) n).functor ≅
      pullback (f ≫ g) L n :=
  natIsoMk (fun R ↦ (InvertibleSheaf.pullbackComp f g).app R.lineBundle)
    (fun R ↦ tensorPowMapIso_pullbackComp f g R)
    (fun _ _ a ↦ Iso.ext ((InvertibleSheaf.pullbackComp f g).hom.naturality a.left.iso.hom))

@[simp]
lemma pullbackComp_hom_app_left_iso (f : X ⟶ Y) (g : Y ⟶ Z) (L : InvertibleSheaf Z) (n : ℕ)
    (R : Root L n) :
    ((pullbackComp f g L n).hom.app R).left.iso =
      (InvertibleSheaf.pullbackComp f g).app R.lineBundle :=
  natIsoMk_hom_app_left_iso ..

@[simp]
lemma pullbackComp_inv_app_left_iso (f : X ⟶ Y) (g : Y ⟶ Z) (L : InvertibleSheaf Z) (n : ℕ)
    (R : Root L n) :
    ((pullbackComp f g L n).inv.app R).left.iso =
      ((InvertibleSheaf.pullbackComp f g).app R.lineBundle).symm :=
  natIsoMk_inv_app_left_iso ..

/-- Changing the target of a root by {lean}`e` and pulling back changes the target of the
pulled-back root by $`f^*e`. -/
private lemma pullback_obj_mapIso_powerIso (f : X ⟶ Y) {L K : InvertibleSheaf Y} (e : L ≅ K) {n : ℕ}
    (R : Root L n) :
    ((pullback f K n).obj ((mapIso e n).functor.obj R)).powerIso =
      ((pullback f L n).obj R).powerIso ≪≫ (InvertibleSheaf.pullback f).mapIso e := by
  simp only [pullback_obj_powerIso, pullback_obj_lineBundle, mapIso_powerIso, mapIso_lineBundle]
  ext1
  simp

/-- Pullback of roots commutes with the equivalences of root groupoids induced by an isomorphism
$`e : L \cong K` and by its pullback $`f^*e`. -/
def mapIsoCompPullback (f : X ⟶ Y) {L K : InvertibleSheaf Y} (e : L ≅ K) (n : ℕ) :
    (mapIso e n).functor ⋙ pullback f K n ≅
      pullback f L n ⋙ (mapIso ((InvertibleSheaf.pullback f).mapIso e) n).functor :=
  natIsoMk (fun R ↦ Iso.refl ((InvertibleSheaf.pullback f).obj R.lineBundle))
    (fun R ↦ by
      simp only [Functor.comp_obj, mapIso_powerIso, pullback_obj_mapIso_powerIso,
        TauCeti.tensorPowMapIso_refl, pullback_obj_lineBundle, mapIso_lineBundle, Iso.refl_trans])
    (fun _ _ _ ↦ by ext1; simp)

@[simp]
lemma mapIsoCompPullback_hom_app_left_iso (f : X ⟶ Y) {L K : InvertibleSheaf Y} (e : L ≅ K) (n : ℕ)
    (R : Root L n) :
    ((mapIsoCompPullback f e n).hom.app R).left.iso =
      Iso.refl ((InvertibleSheaf.pullback f).obj R.lineBundle) :=
  natIsoMk_hom_app_left_iso ..

@[simp]
lemma mapIsoCompPullback_inv_app_left_iso (f : X ⟶ Y) {L K : InvertibleSheaf Y} (e : L ≅ K) (n : ℕ)
    (R : Root L n) :
    ((mapIsoCompPullback f e n).inv.app R).left.iso =
      Iso.refl ((InvertibleSheaf.pullback f).obj R.lineBundle) :=
  natIsoMk_inv_app_left_iso ..

/-- Pullback carries the trivial root of $`\mathcal{O}_Y` to the trivial root of $`\mathcal{O}_X`,
after identifying the target $`f^*\mathcal{O}_Y` with $`\mathcal{O}_X`. -/
def pullbackTrivialIso (f : X ⟶ Y) (n : ℕ) :
    (mapIso (InvertibleSheaf.pullbackTrivialIso f) n).functor.obj
      ((pullback f _ n).obj (trivial Y n)) ≅ trivial X n :=
  isoMk (InvertibleSheaf.pullbackTrivialIso f) (by
    simp only [mapIso_powerIso, pullback_obj_powerIso, pullback_obj_lineBundle, powerIso_mk,
      lineBundle_mk]
    rw [Iso.trans_assoc, ← InvertibleSheaf.mapTensorPowIso_trivial_trans_tensorPowTrivialIso]
    simp)

@[simp]
lemma pullbackTrivialIso_hom_left_iso (f : X ⟶ Y) (n : ℕ) :
    (pullbackTrivialIso f n).hom.left.iso = InvertibleSheaf.pullbackTrivialIso f :=
  isoMk_hom_left_iso ..

@[simp]
lemma pullbackTrivialIso_inv_left_iso (f : X ⟶ Y) (n : ℕ) :
    (pullbackTrivialIso f n).inv.left.iso = (InvertibleSheaf.pullbackTrivialIso f).symm :=
  isoMk_inv_left_iso ..

/-- Restriction of roots along a commutative triangle $`f \gg g = h`: pull a root of $`g^*L` back
along {lean}`f`, and identify $`f^*g^*L` with $`h^*L`. -/
abbrev restriction {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (L : InvertibleSheaf Z)
    (n : ℕ) : Root ((InvertibleSheaf.pullback g).obj L) n ⥤
      Root ((InvertibleSheaf.pullback h).obj L) n :=
  pullback f _ n ⋙ (mapIso ((InvertibleSheaf.pullbackCompIsoOfEq w).app L) n).functor

/-- Restriction of roots along an identity morphism is the identity, by the comparison
$`(\mathbb{1}_X)^*M \cong M` of line bundles. -/
def restrictionId (g : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    restriction (Category.id_comp g) L n ≅ 𝟭 _ :=
  natIsoMk (fun R ↦ (InvertibleSheaf.pullbackId X).app R.lineBundle)
    (fun R ↦ by
      simpa only [Functor.comp_obj, Functor.id_obj, mapIso_powerIso, mapIso_lineBundle,
        pullback_obj_lineBundle, InvertibleSheaf.pullbackCompIsoOfEq_id] using
          tensorPowMapIso_pullbackId R)
    (fun _ _ a ↦ Iso.ext ((InvertibleSheaf.pullbackId X).hom.naturality a.left.iso.hom))

@[simp]
lemma restrictionId_hom_app_left_iso (g : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ)
    (R : Root ((InvertibleSheaf.pullback g).obj L) n) :
    ((restrictionId g L n).hom.app R).left.iso =
      (InvertibleSheaf.pullbackId X).app R.lineBundle :=
  natIsoMk_hom_app_left_iso ..

@[simp]
lemma restrictionId_inv_app_left_iso (g : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ)
    (R : Root ((InvertibleSheaf.pullback g).obj L) n) :
    ((restrictionId g L n).inv.app R).left.iso =
      ((InvertibleSheaf.pullbackId X).app R.lineBundle).symm :=
  natIsoMk_inv_app_left_iso ..

/-- The comparison $`f^*g^*M \cong (f \gg g)^*M` identifies the power isomorphisms of the two-step
restriction of a root and of its restriction along $`f \gg g`. -/
private lemma tensorPowMapIso_restrictionComp {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z}
    {l : W ⟶ Z} (w : g ≫ h = k) (w' : f ≫ k = l) {L : InvertibleSheaf Z} {n : ℕ}
    (R : Root ((InvertibleSheaf.pullback h).obj L) n) :
    TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp f g).app R.lineBundle) n ≪≫
        ((restriction (by rw [Category.assoc, w, w'] : (f ≫ g) ≫ h = l) L n).obj R).powerIso =
      ((restriction w' L n).obj ((restriction w L n).obj R)).powerIso := by
  have H := tensorPowMapIso_pullbackComp f g R
  simp only [Functor.comp_obj, mapIso_powerIso, mapIso_lineBundle, pullback_obj_powerIso,
    pullback_obj_lineBundle] at H ⊢
  rw [← Iso.trans_assoc, H, Iso.trans_assoc, ← InvertibleSheaf.pullbackCompIsoOfEq_comp w w' L]
  ext1
  simp

/-- Successive restrictions of roots along {lean}`g` and {lean}`f` are the restriction along
$`f \gg g`, by the comparison $`f^*g^*M \cong (f \gg g)^*M` of line bundles. -/
def restrictionComp {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z} {l : W ⟶ Z}
    (w : g ≫ h = k) (w' : f ≫ k = l) (L : InvertibleSheaf Z) (n : ℕ) :
    restriction w L n ⋙ restriction w' L n ≅
      restriction (by rw [Category.assoc, w, w'] : (f ≫ g) ≫ h = l) L n :=
  natIsoMk (fun R ↦ (InvertibleSheaf.pullbackComp f g).app R.lineBundle)
    (fun R ↦ tensorPowMapIso_restrictionComp w w' R)
    (fun _ _ a ↦ Iso.ext ((InvertibleSheaf.pullbackComp f g).hom.naturality a.left.iso.hom))

@[simp]
lemma restrictionComp_hom_app_left_iso {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z}
    {l : W ⟶ Z} (w : g ≫ h = k) (w' : f ≫ k = l) (L : InvertibleSheaf Z)
    (n : ℕ) (R : Root ((InvertibleSheaf.pullback h).obj L) n) :
    ((restrictionComp w w' L n).hom.app R).left.iso =
      (InvertibleSheaf.pullbackComp f g).app R.lineBundle :=
  natIsoMk_hom_app_left_iso ..

@[simp]
lemma restrictionComp_inv_app_left_iso {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z}
    {l : W ⟶ Z} (w : g ≫ h = k) (w' : f ≫ k = l) (L : InvertibleSheaf Z)
    (n : ℕ) (R : Root ((InvertibleSheaf.pullback h).obj L) n) :
    ((restrictionComp w w' L n).inv.app R).left.iso =
      ((InvertibleSheaf.pullbackComp f g).app R.lineBundle).symm :=
  natIsoMk_inv_app_left_iso ..

/-- *Associativity* of restriction of roots: the two ways of comparing the restriction along a
triple composite $`a \gg b \gg c` with the successive restrictions agree, up to the equality
$`a \gg b \gg c = (a \gg b) \gg c`. -/
theorem restrictionComp_assoc {a : V ⟶ W} {b : W ⟶ X} {c : X ⟶ Y} {h : Y ⟶ Z} {r : X ⟶ Z}
    {s : W ⟶ Z} {t : V ⟶ Z} (wc : c ≫ h = r) (wb : b ≫ r = s) (wa : a ≫ s = t)
    (L : InvertibleSheaf Z) (n : ℕ) (R : Root ((InvertibleSheaf.pullback h).obj L) n) :
    (restrictionComp (by rw [Category.assoc, wc, wb] : (b ≫ c) ≫ h = s) wa L n).inv.app R ≫
      (restriction wa L n).map ((restrictionComp wc wb L n).inv.app R) ≫
      (restrictionComp wb wa L n).hom.app ((restriction wc L n).obj R) ≫
      (restrictionComp wc (by rw [Category.assoc, wb, wa] : (a ≫ b) ≫ r = t) L n).hom.app R =
    eqToHom (by simp only [Category.assoc]) := by
  apply hom_ext
  ext1
  simp only [CostructuredArrow.comp_left, coreCategory_comp_iso, restrictionComp_inv_app_left_iso,
    restrictionComp_hom_app_left_iso, Functor.comp_map, CostructuredArrow.mapIso_functor_map_left,
    pullback_map_left_iso, CostructuredArrow.eqToHom_left, Core.eqToHom_iso]
  -- The line bundles of restricted roots are by definition the pulled-back line bundles.
  exact InvertibleSheaf.pullbackComp_assoc a b c R.lineBundle

/-- *Right unitality* of restriction of roots: comparing the restriction along $`f \gg 𝟙 Y` with the
restriction along {lean}`f` through the identity comparison is the equality $`f \gg 𝟙 Y = f`. -/
theorem restrictionComp_comp_id {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (L : InvertibleSheaf Z) (n : ℕ) (R : Root ((InvertibleSheaf.pullback g).obj L) n) :
    (restrictionComp (Category.id_comp g) w L n).inv.app R ≫
      (restriction w L n).map ((restrictionId g L n).hom.app R) =
    eqToHom (by simp only [Category.comp_id, Functor.id_obj]) := by
  apply hom_ext
  ext1
  simp only [CostructuredArrow.comp_left, coreCategory_comp_iso, restrictionComp_inv_app_left_iso,
    restrictionId_hom_app_left_iso, Functor.comp_map, CostructuredArrow.mapIso_functor_map_left,
    pullback_map_left_iso, CostructuredArrow.eqToHom_left, Core.eqToHom_iso]
  -- The line bundles of restricted roots are by definition the pulled-back line bundles.
  exact InvertibleSheaf.pullbackComp_comp_id f R.lineBundle

/-- *Left unitality* of restriction of roots: comparing the restriction along $`𝟙 X \gg f` with the
restriction along {lean}`f` through the identity comparison is the equality $`𝟙 X \gg f = f`. -/
theorem restrictionComp_id_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (L : InvertibleSheaf Z) (n : ℕ) (R : Root ((InvertibleSheaf.pullback g).obj L) n) :
    (restrictionComp w (Category.id_comp h) L n).inv.app R ≫
      (restrictionId h L n).hom.app ((restriction w L n).obj R) =
    eqToHom (by simp only [Category.id_comp, Functor.id_obj]) := by
  apply hom_ext
  ext1
  simp only [CostructuredArrow.comp_left, coreCategory_comp_iso, restrictionComp_inv_app_left_iso,
    restrictionId_hom_app_left_iso, CostructuredArrow.eqToHom_left, Core.eqToHom_iso]
  -- The line bundles of restricted roots are by definition the pulled-back line bundles.
  exact InvertibleSheaf.pullbackComp_id_comp f R.lineBundle

/-- The groupoids of {lean}`n`-th roots of the pullbacks of {lean}`L` to the schemes over {lean}`X`,
with the restriction functors {name}`Root.restriction`, as a pseudofunctor. -/
-- The body is exposed since the statements of `pseudofunctor_map`, `pseudofunctor_mapId` and
-- `pseudofunctor_mapComp` typecheck only when its values on objects and arrows unfold.
@[expose]
def pseudofunctor (L : InvertibleSheaf X) (n : ℕ) :
    LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun T ↦ Cat.of (Root ((InvertibleSheaf.pullback T.unop.hom).obj L) n))
    (fun f ↦ (restriction (Over.w f.unop) L n).toCatHom)
    (fun T ↦ Cat.Hom.isoMk (restrictionId T.unop.hom L n))
    (fun f g ↦ Cat.Hom.isoMk
      (restrictionComp (Over.w f.unop) (Over.w g.unop) L n).symm)
    (fun f g h ↦ by
      ext R
      simpa using restrictionComp_assoc (Over.w f.unop) (Over.w g.unop) (Over.w h.unop) L n R)
    (fun f ↦ by
      ext R
      simpa using restrictionComp_comp_id (Over.w f.unop) L n R)
    (fun f ↦ by
      ext R
      simpa using restrictionComp_id_comp (Over.w f.unop) L n R)

@[simp]
lemma pseudofunctor_obj (L : InvertibleSheaf X) (n : ℕ) (T : LocallyDiscrete (Over X)ᵒᵖ) :
    (pseudofunctor L n).obj T =
      Cat.of (Root ((InvertibleSheaf.pullback T.as.unop.hom).obj L) n) := rfl

/-- The pseudofunctor of roots takes values in groupoids. -/
instance isGroupoid_pseudofunctor_obj (L : InvertibleSheaf X) (n : ℕ)
    (T : LocallyDiscrete (Over X)ᵒᵖ) : IsGroupoid ((pseudofunctor L n).obj T) :=
  inferInstanceAs (IsGroupoid (Root ((InvertibleSheaf.pullback T.as.unop.hom).obj L) n))

@[simp]
lemma pseudofunctor_map (L : InvertibleSheaf X) (n : ℕ) {T T' : LocallyDiscrete (Over X)ᵒᵖ}
    (f : T ⟶ T') :
    (pseudofunctor L n).map f = (restriction (Over.w f.as.unop) L n).toCatHom := rfl

@[simp]
lemma pseudofunctor_mapId (L : InvertibleSheaf X) (n : ℕ) (T : LocallyDiscrete (Over X)ᵒᵖ) :
    (pseudofunctor L n).mapId T = Cat.Hom.isoMk (restrictionId T.as.unop.hom L n) := rfl

@[simp]
lemma pseudofunctor_mapComp (L : InvertibleSheaf X) (n : ℕ)
    {T T' T'' : LocallyDiscrete (Over X)ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') :
    (pseudofunctor L n).mapComp f g = Cat.Hom.isoMk
      (restrictionComp (Over.w f.as.unop) (Over.w g.as.unop) L n).symm := rfl

end Root

end

end TauCeti.AlgebraicGeometry.LineBundle
