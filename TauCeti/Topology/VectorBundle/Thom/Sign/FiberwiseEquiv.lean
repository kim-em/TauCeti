/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Sign.Class
import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.VectorBundle.EulerClass
import all TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import all TauCeti.Topology.VectorBundle.Thom.Sign.LocalSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom class with coefficients in the orientation system under bundle isomorphisms

Let $`E` and $`E'` be real vector bundles over the same base $`B` with the same model fibre $`F` of
dimension $`r`, and let $`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism whose total-space
map is continuous. Its map of Thom pairs $`\Phi : (E', E'_0) \longrightarrow (E, E_0)`
({name}`TauCeti.thomPairMapOfFiberwise`) lies over the identity of $`B`, and the transport of
orientations by $`\varphi` identifies the orientation local systems $`o(E) \cong o(E')`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Since $`\Phi` lies
over the identity of $`B`, the pull-backs $`\Phi^*\pi^*L` and $`\pi'^*L` of a local system $`L` on
$`B` agree ({forward}`TauCeti.thomPairPullbackIsoOfFiberwise`). Pulled back to the total spaces, the
isomorphism of orientation systems is therefore an isomorphism $`\Phi^*\pi^*o(E) \cong \pi'^*o(E')`
of the coefficient systems of the Thom classes with coefficients in the orientation systems
({forward}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`). No orientation of $`E` or $`E'` is
involved.

This file proves that the Thom class with coefficients in the orientation system
({name}`TauCeti.twistedThomClass`) is natural for such isomorphisms: pulling the class
$`U \in H^r(E, E_0; \pi^*o(E), R)` back along $`\Phi` and reading it with coefficients in
$`\pi'^*o(E')` gives the class $`U' \in H^r(E', E'_0; \pi'^*o(E'), R)` of $`E'`, both normalized by
the same orientation $`\omega` of $`F`
({forward}`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`). This is the
twisted counterpart of the naturality of the Thom class of an oriented bundle
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv")}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClassOfModel`),
and it holds over any commutative ring, $`\mathbb{Z}` included, for non-orientable bundles. For
instance, the negative normal bundles of a Morse–Bott critical submanifold for two choices of data
are identified by such a fibrewise isomorphism, and their twisted Thom classes then correspond.

The class $`U` is characterized by taking the value $`1` on the fibre class over every point
({name}`TauCeti.eq_twistedThomClass_iff`), so the statement reduces to the fibre classes: $`\Phi`
carries the fibre class of $`E'` over $`b` to that of $`E`
({forward}`TauCeti.twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass`). A fibre class
is the image of the generator of $`H_r(E_b, E_b \setminus \{0\}; R)` attached to an orientation of
$`E_b`, with the coefficients over the fibre trivialized by the same orientation
({name}`TauCeti.thomPairSignFiberClass_eq_thomPairSignFiberMap`). The linear isomorphism
$`\varphi b` carries the generator attached to $`o` to the generator attached to $`\varphi b o`
({name}`TauCeti.singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator`): read in linear
trivializations it is an automorphism of $`F`, which acts on $`H_r(F, F \setminus \{0\})` by the
sign of its determinant, and that sign is the one by which the trivializations read the two
orientations. The two fibre trivializations of the coefficients correspond under the isomorphism of
orientation systems
({forward}`TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise`).

## Main definitions and results

* {forward}`TauCeti.thomPairPullbackIsoOfFiberwise`: the isomorphism $`\Phi^*\pi^*L \cong \pi'^*L`
  for a local system $`L` on $`B`, since $`\Phi` lies over the identity of $`B`, with components
  {forward}`TauCeti.thomPairPullbackIsoOfFiberwise_hom_app` and
  {forward}`TauCeti.thomPairPullbackIsoOfFiberwise_inv_app`.
* {forward}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`: the isomorphism
  $`\Phi^*\pi^*o(E) \cong \pi'^*o(E')`, with components
  {forward}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app` and
  {forward}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise_inv_app`, evaluated at orientations by
  {forward}`TauCeti.liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_hom_app_apply` and
  {forward}`TauCeti.liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply`.
* {forward}`TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise`: $`\Phi`
  intertwines the fibre maps into the orientation-twisted homology of the Thom pairs.
* {forward}`TauCeti.twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass`: $`\Phi`
  carries fibre classes to fibre classes.
* {forward}`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`: $`\Phi` pulls the
  Thom class with coefficients in the orientation system of $`E` back to that of $`E'`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (Lemma 10.3, the Thom class characterized on fibres) and §12 (the
  orientation double cover).
* E. H. Spanier, _Algebraic Topology_, Chapter 5, Section 7 (the Thom class with local
  coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open TauCeti.VectorBundleOrientationCover (signLocalSystem signLocalSystemIsoOfFiberwise
  liftFiberEquiv liftFiberEquiv_apply
  signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply
  signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply)

universe w

namespace TauCeti

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (R : Type w) [CommRing R] (hι : Fintype.card ι = finrank ℝ F)
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

omit [FiniteDimensional ℝ F] in
/-- The map of Thom pairs $`\Phi` of a fibrewise isomorphism lies over the identity of {lean}`B`, so
for a local system {lean}`L` on {lean}`B` the pull-backs $`\Phi^*\pi^*L` and $`\pi'^*L` to the total
space of {lean}`E'` are isomorphic ({name}`TauCeti.LocalCoefficientSystem.pullbackCompIso`). -/
def thomPairPullbackIsoOfFiberwise (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) :
    (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        ((LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) ≅
      (LocalCoefficientSystem.pullback
        (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom).obj L :=
  ((LocalCoefficientSystem.pullbackCompIso
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).app L).symm ≪≫
    eqToIso (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj L)
      (ContinuousMap.ext fun v ↦ congrArg TotalSpace.proj
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v) :
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom.comp
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom =
        (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom))

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] [VectorBundle ℝ F E'] in
/-- {name}`TauCeti.thomPairPullbackIsoOfFiberwise` is the identification
$`\Phi^*\pi^*L \cong (\pi \circ \Phi)^*L` followed by the transport along $`\pi \circ \Phi = \pi'`.
-/
theorem thomPairPullbackIsoOfFiberwise_hom (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) :
    (thomPairPullbackIsoOfFiberwise R hφ L).hom =
      (LocalCoefficientSystem.pullbackCompIso
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).inv.app L ≫
        eqToHom (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj L)
          (ContinuousMap.ext fun v ↦ congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v) :
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom.comp
              (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom =
            (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom)) :=
  (rfl)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] [VectorBundle ℝ F E'] in
/-- The inverse of {name}`TauCeti.thomPairPullbackIsoOfFiberwise` is the transport along
$`\pi' = \pi \circ \Phi` followed by the identification $`(\pi \circ \Phi)^*L \cong \Phi^*\pi^*L`.
-/
theorem thomPairPullbackIsoOfFiberwise_inv (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) :
    (thomPairPullbackIsoOfFiberwise R hφ L).inv =
      eqToHom (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj L)
          (ContinuousMap.ext fun v ↦ (congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v)).symm :
            (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom =
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom.comp
              (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom)) ≫
        (LocalCoefficientSystem.pullbackCompIso
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).hom.app L :=
  (rfl)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] [VectorBundle ℝ F E'] in
/-- *The components of {name}`TauCeti.thomPairPullbackIsoOfFiberwise`.* Over a vector {lean}`w` of
{lean}`E'`, the component is the identity of the fibre of {lean}`L` over the base point of
{lean}`w`, read as the fibre over the base point of $`\Phi w`. -/
@[simp]
theorem thomPairPullbackIsoOfFiberwise_hom_app
    (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairPullbackIsoOfFiberwise R hφ L).hom.app w =
      eqToHom (congrArg (fun b ↦ L.obj (FundamentalGroupoid.mk b))
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as))) := by
  -- The `pullbackCompIso` component is an identity. `erw`, as in
  -- `TauCeti.fiberThomPairSignLocalSystemIso_hom_app_apply`: its fibres match the neighbouring ones
  -- only after unfolding `pullback`. The two sides are then the same transport, between fibres of
  -- `L` written through `(FundamentalGroupoid.map _).obj` and through `FundamentalGroupoid.mk`.
  rw [thomPairPullbackIsoOfFiberwise_hom, NatTrans.comp_app, eqToHom_app]
  erw [LocalCoefficientSystem.pullbackCompIso_inv_app_app, Category.id_comp]
  rfl

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] [VectorBundle ℝ F E'] in
/-- The inverse components of {name}`TauCeti.thomPairPullbackIsoOfFiberwise`: over a vector
{lean}`w` of {lean}`E'`, the identity of the fibre of {lean}`L` over the base point of {lean}`w`,
read as the fibre over the base point of $`\Phi w`. -/
@[simp]
theorem thomPairPullbackIsoOfFiberwise_inv_app
    (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairPullbackIsoOfFiberwise R hφ L).inv.app w =
      eqToHom (congrArg (fun b ↦ L.obj (FundamentalGroupoid.mk b))
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm) := by
  have h := (thomPairPullbackIsoOfFiberwise R hφ L).hom_inv_id_app w
  rw [thomPairPullbackIsoOfFiberwise_hom_app] at h
  exact ((eqToHom_comp_iff _ _ _).1 h).trans (Category.comp_id _)

/-- *The coefficient systems of the twisted Thom classes of isomorphic bundles.* For a fibrewise
isomorphism $`\varphi b : E'_b \simeq E_b` with continuous total-space map, the pull-back along its
map of Thom pairs $`\Phi` of the orientation system $`\pi^*o(E)` on the total space of {lean}`E` is
isomorphic to the orientation system $`\pi'^*o(E')` on the total space of {lean}`E'`. Over a vector
$`v` of {lean}`E'`, both fibres are fibres of orientation systems over $`\pi' v`, and the
isomorphism is that of {name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`,
which transports orientations along {lean}`φ`, pulled back along $`\pi'` after identifying
$`\Phi^*\pi^*` with $`(\pi \circ \Phi)^* = \pi'^*`
({name}`TauCeti.LocalCoefficientSystem.pullbackCompIso`). -/
def thomPairSignLocalSystemIsoOfFiberwise :
    (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        (thomPairSignLocalSystem F E R hι) ≅ thomPairSignLocalSystem F E' R hι :=
  (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).mapIso
      (eqToIso (thomPairSignLocalSystem_def hι)) ≪≫
    thomPairPullbackIsoOfFiberwise R hφ (signLocalSystem F E R hι) ≪≫
    (LocalCoefficientSystem.pullback
      (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom).mapIso
      (signLocalSystemIsoOfFiberwise R hι hι hφ) ≪≫
    eqToIso (thomPairSignLocalSystem_def hι).symm

/-- The inverse of {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` is the pull-back along
$`\pi'` of the inverse of $`o(E) \cong o(E')`, followed by the inverse of
{name}`TauCeti.thomPairPullbackIsoOfFiberwise`, up to unfolding
{name}`TauCeti.thomPairSignLocalSystem`. -/
theorem thomPairSignLocalSystemIsoOfFiberwise_inv :
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv =
      ((eqToHom (thomPairSignLocalSystem_def hι) ≫
        (LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) ≫
        (thomPairPullbackIsoOfFiberwise R hφ (signLocalSystem F E R hι)).inv) ≫
        (LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def hι).symm) :=
  (rfl)

/-- *The components of {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`.* Over a vector
{lean}`w` of {lean}`E'`, unfolding {name}`TauCeti.thomPairSignLocalSystem`
({name}`TauCeti.thomPairSignLocalSystem_def`) and identifying the base point of $`\Phi w` with that
of {lean}`w`, the component is that of
{name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise` at the base point of
{lean}`w`. -/
theorem thomPairSignLocalSystemIsoOfFiberwise_hom_app
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).hom.app w =
      ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w ≫
        eqToHom (congrArg (fun b ↦ (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b))
          (congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as))) ≫
        (signLocalSystemIsoOfFiberwise R hι hι hφ).hom.app (FundamentalGroupoid.mk w.as.proj) ≫
        (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι).symm).app w := by
  -- The component of `TauCeti.thomPairPullbackIsoOfFiberwise` is the transport along `π ∘ Φ = π'`;
  -- the remaining factors are those of the statement.
  change _ ≫ (thomPairPullbackIsoOfFiberwise R hφ _).hom.app w ≫ _ = _
  rw [thomPairPullbackIsoOfFiberwise_hom_app]
  rfl

/-- The inverse components of {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`: over a vector
{lean}`w` of {lean}`E'`, they are those of
{name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise` at the base point of
{lean}`w`, up to the same transports as in
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app`. -/
theorem thomPairSignLocalSystemIsoOfFiberwise_inv_app
    (w : FundamentalGroupoid (thomPair F E').fst) :
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv.app w =
      (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w ≫
        (signLocalSystemIsoOfFiberwise R hι hι hφ).inv.app (FundamentalGroupoid.mk w.as.proj) ≫
        eqToHom (congrArg (fun b ↦ (signLocalSystem F E R hι).obj (FundamentalGroupoid.mk b))
          (congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm) ≫
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι).symm)).app w := by
  -- As for `TauCeti.thomPairSignLocalSystemIsoOfFiberwise_hom_app`.
  change (_ ≫ (thomPairPullbackIsoOfFiberwise R hφ _).inv.app w) ≫ _ = _
  rw [thomPairPullbackIsoOfFiberwise_inv_app]
  rfl

/-- Evaluated at an orientation {lean}`o`, the component of
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` over a vector {lean}`w` of {lean}`E'` is
evaluation at the transported orientation $`\varphi o`. -/
theorem liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_hom_app_apply
    (w : FundamentalGroupoid (thomPair F E').fst) (o : Orientation ℝ (E' w.as.proj) ι)
    (z : ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        (thomPairSignLocalSystem F E R hι)).obj w) :
    liftFiberEquiv hι ⟨w.as.proj, o⟩ rfl
        ((eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w
          ((thomPairSignLocalSystemIsoOfFiberwise R hι hφ).hom.app w z)) =
      liftFiberEquiv hι ⟨w.as.proj, Orientation.map ι (φ w.as.proj).toLinearEquiv o⟩
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm
        (((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w z) := by
  rw [thomPairSignLocalSystemIsoOfFiberwise_hom_app]
  exact (liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_hom_app_apply hι hι hφ
      (FundamentalGroupoid.mk w.as.proj) z o).trans (liftFiberEquiv_apply hι _ _ _).symm)

/-- Evaluated at the transported orientation $`\varphi o`, the inverse of
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` over a vector {lean}`w` of {lean}`E'` is
evaluation at {lean}`o`. -/
theorem liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply
    (w : FundamentalGroupoid (thomPair F E').fst) (o : Orientation ℝ (E' w.as.proj) ι)
    (y : (thomPairSignLocalSystem F E' R hι).obj w) :
    liftFiberEquiv hι ⟨w.as.proj, Orientation.map ι (φ w.as.proj).toLinearEquiv o⟩
        (congrArg TotalSpace.proj
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ w.as)).symm
        (((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι))).app w
          ((thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv.app w y)) =
      liftFiberEquiv hι ⟨w.as.proj, o⟩ rfl
        ((eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι)).app w y) := by
  rw [thomPairSignLocalSystemIsoOfFiberwise_inv_app]
  exact (liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_signLocalSystemIsoOfFiberwise_inv_app_apply hι hι hφ
      (FundamentalGroupoid.mk w.as.proj) y o).trans (liftFiberEquiv_apply hι _ _ _).symm)

/-- The square of
{forward}`TauCeti.thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise` with the
constant coefficients of the fibre pairs left twisted: both composites are the map of pairs
$`(E'_b, E'_b \setminus \{0\}) \longrightarrow (E, E_0)` of $`x \mapsto \varphi b x`, and their
coefficient changes agree, since transporting the orientations by {lean}`φ b` matches the
trivializations by {lean}`o` and by $`\varphi b o`. -/
private theorem twistedHomologyCoefficientMap_comp_twistedHomologyMap_fiberThomPairMap (b : B)
    (o : Orientation ℝ (E' b) ι) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
        (fiberThomPairSignLocalSystemIso F E' R hι b o).inv n ≫
      TopPair.twistedHomologyMap (fiberThomPairMap F E' b) (thomPairSignLocalSystem F E' R hι) n ≫
        (thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n ≫
        TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) n =
      (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          (LocalCoefficientSystem.pullbackConstantIso
            (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom (ModuleCat.of R R)).inv n ≫
        (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom).map
            (fiberThomPairSignLocalSystemIso F E R hι b
              (Orientation.map ι (φ b).toLinearEquiv o)).inv) n ≫
        TopPair.twistedHomologyMap (φ b).complZeroPairIso.hom
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (fiberThomPairMap F E b)).hom).obj
            (thomPairSignLocalSystem F E R hι)) n ≫
        TopPair.twistedHomologyMap (fiberThomPairMap F E b)
          (thomPairSignLocalSystem F E R hι) n := by
  have h₁ := TopPair.twistedHomologyMap_naturality (fiberThomPairMap F E' b)
    (thomPairSignLocalSystem F E' R hι) (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
  have h₂ := TopPair.twistedHomologyMap_comp_of_comp_eq (fiberThomPairMap F E' b)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E R hι)
    (fiberThomPairMap_comp_thomPairMapOfFiberwise hφ b) n
  have h₃ := TopPair.twistedHomologyMap_comp_of_comp_eq (φ b).complZeroPairIso.hom
    (fiberThomPairMap F E b) (thomPairSignLocalSystem F E R hι) rfl n
  rw [reassoc_of% h₁, h₂, h₃]
  simp only [← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  congr 2
  -- Compare the two coefficient changes on every fibre, after evaluating at `φ b o`.
  ext v
  apply (liftFiberEquiv (R := R) hι (x := b)
    ⟨b, Orientation.map ι (φ b).toLinearEquiv o⟩ rfl).injective
  -- In both branches, `erw` evaluates the composite on `v`: the components of the composite are
  -- maps between fibres over `(thomPair F E').fst` and over `TopCat.of (TotalSpace F E')`, which
  -- agree only after unfolding `TauCeti.thomPair` and `TopPair.ofSubset`; for the same reason
  -- `TauCeti.liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply` is rewritten by `erw`.
  refine (?_ : _ = (1 : R)).trans (?_ : (1 : R) = _)
  · rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    erw [TopPair.fstPullbackCompIso_inv_app, Category.id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
    have key := liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply (E := E') hι b o v
      (1 : R)
    erw [pullback_map_eqToHom_thomPairSignLocalSystem_app_apply] at key
    -- What remains is the evaluation of `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`.
    exact (liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply R hι hφ
      (FundamentalGroupoid.mk (TotalSpace.mk b v.as)) o _).trans key
  · rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    erw [TopPair.fstPullbackCompIso_inv_app, Category.id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply,
      LocalCoefficientSystem.pullbackConstantIso_inv_app, ModuleCat.id_apply]
    have key := liftFiberEquiv_fiberThomPairSignLocalSystemIso_inv_app_apply (E := E) hι b
      (Orientation.map ι (φ b).toLinearEquiv o)
      ((FundamentalGroupoid.map (TopPair.Hom.fst (φ b).complZeroPairIso.hom).hom).obj v) (1 : R)
    erw [pullback_map_eqToHom_thomPairSignLocalSystem_app_apply] at key
    exact key.symm

/-- *The map of Thom pairs of a fibrewise isomorphism on the fibre maps.* For an orientation
{lean}`o` of $`E'_b`, including the fibre pair of {lean}`E'` over {lean}`b` with the coefficients
trivialized by {lean}`o` ({name}`TauCeti.thomPairSignFiberMap`) and then applying $`\Phi`, with
coefficients read through {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`, is applying
{lean}`φ b` to the fibre pair and then including the fibre pair of {lean}`E` over {lean}`b` with the
coefficients trivialized by $`\varphi b o`. -/
theorem thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise (b : B)
    (o : Orientation ℝ (E' b) ι) (n : ℕ) :
    thomPairSignFiberMap F E' R hι b o n ≫
        (thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n ≫
        TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) n =
      TopPair.singularHomologyMap (φ b).complZeroPairIso.hom (ModuleCat.of R R) n ≫
        thomPairSignFiberMap F E R hι b (Orientation.map ι (φ b).toLinearEquiv o) n := by
  set A := (φ b).complZeroPairIso.hom
  -- The constant-coefficient comparison is natural along the fibre isomorphism `A`.
  have hc : TopPair.singularHomologyMap A (ModuleCat.of R R) n ≫
      ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).twistedHomologyConstantIso
        (ModuleCat.of R R) n).inv =
      ((TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyConstantIso
        (ModuleCat.of R R) n).inv ≫
        (TopPair.ofSubset (X := TopCat.of (E' b)) ({0}ᶜ : Set (E' b))).twistedHomologyCoefficientMap
          (LocalCoefficientSystem.pullbackConstantIso (TopPair.Hom.fst A).hom
            (ModuleCat.of R R)).inv n ≫
        TopPair.twistedHomologyMap A ((LocalCoefficientSystem.constantFunctor _).obj
          (ModuleCat.of R R)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
      TopPair.twistedHomologyConstantIso_hom_pair_naturality,
      ← TopPair.twistedHomologyCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.twistedHomologyCoefficientMap_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [thomPairSignFiberMap_def, thomPairSignFiberMap_def, reassoc_of% hc]
  simp only [Category.assoc]
  rw [cancel_epi, TopPair.twistedHomologyMap_naturality_assoc (f := A)]
  exact twistedHomologyCoefficientMap_comp_twistedHomologyMap_fiberThomPairMap R hι hφ b o n

/-- *Fibrewise isomorphisms carry fibre classes to fibre classes.* The map of Thom pairs $`\Phi` of
a fibrewise isomorphism, with the coefficients read through
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`, carries the fibre class of {lean}`E'` over
{lean}`b` in $`H_r(E', E'_0; \pi'^*o(E'))` to the fibre class of {lean}`E` over {lean}`b` in
$`H_r(E, E_0; \pi^*o(E))`, both normalized by the same orientation {lean}`ω` of the model fibre. -/
theorem twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass (ω : Orientation ℝ F ι)
    (b : B) :
    TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (thomPairSignLocalSystem F E R hι) (finrank ℝ F)
        ((thomPair F E').twistedHomologyCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv (finrank ℝ F)
          (thomPairSignFiberClass F E' R hι ω b)) =
      thomPairSignFiberClass F E R hι ω b := by
  let o : Orientation ℝ (E' b) ι := ((trivializationAt F E' b).mapOrientation ι
    (FiberBundle.mem_baseSet_trivializationAt' b)).symm ω
  rw [thomPairSignFiberClass_eq_thomPairSignFiberMap hι ω b o,
    thomPairSignFiberClass_eq_thomPairSignFiberMap hι ω b
      (Orientation.map ι (φ b).toLinearEquiv o),
    ← singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator ω hι (φ b) o,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (thomPairSignFiberMap_comp_twistedHomologyMap_thomPairMapOfFiberwise R hι hφ b o _) _

/-- *Naturality of the Thom class with coefficients in the orientation system.* Let
$`\varphi b : E'_b \simeq E_b` be a fibrewise isomorphism of real vector bundles over {lean}`B` with
model fibre {lean}`F`, whose total-space map is continuous, and let {lean}`ω` be an orientation of
{lean}`F`. Pulling the Thom class $`U \in H^r(E, E_0; \pi^*o(E), R)` of {lean}`E` back along the map
of Thom pairs of {lean}`φ` and reading it with coefficients in $`\pi'^*o(E')` through
{name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise` gives the Thom class
$`U' \in H^r(E', E'_0; \pi'^*o(E'), R)` of {lean}`E'`. Neither bundle needs to be orientable, and
{lean}`R` is any commutative ring. -/
theorem twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass (ω : Orientation ℝ F ι) :
    (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv (finrank ℝ F)
        (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
          (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) (finrank ℝ F) (twistedThomClass F E R hι ω)) =
      twistedThomClass F E' R hι ω := by
  refine (eq_twistedThomClass_iff hι ω).2 fun b ↦ ?_
  -- `erw`: the coefficient systems of the Thom pairs are those of their total spaces only up to
  -- unfolding `TauCeti.thomPair`.
  erw [TopPair.twistedKronecker_twistedCohomologyCoefficientMap,
    TopPair.twistedKronecker_twistedCohomologyMap]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [twistedHomologyMap_thomPairMapOfFiberwise_thomPairSignFiberClass]
  exact twistedKronecker_twistedThomClass_thomPairSignFiberClass hι ω b

end ThomClass

end TauCeti
