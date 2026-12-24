/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Galois.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of whiskering and conjugation on automorphism groups of fibre functors

For a functor $`F` from $`C` to {name}`FintypeCat`, Mathlib topologizes $`\operatorname{Aut} F` as a
subspace of $`\prod_X \operatorname{Aut}(F(X))`, each factor being discrete
({name}`CategoryTheory.PreGaloisCategory.autEmbedding`). When $`F` is a fibre functor,
$`\operatorname{Aut} F` is the fundamental group of the Galois category at $`F`. Mathlib shows that
post-composition with a functor from {name}`FintypeCat` to itself induces a continuous map on these
groups ({name}`CategoryTheory.PreGaloisCategory.continuous_mapAut_whiskeringRight`). This file
records the two other operations that change the fibre functor:

* precomposition with a functor $`P` from $`D` to $`C`, inducing from $`\operatorname{Aut} F` to
  $`\operatorname{Aut}(P \ggg F)`, which is how a morphism of Galois categories compatible with
  fibre functors acts on fundamental groups;
* conjugation {name (full := CategoryTheory.Iso.conjAut)}`Iso.conjAut` along a natural isomorphism
  $`e : F \cong G`, which is how a path between base points changes the base point of a fundamental
  group.

Both are continuous, because the component at each object only depends on one component of the
argument: the component at $`X` after precomposition is the component at $`P(X)`, and the component
of $`\operatorname{conjAut}_e(\sigma)` at $`X` is the conjugate of the component of $`\sigma` at
$`X` by {name}`CategoryTheory.Iso.app` of $`e` at $`X`. Conjugation is therefore an isomorphism of
topological groups from $`\operatorname{Aut} F` to $`\operatorname{Aut} G`
({forward}`CategoryTheory.Iso.continuousConjAut`).

Finally, Mathlib shows that a fundamental group $`G` of a fibre functor $`F`
({name}`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`) is isomorphic to
$`\operatorname{Aut} F` as a group ({name}`CategoryTheory.PreGaloisCategory.toAutMulEquiv`) by a
homeomorphism ({name}`CategoryTheory.PreGaloisCategory.toAutMulEquiv_isHomeomorph`). This file
packages the two as an isomorphism of topological groups from $`G` to $`\operatorname{Aut} F`
({forward}`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`).

## Main results

* {forward}`CategoryTheory.PreGaloisCategory.continuous_mapAut_whiskeringLeft`: precomposition with
  a functor induces a continuous homomorphism from $`\operatorname{Aut} F` to
  $`\operatorname{Aut}(P \ggg F)`.
* {forward}`CategoryTheory.Iso.continuous_conjAut`: conjugation along $`e : F \cong G` is
  continuous.
* {forward}`CategoryTheory.Iso.continuousConjAut`: conjugation along $`e : F \cong G` as an
  isomorphism of topological groups.
* {forward}`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`: a fundamental group $`G` of a
  fibre functor $`F` is isomorphic to $`\operatorname{Aut} F` as a topological group.
-/

public section

universe u₁ u₂ u₃ u₄ w

namespace CategoryTheory

variable {C : Type u₁} [Category.{u₂} C] {D : Type u₃} [Category.{u₄} D]

namespace PreGaloisCategory

/-- If {lean}`P : D ⥤ C` is a functor, the induced map {lean}`Aut F → Aut (P ⋙ F)` is continuous. -/
lemma continuous_mapAut_whiskeringLeft (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) :
    Continuous (((Functor.whiskeringLeft _ _ _).obj P).mapAut F) := by
  rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding _).isInducing,
    continuous_pi_iff]
  refine fun X ↦ ((continuous_apply (P.obj X)).comp
    (autEmbedding_isClosedEmbedding F).continuous).congr fun σ ↦ ?_
  simp only [Function.comp_apply, autEmbedding_apply, Functor.mapAut_apply_asIso]
  exact congrArg Aut.of (Iso.ext (by simp))

section FundamentalGroup

variable [GaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*) [Group G]
  [∀ X, MulAction G (F.obj X)] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [IsFundamentalGroup F G]

/-- A fundamental group {lean}`G` of a fibre functor {lean}`F` is isomorphic to {lean}`Aut F` as a
topological group, through its action on the fibres: Mathlib's group isomorphism
{lean}`toAutMulEquiv F G`, which is a homeomorphism by {lean}`toAutMulEquiv_isHomeomorph F G`. -/
noncomputable def toAutContinuousMulEquiv : G ≃ₜ* Aut F :=
  (toAutMulEquiv F G).toContinuousMulEquiv fun _ ↦
    (toAutMulEquiv_isHomeomorph F G).homeomorph.isOpen_preimage

variable {G}

/-- The automorphism of {lean}`F` attached to {lean}`g` by {lean}`toAutContinuousMulEquiv F G` is
{lean}`toAut F G g`, which acts on each fibre by {lean}`g` ({name}`toAut_hom_app_apply`). -/
@[simp]
lemma toAutContinuousMulEquiv_apply (g : G) : toAutContinuousMulEquiv F G g = toAut F G g :=
  (rfl)

end FundamentalGroup

end PreGaloisCategory

namespace Iso

open PreGaloisCategory

variable {F G : C ⥤ FintypeCat.{w}}

/-- Conjugation along a natural isomorphism $`e : F \cong G` of functors to finite sets is
continuous on automorphism groups. -/
lemma continuous_conjAut (e : F ≅ G) : Continuous e.conjAut := by
  rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding _).isInducing,
    continuous_pi_iff]
  refine fun X ↦ (continuous_of_discreteTopology.comp ((continuous_apply X).comp
    (autEmbedding_isClosedEmbedding F).continuous) :
      Continuous fun σ ↦ (e.app X).conjAut (autEmbedding F σ X)).congr fun σ ↦ ?_
  ext
  simp [autEmbedding_apply, conjAut_apply]

/-- Conjugation along a natural isomorphism $`e : F \cong G` of functors to finite sets, as an
isomorphism of topological groups {lean}`Aut F ≃ₜ* Aut G`. -/
noncomputable def continuousConjAut (e : F ≅ G) : Aut F ≃ₜ* Aut G where
  __ := e.conjAut
  continuous_toFun := e.continuous_conjAut
  continuous_invFun := e.symm.continuous_conjAut

@[simp]
lemma continuousConjAut_apply (e : F ≅ G) (σ : Aut F) : e.continuousConjAut σ = e.conjAut σ :=
  (rfl)

@[simp]
lemma continuousConjAut_symm_apply (e : F ≅ G) (σ : Aut G) :
    e.continuousConjAut.symm σ = e.symm.conjAut σ :=
  (rfl)

end Iso

end CategoryTheory
