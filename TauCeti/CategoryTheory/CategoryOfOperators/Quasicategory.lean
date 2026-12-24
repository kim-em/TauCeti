/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.CategoryTheory.CategoryOfOperators.Segal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric monoidal quasicategory of a symmetric monoidal category

Let $`C` be a symmetric monoidal category, with category of operators $`C^{\otimes}` over the
category $`\mathrm{Fin}_*` of finite pointed sets. The map of nerves
$`N(C^{\otimes}) \longrightarrow N(\mathrm{Fin}_*)` is a symmetric monoidal quasicategory. Its
underlying quasicategory, the fiber over $`\langle1\rangle`, is strictly isomorphic to the nerve of
$`C` ({name}`TauCeti.CategoryOfOperators.nerveFiberOneIso`).

The map is a coCartesian fibration because every map of $`\mathrm{Fin}_*` has strongly coCartesian
lifts, whose targets are the families of tensor products over its fibers. The cylinders over the
inert projections $`\rho i : \langle n\rangle \longrightarrow \langle1\rangle` have strongly
coCartesian vertical edges, so they are coCartesian transports. Their Segal map is the strict
coordinate isomorphism from the fiber over $`\langle n\rangle` to the product of $`n` copies of the
fiber over $`\langle1\rangle`.

## Main definitions

* {forward}`TauCeti.CategoryOfOperators.nerveFiberProjectionTransport`: the coCartesian transport
  along an inert projection that sends a family to the singleton family of its selected member.

## Main results

* {forward}`TauCeti.CategoryOfOperators.coCartesianFibration_nerveMap_toFinPointed`: the nerve of
  the category of operators is a coCartesian fibration over the nerve of $`\mathrm{Fin}_*`.
* {forward}`TauCeti.CategoryOfOperators.symmetricMonoidal_nerveMap_toFinPointed`: it is a symmetric
  monoidal quasicategory.
* {forward}`TauCeti.CategoryOfOperators.piFunctor_nerveFiberProjectionTransport_comp_map`: under the
  identification of the fiber over $`\langle1\rangle` with the nerve of $`C`, the Segal map of these
  transports is the coordinate isomorphism
  {forward_lean (ns := TauCeti.CategoryOfOperators)}`nerveFiberPiIso`.
* {forward}`TauCeti.CategoryOfOperators.isIso_nerveMap_toFinPointed`: for the symmetric monoidal
  category with one object and one morphism, it is isomorphic to the terminal symmetric monoidal
  quasicategory, the identity of the nerve of $`\mathrm{Fin}_*`.

## References

* J. Lurie, _Higher Algebra_, Construction 2.0.0.1 and Definition 2.0.0.7.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial SSet
open CoCartesianTransport (piFunctor)

namespace TauCeti.CategoryOfOperators

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- *The nerve of the category of operators is a coCartesian fibration* over the nerve of the
category of finite pointed sets. -/
instance coCartesianFibration_nerveMap_toFinPointed :
    CoCartesianFibration (nerveMap (toFinPointed.{max u v} C)) :=
  (nerve.coCartesianFibration_nerveMap_iff _).2 fun {X} _ f ↦
    ⟨X.pushforward f, X.toPushforward f, inferInstance⟩

/-- The coCartesian transport along the inert projection
$`\rho i : \langle n\rangle \longrightarrow \langle1\rangle` whose functor sends a family over
$`\langle n\rangle` to the singleton family of its member at {lean}`i`, and whose homotopy is the
cylinder of the lifts of $`\rho i`. -/
noncomputable def nerveFiberProjectionTransport (b : FinPointed.{max u v}) (i : Fin b.len) :
    CoCartesianTransport (nerveMap (toFinPointed C)) (nerve.edgeMk (FinPointed.ρ i)) where
  functor := nerveFiberProjection C b i
  homotopy := nerveFiberProjectionCylinder C b i
  ι₀_homotopy := ι₀_nerveFiberProjectionCylinder C b i
  ι₁_homotopy := ι₁_nerveFiberProjectionCylinder C b i
  homotopy_comp := nerveFiberProjectionCylinder_comp C b i
  isCoCartesian x :=
    (nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian (toFinPointed C) (FinPointed.ρ i)
      (toSingleton C b i _)).of_edge_eq <|
        (nerveFiberProjectionCylinder_app_verticalEdge C b i x).symm.trans <| by
          rw [Edge.mk'_edge, yonedaEquiv_comp, yonedaEquiv_lift_const_id]

@[simp]
lemma nerveFiberProjectionTransport_functor (b : FinPointed.{max u v}) (i : Fin b.len) :
    (nerveFiberProjectionTransport C b i).functor = nerveFiberProjection C b i :=
  (rfl)

@[simp]
lemma nerveFiberProjectionTransport_homotopy (b : FinPointed.{max u v}) (i : Fin b.len) :
    (nerveFiberProjectionTransport C b i).homotopy = nerveFiberProjectionCylinder C b i :=
  (rfl)

/-- The Segal map of the projection transports is the strict Segal isomorphism, whose components
send a family to the singleton families of its members. -/
@[simp]
lemma piFunctor_nerveFiberProjectionTransport (b : FinPointed.{max u v}) :
    piFunctor (nerveFiberProjectionTransport C b) = Pi.lift (nerveFiberProjection C b) :=
  Pi.hom_ext _ _ fun i ↦
    (CoCartesianTransport.piFunctor_π (nerveFiberProjectionTransport C b) i).trans <|
      (nerveFiberProjectionTransport_functor C b i).trans (Pi.lift_comp_π _ i).symm

/-- Under the identification of the fiber over $`\langle1\rangle` with the nerve of {lean}`C`, the
Segal map of the projection transports is the coordinate isomorphism from the fiber over
$`\langle n\rangle` to the product of $`n` copies of the nerve of {lean}`C`. -/
@[reassoc]
lemma piFunctor_nerveFiberProjectionTransport_comp_map (b : FinPointed.{max u v}) :
    piFunctor (nerveFiberProjectionTransport C b) ≫
      Limits.Pi.map (fun _ ↦ (nerveFiberOneIso C).hom) = (nerveFiberPiIso C b).hom := by
  rw [piFunctor_nerveFiberProjectionTransport, ← pi_lift_nerveFiberProjection]
  exact Pi.hom_ext _ _ fun i ↦ by simp [-nerveFiberOneIso_hom]

/-- *The symmetric monoidal quasicategory of a symmetric monoidal category.* For a symmetric
monoidal category {lean}`C`, the nerve of its category of operators is a symmetric monoidal
quasicategory over the nerve of the category of finite pointed sets. Its underlying quasicategory is
the nerve of {lean}`C`, by {name}`nerveFiberOneIso`. -/
instance symmetricMonoidal_nerveMap_toFinPointed :
    SymmetricMonoidal.{max u v} (nerveMap (toFinPointed.{max u v} C)) where
  isSegal := (isSegal_iff _).2 fun b ↦ ⟨nerveFiberProjectionTransport C b, by
    have : IsIso (piFunctor (nerveFiberProjectionTransport C b)) :=
      piFunctor_nerveFiberProjectionTransport C b ▸ isIso_pi_lift_nerveFiberProjection C b
    exact @QCat.IsCategoricalEquivalence.of_isIso ⟨_, inferInstance⟩ ⟨_, inferInstance⟩ _
      ((ObjectProperty.isIso_hom_iff _).1 this)⟩

/-- The operator nerve of a monoidal category with one object and one morphism is isomorphic, over
the nerve of the category of finite pointed sets, to the terminal symmetric monoidal
quasicategory. -/
instance isIso_nerveMap_toFinPointed [Subsingleton C] [Quiver.IsThin C] :
    IsIso (nerveMap (toFinPointed.{max u v} C)) :=
  nerveIsoOfSubsingleton_hom C ▸ inferInstance

end TauCeti.CategoryOfOperators
