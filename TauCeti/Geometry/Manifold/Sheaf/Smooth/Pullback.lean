/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Sheaf.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back smooth functions into an abelian Lie group

Let $`f : M \to P` be a smooth map of manifolds and $`A` an abelian Lie group. Composing with $`f`
sends a smooth function $`g : U \to A` on an open $`U \subseteq P` to the smooth function
$`g \circ f` on $`f^{-1}(U)`, and this is a group homomorphism for the pointwise product. These
homomorphisms form a morphism {forward}`ContMDiff.smoothSheafCommGroupHom` from Mathlib's sheaf of
abelian groups {name}`smoothSheafCommGroup` $`IP`, $`I`, $`P`, $`A` (for the model with corners
$`IP` on $`P` and $`I` on $`A`) to the pushforward along $`f` of {name}`smoothSheafCommGroup`
$`IM`, $`I`, $`M`, $`A`, and additively {forward}`ContMDiff.smoothSheafAddCommGroupHom` for
{name}`smoothSheafAddCommGroup`. This is the group-valued version of Mathlib's
{name}`ContMDiff.smoothSheafHom`, which pulls back the sheaf of types of smooth functions.
It is the coefficient map of the pullback of Čech cohomology with coefficients in the sheaf of
smooth functions to $`A`.

## Main definitions

* {forward}`ContMDiff.smoothSheafCommGroupHom`, {forward}`ContMDiff.smoothSheafAddCommGroupHom`:
  composition with a smooth map $`f`, from the sheaf of smooth functions to $`A` on the target to
  the pushforward along $`f` of the sheaf of smooth functions to $`A` on the source.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners 𝕜 EM HM)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] {HP : Type*} [TopologicalSpace HP]
  (IP : ModelWithCorners 𝕜 EP HP)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace HM M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace HP P]
  (A : Type u) [TopologicalSpace A] [ChartedSpace H A] [CommGroup A] [LieGroup I ∞ A]
  {f : M → P}

namespace ContMDiff

/-- *Pulling back smooth functions to an abelian Lie group.* For a smooth map $`f : M \to P`, the
morphism from the sheaf of smooth functions to {lean}`A` on {lean}`P` to the pushforward along
{lean}`f` of the sheaf of smooth functions to {lean}`A` on {lean}`M`, sending a smooth function $`g`
on an open $`U \subseteq P` to $`g \circ f` on $`f^{-1}(U)`. -/
@[to_additive /-- *Pulling back smooth functions to an additive abelian Lie group.* For a smooth map
$`f : M \to P`, the morphism from the sheaf of smooth functions to {lean}`A` on {lean}`P` to the
pushforward along {lean}`f` of the sheaf of smooth functions to {lean}`A` on {lean}`M`, sending a
smooth function $`g` on an open $`U \subseteq P` to $`g \circ f` on $`f^{-1}(U)`. -/]
def smoothSheafCommGroupHom (hf : ContMDiff IM IP ∞ f) :
    smoothSheafCommGroup IP I P A ⟶
      (TopCat.Sheaf.pushforward CommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (smoothSheafCommGroup IM I M A) :=
  ObjectProperty.homMk
    { app U := CommGrpCat.ofHom
        { toFun := (hf.smoothSheafHom _ _ f).hom.app U
          map_one' := rfl
          map_mul' _ _ := rfl }
      naturality _ _ _ := rfl }

variable {IM IP I A}

/-- The pullback of a smooth function {lean}`g` on an open $`U \subseteq P` along {lean}`f` is
$`g \circ f`, pointwise. Not a simp lemma: {tactic}`simp` rewrites the type of its left-hand side
first, so use it with {tactic}`rw`. -/
@[to_additive /-- The pullback of a smooth function {lean}`g` on an open $`U \subseteq P` along
{lean}`f` is $`g \circ f`, pointwise. Not a simp lemma: {tactic}`simp` rewrites the type of its
left-hand side first, so use it with {tactic}`rw`. -/]
theorem smoothSheafCommGroupHom_hom_app_apply (hf : ContMDiff IM IP ∞ f) {U : Opens P}
    (g : C^∞⟮IP, U; I, A⟯) (x : f ⁻¹' (U : Set P)) :
    @DFunLike.coe (no_index C^∞⟮IM, (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M); I, A⟯)
        (no_index ↥(f ⁻¹' (U : Set P))) (fun _ ↦ A) _
        (no_index ((hf.smoothSheafCommGroupHom IM IP I A).hom.app (op U) g)) x =
      g ⟨f x, x.property⟩ :=
  (rfl)

end ContMDiff
