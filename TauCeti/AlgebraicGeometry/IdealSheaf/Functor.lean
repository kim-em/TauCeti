/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The functor of ideal sheaves on base changes

Let $`f : X \longrightarrow S` be a morphism of schemes. For a scheme $`T` over $`S`, write
$`X_T = T \times_S X` for the base change of $`X`. A morphism $`T' \longrightarrow T` over $`S`
induces $`X_{T'} \longrightarrow X_T`, and pulling back ideal sheaves along it makes
$`T \mapsto \{\text{ideal sheaves on } X_T\}` a functor
$`(\operatorname{Over} S)^{\mathrm{op}} \to \mathrm{Type}`.

The base change $`X_T = T \times_S X` and the induced morphisms the left components of the images of
$`\varphi` under {name}`CategoryTheory.Over.pullback` $`f` are those used by
{name (scope := "TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic")}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor`: the functor
  $`T \mapsto \operatorname{IdealSheafData}(X_T)` of closed subschemes of the base changes of $`X`,
  acting by pullback of ideal sheaves.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The functor of closed subschemes of the base changes of $`f : X \longrightarrow S`: it sends a
scheme $`T` over {lean}`S` to the ideal sheaves on $`X_T = T \times_S X`, and a morphism
$`T' \longrightarrow T` over {lean}`S` to pullback of ideal sheaves along the induced morphism
$`X_{T'} \longrightarrow X_T`. -/
-- Expose the object type so that values of the functor and its subfunctors can be used
-- directly as ideal sheaves. Implicit reducibility also lets simplification identify these types.
@[expose, implicit_reducible]
def baseChangeIdealSheafFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := (pullback T.unop.hom f).IdealSheafData
  map φ := TypeCat.ofHom fun I ↦ I.comap ((Over.pullback f).map φ.unop).left

/-- The value of {lean}`baseChangeIdealSheafFunctor f` at {lean}`T` is the type of ideal sheaves on
$`T \times_S X`. -/
lemma baseChangeIdealSheafFunctor_obj (T : (Over S)ᵒᵖ) :
    (baseChangeIdealSheafFunctor f).obj T = (pullback T.unop.hom f).IdealSheafData :=
  rfl

/-- The ideal sheaves on a base change retain their complete lattice structure when viewed as
values of {name}`baseChangeIdealSheafFunctor`. The delegate lets typeclass search use the inclusion
order and lattice operations through the functor's object presentation. -/
instance (T : (Over S)ᵒᵖ) : CompleteLattice ((baseChangeIdealSheafFunctor f).obj T) :=
  inferInstanceAs (CompleteLattice (pullback T.unop.hom f).IdealSheafData)

/-- Ideal-sheaf values of the base-change functor retain their native commutative semiring
structure, with multiplication given by products of ideals. -/
instance (T : (Over S)ᵒᵖ) : CommSemiring ((baseChangeIdealSheafFunctor f).obj T) :=
  inferInstanceAs (CommSemiring (pullback T.unop.hom f).IdealSheafData)

/-- {lean}`baseChangeIdealSheafFunctor f` acts by pullback of ideal sheaves along the induced
morphism of base changes. -/
@[simp]
lemma baseChangeIdealSheafFunctor_map_apply {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (I : (baseChangeIdealSheafFunctor f).obj T) :
    (baseChangeIdealSheafFunctor f).map φ I =
      Scheme.IdealSheafData.comap I ((Over.pullback f).map φ.unop).left :=
  rfl

/-- Base change preserves the unit ideal sheaf, that is, the empty closed subscheme. -/
-- Apply before the map-application lemma changes the presentation of the underlying sheaves.
@[simp↓]
lemma baseChangeIdealSheafFunctor_map_top {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    (baseChangeIdealSheafFunctor f).map φ (⊤ : (baseChangeIdealSheafFunctor f).obj T) = ⊤ :=
  Scheme.IdealSheafData.comap_top _

end

end AlgebraicGeometry

end TauCeti
