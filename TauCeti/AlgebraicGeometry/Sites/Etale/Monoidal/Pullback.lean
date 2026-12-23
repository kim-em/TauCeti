/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal
public import TauCeti.CategoryTheory.Sites.Point.Comap.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse image of étale sheaves of modules commutes with tensor products

Let $`f : X \longrightarrow Y` be a morphism of schemes and $`\Lambda` a commutative ring. The
inverse image $`f^* = \operatorname{smallEtalePullback}(f, \operatorname{ModuleCat}(\Lambda))` of
étale sheaves of $`\Lambda`-modules is oplax monoidal, as the left adjoint of the lax monoidal
pushforward ({name}`CategoryTheory.Functor.sheafPullbackOplaxMonoidal`), and it commutes with tensor
products: its tensor comparison
$`\delta_{f^*}(F, G) : f^*(F \otimes G) \longrightarrow f^*F \otimes f^*G`
({name}`CategoryTheory.Functor.OplaxMonoidal.δ`) is an isomorphism, and so is its unit comparison
$`\eta_{f^*} : f^*\mathbb{1} \longrightarrow \mathbb{1}`
({name}`CategoryTheory.Functor.OplaxMonoidal.η`). Both are checked on stalks at geometric points
$`s` of $`X`: there the stalks of $`f^* F` and $`f^* G` are the stalks of $`F` and $`G` at
$`s \gg f`, and the comparisons are isomorphisms on every such stalk.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_smallEtalePullback_δ`: the tensor comparison of
  $`f^*` is an isomorphism.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_smallEtalePullback_η`: the unit comparison of $`f^*`
  is an isomorphism.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]

/-- *Inverse image commutes with tensor products.* For a morphism of schemes
$`f : X \longrightarrow Y`, the tensor comparison
$`f^*(F \otimes G) \longrightarrow f^*F \otimes f^*G` of étale sheaves of {lean}`Λ`-modules is an
isomorphism. -/
instance isIso_smallEtalePullback_δ (F G : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) :
    IsIso (δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F G) :=
  isIso_of_forall_isIso_etaleStalk _ fun _ _ _ s ↦
    (pointSmallEtale s).isIso_sheafFiber_map_sheafPullback_δ f.smallEtaleBaseChange
      (f.pointSmallEtaleFiberCompIso s) _ F G

/-- *Inverse image preserves the unit.* For a morphism of schemes $`f : X \longrightarrow Y`, the
unit comparison $`f^*\mathbb{1} \longrightarrow \mathbb{1}` of étale sheaves of {lean}`Λ`-modules is
an isomorphism. -/
instance isIso_smallEtalePullback_η : IsIso (η (f.smallEtalePullback (ModuleCat.{u} Λ))) :=
  isIso_of_forall_isIso_etaleStalk _ fun _ _ _ s ↦
    (pointSmallEtale s).isIso_sheafFiber_map_sheafPullback_η f.smallEtaleBaseChange
      (f.pointSmallEtaleFiberCompIso s) _

end AlgebraicGeometry.Scheme.Hom
