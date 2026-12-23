/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct and inverse images of sheaves on big sites

Let $`J` be a Grothendieck topology on schemes, such as the étale or the fppf topology, and
$`f : Y \longrightarrow X` a morphism of schemes. Base change
{name (full := CategoryTheory.Over.pullback)}`Over.pullback`
$`f : \operatorname{Over}(X) \to \operatorname{Over}(Y)` is continuous for the induced topologies on
the big sites, so restriction along it is the direct image of big $`J`-sheaves
{forward}`AlgebraicGeometry.Scheme.Hom.bigPushforward` of $`f`, $`J` and $`A`, sending a sheaf $`F`
on $`Y`-schemes to $`T \mapsto F(T \times_X Y)`. The inverse image is Mathlib's
{name}`CategoryTheory.GrothendieckTopology.overMapPullback` of $`J`, $`A` and $`f`, the restriction
along {name (full := CategoryTheory.Over.map)}`Over.map` $`f`, left adjoint to the direct image
({forward}`AlgebraicGeometry.Scheme.Hom.bigAdjunction` of $`f`, $`J` and $`A`) since
{name (full := CategoryTheory.Over.map)}`Over.map` $`f` is left adjoint to
{name (full := CategoryTheory.Over.pullback)}`Over.pullback` $`f`
({name}`CategoryTheory.Over.mapPullbackAdj`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.bigPushforward`: the direct image of big $`J`-sheaves along
  a morphism of schemes.
* {forward}`AlgebraicGeometry.Scheme.Hom.bigAdjunction`: the inverse image
  {name (full := CategoryTheory.GrothendieckTopology.overMapPullback)}`GrothendieckTopology.overMapPullback`
  is left adjoint to the direct image.
* {forward}`AlgebraicGeometry.Scheme.Hom.bigPullbackConstantSheafIso`: inverse image preserves
  constant sheaves whenever the sites admit weak sheafification.
-/

public section

universe v' u u'

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (J : GrothendieckTopology Scheme.{u}) (A : Type u') [Category.{v'} A]
  {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The direct image of big {lean}`J`-sheaves along $`f : Y \longrightarrow X`: a sheaf $`F` on
{lean}`Y`-schemes gives the sheaf $`T \mapsto F(T \times_X Y)` on {lean}`X`-schemes, the restriction
along base change {lean}`Over.pullback f`, which is continuous for the induced topologies. -/
noncomputable abbrev Hom.bigPushforward : Sheaf (J.over Y) A ⥤ Sheaf (J.over X) A :=
  (Over.pullback f).sheafPushforwardContinuous A (J.over X) (J.over Y)

/-- The inverse image of big {lean}`J`-sheaves along {lean}`f`, Mathlib's
{lean}`J.overMapPullback A f` (a sheaf $`G` on {lean}`X`-schemes gives the sheaf $`V \mapsto G(V)`
on {lean}`Y`-schemes, regarding a {lean}`Y`-scheme as an {lean}`X`-scheme via {lean}`f`), is left
adjoint to the direct image, as {lean}`Over.map f` is left adjoint to {lean}`Over.pullback f`. -/
noncomputable abbrev Hom.bigAdjunction : J.overMapPullback A f ⊣ f.bigPushforward J A :=
  (Over.mapPullbackAdj f).sheafPushforwardContinuous (J.over Y) (J.over X)

instance bigPushforward_isRightAdjoint : (f.bigPushforward J A).IsRightAdjoint :=
  (f.bigAdjunction J A).isRightAdjoint

instance overMapPullback_isLeftAdjoint : (J.overMapPullback A f).IsLeftAdjoint :=
  (f.bigAdjunction J A).isLeftAdjoint

variable [HasWeakSheafify (J.over X) A] [HasWeakSheafify (J.over Y) A]

/-- The constant sheaf on {lean}`Y` with value {lean}`M` is the inverse image of the constant sheaf
on {lean}`X` with the same value. -/
noncomputable def Hom.bigPullbackConstantSheafIso (M : A) :
    (constantSheaf (J.over Y) A).obj M ≅
      (J.overMapPullback A f).obj ((constantSheaf (J.over X) A).obj M) := by
  let : (Over.pullback f).Final := final_of_representablyFlat _
  exact ((Over.pullback f).sheafPullbackConstantSheafIso A (J.over X) (J.over Y) M).symm ≪≫
    ((Over.mapPullbackAdj f).sheafPullbackIso A (J.over Y) (J.over X)).app _

/-- The big-site comparison uses the constant-sheaf comparison for base change followed by the
comparison between the two inverse-image functors. -/
theorem Hom.bigPullbackConstantSheafIso_eq (M : A) :
    letI : (Over.pullback f).Final := final_of_representablyFlat _
    f.bigPullbackConstantSheafIso J A M =
      ((Over.pullback f).sheafPullbackConstantSheafIso A (J.over X) (J.over Y) M).symm ≪≫
        ((Over.mapPullbackAdj f).sheafPullbackIso A (J.over Y) (J.over X)).app _ := by
  unfold Hom.bigPullbackConstantSheafIso
  rfl

end AlgebraicGeometry.Scheme
