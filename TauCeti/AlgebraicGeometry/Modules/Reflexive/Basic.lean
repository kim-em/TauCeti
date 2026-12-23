/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflexive sheaves of modules on a scheme

Let $`X` be a scheme. The _dual_ of an $`\mathcal{O}_X`-module $`M` is the internal Hom
$`M^\vee = \mathcal{H}om(M, \mathcal{O}_X)`, and the evaluation map
$`M \longrightarrow M^{\vee\vee}` into the double dual sends a section $`m` to evaluation at $`m`
({name}`TauCeti.doubleDualMap`, the transpose of the braided evaluation
$`M^\vee \otimes M \longrightarrow \mathcal{O}_X`). The module $`M` is _reflexive_ when this map is
an isomorphism
({forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive)}`Scheme.Modules.IsReflexive`;
Stacks, Definition 31.13.1 (0AVU), stated there for an integral scheme and coherent $`M`; the same
evaluation-map definition is made here for every $`\mathcal{O}_X`-module).

Reflexivity is invariant under isomorphism
({forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.of_iso)}`Scheme.Modules.IsReflexive.of_iso`).
Locally free modules of finite type are reflexive
({forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.locallyFree)}`Scheme.Modules.IsReflexive.locallyFree`):
$`M^\vee` is a left dual of $`M`, and the double-dual map of a dualizable object is an isomorphism.
In particular the structure sheaf is reflexive. The dual of a reflexive module is reflexive
({forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.dual)}`Scheme.Modules.IsReflexive.dual`):
in a symmetric monoidal category the double-dual map of $`M^\vee` is a section of the dual of the
double-dual map of $`M`.

## Main declarations

* {forward_lean (ns := AlgebraicGeometry.Scheme.Modules.IsReflexive)}`Scheme.Modules.IsReflexive M`:
  the evaluation map $`M \longrightarrow M^{\vee\vee}` is an isomorphism, with the isomorphism
  {forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso)}`Scheme.Modules.IsReflexive.doubleDualIso`;
* {forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.of_iso)}`Scheme.Modules.IsReflexive.of_iso`:
  reflexivity transports along isomorphisms;
* {forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.locallyFree)}`Scheme.Modules.IsReflexive.locallyFree`:
  locally free modules of finite type are reflexive;
* {forward (full := AlgebraicGeometry.Scheme.Modules.IsReflexive.dual)}`Scheme.Modules.IsReflexive.dual`:
  the dual of a reflexive module is reflexive;
* {forward (full := AlgebraicGeometry.Scheme.Modules.reflexiveHull)}`Scheme.Modules.reflexiveHull`:
  the double dual, which is reflexive when the first dual is;
* {forward (full := AlgebraicGeometry.Scheme.Modules.reflexiveHullLift)}`Scheme.Modules.reflexiveHullLift`:
  a lift into a reflexive module along evaluation, unique when the first dual is reflexive (Stacks,
  Remark 31.13.9 (0EBH)).

## References

* [Stacks Project, Definition 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Remark 31.13.9](https://stacks.math.columbia.edu/tag/0EBH)
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- An $`\mathcal{O}_X`-module {lean}`M` is *reflexive* when the evaluation map
$`M \longrightarrow M^{\vee\vee}` into its double dual
$`\mathcal{H}om(\mathcal{H}om(M, \mathcal{O}_X), \mathcal{O}_X)` is an isomorphism (Stacks,
Definition 0AVU). -/
@[stacks 0AVU]
class _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive (M : X.Modules) : Prop where
  isIso_doubleDualMap : IsIso (doubleDualMap M)

attribute [instance] _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.isIso_doubleDualMap

/-- The isomorphism $`M \cong M^{\vee\vee}` of a reflexive module with its double dual, given by
evaluation. -/
def _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso (M : X.Modules)
    [M.IsReflexive] :
    M ≅ ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)) :=
  asIso (doubleDualMap M)

/-- The forward map of {name}`Scheme.Modules.IsReflexive.doubleDualIso` is the evaluation map. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso_hom (M : X.Modules)
    [M.IsReflexive] : (Scheme.Modules.IsReflexive.doubleDualIso M).hom = doubleDualMap M :=
  (rfl)

/-- The inverse of {name}`Scheme.Modules.IsReflexive.doubleDualIso` is the inverse of evaluation. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso_inv (M : X.Modules)
    [M.IsReflexive] : (Scheme.Modules.IsReflexive.doubleDualIso M).inv = inv (doubleDualMap M) :=
  (rfl)

/-- Reflexivity is invariant under isomorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.of_iso {M N : X.Modules} (e : M ≅ N)
    [M.IsReflexive] : N.IsReflexive :=
  ⟨isIso_doubleDualMap_of_iso e⟩

/-- A locally free $`\mathcal{O}_X`-module of finite type is reflexive: its dual
$`\mathcal{H}om(M, \mathcal{O}_X)` is a left dual of {lean}`M`, and the double-dual map of a
dualizable object is an isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.locallyFree (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] : M.IsReflexive :=
  letI : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M := exactPairingOfIsIsoDualTensorIhom
  ⟨isIso_doubleDualMap_of_exactPairing ((ihom M).obj (𝟙_ X.Modules))⟩

/-- The structure sheaf is reflexive. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.unit :
    (𝟙_ X.Modules).IsReflexive :=
  ⟨inferInstance⟩

/-- The dual $`\mathcal{H}om(M, \mathcal{O}_X)` of a reflexive module is reflexive: its double-dual
map is a section of the dual of the double-dual map of {lean}`M`, which is an isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.dual (M : X.Modules)
    [M.IsReflexive] : ((ihom M).obj (𝟙_ X.Modules)).IsReflexive :=
  ⟨inferInstance⟩

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

noncomputable section

variable {X : Scheme.{u}}

/-- The double dual $`F^{\vee\vee}` of an $`\mathcal{O}_X`-module {lean}`F`. When $`F^\vee` is
reflexive, {name}`IsReflexive.dual` makes $`F^{\vee\vee}` reflexive, and {lean}`doubleDualMap F` is
the unit of the reflexive hull. -/
abbrev reflexiveHull (F : X.Modules) : X.Modules :=
  (ihom ((ihom F).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)

/-- Lift $`F^{\vee\vee} \longrightarrow G` of $`f : F \longrightarrow G` into a reflexive module
{lean}`G`, unique when $`F^\vee` is reflexive (Stacks, Remark 31.13.9 (0EBH)). -/
@[stacks 0EBH]
def reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) : reflexiveHull F ⟶ G :=
  (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫ (IsReflexive.doubleDualIso G).inv

/-- Composing the lift of {lean}`f` with evaluation on the reflexive target gives the double dual of
{lean}`f`. -/
@[reassoc]
theorem reflexiveHullLift_comp_doubleDualMap {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) :
    reflexiveHullLift f ≫ doubleDualMap G =
      (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) := by
  rw [reflexiveHullLift, ← IsReflexive.doubleDualIso_hom G, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Precomposing the lift {lean}`reflexiveHullLift f` $`: F^{\vee\vee} \longrightarrow G` with the
unit $`F \longrightarrow F^{\vee\vee}` recovers {lean}`f`. -/
@[reassoc (attr := simp)]
theorem doubleDualMap_comp_reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) :
    doubleDualMap F ≫ reflexiveHullLift f = f := by
  rw [reflexiveHullLift, ← Category.assoc, ← doubleDualMap_naturality, Category.assoc,
    ← IsReflexive.doubleDualIso_hom G, Iso.hom_inv_id, Category.comp_id]

/-- Uniqueness of the lift {lean}`reflexiveHullLift f` out of the reflexive hull when $`F^\vee` is
reflexive. -/
theorem reflexiveHullLift_unique {F G : X.Modules} [((ihom F).obj (𝟙_ X.Modules)).IsReflexive]
    [G.IsReflexive] (f : F ⟶ G) (g : reflexiveHull F ⟶ G) (hg : doubleDualMap F ≫ g = f) :
    g = reflexiveHullLift f := by
  have hiso : IsIso ((pre (doubleDualMap F)).app (𝟙_ X.Modules)) :=
    isIso_of_hom_comp_eq_id _ (doubleDualMap_comp_pre_doubleDualMap F)
  have hpre : (pre (doubleDualMap F ≫ g)).app (𝟙_ X.Modules) =
      (pre (doubleDualMap F ≫ reflexiveHullLift f)).app (𝟙_ X.Modules) := by
    rw [hg, doubleDualMap_comp_reflexiveHullLift]
  simp only [pre_map, NatTrans.comp_app] at hpre
  have hdd := congrArg (fun k ↦ (pre k).app (𝟙_ X.Modules))
    ((cancel_mono ((pre (doubleDualMap F)).app (𝟙_ X.Modules))).mp hpre)
  have hnat := doubleDualMap_naturality g
  rw [hdd, ← doubleDualMap_naturality (reflexiveHullLift f)] at hnat
  exact (cancel_mono (doubleDualMap G)).mp hnat

/-- Lifting the unit $`F \longrightarrow F^{\vee\vee}` gives the identity of $`F^{\vee\vee}`. -/
@[simp]
theorem reflexiveHullLift_doubleDualMap (F : X.Modules)
    [((ihom F).obj (𝟙_ X.Modules)).IsReflexive] :
    reflexiveHullLift (doubleDualMap F) = 𝟙 (reflexiveHull F) :=
  (reflexiveHullLift_unique _ _ (Category.comp_id _)).symm

/-- The lift {name}`reflexiveHullLift` is compatible with postcomposition by a morphism of reflexive
modules. -/
theorem reflexiveHullLift_comp {F G H : X.Modules} [G.IsReflexive] [H.IsReflexive]
    (f : F ⟶ G) (g : G ⟶ H) :
    reflexiveHullLift f ≫ g = reflexiveHullLift (f ≫ g) := by
  rw [← cancel_mono (doubleDualMap H), Category.assoc, doubleDualMap_naturality g]
  simp only [reflexiveHullLift_comp_doubleDualMap_assoc, reflexiveHullLift_comp_doubleDualMap,
    pre_map, NatTrans.comp_app]

end

end AlgebraicGeometry.Scheme.Modules
