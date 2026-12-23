/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.RingTheory.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalks of the direct image of a module

Let $`f : X \longrightarrow Y` be a morphism of schemes and $`M` an $`\mathcal{O}_X`-module. The
stalk of the direct image $`f_* M` at $`f(x)` maps to the stalk $`M_x` by sending the germ at
$`f(x)` of a section over $`V` to its germ at $`x` as a section of $`M` over $`f^{-1} V`. This map
is semilinear along the map of local rings
$`f^\# : \mathcal{O}_{Y,f(x)} \longrightarrow \mathcal{O}_{X,x}`
({forward}`AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ`), and it is bijective when $`f` is a
topological embedding, for then the preimages of the neighbourhoods of $`f(x)` are cofinal among the
neighbourhoods of $`x`.

For a preimmersion, such as a closed or an open immersion, $`f^\#` is moreover surjective on stalks,
so a bijective semilinear map along it identifies the submodule lattices: the stalk of $`f_* M` at
$`f(x)` has the same length over $`\mathcal{O}_{Y,f x}` as $`M_x` has over $`\mathcal{O}_{X,x}`
({forward}`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ`: the map $`(f_* M)_{f(x)} \to M_x`,
  semilinear along $`f^\#`.
* {forward}`AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ_bijective`: it is bijective when
  $`f` is an embedding.
* {forward}`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`: along a preimmersion, the
  stalks of $`f_* M` and $`M` have the same length.
-/

public section

open CategoryTheory TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (x : X)

/-- Mathlib's map $`(f_* M)_{f(x)} \longrightarrow M_x` of abelian stalks sends the germ at
{lean}`f x` of a section of $`f_* M` over {lean}`V` to the germ at {lean}`x` of the same section of
{lean}`M` over $`f^{-1} V`. -/
private theorem stalkPushforward_hom_germ (V : Y.Opens) (hx : f x ∈ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    (M.presheaf.stalkPushforward Ab f.base x).hom
        (((pushforward f).obj M).presheaf.germ V (f x) hx s) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hx s :=
  congrArg (fun g ↦ (ConcreteCategory.hom g) s)
    (TopCat.Presheaf.stalkPushforward_germ Ab f.base M.presheaf V x hx)

/-- The stalk of the direct image $`f_* M` at {lean}`f x` maps to the stalk $`M_x`, semilinearly
along the map of local rings $`f^\# : \mathcal{O}_{Y,f(x)} \longrightarrow \mathcal{O}_{X,x}`. On
abelian groups this is Mathlib's {name}`TopCat.Presheaf.stalkPushforward`, which sends the germ at
{lean}`f x` of a section over $`V` to its germ at {lean}`x` as a section over $`f^{-1} V`. -/
def stalkPushforwardₛₗ :
    ((pushforward f).obj M).presheaf.stalk (f x) →ₛₗ[(f.stalkMap x).hom] M.presheaf.stalk x where
  toFun := (M.presheaf.stalkPushforward Ab f.base x).hom
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨V, hxV, s, rfl⟩ := ((pushforward f).obj M).presheaf.exists_germ_eq m
    obtain ⟨W, hW, hxW, a, rfl⟩ := Y.presheaf.exists_le_germ_eq r hxV
    rw [← ((pushforward f).obj M).presheaf.germ_res_apply (homOfLE hW) (f x) hxW s,
      ← germ_smul]
    generalize ((pushforward f).obj M).presheaf.map (homOfLE hW).op s = t
    -- On `f⁻¹ W`, a function `a` on `W` acts on the sections of `f_* M` through `f^# a`; the
    -- `id` presents `t` as a section of `M`, where that action is `germ_smul` of `M`.
    refine (stalkPushforward_hom_germ f M x W hxW (f.app W a • @id Γ(M, f ⁻¹ᵁ W) t)).trans ?_
    refine (germ_smul M x (f ⁻¹ᵁ W) hxW _ _).trans ?_
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact congrArg _ (stalkPushforward_hom_germ f M x W hxW t).symm

/-- The map {name}`stalkPushforwardₛₗ` sends the germ at {lean}`f x` of a section of $`f_* M` over
{lean}`V` to the germ at {lean}`x` of the same section of {lean}`M` over $`f^{-1} V`. It is not a
{tactic}`simp` lemma: the type of {lean}`s` is not in {tactic}`simp` normal form as a section of
$`f_* M`. -/
theorem stalkPushforwardₛₗ_germ (V : Y.Opens) (hx : f x ∈ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    stalkPushforwardₛₗ f M x (((pushforward f).obj M).presheaf.germ V (f x) hx s) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hx s :=
  stalkPushforward_hom_germ f M x V hx s

/-- Along a morphism that is a topological embedding, the map $`(f_* M)_{f(x)} \to M_x` is
bijective: the preimages of the neighbourhoods of {lean}`f x` are cofinal among those of {lean}`x`.
-/
theorem stalkPushforwardₛₗ_bijective (hf : Topology.IsInducing f.base) :
    Function.Bijective (stalkPushforwardₛₗ f M x) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab hf M.presheaf x
  exact ConcreteCategory.bijective_of_isIso (M.presheaf.stalkPushforward Ab f.base x)

/-- *Lengths of stalks along a preimmersion.* For a preimmersion $`f : X \longrightarrow Y`, for
instance a closed or an open immersion, and an $`\mathcal{O}_X`-module {lean}`M`, the stalk of
$`f_* M` at {lean}`f x` has the same length over $`\mathcal{O}_{Y,f x}` as $`M_x` has over
$`\mathcal{O}_{X,x}`. -/
theorem length_stalk_pushforward [IsPreimmersion f] :
    Module.length (Y.presheaf.stalk (f x)) (((pushforward f).obj M).presheaf.stalk (f x)) =
      Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have : RingHomSurjective (f.stalkMap x).hom := ⟨f.stalkMap_surjective x⟩
  exact (stalkPushforwardₛₗ f M x).length_eq_of_bijective
    (stalkPushforwardₛₗ_bijective f M x f.isEmbedding.isInducing)

end AlgebraicGeometry.Scheme.Modules
