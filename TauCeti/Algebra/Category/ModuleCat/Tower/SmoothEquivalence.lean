/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth modules are the discrete modules over the completion

Let $`A` be a ring and $`J_0 \supseteq J_1 \supseteq J_2 \supseteq \cdots` a decreasing family of
left ideals of $`A` satisfying the right-shift estimate
$`\forall b\, n,\ \exists m,\ J_m b \subseteq J_n`, so that the completion $`\hat{A} = \lim A / J_n`
is a topological ring ({name}`TauCeti.ModuleTower.limRing`). This file proves that the category of
$`A`-modules which are smooth for $`J` ({name}`TauCeti.smoothModules`) is equivalent to the category
of discrete {forward_lean}`Â`-modules ({name}`TauCeti.discreteModules`), the
{forward_lean}`Â`-modules all of whose orbit maps $`x \mapsto x \cdot m` are continuous for the
discrete topology on the module ({forward}`TauCeti.ModuleTower.smoothModulesEquivalence`).

The two functors do not change the underlying abelian groups or linear maps.

* A smooth $`A`-module is an {forward_lean}`Â`-module through the action
  {name}`TauCeti.ModuleTower.limSmul`, under which $`x` acts on a vector killed by $`J_n` as any
  representative of the $`n`-th coordinate of $`x` ({name}`TauCeti.ModuleTower.limModule`). Its
  orbit maps are locally constant, so it is discrete.
* A discrete {forward_lean}`Â`-module restricts along the canonical ring homomorphism
  {forward_lean}`A → Â` ({name}`TauCeti.ModuleTower.toLimRingHom`) to a smooth $`A`-module: the
  annihilator of a vector is an open neighbourhood of zero, so it contains the kernel of some
  projection $`\hat{A} \to A / J_n`, whose preimage in $`A` is $`J_n`.

Extending and then restricting gives back the action of $`A`, since
{name (full := TauCeti.ModuleTower.limSmul)}`limSmul` extends it. Restricting and then extending
gives back the action of {forward_lean}`Â`, by the uniqueness of an extension of the action of $`A`
with locally constant orbit maps ({name}`TauCeti.ModuleTower.eq_limSmul_of_isLocallyConstant`),
which rests on the density of $`A` in {forward_lean}`Â`.

## Implementation notes

The functors and the equivalence are exposed, so that the image of a module definitionally has the
same carrier; the formulas for the actions
({forward}`TauCeti.ModuleTower.smoothModulesToDiscrete_obj_smul`,
{forward}`TauCeti.ModuleTower.discreteModulesToSmooth_obj_smul`) are stated on that carrier. The
unit and counit of the equivalence are identity maps on carriers
({forward}`TauCeti.ModuleTower.smoothModulesEquivalence_unitIso_hom_app_hom_apply` and its
companions).

## Main definitions

* {forward}`TauCeti.ModuleTower.smoothModulesToDiscrete`: smooth $`A`-modules as discrete
  {forward_lean}`Â`-modules.
* {forward}`TauCeti.ModuleTower.discreteModulesToSmooth`: restriction of discrete
  {forward_lean}`Â`-modules to $`A`.
* {forward}`TauCeti.ModuleTower.smoothModulesEquivalence`: the equivalence of categories they form.

## Main results

* {forward}`TauCeti.ModuleTower.discreteModules_limModule`: a smooth module is a discrete module
  over the completion.
* {forward}`TauCeti.ModuleTower.smoothModules_restrictScalars_toLimRingHom`: a discrete module over
  the completion restricts to a smooth module.
* {forward}`TauCeti.ModuleTower.limSmul_restrictScalars_toLimRingHom`: the action of the completion
  on a discrete module is recovered from its restriction to $`A`.
* {forward}`TauCeti.ModuleTower.limSmul_restrictScalars`: the action of the completion on a smooth
  module with scalars restricted along a ring endomorphism of $`A` with a continuous extension.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §2.1.2 and §3.2.1, for the identification
  of smooth modules over an affine Kac--Moody algebra with discrete modules over its completed
  enveloping algebra.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory

universe u w

variable {A : Type u} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J}
  (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)

/-- *A smooth module is a discrete module over the completion*: for the action
{name}`TauCeti.ModuleTower.limSmul`, every orbit map $`x \mapsto x \cdot m` is locally constant. -/
theorem discreteModules_limModule {M : ModuleCat.{w} A} (hM : smoothModules J M) :
    letI := limRing (hJ := hJ) hJr
    letI := limModule hJr hM
    discreteModules (quotients J hJ).lim (ModuleCat.of (quotients J hJ).lim M) :=
  letI := limRing (hJ := hJ) hJr
  letI := limModule hJr hM
  discreteModules_iff.2 fun m ↦ by
    let _ : TopologicalSpace M := ⊥
    exact (isLocallyConstant_limSmul hM m).continuous

/-- *A discrete module over the completion restricts to a smooth module*: the annihilator of a
vector is open, so it contains the kernel of a projection $`\lim A / J_n \to A / J_n`, and the image
of $`J_n` lies in that kernel. -/
theorem smoothModules_restrictScalars_toLimRingHom :
    letI := limRing (hJ := hJ) hJr
    ∀ {M : ModuleCat.{w} (quotients J hJ).lim}, discreteModules (quotients J hJ).lim M →
      smoothModules J ((ModuleCat.restrictScalars (toLimRingHom hJr)).obj M) := by
  let := limRing (hJ := hJ) hJr
  intro M hM
  refine smoothModules_iff.2 fun m ↦ ?_
  obtain ⟨n, -, hn⟩ := (quotients J hJ).hasBasis_nhds_zero.mem_iff.1
    ((discreteModules_iff_isOpen.1 hM m 0).mem_nhds (zero_smul _ m))
  refine ⟨n, fun a ha ↦ (ModuleCat.restrictScalars.smul_def _ a m).trans (hn ?_)⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, coe_toLimRingHom, ← LinearMap.comp_apply,
    limπ_comp_toLimQuotients, quotientsπ_eq_zero_iff]
  exact ha

/-- *The action of the completion on a discrete module is determined by the action of {lean}`A`*: it
is the action {name}`TauCeti.ModuleTower.limSmul` on the restriction of the module to {lean}`A`. -/
theorem limSmul_restrictScalars_toLimRingHom :
    letI := limRing (hJ := hJ) hJr
    ∀ {M : ModuleCat.{w} (quotients J hJ).lim} (hM : discreteModules (quotients J hJ).lim M)
      (x : (quotients J hJ).lim) (m : M),
      limSmul (smoothModules_restrictScalars_toLimRingHom hJr hM) x m = x • m := by
  let := limRing (hJ := hJ) hJr
  intro M hM x m
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hg : IsLocallyConstant fun x : (quotients J hJ).lim ↦ x • m :=
    (IsLocallyConstant.iff_continuous _).2 (discreteModules_iff.1 hM m)
  exact (congrFun (eq_limSmul_of_isLocallyConstant
    (smoothModules_restrictScalars_toLimRingHom hJr hM) hg
    fun a ↦ ((ModuleCat.restrictScalars.smul_def (toLimRingHom hJr) a m).trans
      (by rw [coe_toLimRingHom])).symm) x).symm

/-- *The action of the completion on a module with restricted scalars.* If {lean}`f : A →+* A` and a
continuous map {lean}`g` of $`\lim A / J_n` satisfy $`g \circ \iota = \iota \circ f`, then the
completion acts on the restriction of scalars of a smooth module {lean}`M` along {lean}`f` by
$`x \cdot m = g x \cdot m`. -/
theorem limSmul_restrictScalars {f : A →+* A} {g : (quotients J hJ).lim → (quotients J hJ).lim}
    (hg : Continuous g) (hfg : ∀ x, g (toLimQuotients J hJ x) = toLimQuotients J hJ (f x))
    {M : ModuleCat.{w} A} (hM : smoothModules J M)
    (hM' : smoothModules J ((ModuleCat.restrictScalars f).obj M))
    (x : (quotients J hJ).lim) (m : M) :
    limSmul hM' x m = limSmul hM (g x) m :=
  -- Both sides are locally constant in `x` and extend the action `c • m = f c • m` of `A`. The
  -- restriction of scalars has the same carrier as `M`.
  (congrFun (eq_limSmul_of_isLocallyConstant hM' (m := m)
    (g := (fun y ↦ limSmul hM (g y) m : (quotients J hJ).lim → M))
    ((isLocallyConstant_limSmul hM m).comp_continuous hg) fun c ↦
      ((congrArg (limSmul hM · m) (hfg c)).trans (limSmul_toLimQuotients hM (f c) m)).trans
        (ModuleCat.restrictScalars.smul_def f c m).symm) x).symm

/-- *Smooth {lean}`A`-modules are discrete modules over the completion* $`\lim A / J_n`, through the
action {name}`TauCeti.ModuleTower.limSmul`, with the same underlying linear maps. -/
@[expose]
def smoothModulesToDiscrete :
    letI := limRing (hJ := hJ) hJr
    (smoothModules.{w} J).FullSubcategory ⥤
      (discreteModules.{w} (quotients J hJ).lim).FullSubcategory :=
  letI := limRing (hJ := hJ) hJr
  { obj M :=
      letI := limModule hJr M.property
      ⟨ModuleCat.of _ M.obj, discreteModules_limModule hJr M.property⟩
    map {M N} f :=
      letI := limModule hJr M.property
      letI := limModule hJr N.property
      ObjectProperty.homMk <| ModuleCat.ofHom
        { toFun := f.hom.hom
          map_add' := map_add f.hom.hom
          map_smul' x m := map_limSmul M.property N.property f.hom.hom x m } }

/-- The completion acts on the image of a smooth module through
{name}`TauCeti.ModuleTower.limSmul`. -/
theorem smoothModulesToDiscrete_obj_smul (M : (smoothModules.{w} J).FullSubcategory)
    (x : (quotients J hJ).lim) (m : ((smoothModulesToDiscrete hJr).obj M).obj) :
    letI := limRing (hJ := hJ) hJr
    x • m = limSmul M.property x m :=
  (rfl)

/-- The image of a linear map of smooth modules is the same map. -/
@[simp]
theorem smoothModulesToDiscrete_map_hom_apply {M N : (smoothModules.{w} J).FullSubcategory}
    (f : M ⟶ N) (m : ((smoothModulesToDiscrete (hJ := hJ) hJr).obj M).obj) :
    letI := limRing (hJ := hJ) hJr
    ((smoothModulesToDiscrete hJr).map f).hom m = f.hom m :=
  (rfl)

/-- *Restriction of discrete modules over the completion* $`\lim A / J_n` along the canonical ring
homomorphism $`A \to \lim A / J_n`, which lands in smooth {lean}`A`-modules. -/
@[expose]
def discreteModulesToSmooth :
    letI := limRing (hJ := hJ) hJr
    (discreteModules.{w} (quotients J hJ).lim).FullSubcategory ⥤
      (smoothModules.{w} J).FullSubcategory :=
  letI := limRing (hJ := hJ) hJr
  (smoothModules J).lift ((discreteModules _).ι ⋙ ModuleCat.restrictScalars (toLimRingHom hJr))
    fun M ↦ smoothModules_restrictScalars_toLimRingHom hJr M.property

/-- An element of {lean}`A` acts on the restriction of a discrete module over the completion through
its image in the completion. -/
theorem discreteModulesToSmooth_obj_smul :
    letI := limRing (hJ := hJ) hJr
    ∀ (M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory) (a : A)
      (m : ((discreteModulesToSmooth hJr).obj M).obj),
      a • m = toLimQuotients J hJ a • show M.obj from m :=
  let := limRing (hJ := hJ) hJr
  fun _ a m ↦ (ModuleCat.restrictScalars.smul_def (toLimRingHom hJr) a m).trans
    (by rw [coe_toLimRingHom])

/-- The restriction of a linear map of discrete modules over the completion is the same map. -/
@[simp]
theorem discreteModulesToSmooth_map_hom_apply :
    letI := limRing (hJ := hJ) hJr
    ∀ {M N : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory} (f : M ⟶ N)
      (m : ((discreteModulesToSmooth hJr).obj M).obj),
      ((discreteModulesToSmooth hJr).map f).hom m = f.hom m :=
  fun _ _ ↦ (rfl)

/-- *Smooth modules are the discrete modules over the completion.* For a decreasing family of left
ideals $`J_n` of {lean}`A` with the right-shift estimate, extending the action of {lean}`A` to
$`\lim A / J_n` ({name}`TauCeti.ModuleTower.smoothModulesToDiscrete`) is an equivalence from the
category of {lean}`A`-modules smooth for {lean}`J` to the category of discrete
$`\lim A / J_n`-modules, with inverse the restriction of scalars
{name}`TauCeti.ModuleTower.discreteModulesToSmooth`. -/
@[expose]
def smoothModulesEquivalence :
    letI := limRing (hJ := hJ) hJr
    (smoothModules.{w} J).FullSubcategory ≌
      (discreteModules.{w} (quotients J hJ).lim).FullSubcategory :=
  letI := limRing (hJ := hJ) hJr
  -- Both composites have the same underlying abelian groups as the identity, so the unit and
  -- counit are identity maps; the explicit instances name the two module structures compared.
  CategoryTheory.Equivalence.mk (smoothModulesToDiscrete hJr) (discreteModulesToSmooth hJr)
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ <| LinearEquiv.toModuleIso <|
        @AddEquiv.toLinearEquiv _ _ _ _ _ _ M.obj.isModule
          ((discreteModulesToSmooth hJr).obj ((smoothModulesToDiscrete hJr).obj M)).obj.isModule
          (AddEquiv.refl M.obj) fun a m ↦
            ((discreteModulesToSmooth_obj_smul hJr ((smoothModulesToDiscrete hJr).obj M) a m).trans
              ((smoothModulesToDiscrete_obj_smul hJr M _ m).trans
                (limSmul_toLimQuotients M.property a m))).symm)
      fun _ ↦ rfl)
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ <| LinearEquiv.toModuleIso <|
        @AddEquiv.toLinearEquiv _ _ _ _ _ _
          ((smoothModulesToDiscrete hJr).obj ((discreteModulesToSmooth hJr).obj M)).obj.isModule
          M.obj.isModule (AddEquiv.refl M.obj)
          fun x m ↦ (smoothModulesToDiscrete_obj_smul hJr _ x m).trans
            (limSmul_restrictScalars_toLimRingHom hJr M.property x m))
      fun _ ↦ rfl)

/-- The functor of the equivalence extends the action of {lean}`A` to the completion. -/
@[simp]
theorem smoothModulesEquivalence_functor :
    (smoothModulesEquivalence (hJ := hJ) hJr).functor = smoothModulesToDiscrete hJr :=
  (rfl)

/-- The inverse of the equivalence restricts the action of the completion to {lean}`A`. -/
@[simp]
theorem smoothModulesEquivalence_inverse :
    (smoothModulesEquivalence (hJ := hJ) hJr).inverse = discreteModulesToSmooth hJr :=
  (rfl)

/-- The unit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothModulesEquivalence_unitIso_hom_app_hom_apply
    (M : (smoothModules.{w} J).FullSubcategory) (m : M.obj) :
    dsimp% ((smoothModulesEquivalence (hJ := hJ) hJr).unitIso.hom.app M).hom m = m :=
  (rfl)

/-- The inverse of the unit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothModulesEquivalence_unitIso_inv_app_hom_apply
    (M : (smoothModules.{w} J).FullSubcategory)
    (m : ((smoothModulesEquivalence (hJ := hJ) hJr).inverse.obj
      ((smoothModulesEquivalence hJr).functor.obj M)).obj) :
    dsimp% ((smoothModulesEquivalence hJr).unitIso.inv.app M).hom m = show M.obj from m :=
  (rfl)

/-- The counit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothModulesEquivalence_counitIso_hom_app_hom_apply :
    letI := limRing (hJ := hJ) hJr
    ∀ (M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory)
      (m : ((smoothModulesEquivalence hJr).functor.obj
        ((smoothModulesEquivalence hJr).inverse.obj M)).obj),
      dsimp% ((smoothModulesEquivalence hJr).counitIso.hom.app M).hom m = show M.obj from m :=
  fun _ _ ↦ (rfl)

/-- The inverse of the counit of the equivalence is the identity on the underlying abelian
group. -/
@[simp]
theorem smoothModulesEquivalence_counitIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr
    ∀ (M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory) (m : M.obj),
      dsimp% ((smoothModulesEquivalence hJr).counitIso.inv.app M).hom m = m :=
  fun _ _ ↦ (rfl)

end TauCeti.ModuleTower
