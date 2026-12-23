/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Hyperfunction.OneDimensional
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Topology.Sheaves.SupportedCohomology.Module
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Leray
import scripts.DocRoles

set_option doc.verso true

/-!
# One-dimensional hyperfunctions as local cohomology of holomorphic functions

Sato defines the hyperfunctions on an open set $`U \subseteq \mathbb{R}` as the local cohomology
$`H^1_U(W, \mathcal{O})` of the sheaf $`\mathcal{O}` of holomorphic functions, for any open
$`W \subseteq \mathbb{C}` in which $`U` is closed. This file compares that definition with the
explicit quotient $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` of
{module}`TauCeti.Analysis.Hyperfunction.OneDimensional`, where
$`W(U) = \mathbb{C} \setminus (\mathbb{R} \setminus U)`.

First, the holomorphic functions on an open $`V \subseteq \mathbb{C}`, encoded as functions on
$`\mathbb{C}` vanishing off $`V` ({name}`TauCeti.Hyperfunction.holomorphicSections`), are identified
with the sections over $`V` of the holomorphic structure sheaf
{lean}`TauCeti.holomorphicStructureSheafModules (modelWithCornersSelf ℂ ℂ) ℂ`,
compatibly with restriction
({forward}`TauCeti.Hyperfunction.holomorphicSectionsEquiv`).

Second, take $`W = W(U)` and the closed set $`\mathbb{R} \subseteq \mathbb{C}`
({name}`TauCeti.Hyperfunction.realAxis`), so that $`W(U) \cap \mathbb{R} = U` and
$`W(U) \setminus \mathbb{R} = \mathbb{C} \setminus \mathbb{R}`. The long exact sequence of supports
$`\mathcal{O}(W(U)) \longrightarrow \mathcal{O}(\mathbb{C} \setminus \mathbb{R}) \longrightarrow H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`
shows that its connecting map induces an injective complex-linear map
$`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U)) \longrightarrow H^1_{\mathbb{R}}(W(U), \mathcal{O})`
({forward}`TauCeti.Hyperfunction.oneDimBoundaryToSupportedModuleH`), whose image is the kernel of
$`H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`. It commutes with
restriction to smaller real open sets.

Third, the first cohomology of $`\mathcal{O}` vanishes on every open subset of $`\mathbb{C}`
({name}`TauCeti.subsingleton_supportedModuleH_top_one_holomorphicStructureSheafModules`, from the
Dolbeault lemma), so this map is an isomorphism
$`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U)) \simeq_{\mathbb{C}} H^1_{\mathbb{R}}(W(U), \mathcal{O})`
of $`\mathbb{C}`-modules ({forward}`TauCeti.Hyperfunction.oneDimBoundaryEquivSupportedModuleH`), and
the presheaf of one-dimensional hyperfunctions is isomorphic to
$`U \mapsto H^1_{\mathbb{R}}(W(U), \mathcal{O})`. By excision the same holds for any open
$`W \subseteq \mathbb{C}` with $`W \cap \mathbb{R} = U` in place of $`W(U)`. Together with the
general isomorphism
$`H^1_{\mathbb{R}}(W, \mathcal{O}) \simeq_{\mathbb{C}} \mathcal{O}(W \setminus \mathbb{R}) / \mathcal{O}(W)`
of $`\mathbb{C}`-modules, which is {name}`CategoryTheory.Sheaf.supportedModuleHOneEquiv` for the
closed set $`\mathbb{R}`, this identifies the one-dimensional hyperfunctions on $`U` with
$`\mathcal{O}(W \setminus \mathbb{R}) / \mathcal{O}(W)` for every such $`W`.

## Main declarations

* {forward}`TauCeti.Hyperfunction.holomorphicSectionsEquiv`: holomorphic functions on $`V` in the
  ambient encoding are the sections of the holomorphic structure sheaf over $`V`;
* {forward}`TauCeti.Hyperfunction.oneDimBoundaryToSupportedModuleH`: the map
  $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U)) \longrightarrow H^1_{\mathbb{R}}(W(U), \mathcal{O})`,
  injective ({forward}`TauCeti.Hyperfunction.oneDimBoundaryToSupportedModuleH_injective`), with
  image the kernel of $`H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`
  ({forward}`TauCeti.Hyperfunction.mem_range_oneDimBoundaryToSupportedModuleH_iff`), and natural in
  $`U`
  ({forward}`TauCeti.Hyperfunction.supportedModuleHPresheaf_map_oneDimBoundaryToSupportedModuleH`);
* {forward}`TauCeti.Hyperfunction.oneDimBoundaryEquivSupportedModuleH`: the isomorphism
  $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U)) \simeq_{\mathbb{C}} H^1_{\mathbb{R}}(W(U), \mathcal{O})`
  of $`\mathbb{C}`-modules, and {forward}`TauCeti.Hyperfunction.oneDimBoundaryPresheafIso`, the
  isomorphism of presheaves on $`\mathbb{R}`;
* {forward}`TauCeti.Hyperfunction.oneDimBoundaryEquivSupportedModuleHOfPreimageEq`: the isomorphism
  $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U)) \simeq_{\mathbb{C}} H^1_{\mathbb{R}}(W, \mathcal{O})`
  of $`\mathbb{C}`-modules for any open $`W \subseteq \mathbb{C}` with $`W \cap \mathbb{R} = U`.

## References

* M. Sato, _Theory of hyperfunctions I_, J. Fac. Sci. Univ. Tokyo Sect. I 8 (1959), 139–193.
* H. Komatsu, _An introduction to the theory of hyperfunctions_, in *Hyperfunctions and
  pseudo-differential equations*, Lecture Notes in Mathematics 287 (1973), 3–40, §1.
* A. Kaneko, _Introduction to hyperfunctions_, Kluwer, 1988, Chapter 1.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Hyperfunction

/-! ### Holomorphic sections as sections of the structure sheaf -/

/-- A holomorphic function on an open $`V \subseteq \mathbb{C}` is complex analytic on the open
submanifold {lean}`V`. -/
theorem contMDiff_subtype_of_mem_holomorphicSections {V : Opens ℂ} {f : ℂ → ℂ}
    (hf : f ∈ holomorphicSections V) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x : V ↦ f x) :=
  (contMDiffOn_iff_contDiffOn.2 (((mem_holomorphicSections_iff.1 hf).1.analyticOnNhd
    V.isOpen).contDiffOn V.isOpen.uniqueDiffOn)).comp_contMDiff contMDiff_subtypeVal
    fun x ↦ x.property

/-- A section of the holomorphic structure sheaf over {lean}`V`, extended by zero off {lean}`V`, is
a holomorphic function on {lean}`V` in the ambient encoding. -/
theorem extend_mem_holomorphicSections {V : Opens ℂ}
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op V)) :
    Subtype.val.extend s 0 ∈ holomorphicSections V := by
  refine mem_holomorphicSections_iff.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h := (holomorphicStructureSheafModules.contMDiff s ⟨z, hz⟩).extend_subtypeVal 0
    exact ((contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)).differentiableWithinAt
  · exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hz (hx ▸ x.property)

/-- The holomorphic functions on an open $`V \subseteq \mathbb{C}`, encoded as functions on
$`\mathbb{C}` vanishing off {lean}`V`, are the sections over {lean}`V` of the holomorphic structure
sheaf of $`\mathbb{C}`. -/
def holomorphicSectionsEquiv (V : Opens ℂ) :
    holomorphicSections V ≃ₗ[ℂ] (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op V) where
  toFun f := holomorphicStructureSheafModules.ofContMDiff _
    (contMDiff_subtype_of_mem_holomorphicSections f.property)
  invFun s := ⟨Subtype.val.extend s 0, extend_mem_holomorphicSections s⟩
  map_add' f g := holomorphicStructureSheafModules.ext fun x ↦ by simp
  map_smul' c f := holomorphicStructureSheafModules.ext fun x ↦ by simp
  left_inv f := Subtype.ext <| funext fun z ↦ by
    by_cases hz : z ∈ V
    · exact (Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩).trans
        (holomorphicStructureSheafModules.ofContMDiff_apply _ _ _)
    · exact (Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hz (hx ▸ x.property)).trans
        ((mem_holomorphicSections_iff.1 f.property).2 z hz).symm
  right_inv s := holomorphicStructureSheafModules.ext fun x ↦
    (holomorphicStructureSheafModules.ofContMDiff_apply _ _ x).trans
      (Subtype.val_injective.extend_apply _ _ x)

@[simp]
theorem holomorphicSectionsEquiv_apply {V : Opens ℂ} (f : holomorphicSections V) (x : V) :
    holomorphicSectionsEquiv V f x = (f : ℂ → ℂ) x :=
  holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

@[simp]
theorem coe_holomorphicSectionsEquiv_symm_apply {V : Opens ℂ}
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op V)) (x : V) :
    ((holomorphicSectionsEquiv V).symm s : ℂ → ℂ) x = s x :=
  Subtype.val_injective.extend_apply _ _ x

/-- A restriction of the section of the structure sheaf attached to a holomorphic function {lean}`f`
takes the values of {lean}`f`. -/
theorem map_holomorphicSectionsEquiv_apply {U V : Opens ℂ} (h : U ≤ V)
    (f : holomorphicSections V) (x : U) :
    (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map (homOfLE h).op
      (holomorphicSectionsEquiv V f) x = (f : ℂ → ℂ) x := by
  rw [holomorphicStructureSheafModules.map_apply, holomorphicSectionsEquiv_apply]

/-- The identification of holomorphic functions with sections of the structure sheaf commutes
with restriction to a smaller open set. -/
theorem holomorphicSectionsEquiv_holomorphicRestrict {U V : Opens ℂ} (h : U ≤ V)
    (f : holomorphicSections V) :
    holomorphicSectionsEquiv U (holomorphicRestrict h f) =
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map (homOfLE h).op
        (holomorphicSectionsEquiv V f) :=
  holomorphicStructureSheafModules.ext fun x ↦ by
    rw [holomorphicSectionsEquiv_apply, map_holomorphicSectionsEquiv_apply,
      coe_holomorphicRestrict, indicator_of_mem x.property]

/-! ### The comparison with local cohomology -/

/-- The holomorphic functions on $`\mathbb{C} \setminus \mathbb{R}`, as sections of the holomorphic
structure sheaf over $`W(U) \setminus \mathbb{R} = \mathbb{C} \setminus \mathbb{R}`. -/
private def nonRealSectionsEquiv (U : Opens ℝ) :
    holomorphicSections nonRealOpen ≃ₗ[ℂ] (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj
      (op (complexNeighborhood U ⊓ realAxis.compl)) :=
  (LinearEquiv.ofEq _ _ (by rw [complexNeighborhood_inf_compl_realAxis])).trans
    (holomorphicSectionsEquiv _)

@[simp]
private theorem nonRealSectionsEquiv_apply (U : Opens ℝ) (f : holomorphicSections nonRealOpen)
    (x : ↥(complexNeighborhood U ⊓ realAxis.compl)) :
    nonRealSectionsEquiv U f x = (f : ℂ → ℂ) x := by
  rw [nonRealSectionsEquiv, LinearEquiv.trans_apply, holomorphicSectionsEquiv_apply,
    LinearEquiv.coe_ofEq_apply]

/-- A restriction of the section over $`W(U) \setminus \mathbb{R}` attached to {lean}`f` takes the
values of {lean}`f`. -/
private theorem map_nonRealSectionsEquiv_apply {U : Opens ℝ} {W : Opens ℂ}
    (h : W ≤ complexNeighborhood U ⊓ realAxis.compl) (f : holomorphicSections nonRealOpen)
    (x : W) :
    (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map (homOfLE h).op
      (nonRealSectionsEquiv U f) x = (f : ℂ → ℂ) x := by
  rw [holomorphicStructureSheafModules.map_apply, nonRealSectionsEquiv_apply]

/-- The connecting map
$`O(\mathbb{C} \setminus \mathbb{R}) \longrightarrow H^1_{\mathbb{R}}(W(U), \mathcal{O})` of the
long exact sequence of supports. -/
private def nonRealToSupportedModuleH (U : Opens ℝ) :
    holomorphicSections nonRealOpen →ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis
        (complexNeighborhood U) 1 :=
  (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ realAxis
    (complexNeighborhood U) ∘ₗ (nonRealSectionsEquiv U).toLinearMap

/-- The kernel of the connecting map consists of the functions extending holomorphically
across {lean}`U`. -/
private theorem ker_nonRealToSupportedModuleH (U : Opens ℝ) :
    LinearMap.ker (nonRealToSupportedModuleH U) = throughReal U := by
  ext f
  rw [LinearMap.mem_ker, nonRealToSupportedModuleH, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
    ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).exact_map_supportedModuleHSectionsδ _ _ _),
    mem_throughReal_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨_, ((holomorphicSectionsEquiv _).symm g).property, fun z hz ↦ ?_⟩
    have hzW : z ∈ complexNeighborhood U ⊓ realAxis.compl := by
      rwa [complexNeighborhood_inf_compl_realAxis]
    -- both sides are the value at `z` of the section over `W(U) ∖ ℝ`
    have := congr($hg ⟨z, hzW⟩)
    rw [holomorphicStructureSheafModules.map_apply, nonRealSectionsEquiv_apply] at this
    exact (coe_holomorphicSectionsEquiv_symm_apply g ⟨z, hzW.1⟩).trans this
  · rintro ⟨g, hg, hgf⟩
    refine ⟨holomorphicSectionsEquiv _ ⟨g, hg⟩, holomorphicStructureSheafModules.ext fun x ↦ ?_⟩
    have hx : (x : ℂ) ∈ nonRealOpen := by
      rw [← complexNeighborhood_inf_compl_realAxis U]
      exact x.property
    rw [map_holomorphicSectionsEquiv_apply, nonRealSectionsEquiv_apply]
    exact hgf hx

/-- The one-dimensional hyperfunctions $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` on an open
$`U \subseteq \mathbb{R}` map to the local cohomology $`H^1_{\mathbb{R}}(W(U), \mathcal{O})` of the
holomorphic structure sheaf, by the connecting map of the long exact sequence of supports
$`\mathcal{O}(W(U)) \longrightarrow \mathcal{O}(\mathbb{C} \setminus \mathbb{R}) \longrightarrow H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`.
-/
def oneDimBoundaryToSupportedModuleH (U : Opens ℝ) :
    OneDimBoundaryQuotient U →ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis
        (complexNeighborhood U) 1 :=
  (throughReal U).liftQ (nonRealToSupportedModuleH U) (ker_nonRealToSupportedModuleH U).ge

/-- The class of a holomorphic function {lean}`f` on $`\mathbb{C} \setminus \mathbb{R}` is the
connecting image of any section of the structure sheaf over
$`W(U) \setminus \mathbb{R} = \mathbb{C} \setminus \mathbb{R}` with the same values as {lean}`f`. -/
theorem oneDimBoundaryToSupportedModuleH_mk_of_forall_apply_eq (U : Opens ℝ)
    (f : holomorphicSections nonRealOpen)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj
      (op (complexNeighborhood U ⊓ realAxis.compl)))
    (hs : ∀ x, s x = (f : ℂ → ℂ) x) :
    oneDimBoundaryToSupportedModuleH U (Submodule.Quotient.mk f) =
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ realAxis
        (complexNeighborhood U) s := by
  rw [oneDimBoundaryToSupportedModuleH, Submodule.liftQ_apply, nonRealToSupportedModuleH,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg _ (holomorphicStructureSheafModules.ext fun x ↦ by
    rw [nonRealSectionsEquiv_apply, hs])

/-- The class of a holomorphic function {lean}`f` on $`\mathbb{C} \setminus \mathbb{R}` is the
connecting image of {lean}`f`, viewed as a section of the structure sheaf over
$`\mathbb{C} \setminus \mathbb{R}` and restricted to
$`W(U) \setminus \mathbb{R} = \mathbb{C} \setminus \mathbb{R}`. -/
@[simp]
theorem oneDimBoundaryToSupportedModuleH_mk (U : Opens ℝ) (f : holomorphicSections nonRealOpen) :
    oneDimBoundaryToSupportedModuleH U (Submodule.Quotient.mk f) =
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ realAxis
        (complexNeighborhood U) ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map
          (homOfLE (complexNeighborhood_inf_compl_realAxis U).le).op
          (holomorphicSectionsEquiv nonRealOpen f)) :=
  oneDimBoundaryToSupportedModuleH_mk_of_forall_apply_eq U f _
    (map_holomorphicSectionsEquiv_apply _ f)

/-- The map from one-dimensional hyperfunctions to local cohomology is injective. -/
theorem oneDimBoundaryToSupportedModuleH_injective (U : Opens ℝ) :
    Function.Injective (oneDimBoundaryToSupportedModuleH U) :=
  LinearMap.ker_eq_bot.1 <|
    (throughReal U).ker_liftQ_eq_bot' _ (ker_nonRealToSupportedModuleH U).symm

/-- The image of the one-dimensional hyperfunctions in $`H^1_{\mathbb{R}}(W(U), \mathcal{O})` is the
kernel of the map $`H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`
forgetting the support, where $`H^1(W(U), \mathcal{O})` is cohomology with supports in the whole
plane. -/
theorem mem_range_oneDimBoundaryToSupportedModuleH_iff (U : Opens ℝ)
    (x : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis
      (complexNeighborhood U) 1) :
    x ∈ LinearMap.range (oneDimBoundaryToSupportedModuleH U) ↔
      ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHPresheafMap
        (le_top : realAxis ≤ ⊤) 1).app (op (complexNeighborhood U)) x = 0 := by
  rw [oneDimBoundaryToSupportedModuleH, Submodule.range_liftQ, nonRealToSupportedModuleH,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.mem_range]
  exact ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ)
    |>.exact_supportedModuleHSectionsδ_supportedModuleHPresheafMap_app _ _ x).symm

/-- The map from one-dimensional hyperfunctions to local cohomology commutes with restriction to
a smaller real open set $`U \le V`. -/
theorem supportedModuleHPresheaf_map_oneDimBoundaryToSupportedModuleH {U V : Opens ℝ}
    (h : U ≤ V) (q : OneDimBoundaryQuotient V) :
    ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHPresheaf realAxis 1).map
        (homOfLE (complexNeighborhood_mono h)).op (oneDimBoundaryToSupportedModuleH V q) =
      oneDimBoundaryToSupportedModuleH U (oneDimBoundaryRestrict h q) := by
  induction q using Submodule.Quotient.induction_on with
  | H f =>
    rw [oneDimBoundaryRestrict_mk,
      oneDimBoundaryToSupportedModuleH_mk_of_forall_apply_eq V f _ (nonRealSectionsEquiv_apply V f),
      CategoryTheory.Sheaf.supportedModuleHPresheaf_map_supportedModuleHSectionsδ,
      oneDimBoundaryToSupportedModuleH_mk_of_forall_apply_eq U f _
        (map_nonRealSectionsEquiv_apply _ f)]

/-! ### One-dimensional hyperfunctions are local cohomology -/

/-- The map from one-dimensional hyperfunctions to local cohomology is surjective: its image is the
kernel of $`H^1_{\mathbb{R}}(W(U), \mathcal{O}) \longrightarrow H^1(W(U), \mathcal{O})`, and
$`H^1(W(U), \mathcal{O}) = 0`. -/
theorem oneDimBoundaryToSupportedModuleH_surjective (U : Opens ℝ) :
    Function.Surjective (oneDimBoundaryToSupportedModuleH U) := fun x ↦
  (mem_range_oneDimBoundaryToSupportedModuleH_iff U x).2
    (Subsingleton.elim (α := (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH ⊤
      (complexNeighborhood U) 1) _ _)

/-- *One-dimensional hyperfunctions are local cohomology.* For an open $`U \subseteq \mathbb{R}`,
the space $`O(\mathbb{C} \setminus \mathbb{R}) / O(W(U))` of one-dimensional hyperfunctions on
{lean}`U` is isomorphic to the local cohomology $`H^1_{\mathbb{R}}(W(U), \mathcal{O})` of the
holomorphic structure sheaf, by the connecting map of the long exact sequence of supports. -/
def oneDimBoundaryEquivSupportedModuleH (U : Opens ℝ) :
    OneDimBoundaryQuotient U ≃ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis
        (complexNeighborhood U) 1 :=
  LinearEquiv.ofBijective (oneDimBoundaryToSupportedModuleH U)
    ⟨oneDimBoundaryToSupportedModuleH_injective U, oneDimBoundaryToSupportedModuleH_surjective U⟩

@[simp]
theorem coe_oneDimBoundaryEquivSupportedModuleH (U : Opens ℝ) :
    ⇑(oneDimBoundaryEquivSupportedModuleH U) = oneDimBoundaryToSupportedModuleH U :=
  (rfl)

/-- The inverse of {name}`oneDimBoundaryEquivSupportedModuleH` undoes
{name}`oneDimBoundaryToSupportedModuleH`, the simp normal form of its forward map. -/
@[simp]
theorem oneDimBoundaryEquivSupportedModuleH_symm_oneDimBoundaryToSupportedModuleH (U : Opens ℝ)
    (q : OneDimBoundaryQuotient U) :
    (oneDimBoundaryEquivSupportedModuleH U).symm (oneDimBoundaryToSupportedModuleH U q) = q :=
  (oneDimBoundaryEquivSupportedModuleH U).symm_apply_apply q

/-- The presheaf of one-dimensional hyperfunctions on $`\mathbb{R}` is isomorphic to the presheaf
$`U \mapsto H^1_{\mathbb{R}}(W(U), \mathcal{O})` of local cohomology of the holomorphic structure
sheaf, with the restriction maps of local cohomology along the inclusions $`W(V) \subseteq W(U)` for
$`V \subseteq U`. -/
def oneDimBoundaryPresheafIso :
    oneDimBoundaryPresheaf ≅ complexNeighborhood_mono.functor.op ⋙
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHPresheaf realAxis 1 :=
  NatIso.ofComponents (fun U ↦ (oneDimBoundaryEquivSupportedModuleH U.unop).toModuleIso)
    fun {U V} f ↦ by
      ext q
      exact (supportedModuleHPresheaf_map_oneDimBoundaryToSupportedModuleH (leOfHom f.unop) q).symm

@[simp↓]
theorem oneDimBoundaryPresheafIso_hom_app_apply (U : (Opens (TopCat.of ℝ))ᵒᵖ)
    (q : OneDimBoundaryQuotient U.unop) :
    oneDimBoundaryPresheafIso.hom.app U q = oneDimBoundaryToSupportedModuleH U.unop q :=
  (rfl)

@[simp↓]
theorem oneDimBoundaryPresheafIso_inv_app_apply (U : (Opens (TopCat.of ℝ))ᵒᵖ)
    (x : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis
      (complexNeighborhood U.unop) 1) :
    oneDimBoundaryPresheafIso.inv.app U x = (oneDimBoundaryEquivSupportedModuleH U.unop).symm x :=
  (rfl)

/-- *The local cohomology of any complex neighbourhood.* For an open $`U \subseteq \mathbb{R}` and
any open $`W \subseteq \mathbb{C}` with $`W \cap \mathbb{R} = U`, the one-dimensional hyperfunctions
on {lean}`U` are isomorphic to the local cohomology $`H^1_{\mathbb{R}}(W, \mathcal{O})`: restrict
from $`W(U)` to $`W \subseteq W(U)`, an isomorphism by excision. -/
def oneDimBoundaryEquivSupportedModuleHOfPreimageEq {U : Opens ℝ} {W : Opens ℂ}
    (hW : ((↑) : ℝ → ℂ) ⁻¹' (W : Set ℂ) = U) :
    OneDimBoundaryQuotient U ≃ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH realAxis W 1 :=
  (oneDimBoundaryEquivSupportedModuleH U).trans
    ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHExcisionEquiv realAxis
      (le_complexNeighborhood_iff.2 hW.subset)
      (complexNeighborhood_le_sup_compl_realAxis_iff.2 hW.symm.subset) 1)

/-- The isomorphism {name}`oneDimBoundaryEquivSupportedModuleHOfPreimageEq` sends the class of a
holomorphic function {lean}`f` on $`\mathbb{C} \setminus \mathbb{R}` to the connecting image of the
restriction of {lean}`f` to $`W \setminus \mathbb{R}`. -/
@[simp]
theorem oneDimBoundaryEquivSupportedModuleHOfPreimageEq_mk {U : Opens ℝ} {W : Opens ℂ}
    (hW : ((↑) : ℝ → ℂ) ⁻¹' (W : Set ℂ) = U) (f : holomorphicSections nonRealOpen) :
    oneDimBoundaryEquivSupportedModuleHOfPreimageEq hW (Submodule.Quotient.mk f) =
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ realAxis W
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map
          (homOfLE (inf_le_right.trans compl_realAxis.le)).op
          (holomorphicSectionsEquiv nonRealOpen f)) := by
  rw [oneDimBoundaryEquivSupportedModuleHOfPreimageEq, LinearEquiv.trans_apply,
    coe_oneDimBoundaryEquivSupportedModuleH,
    oneDimBoundaryToSupportedModuleH_mk_of_forall_apply_eq U f _ (nonRealSectionsEquiv_apply U f),
    CategoryTheory.Sheaf.supportedModuleHExcisionEquiv_apply,
    CategoryTheory.Sheaf.supportedModuleHPresheaf_map_supportedModuleHSectionsδ]
  exact congrArg _ (holomorphicStructureSheafModules.ext fun x ↦ by
    rw [map_nonRealSectionsEquiv_apply, map_holomorphicSectionsEquiv_apply])

/-- The inverse of {name}`oneDimBoundaryEquivSupportedModuleHOfPreimageEq` sends the connecting
image of the restriction to $`W \setminus \mathbb{R}` of a holomorphic function {lean}`f` on
$`\mathbb{C} \setminus \mathbb{R}` back to the class of {lean}`f`. -/
@[simp]
theorem oneDimBoundaryEquivSupportedModuleHOfPreimageEq_symm_supportedModuleHSectionsδ
    {U : Opens ℝ} {W : Opens ℂ} (hW : ((↑) : ℝ → ℂ) ⁻¹' (W : Set ℂ) = U)
    (f : holomorphicSections nonRealOpen) :
    (oneDimBoundaryEquivSupportedModuleHOfPreimageEq hW).symm
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ realAxis W
          ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map
            (homOfLE (inf_le_right.trans compl_realAxis.le)).op
            (holomorphicSectionsEquiv nonRealOpen f))) =
      Submodule.Quotient.mk f :=
  (LinearEquiv.symm_apply_eq _).2 (oneDimBoundaryEquivSupportedModuleHOfPreimageEq_mk hW f).symm

end TauCeti.Hyperfunction
