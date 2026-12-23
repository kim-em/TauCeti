/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.Compactness.SigmaCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# The local Hölder spaces $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`

For an open set $`\Omega` of a real normed space $`E`, this file constructs the space
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)` of maps $`\Omega \to F` that are $`C^{k,\alpha}` near
every compact subset of $`\Omega`, with its compact-exhaustion topology. An element is a function
$`f` on $`\Omega` such that every compact $`K \subseteq \Omega` has an open neighbourhood
$`U \subseteq \Omega` on which $`f` lies in the Banach space $`C^{k,\alpha}(U)` of
{name}`TauCeti.CkHolderSpaceOn`. On a finite-dimensional $`E` these are exactly the functions that
are $`C^k` on $`\Omega` and whose $`k`-th derivative is $`\alpha`-Hölder on every compact subset of
$`\Omega` ({forward}`TauCeti.CkHolderSpaceLoc.ofContDiffOn`,
{forward}`TauCeti.CkHolderSpaceLoc.contDiffOn` and
{forward}`TauCeti.CkHolderSpaceLoc.exists_holderOnWith_iteratedFDeriv`; a real normed space is
locally compact exactly when it is finite dimensional): this is the space written
$`C^{k,\alpha}(\Omega)` in Gilbarg–Trudinger, Section 4.1. For $`\alpha \le 1` it contains every
function of class $`C^{k+1}` on $`\Omega`
({forward}`TauCeti.CkHolderSpaceLoc.exists_eq_of_contDiffOn`), and for every $`\alpha` every
function that is constant near each point of $`\Omega`
({forward}`TauCeti.CkHolderSpaceLoc.exists_eq_of_eventuallyEq`).

The topology is the coarsest one making every restriction map
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega) \to C^{k,\alpha}(U)` continuous, where $`U` runs over the open
sets with compact closure contained in $`\Omega`. Since the $`C^{k,\alpha}(U)` norm is the sum of
the supremum norms over $`U` of the derivatives through order $`k` and the Hölder seminorm over $`U`
of the $`k`-th derivative, this is the locally convex topology of these seminorms on the relatively
compact open subsets of $`\Omega`. When $`E` is finite dimensional, a countable compact exhaustion
of $`\Omega` already generates it, so the space is metrizable; with a Banach codomain it is
complete, hence a Fréchet space. When $`E` is not locally compact, that is infinite dimensional, the
empty set is the only open set with compact closure, so the topology is indiscrete: the construction
is meaningful only for finite-dimensional $`E`.

$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is not the Banach space $`C^{k,\alpha}(\Omega)` of
{name}`TauCeti.CkHolderSpaceOn`, which asks for bounded derivatives and a global Hölder seminorm
over all of $`\Omega`; the latter includes continuously into the former
({forward}`TauCeti.CkHolderSpaceOn.toLocL`). On $`\Omega = (-1, 0) \cup (0, 1)` the sign function
lies in $`C^{0,\alpha}_{\mathrm{loc}}(\Omega)` but not in $`C^{0,\alpha}(\Omega)`, and on $`(0, 1)`
the function $`x \mapsto 1 / x` lies in every $`C^{k,\alpha}_{\mathrm{loc}}` with $`\alpha \le 1`
but is unbounded
({name (scope := "TauCeti.Analysis.Holder.Examples")}`TauCeti.exists_ckHolderSpaceLoc_eq_sign`,
{name (scope := "TauCeti.Analysis.Holder.Examples")}`TauCeti.exists_ckHolderSpaceLoc_eq_inv`). Nor
is $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` a Banach space under some other norm: for $`\alpha \le 1`,
nonempty $`\Omega` in a nontrivial finite-dimensional space and a nontrivial codomain $`F`, no
neighbourhood of zero is bounded
({forward}`TauCeti.CkHolderSpaceLoc.not_exists_isVonNBounded_mem_nhds_zero`), so no norm induces its
topology.

## Main declarations

* {forward_lean}`TauCeti.CkHolderSpaceLoc k α Ω F`: the space
  $`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)` for $`\Omega` an element of
  {name}`TopologicalSpace.Opens` $`E`.
* {forward}`TauCeti.CkHolderSpaceLoc.IsLoc`: the defining property of an element of
  $`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)`.
* {forward}`TauCeti.CkHolderSpaceLoc.mk`: the element defined by a function on $`\Omega` that lies
  in $`C^{k,\alpha}` on an open neighbourhood in $`\Omega` of every compact subset of $`\Omega`.
* {forward}`TauCeti.CkHolderSpaceLoc.exists_ckHolderSpaceOn`: every compact subset of $`\Omega` has
  an open neighbourhood in $`\Omega` on which an element lies in $`C^{k,\alpha}`.
* {forward}`TauCeti.CkHolderSpaceLoc.restrictL`: the continuous linear restriction map to
  $`C^{k,\alpha}(U)` for an open $`U` with compact closure contained in $`\Omega`; these maps define
  the topology ({forward}`TauCeti.CkHolderSpaceLoc.continuous_iff`,
  {forward}`TauCeti.CkHolderSpaceLoc.tendsto_nhds_iff`).
* {forward}`TauCeti.CkHolderSpaceLoc.ofContDiffOn`: on a finite-dimensional space, the element
  defined by a function that is $`C^k` on $`\Omega` with $`k`-th derivative $`\alpha`-Hölder on
  every compact subset of $`\Omega`.
* {forward}`TauCeti.CkHolderSpaceLoc.exists_eq_of_contDiffOn` and
  {forward}`TauCeti.CkHolderSpaceLoc.exists_eq_of_eventuallyEq`: on a finite-dimensional space,
  functions of class $`C^{k+1}` on $`\Omega` (for $`\alpha \le 1`) and functions constant near each
  point of $`\Omega` (for every $`\alpha`) lie in $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`.
* {forward}`TauCeti.CkHolderSpaceLoc.instLocallyConvexSpace`,
  {forward}`TauCeti.CkHolderSpaceLoc.instT2Space`,
  {forward}`TauCeti.CkHolderSpaceLoc.instCompleteSpace` and
  {forward}`TauCeti.CkHolderSpaceLoc.instMetrizableSpace`: together with the topological vector
  space structure, these make $`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)` a Fréchet space when $`E` is
  finite dimensional and $`F` is complete.
* {forward}`TauCeti.CkHolderSpaceLoc.not_exists_isVonNBounded_mem_nhds_zero`: for $`\alpha \le 1`,
  nonempty $`\Omega`, $`E` nontrivial and finite dimensional, and $`F` nontrivial,
  $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` has no bounded neighbourhood of zero, so it is not
  normable.
* {forward}`TauCeti.CkHolderSpaceOn.toLocL`: the continuous inclusion
  $`C^{k,\alpha}(\Omega) \to C^{k,\alpha}_{\mathrm{loc}}(\Omega)`.

## Implementation notes

The topology, the uniform structure, the topological vector space and local convexity instances,
{forward}`TauCeti.CkHolderSpaceLoc.continuous_iff` and the completeness argument through the uniform
embedding into the product of the spaces $`C^{k,\alpha}(U)` follow Mathlib's
{name (scope := "Mathlib.Analysis.Distribution.ContDiffMapSupportedIn")}`ContDiffMapSupportedIn`
({module -checked}`Mathlib.Analysis.Distribution.ContDiffMapSupportedIn`).

## References

D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
Section 4.1.
-/

public section

noncomputable section

namespace TauCeti

open TopologicalSpace Filter Set
open scoped NNReal Topology Uniformity

universe u v

variable (k : ℕ) (α : ℝ≥0) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Ω : Opens E) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Ω F} in
/-- The defining property of an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)`: every compact
subset of {lean}`Ω` has an open neighbourhood $`U \subseteq \Omega` on which {lean}`f` agrees with
an element of $`C^{k,\alpha}(U, F)`. -/
@[expose] def CkHolderSpaceLoc.IsLoc (f : Ω → F) : Prop :=
  ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ U : Opens E, K ⊆ U ∧
    ∃ hU : U ≤ Ω, ∃ g : CkHolderSpaceOn k α U F, ∀ x : U, g x = f ⟨x, hU x.property⟩

/-- The space $`C^{k,\alpha}_{\mathrm{loc}}(\Omega, F)` of maps $`f : \Omega \to F` such that every
compact subset of {lean}`Ω` has an open neighbourhood $`U \subseteq \Omega` on which $`f` lies in
$`C^{k,\alpha}(U, F)`. Its topology is the coarsest one making the restrictions to the open sets
with compact closure in {lean}`Ω` continuous into $`C^{k,\alpha}(U, F)`. When {lean}`E` is not
locally compact, that is infinite dimensional, the only such open set is empty and the topology is
indiscrete, so the construction is meaningful only for finite-dimensional {lean}`E`. -/
-- The module system requires exposure while the declarations below construct and project through
-- this submodule alias. The `irreducible` attribute after the basic API restores the abstraction
-- boundary.
@[expose] def CkHolderSpaceLoc : Type _ :=
  ({ carrier := {f : Ω → F | CkHolderSpaceLoc.IsLoc k α f}
     zero_mem' := fun K hKΩ _ ↦ ⟨Ω, hKΩ, le_rfl, 0, fun x ↦ by simp⟩
     add_mem' := fun {f₁ f₂} h₁ h₂ K hKΩ hK ↦ by
       obtain ⟨U₁, hK₁, hU₁, g₁, hg₁⟩ := h₁ K hKΩ hK
       obtain ⟨U₂, hK₂, hU₂, g₂, hg₂⟩ := h₂ K hKΩ hK
       refine ⟨U₁ ⊓ U₂, by simpa using subset_inter hK₁ hK₂, inf_le_left.trans hU₁,
         CkHolderSpaceOn.restrictL inf_le_left g₁ + CkHolderSpaceOn.restrictL inf_le_right g₂,
         fun x ↦ ?_⟩
       simp [hg₁, hg₂]
     smul_mem' := fun c {f} h K hKΩ hK ↦ by
       obtain ⟨U, hKU, hU, g, hg⟩ := h K hKΩ hK
       exact ⟨U, hKU, hU, c • g, fun x ↦ by simp [hg]⟩ } : Submodule ℝ (Ω → F))

namespace CkHolderSpaceLoc

variable {k α Ω F}

/-- Elements are the functions with the defining property. This is the identity map. -/
private def equivSubtype : CkHolderSpaceLoc k α Ω F ≃ {f : Ω → F // IsLoc k α f} :=
  Equiv.refl _

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is an additive group under pointwise addition. -/
instance instAddCommGroup : AddCommGroup (CkHolderSpaceLoc k α Ω F) := by
  unfold CkHolderSpaceLoc
  infer_instance

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is a real vector space under pointwise operations. -/
instance instModule : Module ℝ (CkHolderSpaceLoc k α Ω F) := by
  unfold CkHolderSpaceLoc
  infer_instance

/-- The underlying function on {lean}`Ω` of an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`.
Use the coercion {lean}`⇑f` instead. -/
def toFun (f : CkHolderSpaceLoc k α Ω F) : Ω → F :=
  (equivSubtype f).val

/-- An element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is determined by its values on {lean}`Ω`.
-/
theorem toFun_injective :
    Function.Injective (toFun (k := k) (α := α) (Ω := Ω) (F := F)) :=
  fun _ _ h ↦ equivSubtype.injective (Subtype.ext h)

/-- An element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is coerced to its underlying function on
{lean}`Ω`. -/
instance instFunLike : FunLike (CkHolderSpaceLoc k α Ω F) Ω F where
  coe := toFun
  coe_injective := toFun_injective

/-- {lean}`CkHolderSpaceLoc.toFun f` is equal to the coercion {lean}`⇑f` of {lean}`f` to a function.
-/
@[simp]
theorem toFun_eq_coe (f : CkHolderSpaceLoc k α Ω F) : f.toFun = ⇑f :=
  (rfl)

/-- Two elements of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` are equal when their underlying functions
agree on {lean}`Ω`.
-/
@[ext]
theorem ext {f g : CkHolderSpaceLoc k α Ω F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The zero element is the zero function. -/
@[simp]
theorem coe_zero : ⇑(0 : CkHolderSpaceLoc k α Ω F) = 0 :=
  (rfl)

/-- Addition is pointwise. -/
@[simp]
theorem coe_add (f g : CkHolderSpaceLoc k α Ω F) : ⇑(f + g) = f + g :=
  (rfl)

/-- Scalar multiplication is pointwise. -/
@[simp]
theorem coe_smul (c : ℝ) (f : CkHolderSpaceLoc k α Ω F) : ⇑(c • f) = c • ⇑f :=
  (rfl)

attribute [irreducible] instAddCommGroup instModule _root_.TauCeti.CkHolderSpaceLoc

/-- Every compact subset of {lean}`Ω` has an open neighbourhood $`U \subseteq \Omega` on which an
element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` agrees with an element of $`C^{k,\alpha}(U)`. -/
theorem exists_ckHolderSpaceOn (f : CkHolderSpaceLoc k α Ω F) {K : Set E}
    (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ U : Opens E, K ⊆ U ∧ ∃ hU : U ≤ Ω, ∃ g : CkHolderSpaceOn k α U F,
      ∀ x : U, g x = f ⟨x, hU x.property⟩ :=
  (equivSubtype f).property K hKΩ hK

/-- The element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` defined by a function {lean}`f` on
{lean}`Ω` such that every compact subset of {lean}`Ω` has an open neighbourhood
$`U \subseteq \Omega` on which {lean}`f` agrees with an element of $`C^{k,\alpha}(U)`. -/
def mk (f : Ω → F) (hf : IsLoc k α f) : CkHolderSpaceLoc k α Ω F :=
  equivSubtype.symm ⟨f, hf⟩

/-- The underlying function of {lean}`mk f hf` is {lean}`f`. -/
@[simp]
theorem mk_apply (f : Ω → F) (hf : IsLoc k α f) (x : Ω) :
    mk f hf x = f x :=
  (rfl)

/-- On an open set whose closure is compact and contained in {lean}`Ω`, an element of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` agrees with an element of $`C^{k,\alpha}(U)`. -/
private theorem exists_restrict (f : CkHolderSpaceLoc k α Ω F) {U : Opens E}
    (hU : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ g : CkHolderSpaceOn k α U F, ∀ x : U, g x = f ⟨x, hUΩ (subset_closure x.property)⟩ := by
  obtain ⟨V, hUV, hV, g, hg⟩ := f.exists_ckHolderSpaceOn hUΩ hU
  have hUV' : U ≤ V := fun x hx ↦ hUV (subset_closure hx)
  exact ⟨CkHolderSpaceOn.restrictL hUV' g, fun x ↦ by simp [hg]⟩

/-- The restriction of an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` to an open set with
compact closure in {lean}`Ω`, as a function to $`C^{k,\alpha}(U)`. -/
private def restrictFun (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceLoc k α Ω F) : CkHolderSpaceOn k α U F :=
  (f.exists_restrict hU hUΩ).choose

/-- The restriction to {lean}`U` has the same values on {lean}`U`. -/
@[simp]
private theorem restrictFun_apply (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceLoc k α Ω F) (x : U) :
    restrictFun U hU hUΩ f x = f ⟨x, hUΩ (subset_closure x.property)⟩ :=
  (f.exists_restrict hU hUΩ).choose_spec x

/-- The restriction of an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` to an open set with
compact closure in {lean}`Ω`, as a linear map to $`C^{k,\alpha}(U)`. Use its continuous version
{forward}`CkHolderSpaceLoc.restrictL` instead; this linear map only defines the topology. -/
def restrictLM (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) : CkHolderSpaceLoc k α Ω F →ₗ[ℝ] CkHolderSpaceOn k α U F where
  toFun := restrictFun U hU hUΩ
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

/-- The linear restriction to {lean}`U` has the same values on {lean}`U`. -/
private theorem restrictLM_apply (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceLoc k α Ω F) (x : U) :
    restrictLM U hU hUΩ f x = f ⟨x, hUΩ (subset_closure x.property)⟩ :=
  restrictFun_apply U hU hUΩ f x

variable (Ω) in
/-- The open sets whose closure is compact and contained in {lean}`Ω`; they index the restriction
maps defining the topology. -/
private abbrev Idx : Type u :=
  {U : Opens E // IsCompact (closure (U : Set E)) ∧ closure (U : Set E) ⊆ Ω}

/-- The restriction to an index set. -/
private abbrev res (i : Idx Ω) : CkHolderSpaceLoc k α Ω F →ₗ[ℝ] CkHolderSpaceOn k α i.val F :=
  restrictLM i.val i.property.1 i.property.2

/-- The compact-exhaustion topology: the coarsest topology making every restriction to an open
set with compact closure in {lean}`Ω` continuous into $`C^{k,\alpha}(U)`. -/
-- The index type is spelled out here and in `instUniformSpace` rather than written as `Idx Ω`, and
-- the maps as `restrictLM` rather than `res`, because a public instance body cannot mention the
-- private abbreviations `Idx` and `res`.
instance instTopologicalSpace : TopologicalSpace (CkHolderSpaceLoc k α Ω F) :=
  ⨅ i : {U : Opens E // IsCompact (closure (U : Set E)) ∧ closure (U : Set E) ⊆ Ω},
    induced (restrictLM i.val i.property.1 i.property.2) inferInstance

/-- The uniform structure of the compact-exhaustion topology. -/
instance instUniformSpace : UniformSpace (CkHolderSpaceLoc k α Ω F) := .replaceTopology
  (⨅ i : {U : Opens E // IsCompact (closure (U : Set E)) ∧ closure (U : Set E) ⊆ Ω},
    UniformSpace.comap (restrictLM i.val i.property.1 i.property.2) inferInstance)
  UniformSpace.toTopologicalSpace_iInf.symm

/-- The uniform structure is the infimum of those pulled back along the restrictions. -/
private theorem uniformSpace_eq_iInf :
    (instUniformSpace : UniformSpace (CkHolderSpaceLoc k α Ω F)) =
      ⨅ i : Idx Ω, UniformSpace.comap (res i) inferInstance :=
  UniformSpace.replaceTopology_eq _ UniformSpace.toTopologicalSpace_iInf.symm

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (CkHolderSpaceLoc k α Ω F) :=
  isTopologicalAddGroup_iInf fun _ ↦ isTopologicalAddGroup_induced _

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (CkHolderSpaceLoc k α Ω F) := by
  rw [uniformSpace_eq_iInf]
  exact isUniformAddGroup_iInf fun _ ↦ IsUniformAddGroup.comap _

/-- Scalar multiplication on $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ (CkHolderSpaceLoc k α Ω F) :=
  continuousSMul_iInf fun i ↦ continuousSMul_induced
    (restrictLM (k := k) (α := α) (F := F) i.val i.property.1 i.property.2)

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is locally convex: its topology is induced by the
restriction maps to the normed spaces $`C^{k,\alpha}(U)`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (CkHolderSpaceLoc k α Ω F) :=
  LocallyConvexSpace.iInf fun _ ↦ LocallyConvexSpace.induced _

/-- Restriction of an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` to an open set {lean}`U`
whose closure is compact and contained in {lean}`Ω`, as a continuous linear map to
$`C^{k,\alpha}(U)`. -/
def restrictL (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) : CkHolderSpaceLoc k α Ω F →L[ℝ] CkHolderSpaceOn k α U F where
  toLinearMap := restrictLM U hU hUΩ
  cont := continuous_iInf_dom (i := ⟨U, ⟨hU, hUΩ⟩⟩) continuous_induced_dom

/-- The restriction to {lean}`U` has the same values on {lean}`U`. -/
@[simp]
theorem restrictL_apply (U : Opens E) (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceLoc k α Ω F) (x : U) :
    restrictL U hU hUΩ f x = f ⟨x, hUΩ (subset_closure x.property)⟩ :=
  restrictLM_apply U hU hUΩ f x

/-- Restricting to {lean}`U` and then to a smaller {lean}`V` is restricting to {lean}`V`. -/
@[simp]
theorem restrictL_restrictL {U V : Opens E} (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (h : V ≤ U) (f : CkHolderSpaceLoc k α Ω F) :
    CkHolderSpaceOn.restrictL h (restrictL U hU hUΩ f) =
      restrictL V (hU.of_isClosed_subset isClosed_closure (closure_mono h))
        ((closure_mono h).trans hUΩ) f := by
  ext x
  simp

/-- The universal property of the topology of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`: a map into it
is continuous if and only if its restrictions to the open sets with compact closure in {lean}`Ω` are
continuous into $`C^{k,\alpha}(U)`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] (φ : X → CkHolderSpaceLoc k α Ω F) :
    Continuous φ ↔ ∀ (U : Opens E) (hU : IsCompact (closure (U : Set E)))
      (hUΩ : closure (U : Set E) ⊆ Ω), Continuous (restrictL U hU hUΩ ∘ φ) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Subtype.forall]
  exact ⟨fun h U hU hUΩ ↦ h U ⟨hU, hUΩ⟩, fun h U hU ↦ h U hU.1 hU.2⟩

/-- Convergence in $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is convergence in $`C^{k,\alpha}(U)` of
the restrictions to every open set $`U` with compact closure in {lean}`Ω`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {φ : ι → CkHolderSpaceLoc k α Ω F}
    {f : CkHolderSpaceLoc k α Ω F} :
    Tendsto φ l (𝓝 f) ↔ ∀ (U : Opens E) (hU : IsCompact (closure (U : Set E)))
      (hUΩ : closure (U : Set E) ⊆ Ω),
        Tendsto (restrictL U hU hUΩ ∘ φ) l (𝓝 (restrictL U hU hUΩ f)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Subtype.forall]
  exact ⟨fun h U hU hUΩ ↦ h U ⟨hU, hUΩ⟩, fun h U hU ↦ h U hU.1 hU.2⟩

/-- A function on the whole space that agrees with an element of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` on {lean}`Ω` is $`C^k` on {lean}`Ω`. -/
theorem contDiffOn (f : CkHolderSpaceLoc k α Ω F) {g : E → F} (hg : ∀ x : Ω, g x = f x) :
    ContDiffOn ℝ k g Ω := by
  refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
  obtain ⟨U, hxU, hU, g', hg'⟩ :=
    f.exists_ckHolderSpaceOn (singleton_subset_iff.2 hx) isCompact_singleton
  exact ⟨U, U.isOpen, singleton_subset_iff.1 hxU,
    (g'.contDiffOn fun y ↦ (hg ⟨y, hU y.property⟩).trans (hg' y).symm).mono inter_subset_right⟩

/-- The {lean}`k`-th iterated derivative of a function on the whole space that agrees with an
element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` on {lean}`Ω` is {lean}`α`-Hölder on every compact
subset of {lean}`Ω`.
-/
theorem exists_holderOnWith_iteratedFDeriv (f : CkHolderSpaceLoc k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) {K : Set E} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ C, HolderOnWith C α (iteratedFDeriv ℝ k g) K := by
  obtain ⟨U, hKU, hU, g', hg'⟩ := f.exists_ckHolderSpaceOn hKΩ hK
  exact ⟨_, (g'.holderOnWith_iteratedFDeriv fun y ↦ (hg ⟨y, hU y.property⟩).trans
      (hg' y).symm).mono hKU⟩

omit [NormedSpace ℝ E] in
variable (Ω) in
/-- In a locally compact space, every compact subset of {lean}`Ω` lies in an open set whose closure
is compact and contained in {lean}`Ω`. -/
private theorem exists_idx_superset [LocallyCompactSpace E] {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ i : Idx Ω, K ⊆ i.val := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  exact ⟨⟨⟨V, hVo⟩, hVc, hVΩ⟩, hKV⟩

omit [NormedSpace ℝ E] in
/-- In a locally compact space, every point of {lean}`Ω` lies in an open set whose closure is
compact and contained in {lean}`Ω`. -/
private theorem exists_idx_mem [LocallyCompactSpace E] {x : E} (hx : x ∈ Ω) :
    ∃ i : Idx Ω, x ∈ i.val := by
  obtain ⟨i, hi⟩ := exists_idx_superset Ω isCompact_singleton (singleton_subset_iff.2 hx)
  exact ⟨i, singleton_subset_iff.1 hi⟩

/-- On a locally compact, that is finite-dimensional, space, the element of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` defined by a function on the whole space that is $`C^k` on
{lean}`Ω` and whose {lean}`k`-th iterated derivative is {lean}`α`-Hölder on every compact subset of
{lean}`Ω`. Local compactness of {lean}`E` is what makes every compact subset of {lean}`Ω` lie in an
open set with compact closure in {lean}`Ω`, on which the derivatives through order {lean}`k` are
bounded. -/
def ofContDiffOn [LocallyCompactSpace E] (g : E → F) (hg : ContDiffOn ℝ k g Ω)
    (hH : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ C, HolderOnWith C α (iteratedFDeriv ℝ k g) K) :
    CkHolderSpaceLoc k α Ω F :=
  mk (fun x ↦ g x) fun K hKΩ hK ↦ by
    obtain ⟨⟨U, hUc, hUΩ⟩, hKU⟩ := exists_idx_superset Ω hK hKΩ
    obtain ⟨C, hC⟩ := hH _ hUΩ hUc
    have hUΩ' : (U : Set E) ⊆ Ω := subset_closure.trans hUΩ
    refine ⟨U, hKU, hUΩ', CkHolderSpaceOn.ofContDiffOn g (hg.mono hUΩ') (fun i hi ↦ ?_)
      ⟨C, (hC.mono subset_closure).holderWith⟩,
      fun x ↦ CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ x⟩
    have hcont : ContinuousOn (iteratedFDeriv ℝ i g) Ω :=
      ContinuousOn.continuousOn_iteratedFDeriv hg Ω.isOpen (by exact_mod_cast hi)
    obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn (hcont.mono hUΩ)
    exact ⟨M, fun x ↦ hM x (subset_closure x.property)⟩

/-- The underlying function of {lean}`ofContDiffOn g` is the restriction of {lean}`g` to {lean}`Ω`.
-/
@[simp]
theorem ofContDiffOn_apply [LocallyCompactSpace E] (g : E → F) (hg : ContDiffOn ℝ k g Ω)
    (hH : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ C, HolderOnWith C α (iteratedFDeriv ℝ k g) K)
    (x : Ω) : ofContDiffOn g hg hH x = g x :=
  (rfl)

/-- On a locally compact, that is finite-dimensional, space, a function on the whole space agrees on
{lean}`Ω` with an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` exactly when it is $`C^k` on
{lean}`Ω` and its {lean}`k`-th iterated derivative is {lean}`α`-Hölder on every compact subset of
{lean}`Ω`. -/
theorem exists_eq_iff [LocallyCompactSpace E] {g : E → F} :
    (∃ f : CkHolderSpaceLoc k α Ω F, ∀ x : Ω, g x = f x) ↔ ContDiffOn ℝ k g Ω ∧
      ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ C, HolderOnWith C α (iteratedFDeriv ℝ k g) K :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.contDiffOn hf, fun _ hKΩ hK ↦ f.exists_holderOnWith_iteratedFDeriv hf hKΩ hK⟩,
    fun ⟨hg, hH⟩ ↦ ⟨ofContDiffOn g hg hH, fun x ↦ (ofContDiffOn_apply g hg hH x).symm⟩⟩

/-- On a locally compact, that is finite-dimensional, space and for $`\alpha \le 1`, a function of
class $`C^{k+1}` on {lean}`Ω` agrees on {lean}`Ω` with an element of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`. The bound $`\alpha \le 1` is needed: for $`\alpha > 1` a
{lean}`k`-th derivative that is {lean}`α`-Hölder near each point is locally constant. -/
theorem exists_eq_of_contDiffOn [LocallyCompactSpace E] (hα : α ≤ 1) {g : E → F}
    (hg : ContDiffOn ℝ (k + 1) g Ω) : ∃ f : CkHolderSpaceLoc k α Ω F, ∀ x : Ω, g x = f x :=
  exists_eq_iff.2 ⟨hg.of_le (by exact_mod_cast k.le_succ),
    fun _ hKΩ hK ↦ hg.exists_holderOnWith_iteratedFDeriv Ω.isOpen hα hK hKΩ⟩

/-- On a locally compact, that is finite-dimensional, space, a function that is constant near each
point of {lean}`Ω` agrees on {lean}`Ω` with an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` for
every order {lean}`k` and every exponent {lean}`α`. Such a function need not be globally Hölder on
{lean}`Ω`: the sign function on $`(-1, 0) \cup (0, 1)` is not. -/
theorem exists_eq_of_eventuallyEq [LocallyCompactSpace E] {g : E → F}
    (hg : ∀ x ∈ Ω, g =ᶠ[𝓝 x] fun _ ↦ g x) :
    ∃ f : CkHolderSpaceLoc k α Ω F, ∀ x : Ω, g x = f x := by
  refine exists_eq_iff.2 ⟨fun x hx ↦
    (contDiffAt_const.congr_of_eventuallyEq (hg x hx)).contDiffWithinAt,
    fun K hKΩ hK ↦ hK.exists_holderOnWith_of_eventuallyEq (fun x hx ↦ ?_) α⟩
  -- Near `x`, the `k`-th derivative of `g` is that of a constant map, which is itself constant.
  have h := (hg x (hKΩ hx)).iteratedFDeriv ℝ k
  have hc (y : E) :
      iteratedFDeriv ℝ k (fun _ : E ↦ g x) y = iteratedFDeriv ℝ k (fun _ : E ↦ g x) x :=
    dist_le_zero.1 (by simpa using (holderWith_iteratedFDeriv_const k 1 (g x)).dist_le y x)
  exact h.trans (Eventually.of_forall fun y ↦ (hc y).trans h.eq_of_nhds.symm)

/-- On a locally compact space, $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is Hausdorff: the
restrictions to the open sets with compact closure in {lean}`Ω` separate points. -/
instance instT2Space [LocallyCompactSpace E] : T2Space (CkHolderSpaceLoc k α Ω F) := by
  refine T2Space.of_injective_continuous
    (f := fun f (i : Idx Ω) ↦ restrictL i.val i.property.1 i.property.2 f)
    (fun f g h ↦ ext fun x ↦ ?_) (continuous_pi fun i ↦ (restrictL _ _ _).continuous)
  obtain ⟨i, hi⟩ := exists_idx_mem x.property
  simpa using DFunLike.congr_fun (congr_fun h i) ⟨x, hi⟩

/-- Restricting to a smaller index factors through the restriction to the larger one. -/
private theorem res_eq_comp {i j : Idx Ω} (h : i.val ≤ j.val) :
    (res i : CkHolderSpaceLoc k α Ω F → CkHolderSpaceOn k α i.val F) =
      CkHolderSpaceOn.restrictL h ∘ res j :=
  funext fun f ↦ (restrictL_restrictL j.property.1 j.property.2 h f).symm

/-- The family of all restrictions is a uniform inducing map into the product of the spaces
$`C^{k,\alpha}(U)`. -/
private theorem isUniformInducing_pi_res :
    IsUniformInducing (fun f (i : Idx Ω) ↦ res (k := k) (α := α) (F := F) i f) := by
  simp_rw [isUniformInducing_iff_uniformSpace, uniformSpace_eq_iInf, Pi.uniformSpace_eq,
    UniformSpace.comap_iInf, ← UniformSpace.comap_comap]
  -- `Idx Ω` and `res i` are the index type and the restriction used to define `instUniformSpace`,
  -- and evaluating the family of restrictions at `i` is `res i` by beta reduction.
  rfl

omit [NormedSpace ℝ E] in
/-- The intersection of two open sets with compact closure in {lean}`Ω` is another one. -/
private theorem Idx.exists_coe_eq_inter (i j : Idx Ω) :
    ∃ m : Idx Ω, (m.val : Set E) = (i.val : Set E) ∩ j.val :=
  ⟨⟨i.val ⊓ j.val, i.property.1.of_isClosed_subset isClosed_closure
      (closure_mono inter_subset_left),
    (closure_mono inter_subset_left).trans i.property.2⟩, rfl⟩

/-- A family of elements of the spaces $`C^{k,\alpha}(U)` that is compatible under restriction comes
from an element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`, when {lean}`E` is locally compact. -/
private theorem range_pi_res [LocallyCompactSpace E] :
    range (fun f (i : Idx Ω) ↦ res (k := k) (α := α) (F := F) i f) =
      {G | ∀ (i j : Idx Ω) (h : i.val ≤ j.val), CkHolderSpaceOn.restrictL h (G j) = G i} := by
  ext G
  constructor
  · rintro ⟨f, rfl⟩ i j h
    ext x
    simp [restrictLM_apply]
  · intro hG
    have key : ∀ (i j : Idx Ω) (x : E) (hi : x ∈ i.val) (hj : x ∈ j.val),
        G i ⟨x, hi⟩ = G j ⟨x, hj⟩ := fun i j x hi hj ↦ by
      obtain ⟨m, hm⟩ := Idx.exists_coe_eq_inter i j
      have hmi : m.val ≤ i.val := by rw [← SetLike.coe_subset_coe, hm]; exact inter_subset_left
      have hmj : m.val ≤ j.val := by rw [← SetLike.coe_subset_coe, hm]; exact inter_subset_right
      have hxm : x ∈ (m.val : Set E) := by rw [hm]; exact ⟨hi, hj⟩
      have h₁ := DFunLike.congr_fun (hG m i hmi) ⟨x, hxm⟩
      have h₂ := DFunLike.congr_fun (hG m j hmj) ⟨x, hxm⟩
      rw [CkHolderSpaceOn.restrictL_apply] at h₁ h₂
      exact h₁.trans h₂.symm
    choose idx hidx using fun x : Ω ↦ exists_idx_mem x.property
    refine ⟨mk (fun x ↦ G (idx x) ⟨x, hidx x⟩) fun K hKΩ hK ↦ ?_, ?_⟩
    · obtain ⟨j, hKj⟩ := exists_idx_superset Ω hK hKΩ
      exact ⟨j.val, hKj, subset_closure.trans j.property.2, G j, fun y ↦ key _ _ _ _ _⟩
    · funext i
      ext y
      rw [restrictLM_apply]
      exact key _ _ _ _ _

/-- On a locally compact space and with a Banach codomain, $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is
complete. -/
instance instCompleteSpace [LocallyCompactSpace E] [CompleteSpace F] :
    CompleteSpace (CkHolderSpaceLoc k α Ω F) := by
  rw [completeSpace_iff_isComplete_range isUniformInducing_pi_res, range_pi_res]
  refine IsClosed.isComplete ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((CkHolderSpaceOn.restrictL h).continuous.comp (continuous_apply j))
      (continuous_apply i)

/-- On a locally compact space, the restrictions to a countable family of open sets with compact
closure in {lean}`Ω`, cofinal among all of them, already generate the uniformity of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`; so the uniformity is countably generated. -/
private theorem isCountablyGenerated_uniformity [LocallyCompactSpace E] :
    IsCountablyGenerated (𝓤 (CkHolderSpaceLoc k α Ω F)) := by
  have : ProperSpace E := ProperSpace.of_locallyCompactSpace ℝ
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨L, hLc, hLΩ, -, hL⟩ :=
    Ω.isOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  choose V hV using fun m ↦ exists_idx_superset Ω (hLc m) (hLΩ m)
  have hcof : ∀ i : Idx Ω, ∃ m, i.val ≤ (V m).val := fun i ↦ by
    obtain ⟨m, hm⟩ := hL _ i.property.1 i.property.2
    exact ⟨m, fun x hx ↦ hV m (hm (subset_closure hx))⟩
  let A : Idx Ω → Filter (CkHolderSpaceLoc k α Ω F × CkHolderSpaceLoc k α Ω F) := fun i ↦
    comap (Prod.map (res i) (res i)) (𝓤 (CkHolderSpaceOn k α i.val F))
  have hU : 𝓤 (CkHolderSpaceLoc k α Ω F) = ⨅ i, A i := by
    rw [congrArg (@uniformity _) uniformSpace_eq_iInf, iInf_uniformity]
    simp only [uniformity_comap, A]
  have hA : ⨅ i, A i = ⨅ m, A (V m) := by
    refine le_antisymm (le_iInf fun m ↦ iInf_le _ _) (le_iInf fun i ↦ ?_)
    obtain ⟨m, hm⟩ := hcof i
    refine iInf_le_of_le m ?_
    simp only [A, res_eq_comp hm]
    rw [← Prod.map_comp_map, ← comap_comap]
    exact comap_mono (CkHolderSpaceOn.restrictL hm).uniformContinuous.le_comap
  rw [hU, hA]
  infer_instance

/-- On a locally compact space, $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is metrizable: a countable
compact exhaustion of {lean}`Ω` generates its topology. With a Banach codomain it is therefore a
Fréchet space. -/
instance instMetrizableSpace [LocallyCompactSpace E] :
    MetrizableSpace (CkHolderSpaceLoc k α Ω F) :=
  haveI := isCountablyGenerated_uniformity (k := k) (α := α) (Ω := Ω) (F := F)
  UniformSpace.metrizableSpace

omit [NormedSpace ℝ E] in
/-- Two open sets with compact closure in {lean}`Ω` lie in a third one, their union. -/
private theorem Idx.exists_le_and_le (i j : Idx Ω) : ∃ m : Idx Ω, i.val ≤ m.val ∧ j.val ≤ m.val :=
  ⟨⟨i.val ⊔ j.val, by simpa [closure_union] using i.property.1.union j.property.1,
    by simpa [closure_union] using union_subset i.property.2 j.property.2⟩,
    le_sup_left, le_sup_right⟩

/-- In a nontrivial space, a nonempty open set {lean}`Ω` is never covered by the closure of an open
set with compact closure in {lean}`Ω`: otherwise {lean}`Ω` would be clopen, hence the whole space,
hence compact. -/
private theorem exists_mem_notMem_closure [Nontrivial E] (hΩ : (Ω : Set E).Nonempty)
    (i : Idx Ω) : ∃ x ∈ (Ω : Set E), x ∉ closure (i.val : Set E) := by
  by_contra! h
  have heq : (Ω : Set E) = closure (i.val : Set E) := subset_antisymm h i.property.2
  have hclosed : IsClosed (Ω : Set E) := by
    rw [heq]
    exact isClosed_closure
  have huniv : (Ω : Set E) = univ := IsClopen.eq_univ ⟨hclosed, Ω.isOpen⟩ hΩ
  have hcompact : IsCompact (univ : Set E) := by
    rw [← huniv, heq]
    exact i.property.1
  exact noncompact_univ E hcompact

/-- Every neighbourhood of zero in $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` contains the preimage of a
neighbourhood of zero under a single restriction: the restrictions form a directed family. -/
private theorem exists_res_preimage_subset {s : Set (CkHolderSpaceLoc k α Ω F)}
    (hs : s ∈ 𝓝 0) : ∃ i : Idx Ω, ∃ t ∈ 𝓝 (0 : CkHolderSpaceOn k α i.val F), res i ⁻¹' t ⊆ s := by
  have hdir : Directed (· ≥ ·)
      fun i : Idx Ω ↦ comap (res (k := k) (α := α) (F := F) i) (𝓝 0) := fun i j ↦ by
    obtain ⟨m, him, hjm⟩ := Idx.exists_le_and_le i j
    have key {i : Idx Ω} (h : i.val ≤ m.val) :
        comap (res (k := k) (α := α) (F := F) m) (𝓝 0) ≤ comap (res i) (𝓝 0) := by
      rw [res_eq_comp h, ← comap_comap]
      exact comap_mono ((CkHolderSpaceOn.restrictL h).continuous.tendsto' 0 0
        (map_zero _)).le_comap
    exact ⟨m, key him, key hjm⟩
  have hne : Nonempty (Idx Ω) := ⟨⟨⊥, by simp, by simp⟩⟩
  rw [nhds_iInf] at hs
  simp only [nhds_induced, map_zero] at hs
  obtain ⟨i, hi⟩ := (mem_iInf_of_directed hdir s).1 hs
  exact ⟨i, mem_comap.1 hi⟩

/-- A bump function: for $`x \in \Omega` outside the closure of an open set $`U` with compact
closure in {lean}`Ω`, and $`\alpha \le 1`, some element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`
takes the value {lean}`v` at {lean}`x` and vanishes on $`U`. -/
private theorem exists_res_eq_zero_apply_eq [LocallyCompactSpace E] (hα : α ≤ 1) (i : Idx Ω)
    {x : E} (hxΩ : x ∈ Ω) (hxi : x ∉ closure (i.val : Set E)) (v : F) :
    ∃ f : CkHolderSpaceLoc k α Ω F, res i f = 0 ∧ f ⟨x, hxΩ⟩ = v := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Ω.isOpen.sdiff isClosed_closure) x ⟨hxΩ, hxi⟩
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφ : ContDiff ℝ (k + 1 : ℕ) fun y ↦ b y • v := b.contDiff.smul contDiff_const
  obtain ⟨f, hf⟩ := exists_eq_of_contDiffOn (k := k) (Ω := Ω) hα (by exact_mod_cast hφ.contDiffOn)
  refine ⟨f, ?_, ?_⟩
  · ext y
    have hby : b y = 0 :=
      b.zero_of_le_dist (not_lt.1 fun h ↦ (hball (Metric.mem_ball.2 h)).2
          (subset_closure y.property))
    simp [restrictLM_apply, ← hf, hby]
  · rw [← hf, b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), one_smul]

/-- $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` is not normable: no neighbourhood of zero is von Neumann
bounded, which by Kolmogorov's criterion rules out any norm inducing its topology.

Each hypothesis is necessary: for $`\alpha > 1` and connected {lean}`Ω` the space consists of
polynomials of degree at most {lean}`k` and is normable (a finite product of spaces of symmetric
multilinear maps into {lean}`F`); for {lean}`E` not locally compact the topology is indiscrete, so
every set is bounded; for {lean}`E` trivial {lean}`Ω` is a point and the space is {lean}`F`; for
{lean}`F` trivial or {lean}`Ω` empty the space is zero. -/
theorem not_exists_isVonNBounded_mem_nhds_zero [LocallyCompactSpace E] [Nontrivial E]
    [Nontrivial F] (hα : α ≤ 1) (hΩ : (Ω : Set E).Nonempty) :
    ¬ ∃ s ∈ 𝓝 (0 : CkHolderSpaceLoc k α Ω F), Bornology.IsVonNBounded ℝ s := by
  -- Every neighbourhood of zero contains all functions vanishing on some open set `U` with compact
  -- closure in `Ω`, while a bump function supported in `Ω` away from `U` is unbounded in the
  -- seminorm of a larger open set.
  rintro ⟨s, hs0, hs⟩
  obtain ⟨i, t, ht, hts⟩ := exists_res_preimage_subset hs0
  obtain ⟨x, hxΩ, hxi⟩ := exists_mem_notMem_closure hΩ i
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨f, hres0, hfx⟩ := exists_res_eq_zero_apply_eq hα i hxΩ hxi v
  -- Every multiple of `f` lies in `s`, since its restriction to `i` vanishes.
  have hmem (c : ℝ) : c • f ∈ s := hts <| by
    rw [mem_preimage, map_smul, hres0, smul_zero]
    exact mem_of_mem_nhds ht
  -- But `f` has norm at least `‖v‖` on an open set containing `x`.
  obtain ⟨j, hj⟩ := exists_idx_mem hxΩ
  let V := restrictL (k := k) (α := α) (F := F) j.val j.property.1 j.property.2 ⁻¹' Metric.ball 0
      ‖v‖
  have hV : V ∈ 𝓝 (0 : CkHolderSpaceLoc k α Ω F) :=
    (restrictL j.val j.property.1 j.property.2).continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.ball_mem_nhds 0 (norm_pos_iff.2 hv))
  obtain ⟨R, hR, hRs⟩ := (hs hV).exists_pos
  have hfV : f ∈ V := (smul_mem_smul_set_iff₀ hR.ne' V f).1
    (hRs R (by rw [Real.norm_eq_abs, abs_of_pos hR]) (hmem R))
  have hle := CkHolderSpaceOn.norm_apply_le (restrictL j.val j.property.1 j.property.2 f) ⟨x, hj⟩
  rw [restrictL_apply, hfx] at hle
  have hlt := mem_ball_zero_iff.1 hfV
  linarith

end CkHolderSpaceLoc

namespace CkHolderSpaceOn

variable {k α Ω F}

/-- An element of $`C^{k,\alpha}(\Omega)` has the defining property of
$`C^{k,\alpha}_{\mathrm{loc}}(\Omega)`, with $`U = \Omega` for every compact set. -/
private theorem isLoc (f : CkHolderSpaceOn k α Ω F) :
    CkHolderSpaceLoc.IsLoc k α (⇑f) :=
  fun _ hKΩ _ ↦ ⟨Ω, hKΩ, le_rfl, f, fun _ ↦ rfl⟩

/-- Restricting the element of $`C^{k,\alpha}_{\mathrm{loc}}(\Omega)` defined by
$`f \in C^{k,\alpha}(\Omega)` to {lean}`U` is restricting {lean}`f` to {lean}`U`. -/
private theorem restrictL_mk {U : Opens E} (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceOn k α Ω F) :
    CkHolderSpaceLoc.restrictL U hU hUΩ (CkHolderSpaceLoc.mk f f.isLoc) =
      restrictL (fun _ hx ↦ hUΩ (subset_closure hx)) f := by
  ext
  simp

/-- The inclusion $`C^{k,\alpha}(\Omega) \to C^{k,\alpha}_{\mathrm{loc}}(\Omega)`, as a continuous
linear map. -/
def toLocL : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceLoc k α Ω F where
  toFun f := CkHolderSpaceLoc.mk f f.isLoc
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp
  cont := (CkHolderSpaceLoc.continuous_iff _).2 fun U hU hUΩ ↦
    (restrictL fun _ hx ↦ hUΩ (subset_closure hx)).continuous.congr fun f ↦
      (restrictL_mk hU hUΩ f).symm

/-- Restricting the inclusion of $`f \in C^{k,\alpha}(\Omega)` to {lean}`U` is restricting {lean}`f`
to {lean}`U`. -/
@[simp]
theorem restrictL_toLocL {U : Opens E} (hU : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω) (f : CkHolderSpaceOn k α Ω F) :
    CkHolderSpaceLoc.restrictL U hU hUΩ (toLocL f) =
      restrictL (fun _ hx ↦ hUΩ (subset_closure hx)) f :=
  restrictL_mk hU hUΩ f

/-- The inclusion $`C^{k,\alpha}(\Omega) \to C^{k,\alpha}_{\mathrm{loc}}(\Omega)` does not change
the underlying function. -/
@[simp]
theorem toLocL_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω) : toLocL f x = f x :=
  CkHolderSpaceLoc.mk_apply _ f.isLoc x

end CkHolderSpaceOn

end TauCeti
