/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.OpenSubspace
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex manifolds are complex analytic spaces

A finite-dimensional complex manifold $`X` without boundary, with its sheaf of holomorphic
functions, is a complex analytic space: near every point it is isomorphic, over
$`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`, to the local model of the zero ideal on an
open subset of $`\mathbb{C}^n`, namely to the open subset itself with its holomorphic functions. The
isomorphism is given by a coordinate chart.

## Main definitions and results

* {forward}`TauCeti.holomorphicStructureSheaf.toOver` of $`I` and $`X`: the holomorphic locally
  ringed space of $`X`, lifted to universe $`u`, over
  $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` through its constant functions.
* {forward}`TauCeti.holomorphicStructureSheaf.chartImmersion` of $`I` and $`x`: the inverse chart at
  $`x`, read in linear coordinates, as an open immersion
  ({forward}`TauCeti.holomorphicStructureSheaf.isOpenImmersion_chartImmersion`) of the local model
  of the zero ideal on the chart target
  {forward}`TauCeti.holomorphicStructureSheaf.chartTargetOpens` of $`I` and $`x`
  ({forward}`TauCeti.holomorphicStructureSheaf.mem_chartTargetOpens`) into $`X`. On points it is the
  inverse chart ({forward}`TauCeti.holomorphicStructureSheaf.chartImmersion_base_apply`), and its
  range is the chart source ({forward}`TauCeti.holomorphicStructureSheaf.range_chartImmersion`),
  which contains $`x` ({forward}`TauCeti.holomorphicStructureSheaf.mem_range_chartImmersion`).
* {forward}`TauCeti.holomorphicStructureSheaf.chartImmersionOver` of $`I`, $`X` and $`x`: the
  universe lift of {forward}`TauCeti.holomorphicStructureSheaf.chartImmersion` of $`I` and $`x`
  as a morphism over
  $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`
  ({forward}`TauCeti.holomorphicStructureSheaf.uliftMap_chartImmersion_comp_hom`).
* {forward}`TauCeti.holomorphicStructureSheaf.isComplexAnalyticSpace_toOver`: the local-model
  condition.
* {forward}`TauCeti.ComplexAnalyticSpace.ofManifold` of $`I` and $`X`: the complex manifold $`X` as
  a complex analytic space.
* {forward}`TauCeti.ComplexAnalyticSpace.ofManifoldMap` of $`f` and the holomorphy hypothesis hf: a
  holomorphic map $`f : X \to Y` as a morphism of complex analytic spaces, $`f` on points and
  pullback along $`f` on sections. It lies over
  $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` because pullback preserves the constant
  functions
  ({forward}`TauCeti.holomorphicStructureSheaf.uliftMap_locallyRingedSpaceHom_comp_toOver_hom`), and
  it is functorial ({forward}`TauCeti.ComplexAnalyticSpace.ofManifoldMap_id`,
  {forward}`TauCeti.ComplexAnalyticSpace.ofManifoldMap_comp`). A holomorphic open embedding with
  holomorphic local inverses gives an open immersion
  ({forward}`TauCeti.ComplexAnalyticSpace.isOpenImmersion_ofManifoldMap`).
* {forward}`TauCeti.ComplexAnalyticSpace.ofManifoldOpensIso` of $`I` and $`V`: *open submanifolds
  are open subspaces.* For an open subset $`V` of $`X`, the complex analytic space of the manifold
  $`V` is isomorphic to the open subspace
  $`\operatorname{ofManifold}(I, X)|_{\operatorname{ofManifoldOpens}(I, V)}` on the corresponding
  open subset, compatibly with the inclusions
  ({forward}`TauCeti.ComplexAnalyticSpace.ofManifoldOpensIso_hom_comp_ofRestrict`).
* {forward}`TauCeti.closedAnalyticSubspace.isComplexAnalyticSpace_toOver`: more generally, the
  closed analytic subspace of $`X` cut out by a finitely generated ideal $`J` of holomorphic
  functions satisfies the local-model condition, and
  {forward}`TauCeti.ComplexAnalyticSpace.ofClosedAnalyticSubspace` of $`J` and the finite
  generation hypothesis hJ is this complex analytic space. For
  an open subset of $`\mathbb{C}^n` these are the local models themselves.

For a point $`x`, the inverse of the chart at $`x`, read in linear coordinates
$`E \simeq \mathbb{C}^n`, is a holomorphic open embedding of the chart target
$`U \subseteq \mathbb{C}^n` into $`X`, because the extended chart is a diffeomorphism onto its
target ({name}`TauCeti.extChartAtDiffeomorph`). Composed with the inclusion
{name}`TauCeti.closedAnalyticSubspace.ι` of the local model of the zero ideal on $`U`, which is an
open immersion ({name}`TauCeti.closedAnalyticSubspace.isOpenImmersion_ι_bot`), it is an open
immersion of locally ringed spaces: the chart is an analytic local inverse of the inverse chart, so
the inverse chart is an open immersion by
{name}`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom`. Its universe lift
({name}`AlgebraicGeometry.LocallyRingedSpace.uliftMap`) is then isomorphic to the restriction of the
lifted space of $`X` to its range. Pullback of functions preserves the constant functions, so these
open immersions lie over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`. No Hausdorff or
second-countability assumption is needed, as none is part of the definition of complex analytic
spaces.

The comparison of open submanifolds is the lift through the open subspace
({name}`TauCeti.ComplexAnalyticSpace.restrictLift`) of the morphism attached to the inclusion
$`V \to X`. That inclusion is a holomorphic open embedding which is inverted near each point of $`V`
by the identity of $`X`, so its morphism is an open immersion
({name}`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom_subtypeVal`), with
image the points of $`V`; an open immersion with image an open subset $`W` is an isomorphism onto
the open subspace on $`W` ({name}`TauCeti.ComplexAnalyticSpace.isIso_restrictLift`).

For a closed analytic subspace $`V(J)` of $`X`, the inverse chart restricts to an open immersion
from the local model cut out on the chart target by the pullback of $`J`
({name}`TauCeti.closedAnalyticSubspace.isOpenImmersion_map`), and the pullback of a finitely
generated ideal is finitely generated. Nilpotents are kept: the structure sheaf is the quotient by
$`J` itself.

## References

* Gerd Fischer, _Complex Analytic Geometry_, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (complex manifolds as complex spaces).
* Hans Grauert and Reinhold Remmert, _Coherent Analytic Sheaves_, Grundlehren der mathematischen
  Wissenschaften 265, Springer, 1984, Chapter 1.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- *A complex manifold over $`\operatorname{Spec} \mathbb{C}`.* The holomorphic locally ringed
space of {lean}`X`, lifted to universe $`u`, over
$`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` through its constant functions.

The body is exposed because the statement of {forward}`toOver_hom` gives the structure morphism as a
morphism out of the universe lift, which typechecks only when the underlying space of
{lean}`toOver I X` is definitionally that universe lift ({forward}`toOver_left`). -/
@[expose] def toOver : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
  Over.mk ((locallyRingedSpace I X).ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))).ulift ≫
        ((locallyRingedSpace I X).uliftΓIso.{u}).inv))

/-- The underlying locally ringed space of {lean}`toOver I X` is the universe lift of the
holomorphic locally ringed space of {lean}`X`. -/
@[simp]
theorem toOver_left : (toOver.{u} I X).left = (locallyRingedSpace I X).ulift.{u} :=
  (rfl)

/-- The structure morphism of {lean}`toOver I X` is induced by the constant functions. -/
theorem toOver_hom : (toOver.{u} I X).hom = (locallyRingedSpace I X).ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))).ulift ≫
        ((locallyRingedSpace I X).uliftΓIso.{u}).inv) :=
  (rfl)

section Map

variable {I X}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- *Holomorphic maps lie over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`.* The
universe lift of the morphism attached to a holomorphic map $`f : X \to Y` commutes with the
structure morphisms of {lean}`toOver I X` and {lean}`toOver J Y`: pullback along {lean}`f` sends
constant functions to constant functions. -/
theorem uliftMap_locallyRingedSpaceHom_comp_toOver_hom (f : X → Y) (hf : ContMDiff I J ω f) :
    LocallyRingedSpace.uliftMap.{u} (locallyRingedSpaceHom f hf) ≫ (toOver.{u} J Y).hom =
      (toOver.{u} I X).hom := by
  rw [toOver_hom, toOver_hom]
  -- `CommRingCat.ofHom φ.ulift` is the image of `CommRingCat.ofHom φ` under
  -- `CommRingCat.uliftFunctor` (`CommRingCat.uliftFunctor_map_hom`).
  exact LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap
    (locallyRingedSpaceHom f hf)
    (CommRingCat.ofHom (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))))
    (CommRingCat.ofHom (algebraMap ℂ ((holomorphicStructureSheaf J Y).presheaf.obj (op ⊤))))
    (by ext c; exact locallyRingedSpaceHom_c_app_top_algebraMap f hf c)

end Map

/-! ### Charts as open immersions of local models -/

section Chart

variable {X} [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω X] (x : X)

/-- Linear coordinates on the model space. -/
private abbrev coordEquiv : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The target of the chart at {lean}`x`, in linear coordinates: an open subset of $`\mathbb{C}^n`,
where $`n` is the complex dimension of {lean}`X`. -/
def chartTargetOpens : Opens (Fin (Module.finrank ℂ E) → ℂ) :=
  ⟨coordEquiv.symm ⁻¹' (extChartAt I x).target,
    (isOpen_extChartAt_target x).preimage coordEquiv.symm.continuous⟩

/-- The inverse of the chart at {lean}`x`, read in linear coordinates. -/
private def chartInv (w : chartTargetOpens I x) : X :=
  (extChartAt I x).symm (coordEquiv.symm w.val)

/-- The linear coordinates identify {lean}`chartTargetOpens I x` with the chart target. -/
private def chartCoordHomeomorph : chartTargetOpens I x ≃ₜ extChartTargetOpens I x :=
  coordEquiv.symm.toHomeomorph.subtype fun _ ↦ mem_extChartTargetOpens.symm

/-- The inverse chart in linear coordinates is the inverse of the chart diffeomorphism
{name}`extChartAtDiffeomorph`, after the linear change of coordinates. -/
private theorem chartInv_eq : chartInv I x =
    Subtype.val ∘ (extChartAtDiffeomorph (I := I) ω x).symm ∘ chartCoordHomeomorph I x :=
  funext fun w ↦
    (coe_extChartAtDiffeomorph_symm_apply (n := ω) x (chartCoordHomeomorph I x w)).symm

private theorem contMDiff_chartInv :
    ContMDiff 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) I ω (chartInv I x) := by
  have hcoord : ContMDiff 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ω
      (chartCoordHomeomorph I x) :=
    (ContMDiff.subtypeVal_comp_iff (extChartTargetOpens I x) _).mp
      ((coordEquiv (E := E)).symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
  rw [chartInv_eq]
  exact contMDiff_subtypeVal.comp ((extChartAtDiffeomorph ω x).symm.contMDiff.comp hcoord)

/-- The point of the chart target at which the inverse chart takes the value {lean}`x`. -/
private def chartPoint : chartTargetOpens I x :=
  ⟨coordEquiv (extChartAt I x x), by
    simp [chartTargetOpens]⟩

private theorem isOpenEmbedding_chartInv : IsOpenEmbedding (chartInv I x) := by
  rw [chartInv_eq]
  exact (chartSourceOpens H x).isOpen.isOpenEmbedding_subtypeVal.comp
    ((extChartAtDiffeomorph (I := I) ω x).symm.toHomeomorph.isOpenEmbedding.comp
      (chartCoordHomeomorph I x).isOpenEmbedding)

open scoped Classical in
/-- The chart at {lean}`x`, read in linear coordinates, extended by {name}`chartPoint` outside its
source: an analytic local inverse of {name}`chartInv`. -/
private def chartCoord (y : X) : chartTargetOpens I x :=
  if h : y ∈ (extChartAt I x).source then
    ⟨coordEquiv (extChartAt I x y), by
      simpa [chartTargetOpens] using (extChartAt I x).map_source h⟩
  else chartPoint I x

omit [IsManifold I ω X] in
private theorem chartCoord_chartInv (v : chartTargetOpens I x) :
    chartCoord I x (chartInv I x v) = v := by
  have hv : chartInv I x v ∈ (extChartAt I x).source := (extChartAt I x).map_target v.property
  simp only [chartInv] at hv
  apply Subtype.ext
  simp only [chartCoord, chartInv, hv, ↓reduceDIte, (extChartAt I x).right_inv v.property,
    ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I ω X] in
private theorem chartInv_chartCoord {y : X} (hy : y ∈ (extChartAt I x).source) :
    chartInv I x (chartCoord I x y) = y := by
  simp only [chartCoord, hy, ↓reduceDIte, chartInv, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I x).left_inv hy]

private theorem contMDiffAt_chartCoord {y : X} (hy : y ∈ (extChartAt I x).source) :
    ContMDiffAt I 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ω (chartCoord I x) y := by
  refine (ContMDiffAt.subtypeVal_comp_iff (chartTargetOpens I x) _ y).mp ?_
  refine (coordEquiv.contDiff.contMDiff.contMDiffAt.comp y
    (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with y' hy'
  simp only [chartCoord, hy', ↓reduceDIte, Function.comp_apply]

/-- The zero ideal of holomorphic functions on the chart target. -/
private abbrev chartIdeal : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
    (chartTargetOpens I x)).presheaf.obj (op ⊤)) := ⊥

/-- *The chart at {lean}`x` as an open immersion.* The inverse chart at {lean}`x`, read in linear
coordinates, from the local model of the zero ideal on the chart target
$`\operatorname{chartTargetOpens}(I, x) \subseteq \mathbb{C}^n`. It is an open immersion of locally
ringed spaces whose range contains {lean}`x` ({forward}`mem_range_chartImmersion`). -/
def chartImmersion : closedAnalyticSubspace (⊥ : Ideal ((holomorphicStructureSheaf
    𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartTargetOpens I x)).presheaf.obj (op ⊤))) ⟶
      locallyRingedSpace I X :=
  closedAnalyticSubspace.ι (chartIdeal I x) ≫
    locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)

/-- The inverse chart is an analytic open embedding with the analytic local inverse
{name}`chartCoord`, so it induces an open immersion of holomorphic locally ringed spaces. -/
private theorem isOpenImmersion_locallyRingedSpaceHom_chartInv :
    LocallyRingedSpace.IsOpenImmersion
      (locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)) :=
  isOpenImmersion_locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)
    (isOpenEmbedding_chartInv I x) fun w ↦ ⟨chartCoord I x,
      (isOpen_extChartAt_source x).eventually_mem ((extChartAt I x).map_target w.property)
        |>.mono fun _ ↦ contMDiffAt_chartCoord I x,
      Eventually.of_forall (chartCoord_chartInv I x)⟩

/-- The inverse chart at {lean}`x` is an open immersion of the local model of the zero ideal: it is
the inclusion of the local model, followed by the inverse chart, which is an analytic open embedding
with the analytic local inverse {name}`chartCoord`. -/
instance isOpenImmersion_chartImmersion :
    LocallyRingedSpace.IsOpenImmersion (chartImmersion I x) := by
  have := isOpenImmersion_locallyRingedSpaceHom_chartInv I x
  unfold chartImmersion
  infer_instance

omit [IsManifold I ω X] in
/-- The inverse chart at {lean}`x` takes the value {lean}`x`. -/
private theorem mem_range_chartInv : x ∈ Set.range (chartInv I x) :=
  ⟨chartCoord I x x, chartInv_chartCoord I x (mem_extChartAt_source x)⟩

omit [IsManifold I ω X] in
/-- A point of $`\mathbb{C}^n` lies in the chart target {lean}`chartTargetOpens I x` if and only if
it corresponds to a point of the target of the extended chart at {lean}`x` under the linear
coordinates $`E \simeq \mathbb{C}^n`. -/
theorem mem_chartTargetOpens {w : Fin (Module.finrank ℂ E) → ℂ} :
    w ∈ chartTargetOpens I x ↔ (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).symm w ∈ (extChartAt I x).target :=
  Iff.rfl

/-- On points, the open immersion of the chart at {lean}`x` is the inverse of the extended chart at
{lean}`x`, read in the linear coordinates $`E \simeq \mathbb{C}^n`. -/
@[simp]
theorem chartImmersion_base_apply (z : closedAnalyticSubspace.zeroLocus (⊥ : Ideal
    ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      (chartTargetOpens I x)).presheaf.obj (op ⊤)))) :
    (chartImmersion I x).base z = (extChartAt I x).symm
      ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
        E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).symm z.val.val) :=
  (rfl)

/-- The range of the open immersion of the chart at {lean}`x` is the source of the chart at
{lean}`x`. -/
theorem range_chartImmersion : Set.range (chartImmersion I x).base = (extChartAt I x).source := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact (extChartAt I x).map_target ((mem_chartTargetOpens I x).mp z.val.property)
  · intro hy
    exact ⟨⟨chartCoord I x y, by rw [closedAnalyticSubspace.zeroLocus_bot]; trivial⟩,
      chartInv_chartCoord I x hy⟩

/-- The range of the open immersion of the chart at {lean}`x` contains {lean}`x`. -/
theorem mem_range_chartImmersion : x ∈ Set.range (chartImmersion I x).base :=
  (range_chartImmersion I x).symm ▸ mem_extChartAt_source x

/-- The inverse chart pulls constant functions back to constant functions. -/
private theorem chartImmersion_c_app_top_algebraMap (c : ℂ) :
    (chartImmersion I x).c.app (op ⊤)
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c) =
        closedAnalyticSubspace.constRingHom (chartIdeal I x) c := by
  -- The sections of a composite are pulled back along the second map and then along the first,
  -- and the preimage of `⊤` is `⊤`, so `ι` is applied to the pullback of constants along the
  -- inverse chart by unification.
  exact (ConcreteCategory.congr_arg ((closedAnalyticSubspace.ι (chartIdeal I x)).c.app (op ⊤))
    (locallyRingedSpaceHom_c_app_top_algebraMap (chartInv I x) (contMDiff_chartInv I x) c)).trans
    (closedAnalyticSubspace.constRingHom_apply _ c).symm

end Chart

/-! ### The local-model condition -/

variable [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω X]

/-- The universe lift of the open immersion of the chart at {lean}`x` is a morphism over
$`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`: it pulls the constant functions on
{lean}`X` back to the constant functions on the local model. -/
theorem uliftMap_chartImmersion_comp_hom (x : X) :
    LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) ≫ (toOver.{u} I X).hom =
      (closedAnalyticSubspace.toOver.{u} (⊥ : Ideal ((holomorphicStructureSheaf
        𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartTargetOpens I x)).presheaf.obj (op ⊤)))).hom := by
  rw [toOver_hom, closedAnalyticSubspace.toOver_hom]
  -- `CommRingCat.ofHom φ.ulift` is the image of `CommRingCat.ofHom φ` under
  -- `CommRingCat.uliftFunctor` (`CommRingCat.uliftFunctor_map_hom`).
  exact LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap (chartImmersion I x)
    (CommRingCat.ofHom (closedAnalyticSubspace.constRingHom (chartIdeal I x)))
    (CommRingCat.ofHom (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))))
    (by ext c; exact chartImmersion_c_app_top_algebraMap I x c)

/-- *The chart at {lean}`x` over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))`.* The
universe lift of the open immersion of the chart at {lean}`x` ({name}`chartImmersion`), as a
morphism over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` from the local model of the
zero ideal on the chart target {lean}`chartTargetOpens I x` to {lean}`toOver I X`. -/
def chartImmersionOver (x : X) : closedAnalyticSubspace.toOver.{u} (⊥ : Ideal
    ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      (chartTargetOpens I x)).presheaf.obj (op ⊤))) ⟶ toOver.{u} I X :=
  Over.homMk (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x))
    (uliftMap_chartImmersion_comp_hom I X x)

/-- The underlying morphism of {lean}`chartImmersionOver I X x` is the universe lift of the open
immersion of the chart at {lean}`x`. -/
@[simp]
theorem chartImmersionOver_left (x : X) :
    (chartImmersionOver.{u} I X x).left = LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) :=
  (rfl)

/-- *Complex manifolds satisfy the local-model condition.* Near every point, a finite-dimensional
complex manifold without boundary is isomorphic over
$`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` to the local model of the zero ideal on an
open subset of $`\mathbb{C}^n`, through the chart at that point. -/
theorem isComplexAnalyticSpace_toOver : IsComplexAnalyticSpace (toOver.{u} I X) := by
  refine (isComplexAnalyticSpace_iff_exists_isOpenImmersion _).mpr fun ⟨(x : X)⟩ ↦ ?_
  obtain ⟨z, hz⟩ := mem_range_chartImmersion I x
  exact ⟨_, chartTargetOpens I x, chartIdeal I x, Submodule.fg_bot, chartImmersionOver I X x,
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x))),
    ULift.up z, congrArg ULift.up hz⟩

end TauCeti.holomorphicStructureSheaf

/-! ### Closed analytic subspaces of complex manifolds -/

namespace TauCeti.closedAnalyticSubspace

open holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]
  {J : Ideal ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))}

/-- *Closed analytic subspaces of complex manifolds are complex analytic spaces.* On a
finite-dimensional complex manifold {lean}`X` without boundary, the closed analytic subspace
$`(V(J), (\mathcal{O}_X / J \mathcal{O}_X)|_{V(J)})` cut out by a finitely generated ideal {lean}`J`
of holomorphic functions satisfies the local-model condition, in every universe. Near a point of
$`V(J)` it is the local model cut out on a chart target $`U \subseteq \mathbb{C}^n` by the pullback
of {lean}`J` along the inverse chart, which is again finitely generated. -/
theorem isComplexAnalyticSpace_toOver (hJ : J.FG) : IsComplexAnalyticSpace (toOver.{u} J) := by
  refine (isComplexAnalyticSpace_iff_exists_isOpenImmersion _).mpr fun ⟨z⟩ ↦ ?_
  have hf := contMDiff_chartInv I z.val
  have := isOpenImmersion_locallyRingedSpaceHom_chartInv I z.val
  -- The inverse chart restricts to an open immersion of closed analytic subspaces, whose image
  -- contains `z` because the image of the inverse chart contains `z`.
  have : LocallyRingedSpace.IsOpenImmersion (map (J := J) hf le_rfl) := isOpenImmersion_map rfl
  obtain ⟨w, hw⟩ := (range_map_base (J := J) (hf := hf) rfl).ge (mem_range_chartInv I z.val)
  refine ⟨_, chartTargetOpens I z.val, _, hJ.map _, mapOver hf le_rfl, ?_, ULift.up w, ?_⟩
  · rw [mapOver_left]
    -- The local models are only definitionally the universe lifts of the closed subspaces.
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (map (J := J) hf le_rfl)))
  · rw [mapOver_left]
    exact (LocallyRingedSpace.uliftMap_base_apply _ w).trans (congrArg ULift.up hw)

end TauCeti.closedAnalyticSubspace

namespace TauCeti.ComplexAnalyticSpace

section ClosedAnalyticSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]

/-- *A closed analytic subspace as a complex analytic space.* The closed analytic subspace cut out
by a finitely generated ideal {lean}`J` of holomorphic functions on a finite-dimensional complex
manifold without boundary, in universe $`u`. For an open subset $`U` of $`\mathbb{C}^n` these are
the local models.

The body is exposed so that the points and sections of this complex analytic space are
definitionally those of the universe lift of the closed analytic subspace, as the statements about
morphisms between such spaces require. -/
@[expose] def ofClosedAnalyticSubspace
    (J : Ideal ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))) (hJ : J.FG) :
    ComplexAnalyticSpace.{u} :=
  ⟨closedAnalyticSubspace.toOver.{u} J, closedAnalyticSubspace.isComplexAnalyticSpace_toOver hJ⟩

/-- The underlying object over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` of a closed
analytic subspace as a complex analytic space. -/
@[simp]
theorem ofClosedAnalyticSubspace_obj
    (J : Ideal ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))) (hJ : J.FG) :
    (ofClosedAnalyticSubspace.{u} J hJ).obj = closedAnalyticSubspace.toOver.{u} J :=
  (rfl)

end ClosedAnalyticSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]

/-- *A complex manifold as a complex analytic space.* A finite-dimensional complex manifold
without boundary, with its sheaf of holomorphic functions, in universe $`u`.

The body is exposed so that the underlying locally ringed space of {lean}`ofManifold I X` is
definitionally the universe lift of the holomorphic locally ringed space of {lean}`X`, as the types
of the morphisms {forward}`ofManifoldMap` and of their points require. -/
@[expose] def ofManifold : ComplexAnalyticSpace.{u} :=
  ⟨holomorphicStructureSheaf.toOver.{u} I X,
    holomorphicStructureSheaf.isComplexAnalyticSpace_toOver I X⟩

/-- The underlying object over $`\operatorname{Spec}(\operatorname{ULift}(\mathbb{C}))` of the
complex analytic space of a complex manifold. -/
@[simp]
theorem ofManifold_obj : (ofManifold.{u} I X).obj = holomorphicStructureSheaf.toOver.{u} I X :=
  (rfl)

/-! ### Holomorphic maps as morphisms of complex analytic spaces -/

section Map

variable {I X}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'} [J.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ω Y]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''} [K.Boundaryless]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold K ω Z]

/-- *Holomorphic maps as morphisms of complex analytic spaces.* A holomorphic map $`f : X \to Y` of
complex manifolds gives the morphism {lean}`ofManifold I X ⟶ ofManifold J Y` which is {lean}`f` on
points and pullback of functions along {lean}`f` on sections. -/
def ofManifoldMap (f : X → Y) (hf : ContMDiff I J ω f) :
    ofManifold.{u} I X ⟶ ofManifold.{u} J Y :=
  ObjectProperty.homMk <| Over.homMk
    (LocallyRingedSpace.uliftMap.{u} (holomorphicStructureSheaf.locallyRingedSpaceHom f hf))
    (holomorphicStructureSheaf.uliftMap_locallyRingedSpaceHom_comp_toOver_hom f hf)

/-- The underlying morphism of locally ringed spaces of {lean}`ofManifoldMap f hf` is the universe
lift of the morphism of holomorphic locally ringed spaces attached to {lean}`f`. -/
@[simp]
theorem ofManifoldMap_hom_left (f : X → Y) (hf : ContMDiff I J ω f) :
    (ofManifoldMap.{u} f hf).hom.left =
      LocallyRingedSpace.uliftMap.{u} (holomorphicStructureSheaf.locallyRingedSpaceHom f hf) :=
  (rfl)

/-- The image of the morphism attached to a holomorphic map {lean}`f` consists of the points of the
image of {lean}`f`. -/
theorem range_ofManifoldMap_hom_left_base (f : X → Y) (hf : ContMDiff I J ω f) :
    Set.range (ofManifoldMap.{u} f hf).hom.left.base = ULift.down ⁻¹' Set.range f := by
  ext ⟨y⟩
  constructor
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨x, ULift.up.inj ((LocallyRingedSpace.uliftMap_base_apply.{u}
      (holomorphicStructureSheaf.locallyRingedSpaceHom f hf) x).symm.trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨ULift.up x, LocallyRingedSpace.uliftMap_base_apply.{u}
      (holomorphicStructureSheaf.locallyRingedSpaceHom f hf) x⟩

variable (I X) in
/-- The morphism attached to the identity map is the identity. -/
@[simp]
theorem ofManifoldMap_id : ofManifoldMap.{u} (id : X → X) (contMDiff_id (I := I)) = 𝟙 _ :=
  -- The underlying locally ringed space of `ofManifold I X` is the universe lift of the
  -- holomorphic locally ringed space of `X` by definition (`ofManifold_obj`, `toOver_left`).
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <|
    (congrArg LocallyRingedSpace.uliftMap.{u}
      holomorphicStructureSheaf.locallyRingedSpaceHom_id).trans LocallyRingedSpace.uliftMap_id

/-- The morphism attached to a composite of holomorphic maps is the composite of the morphisms. -/
theorem ofManifoldMap_comp (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → Z)
    (hg : ContMDiff J K ω g) :
    ofManifoldMap.{u} (g ∘ f) (hg.comp hf) = ofManifoldMap f hf ≫ ofManifoldMap g hg :=
  -- As for `ofManifoldMap_id`, the underlying morphisms are universe lifts by definition.
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <|
    (congrArg LocallyRingedSpace.uliftMap.{u}
      (holomorphicStructureSheaf.locallyRingedSpaceHom_comp f hf g hg)).trans
      (LocallyRingedSpace.uliftMap_comp _ _)

/-- *Holomorphic open embeddings are open immersions.* If {lean}`f` is a holomorphic open embedding
which has, near every point, a holomorphic local inverse, then the morphism of complex analytic
spaces attached to {lean}`f` is an open immersion. -/
theorem isOpenImmersion_ofManifoldMap (f : X → Y) (hf : ContMDiff I J ω f)
    (hfo : IsOpenEmbedding f)
    (hinv : ∀ x, ∃ g : Y → X, (∀ᶠ y in 𝓝 (f x), ContMDiffAt J I ω g y) ∧
      ∀ᶠ x' in 𝓝 x, g (f x') = x') :
    LocallyRingedSpace.IsOpenImmersion (ofManifoldMap.{u} f hf).hom.left := by
  have := holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom f hf hfo hinv
  rw [ofManifoldMap_hom_left]
  exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
    (LocallyRingedSpace.uliftMap.{u} (holomorphicStructureSheaf.locallyRingedSpaceHom f hf)))

end Map

/-! ### Open submanifolds as open subspaces -/

section Opens

variable {X} (V : Opens X)

/-- The inclusion of an open submanifold is an open immersion of complex analytic spaces. -/
instance isOpenImmersion_ofManifoldMap_subtypeVal :
    LocallyRingedSpace.IsOpenImmersion
      (ofManifoldMap.{u} (Subtype.val : V → X) (contMDiff_subtypeVal (I := I))).hom.left := by
  rw [ofManifoldMap_hom_left]
  exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (LocallyRingedSpace.uliftMap.{u}
    (holomorphicStructureSheaf.locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : V → X)
      contMDiff_subtypeVal)))

/-- The open subset of the complex analytic space of {lean}`X` corresponding to an open subset
{lean}`V` of {lean}`X`: the points {forward_lean}`ULift.up x` with $`x \in V`
({forward}`up_mem_ofManifoldOpens`). -/
def ofManifoldOpens : Opens (ofManifold.{u} I X).obj.left :=
  (LocallyRingedSpace.uliftOpensEquiv.{u}
    (holomorphicStructureSheaf.locallyRingedSpace I X)).inverse.obj V

/-- A point {lean}`ULift.up x` lies in the open subset {lean}`ofManifoldOpens I V` exactly when
$`x \in V`. -/
@[simp]
theorem up_mem_ofManifoldOpens {x : X} : ULift.up x ∈ ofManifoldOpens.{u} I V ↔ x ∈ V :=
  LocallyRingedSpace.up_mem_uliftOpensEquiv_inverse_obj _

/-- The image of the inclusion of an open submanifold {lean}`V` is the open subset of the complex
analytic space of {lean}`X` corresponding to {lean}`V`. -/
theorem range_ofManifoldMap_subtypeVal_hom_left_base :
    Set.range
        (ofManifoldMap.{u} (Subtype.val : V → X) (contMDiff_subtypeVal (I := I))).hom.left.base =
      (ofManifoldOpens.{u} I V : Set (ofManifold.{u} I X).obj.left) := by
  rw [range_ofManifoldMap_hom_left_base, Subtype.range_coe]
  ext ⟨x⟩
  exact (up_mem_ofManifoldOpens.{u} I V).symm

/-- *Open submanifolds are open subspaces.* For an open subset {lean}`V` of a complex manifold
{lean}`X`, the complex analytic space of the manifold {lean}`V` is isomorphic to the open subspace
of the complex analytic space of {lean}`X` on {lean}`V`, through the inclusion $`V \to X`
({forward}`ofManifoldOpensIso_hom_comp_ofRestrict`). -/
def ofManifoldOpensIso : ofManifold.{u} I V ≅ (ofManifold.{u} I X).restrict (ofManifoldOpens I V) :=
  have := isIso_restrictLift _ (range_ofManifoldMap_subtypeVal_hom_left_base I V)
  asIso (restrictLift _ (range_ofManifoldMap_subtypeVal_hom_left_base I V).le)

/-- The isomorphism of an open submanifold with an open subspace, followed by the inclusion of
the open subspace, is the morphism attached to the inclusion of the open submanifold. -/
@[reassoc (attr := simp)]
theorem ofManifoldOpensIso_hom_comp_ofRestrict :
    (ofManifoldOpensIso.{u} I V).hom ≫ (ofManifold.{u} I X).ofRestrict (ofManifoldOpens I V) =
      ofManifoldMap (Subtype.val : V → X) contMDiff_subtypeVal := by
  rw [ofManifoldOpensIso, asIso_hom, restrictLift_comp_ofRestrict]

/-- The inverse of the isomorphism of an open submanifold with an open subspace, followed by the
inclusion of the open submanifold, is the inclusion of the open subspace. -/
@[reassoc (attr := simp)]
theorem ofManifoldOpensIso_inv_comp_ofManifoldMap :
    (ofManifoldOpensIso.{u} I V).inv ≫ ofManifoldMap (Subtype.val : V → X) contMDiff_subtypeVal =
      (ofManifold.{u} I X).ofRestrict (ofManifoldOpens I V) := by
  rw [Iso.inv_comp_eq, ofManifoldOpensIso_hom_comp_ofRestrict]

end Opens

end TauCeti.ComplexAnalyticSpace
