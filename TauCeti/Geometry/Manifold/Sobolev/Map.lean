/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev maps between manifolds

Let $`M` and $`N` be manifolds modelled on real normed spaces $`E` and $`E'`. A map $`f : M \to N`
is in $`W^{1,p}_{\mathrm{loc}}(M, N)`, {forward}`TauCeti.IsSobolevMap` applied to $`I`, $`J`, $`p`
and $`f`, when it is continuous and, for every $`x`, its chart representative
$`\operatorname{writtenInExtChartAt}(I, J, x, f)` lies in the Euclidean class
{name (full := TauCeti.MemW1pLoc)}`TauCeti.MemW1pLoc` with exponent $`p` on
{forward}`TauCeti.chartDomain` of $`I`, $`J`, $`f` and $`x`, the interior of the set of points of
the target of the preferred chart at $`x` that $`f` maps into the source of the preferred chart at
$`f(x)`. For continuous $`f` and a boundaryless source this set is open, so the interior changes
nothing ({forward}`TauCeti.coe_chartDomain_of_continuous`), and it contains the chart image of $`x`.
The class involves no metric, and no measure on $`N`. The definition accepts any real normed space
as the model of $`N`, but for nonempty $`M` it has members only when that space is complete, since a
weak derivative requires a complete codomain ({name}`TauCeti.MemW1pLoc.completeSpace`).

For a model with boundary or corners, the chart targets lie in $`\operatorname{range}(I)`, so
$`\operatorname{chartDomain}(I, J, f, x)` lies in
$`\operatorname{interior}(\operatorname{range}(I))`; in particular it does not contain
$`\operatorname{extChartAt}(I, x, x)` when $`x` is a boundary point of $`M`. For such a model the
class is continuity on $`M` together with the Euclidean condition on the chart images that lie in
$`\operatorname{interior}(\operatorname{range}(I))`. It imposes no integrability up to the boundary,
so it contains, and in general is strictly larger than, the set of continuous members of the usual
$`W^{1,p}_{\mathrm{loc}}` class of a manifold with boundary.

For a finite-dimensional source model with Haar
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` and a complete target model, $`C^1` maps
between $`C^1` manifolds are members for every exponent ({forward}`ContMDiff.isSobolevMap`), and the
identity and constant maps are members for every exponent. When
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` is finite on compacts, the class
decreases in the exponent ({forward}`TauCeti.IsSobolevMap.mono_exponent`). For a normed space seen
as a manifold over itself as target, the class consists of the continuous members of the class
{name}`TauCeti.MemW1pLocM` of functions on $`M` ({forward}`TauCeti.isSobolevMap_iff_memW1pLocM`).
Independence of the atlas is proved in
{module -checked}`TauCeti.Geometry.Manifold.Sobolev.Map.Atlas`.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016).
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {x : M}

variable (I J) in
/-- The open set of the model on which the chart representative {lean}`writtenInExtChartAt I J x f`
is read: the interior of the set of points of the target of the preferred chart at {lean}`x` that
{lean}`f` maps into the source of the preferred chart at {lean}`f x`. -/
def chartDomain (f : M → N) (x : M) : Opens E :=
  ⟨interior ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)), isOpen_interior⟩

/-- The underlying set of {name}`chartDomain`. -/
@[simp]
theorem coe_chartDomain : (chartDomain I J f x : Set E) = interior ((extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)) :=
  (rfl)

/-- Membership in {name}`chartDomain`. -/
@[simp]
theorem mem_chartDomain {y : E} : y ∈ chartDomain I J f x ↔ y ∈ interior ((extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)) :=
  Iff.rfl

/-- {name}`chartDomain` lies in the target of the source chart and is mapped into the source of the
target chart. -/
theorem chartDomain_subset : (chartDomain I J f x : Set E) ⊆ (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) :=
  interior_subset

/-- For a continuous map and a boundaryless source, {name}`chartDomain` is the set of points of the
target of the preferred chart at {lean}`x` that {lean}`f` maps into the source of the preferred
chart at {lean}`f x`. -/
theorem coe_chartDomain_of_continuous [I.Boundaryless] (hf : Continuous f) :
    (chartDomain I J f x : Set E) = (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) :=
  ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
    ((isOpen_extChartAt_source (f x)).preimage hf)).interior_eq

/-- For a continuous map and a boundaryless source, {lean}`chartDomain I J f x` contains the chart
image of {lean}`x`. -/
theorem extChartAt_mem_chartDomain [I.Boundaryless] (hf : Continuous f) (x : M) :
    extChartAt I x x ∈ chartDomain I J f x := by
  rw [← SetLike.mem_coe, coe_chartDomain_of_continuous hf]
  refine ⟨mem_extChartAt_target x, ?_⟩
  rw [mem_preimage, extChartAt_to_inv]
  exact mem_extChartAt_source (f x)

variable [MeasureSpace E] {p q : ℝ≥0∞}

variable (I J) in
/-- A map $`f : M \to N` is in $`W^{1,p}_{\mathrm{loc}}(M, N)` when it is continuous and each of its
chart representatives $`\operatorname{writtenInExtChartAt}(I, J, x, f)` is in the Euclidean class
{name}`MemW1pLoc` with exponent $`p` on $`\operatorname{chartDomain}(I, J, f, x)`, for the measure
{name}`volume` on the model. For a model with boundary, {name}`chartDomain` lies in
{lean}`interior (range I)`, so the Euclidean condition is imposed only on chart images in
{lean}`interior (range I)`. -/
def IsSobolevMap (p : ℝ≥0∞) (f : M → N) : Prop :=
  Continuous f ∧ ∀ x : M, MemW1pLoc p (chartDomain I J f x) (writtenInExtChartAt I J x f)

/-- Unfolding characterization of {name}`IsSobolevMap`. -/
theorem isSobolevMap_iff : IsSobolevMap I J p f ↔
    Continuous f ∧ ∀ x : M, MemW1pLoc p (chartDomain I J f x) (writtenInExtChartAt I J x f) :=
  Iff.rfl

/-- A member of $`W^{1,p}_{\mathrm{loc}}(M, N)` is continuous. -/
theorem IsSobolevMap.continuous (hf : IsSobolevMap I J p f) : Continuous f :=
  hf.1

/-- The chart representatives of a member of $`W^{1,p}_{\mathrm{loc}}(M, N)` are in the Euclidean
class. -/
theorem IsSobolevMap.memW1pLoc (hf : IsSobolevMap I J p f) (x : M) :
    MemW1pLoc p (chartDomain I J f x) (writtenInExtChartAt I J x f) :=
  hf.2 x

/-- *Normed targets.* For a normed space {lean}`E'` seen as a manifold over itself, a map
$`f : M \to E'` is in $`W^{1,p}_{\mathrm{loc}}(M, E')` exactly when it is continuous and in the
class $`W^{1,p}_{\mathrm{loc}}(M; E')` of functions on {lean}`M`. -/
theorem isSobolevMap_iff_memW1pLocM {f : M → E'} :
    IsSobolevMap I 𝓘(ℝ, E') p f ↔ Continuous f ∧ MemW1pLocM I p f := by
  rw [isSobolevMap_iff, memW1pLocM_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [show chartDomain I 𝓘(ℝ, E') f x = ⟨_, isOpen_interior⟩ from Opens.ext coe_chartDomain]
  simp [writtenInExtChartAt]

/-- $`W^{1,p}_{\mathrm{loc}}(M, N)` decreases in the exponent. -/
theorem IsSobolevMap.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hf : IsSobolevMap I J p f) (hqp : q ≤ p) : IsSobolevMap I J q f :=
  ⟨hf.1, fun x ↦ (hf.2 x).mono_exponent hqp⟩

/-- *$`C^1` maps are Sobolev maps.* A $`C^1` map between manifolds with finite-dimensional source
model and complete target model is in $`W^{1,p}_{\mathrm{loc}}(M, N)` for every exponent. -/
theorem _root_.ContMDiff.isSobolevMap [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [CompleteSpace E'] [IsManifold I 1 M]
    [IsManifold J 1 N] (hf : ContMDiff I J 1 f) :
    IsSobolevMap I J p f :=
  ⟨hf.continuous, fun x ↦ ContDiffOn.memW1pLoc (((contMDiff_iff.1 hf).2 x (f x)).mono
    chartDomain_subset)⟩

/-- The identity of a manifold is a Sobolev map for every exponent. -/
@[simp]
theorem isSobolevMap_id [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] :
    IsSobolevMap I I p (id : M → M) :=
  ⟨continuous_id, fun x ↦ ContDiffOn.memW1pLoc
    (((contDiffOn_id (s := (extChartAt I x).target)).congr fun _ hy ↦
      (extChartAt I x).right_inv hy).mono (chartDomain_subset.trans inter_subset_left))⟩

/-- Constant maps are Sobolev maps for every exponent. -/
@[simp]
theorem isSobolevMap_const [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [CompleteSpace E'] (c : N) :
    IsSobolevMap I J p (fun _ : M ↦ c) :=
  ⟨continuous_const, fun _ ↦ memW1pLoc_const (extChartAt J c c)⟩

end TauCeti
