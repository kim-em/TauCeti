/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
public import TauCeti.Topology.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Readings of families of linear maps of fibres in a chart and frames

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` complex vector bundles over $`M`
with model fibres $`V` and $`W`. A family $`s(x, \xi) : E_x \to F_x` of linear maps indexed by
covectors $`\xi \in T^*_x M`, such as the principal symbol of a pseudodifferential operator
$`\Gamma(E) \to \Gamma(F)`, is read in a chart $`c` and trivializations $`t`, $`t'` of $`E`, $`F` as
the function
$`(y, u) \mapsto t'_{c^{-1} y} \circ s(c^{-1} y, \langle u, \cdot \rangle \circ dc) \circ t^{-1}_{c^{-1} y}`
of a position $`y` and a frequency $`u` in $`\mathbb{R}^n`, with values in the linear maps
$`V \to W` ({forward}`Bundle.Trivialization.chartFrameReading`). It is built from the readings
{name}`Bundle.Trivialization.frameReading` of linear maps of fibres in frames.

## Main definitions

* {forward}`Bundle.Trivialization.chartFrameReading`: the reading of a family of linear maps of
  fibres indexed by covectors in a chart and frames.

## Main results

* {forward}`Bundle.Trivialization.chartFrameReading_smul`: the readings of a positively homogeneous
  family are positively homogeneous in the frequency.
* {forward}`Bundle.Trivialization.chartFrameReading_eq_of_forall_ne_zero`: families that agree at
  nonzero covectors have the same readings at nonzero frequencies.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  {m : ℝ}

namespace Bundle.Trivialization

variable (t : Trivialization V (π V E)) [t.IsLinear ℂ] (t' : Trivialization W (π W F))
  [t'.IsLinear ℂ]

/-- The reading of a family $`s(x, \xi) : E_x \to F_x` of linear maps indexed by covectors in a
chart {lean}`c` and the frames of {lean}`t`, {lean}`t'`, as a function of a position $`y` and a
frequency $`u` in $`\mathbb{R}^n`: the reading of {lean}`s` at the point $`c^{-1} y` and the
covector $`\langle u, \cdot \rangle \circ dc`. -/
def chartFrameReading (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  t.frameReading ℂ t' (c.symm z.1)
    (s (c.symm z.1) ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1))))

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- The chart reading at $`(y, u)` is the reading of {lean}`s` at the point $`c^{-1} y` and the
covector $`\langle u, \cdot \rangle \circ dc`. -/
theorem chartFrameReading_apply
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c s z = t.frameReading ℂ t' (c.symm z.1)
      (s (c.symm z.1) ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1)))) :=
  (rfl)

/-- At a point of the chart source, the chart reading is the reading of {lean}`s` at that point. -/
theorem chartFrameReading_of_mem
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) {x : M}
    (hx : x ∈ c.source) (η : CoordinateSpace n) :
    t.chartFrameReading t' c s (c x, η) = t.frameReading ℂ t' x
      (s x ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x))) :=
  congrArg (fun x' ↦ t.frameReading ℂ t' x'
    (s x' ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x')))) (c.left_inv hx)

/-- The chart reading of a positively homogeneous family of degree {lean}`m` is positively
homogeneous of degree {lean}`m` in the frequency. -/
theorem chartFrameReading_smul
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (y u : CoordinateSpace n) {r : ℝ} (hr : 0 < r) :
    t.chartFrameReading t' c s (y, r • u) =
      ((r ^ m : ℝ) : ℂ) • t.chartFrameReading t' c s (y, u) := by
  rw [chartFrameReading_apply, chartFrameReading_apply, map_smul, ContinuousLinearMap.smul_comp,
    hs _ _ _ hr, map_smul]

/-- Families that agree at nonzero covectors have the same readings at nonzero frequencies over the
chart target. -/
theorem chartFrameReading_eq_of_forall_ne_zero
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    {s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hss' : ∀ x ξ, ξ ≠ 0 → s x ξ = s' x ξ) {y : CoordinateSpace n} (hy : y ∈ c.target)
    {u : CoordinateSpace n} (hu : u ≠ 0) :
    t.chartFrameReading t' c s (y, u) = t.chartFrameReading t' c s' (y, u) := by
  rw [chartFrameReading_apply, chartFrameReading_apply, hss']
  rwa [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc (c.map_target hy)]

end Bundle.Trivialization
