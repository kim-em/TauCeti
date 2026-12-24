/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the scalars of a boundaryless manifold

Let $`\mathbb{k}'` be a normed algebra over $`\mathbb{k}` and let $`E` be a normed space over both
fields, compatibly. A map which is $`C^n` over $`\mathbb{k}'` is $`C^n` over $`\mathbb{k}`, so the
$`C^n` groupoid of a boundaryless model $`I` is contained in that of
$`\operatorname{restrictScalars}_{\mathbb{k}}(I)`. Consequently a $`C^n` manifold modelled on $`I`
is, with the same charts, a $`C^n` manifold modelled on {name}`ModelWithCorners.restrictScalars` of
$`I` (restricting scalars to 𝕜), and every chart of its maximal atlas over $`\mathbb{k}'` is a chart
of its maximal atlas over $`\mathbb{k}`. The self-modelled specializations use
$`\mathcal{I}(\mathbb{k}', E)` and $`\mathcal{I}(\mathbb{k}, E)`.

The groupoid comparison is obtained from Mathlib's {name}`ContDiffOn.restrict_scalars`.

The main example is a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`, which is a real
manifold modelled on $`\mathcal{I}(\mathbb{R}, E)`; its holomorphic charts are real $`C^n` charts.
This is how real-analytic notions, such as the real Hessian at a critical point, are applied to
complex manifolds.

## Main results

* {forward}`ModelWithCorners.contDiffGroupoid_le_restrictScalars`,
  {forward}`ModelWithCorners.isManifold_restrictScalars`, and
  {forward}`ModelWithCorners.maximalAtlas_subset_restrictScalars` apply to boundaryless models.
* {forward}`TauCeti.contDiffGroupoid_le_restrictScalars`: the $`C^n` groupoid over $`\mathbb{k}'` is
  contained in the $`C^n` groupoid over $`\mathbb{k}`.
* {forward}`IsManifold.restrictScalars`: a $`C^n` manifold over $`\mathbb{k}'` is a $`C^n` manifold
  over $`\mathbb{k}`.
* {forward}`IsManifold.maximalAtlas_subset_restrictScalars`: the maximal atlas over $`\mathbb{k}'`
  is contained in the maximal atlas over $`\mathbb{k}`.
* {forward}`TauCeti.ComplexManifold.isManifold_restrictScalars_real`: scoped instance equipping a
  $`C^n` manifold over a boundaryless complex model $`I` with
  $`\operatorname{IsManifold}(\operatorname{restrictScalars}_{\mathbb{R}}(I), n, X)`.
-/

public section

open Set
open scoped Manifold

namespace ModelWithCorners

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace 𝕜' E] [IsScalarTower 𝕜 𝕜' E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜' E H) [I.Boundaryless] {n : WithTop ℕ∞}

variable (𝕜)

/-- Restricting scalars enlarges the smooth structure groupoid, without changing the
coordinate maps of a boundaryless model. -/
theorem contDiffGroupoid_le_restrictScalars :
    contDiffGroupoid n I ≤ contDiffGroupoid n (I.restrictScalars 𝕜) := by
  rw [contDiffGroupoid, contDiffGroupoid]
  apply groupoid_of_pregroupoid_le
  intro f s hfs
  simp only [contDiffPregroupoid, coe_restrictScalars, coe_restrictScalars_symm] at hfs ⊢
  exact hfs.restrict_scalars 𝕜

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The same atlas makes a boundaryless manifold a manifold over the smaller field. -/
theorem isManifold_restrictScalars (h : IsManifold I n M) :
    IsManifold (I.restrictScalars 𝕜) n M :=
  { hasGroupoid_of_le h.toHasGroupoid (I.contDiffGroupoid_le_restrictScalars 𝕜) with }

/-- Every maximal chart over the larger field remains a maximal chart after restricting
the scalars of a boundaryless model. -/
theorem maximalAtlas_subset_restrictScalars :
    IsManifold.maximalAtlas I n M ⊆ IsManifold.maximalAtlas (I.restrictScalars 𝕜) n M :=
  StructureGroupoid.maximalAtlas_mono (I.contDiffGroupoid_le_restrictScalars 𝕜)

end ModelWithCorners

namespace TauCeti

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}

/-- The $`C^n` groupoid of the trivial model over {lean}`𝕜'` is contained in the $`C^n` groupoid of
the trivial model over the smaller field {lean}`𝕜`. -/
theorem contDiffGroupoid_le_restrictScalars :
    contDiffGroupoid n 𝓘(𝕜', E) ≤ contDiffGroupoid n 𝓘(𝕜, E) := by
  simpa using (𝓘(𝕜', E).contDiffGroupoid_le_restrictScalars 𝕜 (n := n))

variable (𝕜) in
/-- A $`C^n` manifold modelled on $`\mathcal{I}(\mathbb{k}', E)` is a $`C^n` manifold modelled on
$`\mathcal{I}(\mathbb{k}, E)` with the same charts. For instance, a complex manifold is a real
manifold. -/
theorem _root_.IsManifold.restrictScalars (h : IsManifold 𝓘(𝕜', E) n M) :
    IsManifold 𝓘(𝕜, E) n M := by
  simpa using (𝓘(𝕜', E).isManifold_restrictScalars 𝕜 h)

variable (𝕜) in
/-- Every chart of the $`C^n` maximal atlas over {lean}`𝕜'` is a chart of the $`C^n` maximal atlas
over the smaller field {lean}`𝕜`. For instance, a holomorphic chart of a complex manifold is a real
$`C^n` chart. -/
theorem _root_.IsManifold.maximalAtlas_subset_restrictScalars :
    IsManifold.maximalAtlas 𝓘(𝕜', E) n M ⊆ IsManifold.maximalAtlas 𝓘(𝕜, E) n M := by
  simpa using (𝓘(𝕜', E).maximalAtlas_subset_restrictScalars 𝕜 (n := n) (M := M))

namespace ComplexManifold

/-- A $`C^n` manifold modelled on a boundaryless complex model {lean}`I` is, with the same charts, a
real $`C^n` manifold modelled on {lean}`I.restrictScalars ℝ`. Available after
{syntax command}`open scoped TauCeti.ComplexManifold`. -/
scoped instance isManifold_restrictScalars_real {n : WithTop ℕ∞} {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [h : IsManifold I n X] :
    IsManifold (I.restrictScalars ℝ) n X :=
  I.isManifold_restrictScalars ℝ h

end ComplexManifold

end TauCeti
