/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Spaces charted on a product model, read in the product of normed spaces

Mathlib's product model {name}`ModelWithCorners.prod` of $`I` and $`I'` takes values in the type
synonym {forward_lean}`ModelProd H H'`, so a space $`M` built from a product, such as a product
$`M \times N` of charted spaces ({name}`prodChartedSpace`), a quotient of a product manifold or a
mapping torus $`(\mathbb{R} \times F) / \mathbb{Z}`, is charted on {forward_lean}`ModelProd E E'`
for the product model $`\mathcal{I}(\mathbb{k}, E) \times \mathcal{I}(\mathbb{k}, E')`. When $`E`
and $`E'` are normed spaces, the same charts take values in the normed space $`E \times E'`
({forward}`TauCeti.chartedSpaceOfModelProd`), and the product model is
$`\mathcal{I}(\mathbb{k}, E \times E')` ({name}`modelWithCornersSelf_prod`). Constructions defined
only for manifolds modelled on a normed space $`F` with the model $`\mathcal{I}(\mathbb{k}, F)`
apply to $`M` through these charts: they are $`C^n`-compatible for
$`\mathcal{I}(\mathbb{k}, E \times E')` when they are for the product model
({forward}`TauCeti.isManifold_chartedSpaceOfModelProd`), manifold derivatives of maps into or out of
$`M` are the same for the two models, and so are local diffeomorphisms into $`M`.

For a product $`M \times N` of manifolds modelled on $`E` and $`E'`, these are the product charts
({forward}`TauCeti.chartedSpaceProd`), which are $`C^n`-compatible when the charts of the factors
are ({forward}`TauCeti.isManifold_chartedSpaceProd`). For the total space of a fibre bundle, they
are the charts
{name (scope := "TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd")}`TauCeti.chartedSpaceTotalSpaceProd`
of {module -checked}`TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd`.

{forward}`TauCeti.chartedSpaceOfModelProd` and {forward}`TauCeti.chartedSpaceProd` are not global
instances: the first would let instance search loop between $`E \times E'` and
{forward_lean}`ModelProd E E'`, and on a product of normed spaces the second would compete with the
charts of the normed space itself. They are meant to be used as local instances.

## Main declarations

* {forward}`TauCeti.chartedSpaceOfModelProd`: the charts of $`M`, with values in $`H \times H'`
  rather than in {forward_lean}`ModelProd H H'`.
* {forward}`TauCeti.isManifold_chartedSpaceOfModelProd`: they form a $`C^n` atlas for the model
  $`\mathcal{I}(\mathbb{k}, E \times E')`.
* {forward}`TauCeti.mfderiv_chartedSpaceOfModelProd_left`,
  {forward}`TauCeti.mfderiv_chartedSpaceOfModelProd_right` and
  {forward}`TauCeti.isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff`: manifold derivatives of
  maps into or out of $`M`, and local diffeomorphisms into $`M`, do not depend on which of the two
  models is used.
* {forward}`TauCeti.chartedSpaceProd`: the product charts of $`M \times N`, with values in
  $`H \times H'`.
* {forward}`TauCeti.chartedSpaceProd_chartAt` and {forward}`TauCeti.extChartAt_chartedSpaceProd`:
  the preferred (extended) chart at a point of $`M \times N` is the product of the preferred
  (extended) charts.
* {forward}`TauCeti.isManifold_chartedSpaceProd`: they form a $`C^n` atlas for the model
  $`\mathcal{I}(\mathbb{k}, E \times E')`.
-/

public section

open scoped Manifold

namespace TauCeti

section

variable (H H' M : Type*) [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace (ModelProd H H') M]

/-- The charts of a space charted on Mathlib's type synonym {lean}`ModelProd H H'`, with values in
$`H \times H'`. For normed spaces {lean}`H` and {lean}`H'`, they make {lean}`M` a manifold for the
model $`\mathcal{I}(\mathbb{k}, H \times H')` whenever it is one for the product model
({forward}`TauCeti.isManifold_chartedSpaceOfModelProd`). -/
noncomputable abbrev chartedSpaceOfModelProd : ChartedSpace (H × H') M :=
  ‹ChartedSpace (ModelProd H H') M›

end

section ModelProd

attribute [local instance] chartedSpaceOfModelProd

variable {𝕜 E E' F M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G] {I : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace (ModelProd E E') M] [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- The charts of {lean}`M` with values in $`E \times E'` are $`C^n`-compatible for the model
$`\mathcal{I}(\mathbb{k}, E \times E')` when they are for the product model. -/
theorem isManifold_chartedSpaceOfModelProd [h : IsManifold (𝓘(𝕜, E).prod 𝓘(𝕜, E')) n M] :
    IsManifold 𝓘(𝕜, E × E') n M := by
  rw [modelWithCornersSelf_prod]
  exact h

/-- The manifold derivative of a map out of {lean}`M` is the same for the model
$`\mathcal{I}(\mathbb{k}, E \times E')` as for the product model. -/
theorem mfderiv_chartedSpaceOfModelProd_left (g : M → N) (x : M) :
    mfderiv 𝓘(𝕜, E × E') I g x = mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, E')) I g x := by
  rw [modelWithCornersSelf_prod]

/-- The manifold derivative of a map into {lean}`M` is the same for the model
$`\mathcal{I}(\mathbb{k}, E \times E')` as for the product model. -/
theorem mfderiv_chartedSpaceOfModelProd_right (g : N → M) (y : N) :
    mfderiv I 𝓘(𝕜, E × E') g y = mfderiv I (𝓘(𝕜, E).prod 𝓘(𝕜, E')) g y := by
  rw [modelWithCornersSelf_prod]

/-- A map into {lean}`M` is a $`C^n` local diffeomorphism for the model
$`\mathcal{I}(\mathbb{k}, E \times E')` exactly when it is one for the product model. -/
theorem isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff {g : N → M} :
    IsLocalDiffeomorph I 𝓘(𝕜, E × E') n g ↔ IsLocalDiffeomorph I (𝓘(𝕜, E).prod 𝓘(𝕜, E')) n g := by
  rw [modelWithCornersSelf_prod]

end ModelProd

section

variable (H H' M N : Type*) [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The product charts of $`M \times N`, with values in $`H \times H'` rather than in Mathlib's type
synonym {lean}`ModelProd H H'`: the charts {name}`TauCeti.chartedSpaceOfModelProd` of Mathlib's
product charts {name}`prodChartedSpace`. For normed spaces {lean}`H` and {lean}`H'`, they make
$`M \times N` a manifold for the model $`\mathcal{I}(\mathbb{k}, H \times H')`
({forward}`TauCeti.isManifold_chartedSpaceProd`). -/
noncomputable abbrev chartedSpaceProd : ChartedSpace (H × H') (M × N) :=
  chartedSpaceOfModelProd H H' (M × N)

end

attribute [local instance low] chartedSpaceProd

section

variable {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The preferred chart of $`M \times N` at {lean}`x`, for the product charts with values in
$`H \times H'`, is the product of the preferred charts at {lean}`x.1` and at {lean}`x.2`. -/
@[simp, mfld_simps]
theorem chartedSpaceProd_chartAt (x : M × N) :
    chartAt (H × H') x = (chartAt H x.1).prod (chartAt H' x.2) :=
  (rfl)

end

variable {𝕜 E E' M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]

/-- The product charts of $`M \times N` are $`C^n`-compatible for the model
$`\mathcal{I}(\mathbb{k}, E \times E')`. -/
theorem isManifold_chartedSpaceProd [IsManifold 𝓘(𝕜, E) n M] [IsManifold 𝓘(𝕜, E') n N] :
    IsManifold 𝓘(𝕜, E × E') n (M × N) :=
  isManifold_chartedSpaceOfModelProd

/-- The preferred extended chart of $`M \times N` at {lean}`x`, for the model
$`\mathcal{I}(\mathbb{k}, E \times E')` and the product charts with values in $`E \times E'`, is the
product of the preferred extended charts at {lean}`x.1` and at {lean}`x.2`. This is not a
{tactic}`simp` lemma: {tactic}`simp` unfolds {name}`extChartAt` on the left-hand side, and then
closes the goal with {name}`TauCeti.chartedSpaceProd_chartAt`. -/
theorem extChartAt_chartedSpaceProd (x : M × N) :
    extChartAt 𝓘(𝕜, E × E') x = (extChartAt 𝓘(𝕜, E) x.1).prod (extChartAt 𝓘(𝕜, E') x.2) := by
  rw [modelWithCornersSelf_prod]
  exact extChartAt_prod x

end TauCeti
