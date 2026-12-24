/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts of the total space of a fibre bundle with values in a product

Mathlib charts the total space of a fibre bundle with fibre $`F` over a charted space modelled on
$`\mathit{HB}` by the trivializations of the bundle followed by the charts of the base
({name}`FiberBundle.chartedSpace`), with values in the type synonym {name}`ModelProd` of
$`\mathit{HB}` and $`F`. The same charts take values in the product $`\mathit{HB} \times F`: they
are the charts {name}`TauCeti.chartedSpaceOfModelProd` of Mathlib's charts of the total space. When
the base is modelled on a normed space $`E` and the fibre $`F` is a normed space, this reads the
total space as modelled on the normed space $`E \times F`, as needed, for instance, to give it a
homological orientation modelled on $`E \times F`.

Like {name}`TauCeti.chartedSpaceProd` for products of charted spaces,
{forward}`TauCeti.chartedSpaceTotalSpaceProd` is not a global instance: it would give the total
space a second charted-space structure. It is meant to be used as a local instance.

## Main definitions

* {forward}`TauCeti.chartedSpaceTotalSpaceProd`: the charts of the total space of a fibre bundle,
  with values in $`\mathit{HB} \times F`.
-/

public section

open Bundle

namespace TauCeti

variable (HB F : Type*) {B : Type*} (E : B → Type*) [TopologicalSpace HB] [TopologicalSpace B]
  [ChartedSpace HB B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The charts of the total space of a fibre bundle with fibre {lean}`F` over a charted space
modelled on {lean}`HB`, with values in the product {lean}`HB × F` rather than in Mathlib's type
synonym {lean}`ModelProd HB F` ({name}`FiberBundle.chartedSpace`): the charts
{name}`TauCeti.chartedSpaceOfModelProd` of the total space. It is meant to be used as a local
instance. -/
noncomputable abbrev chartedSpaceTotalSpaceProd : ChartedSpace (HB × F) (TotalSpace F E) :=
  chartedSpaceOfModelProd HB F (TotalSpace F E)

end TauCeti
