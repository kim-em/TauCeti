/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The measure on finite products of the mixed space

For a number field $`K` and a finite type $`\iota`, the volume of
$`\iota \to \operatorname{mixedSpace}(K)` is the product of the volumes of the factors. Instance
search does not find on its own that it is an additive Haar measure, nor that the Borel structure of
$`\iota \to \operatorname{mixedSpace}(K)` is that of its sup-norm topology; this file provides both
instances, for use by the geometry of numbers and by Fourier analysis on
$`(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2})^{\iota}`.

## Main declarations

* {forward}`NumberField.mixedEmbedding.instIsAddHaarMeasureVolumePi`,
  {forward}`NumberField.mixedEmbedding.instBorelSpacePi`: the volume of
  $`\iota \to \operatorname{mixedSpace}(K)` is an additive Haar measure for its Borel structure.

The statements use {syntax command}`open scoped Classical` for the {name}`Fintype` instances of
the real and complex places that the metric and the measure of $`\operatorname{mixedSpace}(K)`
need, as Mathlib does.
-/

public section

open MeasureTheory NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

namespace NumberField.mixedEmbedding

open scoped Classical in
/-- The volume of {lean}`ι → mixedSpace K`, the product of the volumes of the factors, is an
additive Haar measure. Instance search does not find this through
{name}`Measure.pi.isAddHaarMeasure`, whose hypothesis on the factors it fails to resolve for
{lean}`mixedSpace K`. -/
instance instIsAddHaarMeasureVolumePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure :=
  @Measure.pi.isAddHaarMeasure ι _ _ _ _ _ _ _ _ fun _ ↦ inferInstance

open scoped Classical in
/-- The Borel structure of {lean}`ι → mixedSpace K` for the topology of its sup norm. Instance
search does not identify that topology with the product topology on its own. -/
instance instBorelSpacePi :
    @BorelSpace (ι → mixedSpace K) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
  @Pi.borelSpace ι _ _ _ _ _ fun _ ↦ inferInstance

end NumberField.mixedEmbedding
