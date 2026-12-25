/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Inversion of convolutions

On a measurable division monoid, such as a measurable group, inversion reverses the order of a
convolution of s-finite measures:
$`\operatorname{inv}(\mu \ast_m \nu) = \operatorname{inv}(\nu) \ast_m \operatorname{inv}(\mu)`,
since $`(x \cdot y)^{-1} = y^{-1} \cdot x^{-1}`. In additive notation, negation of a convolution is
the convolution of the negations, in the opposite order.

## Main results

* {forward}`MeasureTheory.Measure.inv_mconv`:
  $`\operatorname{inv}(\mu \ast_m \nu) = \operatorname{inv}(\nu) \ast_m \operatorname{inv}(\mu)` for
  s-finite $`\mu` and $`\nu`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean][FloorFibre], declaration
  [New.Floors.inv\_mconv][FloorFibre-424].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorFibre]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean
[FloorFibre-424]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean#L424
-/

public section

namespace MeasureTheory.Measure

/-- *Inversion reverses convolutions.* The image under inversion of the convolution {lean}`μ ∗ₘ ν`
of two s-finite measures is the convolution of their images in the opposite order. -/
@[to_additive /-- *Negation reverses convolutions.* The image under negation of the convolution
$`\mu * \nu` of two s-finite measures is the convolution of their images in the opposite order. -/]
theorem inv_mconv {G : Type*} [DivisionMonoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.inv, lintegral_map hf measurable_inv, lintegral_mconv (by fun_prop),
    lintegral_lintegral_swap (by fun_prop), lintegral_mconv hf]
  simp (disch := fun_prop) only [Measure.inv, lintegral_map, _root_.mul_inv_rev]
  rw [lintegral_map (by fun_prop) measurable_inv]

end MeasureTheory.Measure
