/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Swapping the factors of a product integral of a difference

Swapping the coordinates of a pair turns $`x - y` into its negative. So, for an even function $`f`
on an additive group, the integral of $`f(x - y)` against $`\nu \otimes \mu` equals the one against
$`\mu \otimes \nu` ({forward}`MeasureTheory.integral_prod_swap_comp_sub`). This is Mathlib's
{name}`MeasureTheory.integral_prod_swap` for a kernel depending only on the difference, such as the
logarithmic kernel $`\log |x - y|` or the Gaussian kernel $`\exp (-s (x - y)^2)`.
-/

public section

namespace MeasureTheory

/-- For an even function {lean}`f` on an additive group, the integral of $`f(x - y)` against
$`\nu \otimes \mu` equals the one against $`\mu \otimes \nu`. -/
theorem integral_prod_swap_comp_sub {G E : Type*} [AddGroup G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : ∀ t, f (-t) = f t)
    (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    ∫ z, f (z.1 - z.2) ∂ν.prod μ = ∫ z, f (z.1 - z.2) ∂μ.prod ν := by
  rw [← integral_prod_swap (μ := μ) (ν := ν)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub z.1 z.2, hf]

end MeasureTheory
