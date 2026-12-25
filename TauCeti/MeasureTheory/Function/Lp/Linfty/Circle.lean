/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import TauCeti.Analysis.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Circle-valued functions as unitaries in $`L^\infty`

{forward}`MeasureTheory.Lp.unitaryOfCircle` gives a unitary symbol for multiplication on $`L^2`
from an almost everywhere measurable circle-valued function.
-/

public noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Circle}

/-- An almost everywhere measurable circle-valued function is essentially bounded in $`\mathbb{C}`.
-/
theorem _root_.AEMeasurable.memLp_coe_circle (hf : AEMeasurable f μ) :
    MemLp (fun x ↦ (f x : ℂ)) ∞ μ :=
  memLp_top_of_bound (Circle.measurable_coe.comp_aemeasurable hf).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (f x).norm_coe.le)

/-- The unitary in $`L^\infty(\mu)` represented by the complex values of {lean}`f`. -/
def unitaryOfCircle (hf : AEMeasurable f μ) : unitary (Lp ℂ ∞ μ) := by
  let u := hf.memLp_coe_circle.toLp _
  refine ⟨u, Unitary.mem_iff_star_mul_self.mpr (Lp.ext ?_)⟩
  filter_upwards [coeFn_mul (star u) u, coeFn_star u, hf.memLp_coe_circle.coeFn_toLp,
    coeFn_one (μ := μ) (E := ℂ)] with x hm hs hu h₁
  simp only [hm, Pi.mul_apply, hs, Pi.star_apply, u, hu, h₁, Pi.one_apply]
  exact (Circle.coe_mem_unitary _).1

/-- The underlying $`L^\infty` function agrees with {lean}`f` almost everywhere. -/
theorem coeFn_unitaryOfCircle (hf : AEMeasurable f μ) :
    (unitaryOfCircle hf : Lp ℂ ∞ μ) =ᵐ[μ] fun x ↦ (f x : ℂ) :=
  hf.memLp_coe_circle.coeFn_toLp

end MeasureTheory.Lp
