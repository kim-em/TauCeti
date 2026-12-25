/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate multiplication on $`L^p([0, 1])`

Defines the essentially bounded coordinate symbol {forward}`TauCeti.unitInterval.coordLp`
($`t \mapsto (t : \mathbb{C})`) on the unit interval with Lebesgue measure and proves that
multiplication by {forward (full := TauCeti.unitInterval.coordLp)}`coordLp` on
$`L^p(\operatorname{unitInterval}, E)` (with respect to Lebesgue measure) ($`1 \le p \le \infty`)
has no eigenvalues.

## Main declarations

* {forward}`TauCeti.unitInterval.coordLp`: the coordinate symbol $`t \mapsto (t : \mathbb{C})` in
  {lean}`MeasureTheory.Lp ℂ (⊤ : ENNReal) (MeasureTheory.volume : MeasureTheory.Measure unitInterval)`.
* {forward}`TauCeti.unitInterval.coeFn_coordLp`:
  {forward (full := TauCeti.unitInterval.coordLp)}`coordLp` agrees with
  $`t \mapsto (t : \mathbb{C})` almost everywhere.
* {forward}`TauCeti.unitInterval.star_coordLp`:
  {forward (full := TauCeti.unitInterval.coordLp)}`coordLp` is self-adjoint.
* {forward}`TauCeti.unitInterval.not_hasEigenvalue_multiplicationOperator_coordLp`: multiplication
  by {forward (full := TauCeti.unitInterval.coordLp)}`coordLp` on $`L^p(\operatorname{volume}; E)`
  has no eigenvalues.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

/-- The bounded coordinate symbol $`t \mapsto (t : \mathbb{C})` in
{lean}`Lp ℂ ∞ (volume : Measure unitInterval)`. -/
def coordLp : Lp ℂ ∞ (volume : Measure I) :=
  ContinuousMap.toLp ∞ (volume : Measure I) ℂ
    ⟨fun t : I ↦ ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtypeVal⟩

/-- Almost everywhere on {name}`unitInterval`, {name}`coordLp` evaluates to
$`t \mapsto (t : \mathbb{C})`. -/
theorem coeFn_coordLp :
    ⇑coordLp =ᵐ[volume] fun t : I ↦ ((t : ℝ) : ℂ) := by
  rw [coordLp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure I)
    ⟨fun t : I ↦ ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtypeVal⟩] with t ht
  rw [ht, ContinuousMap.coe_mk]

/-- The real-valued coordinate symbol {name}`coordLp` is self-adjoint. -/
@[simp]
theorem star_coordLp : star coordLp = coordLp :=
  Lp.star_eq_self_of_ae_eq_ofReal coeFn_coordLp

/-- Multiplication by the coordinate function $`t \mapsto (t : \mathbb{C})` on
{lean}`Lp E p (volume : Measure I)` ($`1 \le p \le \infty`) has no eigenvalues. -/
theorem not_hasEigenvalue_multiplicationOperator_coordLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) :
    ¬ Module.End.HasEigenvalue
      (Lp.multiplicationOperator (E := E) (p := p) coordLp).toLinearMap c := by
  have hnull : ∀ᵐ t : I ∂volume, ((t : ℝ) : ℂ) ≠ c := by
    rw [ae_iff]
    exact Set.Subsingleton.measure_zero
      (fun _ hx _ hy ↦ Subtype.ext (Complex.ofReal_injective
        ((not_not.mp hx).trans (not_not.mp hy).symm))) volume
  refine Lp.not_hasEigenvalue_multiplicationOperator coordLp ?_
  filter_upwards [coeFn_coordLp, hnull] with t ht hne
  rwa [ht]

end TauCeti.unitInterval

end
