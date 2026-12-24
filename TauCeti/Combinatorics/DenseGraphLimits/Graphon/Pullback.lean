/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading a graphon on another carrier

A graphon on $`(\Omega, \mu)` may be read on any other probability space through a measurable map
$`f : \Omega' \to \Omega`, by evaluating it at the images of both arguments:
$`\operatorname{comap}(W, f, hf, \mu')(x, y) = W(f(x), f(y))`. Symmetry, measurability and the
$`[0, 1]` range all survive, so the result is again a graphon.

This is {name (full := TauCeti.DenseGraphLimits.SymmKernel.comap)}`SymmKernel.comap` with the range
constraint carried along, and it is the object that makes the cross-carrier theory run: the two
graphons compared by the cut distance live on different spaces, and a coupling $`\pi` of their
carriers turns both into graphons on $`(\Omega_1 \times \Omega_2, \pi)` — the pullbacks along the
two coordinate projections, whose difference is
{name (scope := "TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Coupling")}`TauCeti.DenseGraphLimits.overlayDiff`.
Nothing here needs $`f` to be measure preserving; that hypothesis enters only where an _integral_ is
transported, as in
{name (scope := "TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Pullback")}`TauCeti.DenseGraphLimits.homDensity_comap`.

## Main definitions

* {forward}`TauCeti.DenseGraphLimits.Graphon.comap` — the pullback of a graphon along a measurable
  map.

## Main results

* {forward (full := TauCeti.DenseGraphLimits.Graphon.comap_apply)}`Graphon.comap_apply` — the
  eliminator $`\operatorname{comap}(W, f, hf, \mu')(x, y) = W(f(x), f(y))`;
* {forward (full := TauCeti.DenseGraphLimits.Graphon.toSymmKernel_comap)}`Graphon.toSymmKernel_comap`
  — the pullback of a graphon is the pullback of its kernel, which is how the cut norm and the
  kernel algebra see it;
* {forward (full := TauCeti.DenseGraphLimits.Graphon.comap_id)}`Graphon.comap_id`,
  {forward (full := TauCeti.DenseGraphLimits.Graphon.comap_comap)}`Graphon.comap_comap`,
  {forward (full := TauCeti.DenseGraphLimits.Graphon.comap_const)}`Graphon.comap_const` —
  functoriality and the constant graphon.

## References

* S. Janson, _Graphons, cut norm and distance, couplings and rearrangements_, NYJM Monographs 4
  (2013), §6.
-/

public section

noncomputable section

open MeasureTheory

open scoped unitInterval

namespace TauCeti

namespace DenseGraphLimits

namespace Graphon

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The *pullback of a graphon along a measurable map* $`f : \Omega' \to \Omega`, acting on both
arguments: {lean}`∀ x y, W.comap f hf μ' x y = W (f x) (f y)`.

The underlying kernel is {name}`SymmKernel.comap`, so symmetry, measurability and boundedness are
inherited from there; the $`[0, 1]` range is inherited pointwise. As for kernels, no hypothesis on
either measure is needed — {lean}`μ'` only has to be a probability measure for the result to be a
_graphon_ at all.

The argument order follows {name}`SymmKernel.comap`: the map first, then its measurability, then the
carrier measure of the result, which the data does not determine. -/
def comap (W : Graphon Ω μ) (f : Ω' → Ω) (hf : Measurable f) (μ' : Measure Ω')
    [IsProbabilityMeasure μ'] : Graphon Ω' μ' where
  toSymmKernel := W.toSymmKernel.comap f hf μ'
  mem01' x y := by
    -- `mem01'` is stated through the inherited raw `toFun` field. Since `SymmKernel.comap` is
    -- opaque, expose its coercion definitionally before applying its public evaluation lemma.
    change W.toSymmKernel.comap f hf μ' x y ∈ Set.Icc 0 1
    simpa only [SymmKernel.comap_apply, coe_toSymmKernel] using W.mem_Icc (f x) (f y)

variable (W : Graphon Ω μ) (f : Ω' → Ω) (hf : Measurable f) (μ' : Measure Ω')
  [IsProbabilityMeasure μ']

/-- Pulling back a graphon evaluates it after applying the map to both arguments. -/
@[simp]
theorem comap_apply (x y : Ω') : W.comap f hf μ' x y = W (f x) (f y) := by
  exact SymmKernel.comap_apply W.toSymmKernel f hf μ' x y

/-- The underlying kernel of a pulled-back graphon is the pullback of its kernel. This is the form
the cut norm and the kernel algebra consume, so it is the bridge between this file and
{module -checked}`TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback`. -/
@[simp]
theorem toSymmKernel_comap : (W.comap f hf μ').toSymmKernel = W.toSymmKernel.comap f hf μ' := by
  ext x y
  simp

/-- Pulling back along the identity is the identity. -/
@[simp]
theorem comap_id : W.comap id measurable_id μ = W := by ext; simp

/-- Pullbacks compose contravariantly. -/
@[simp]
theorem comap_comap (g : Ω'' → Ω') (hg : Measurable g) (μ'' : Measure Ω'')
    [IsProbabilityMeasure μ''] :
    (W.comap f hf μ').comap g hg μ'' = W.comap (f ∘ g) (hf.comp hg) μ'' := by ext; simp

/-- The constant graphon pulls back to the constant graphon with the same parameter. -/
@[simp]
theorem comap_const (p : I) : (const μ p).comap f hf μ' = const μ' p := by ext; simp

end Graphon

end DenseGraphLimits

end TauCeti
