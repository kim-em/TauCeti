/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank of a continuous family of projections

Let $`p`, a map from $`B` to the continuous $`\Bbbk`-linear maps from $`F` to $`F`, be a continuous
family of idempotent operators on a Banach space $`F`. Near any $`x_0`, the intertwiner
{name}`TauCeti.intertwiner` of $`p(x_0)` and $`p(x)`, which is
$`p(x) \cdot p(x_0) + (1 - p(x)) \cdot (1 - p(x_0))`, is invertible, since it equals $`1` at
$`x_0` and the units of the algebra of continuous $`\Bbbk`-linear maps from $`F` to $`F` form an
open set. It then
carries the range of $`p x_0` isomorphically onto the range of $`p(x)`
({name}`ContinuousLinearMap.IsIdempotentElem.rangeEquiv`), so the ranges of nearby projections are
isomorphic and the rank of the family is locally constant. No compactness, separation or
finite-dimensionality is assumed of the base or the fibres.

## Main results

* {forward}`TauCeti.isOpen_setOf_isUnit_intertwiner`: the intertwining operator of a continuous
  family is invertible on an open set, and {forward}`TauCeti.continuousOn_inverse_intertwiner`: its
  inverse is continuous there.
* {forward}`TauCeti.eventually_nonempty_continuousLinearEquiv_range`: the ranges of nearby
  projections in a continuous family are isomorphic.
* {forward}`TauCeti.isLocallyConstant_finrank_range`: the rank of a continuous family of projections
  is locally constant.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Springer, Chapter I, §4.6.
-/

public section

open Topology Filter
open scoped Ring

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : B → F →L[𝕜] F}

/-- The intertwiner
$`\operatorname{intertwiner}(p(x_0), p(x)) = p(x) \cdot p(x_0) + (1 - p(x)) \cdot (1 - p(x_0))` of a
continuous family of operators depends continuously on $`x`. -/
theorem continuous_intertwiner (hp : Continuous p) (x₀ : B) :
    Continuous fun x ↦ intertwiner (p x₀) (p x) := by
  simp only [intertwiner_def]
  exact (hp.mul continuous_const).add ((continuous_const.sub hp).mul continuous_const)

variable [CompleteSpace F]

/-- The points at which the intertwiner $`\operatorname{intertwiner}(p(x_0), p(x))` of a continuous
family of operators is invertible form an open set. -/
theorem isOpen_setOf_isUnit_intertwiner (hp : Continuous p) (x₀ : B) :
    IsOpen {x | IsUnit (intertwiner (p x₀) (p x))} :=
  Units.isOpen.preimage (continuous_intertwiner hp x₀)

/-- The inverse of the intertwiner {lean}`intertwiner (p x₀) (p x)` of a continuous family of
operators depends continuously on {lean}`x` where the intertwiner is invertible. -/
theorem continuousOn_inverse_intertwiner (hp : Continuous p) (x₀ : B) :
    ContinuousOn (fun x ↦ (intertwiner (p x₀) (p x))⁻¹ʳ)
      {x | IsUnit (intertwiner (p x₀) (p x))} :=
  fun _ hx ↦ ((NormedRing.inverse_continuousAt hx.unit).comp_of_eq
    (continuous_intertwiner hp x₀).continuousAt hx.unit_spec.symm).continuousWithinAt

/-- The ranges of nearby projections in a continuous family are isomorphic. -/
theorem eventually_nonempty_continuousLinearEquiv_range (hp : Continuous p)
    (hidem : ∀ x, IsIdempotentElem (p x)) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((p x₀).range ≃L[𝕜] (p x).range) := by
  filter_upwards [(isOpen_setOf_isUnit_intertwiner hp x₀).mem_nhds
    (hidem x₀).isUnit_intertwiner_self] with x (hx : IsUnit (intertwiner (p x₀) (p x)))
  exact ⟨ContinuousLinearMap.IsIdempotentElem.rangeEquiv (hidem x₀) (hidem x) hx⟩

/-- *The rank of a continuous family of projections is locally constant.* -/
theorem isLocallyConstant_finrank_range (hp : Continuous p)
    (hidem : ∀ x, IsIdempotentElem (p x)) :
    IsLocallyConstant fun x ↦ Module.finrank 𝕜 ((p x).range) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_range hp hidem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.finrank_eq.symm

end TauCeti
