/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cayley coordinates of complex structures with a prescribed composite

Let $`J_0` and $`J` be complex structures on a real vector space $`V`, and let $`a \colon V \to W`
($`\mathbb{R}`-linear) be a linear map, for instance a covector. The Cayley transform of $`J`
relative to $`J_0` is $`C = -(1 + J_0 J)(1 - J_0 J)^{-1}`
({name}`TauCeti.AlmostComplexStructure.cayley`). This file shows that the condition
$`a \circ J = a \circ J_0` reads, in the Cayley coordinate, as the linear condition $`a \circ C = 0`
({forward}`TauCeti.AlmostComplexStructure.comp_cayley_eq_zero_iff`), whenever $`1 - J_0 J` is
invertible, as it is for two structures tamed by a common symplectic form
({name}`TauCeti.SymplecticForm.Tames.isUnit_one_sub_mul`).

Both conditions are equivalent to $`a \circ (1 + J_0 J) = 0`
({forward}`TauCeti.AlmostComplexStructure.comp_one_add_mul_eq_zero_iff`). Indeed $`a(v + J_0(J(v)))`
vanishes for all $`v` exactly when $`a(J(w)) = a(J_0(w))` for all $`w`, by taking $`v = J(w)` and
using $`J^2 = -1`.

The endomorphisms $`C` with $`a \circ C = 0` form a linear subspace. So the complex structures $`J`
tamed by a symplectic form $`\omega` with $`a \circ J = a \circ J_0`, for an $`\omega`-compatible
$`J_0`, correspond to a convex subset of the Cayley ball of $`\omega` at $`J_0`
({name}`TauCeti.SymplecticForm.cayleyBall`), containing $`0` and stable under scaling by
$`t \in [0, 1]`: the segments and contractions which the Cayley chart provides stay among them. An
example is a pair of covectors $`a` and $`b` and the structures with $`a \circ J = -b`. On the
cylindrical end of a Liouville completion, with $`a = dr` the derivative of the radial coordinate
and $`b = \alpha` the Liouville form, these are the structures of contact type, along which
pseudoholomorphic curves satisfy a maximum principle.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.comp_one_add_mul_eq_zero_iff`: $`a \circ (1 + J_0 J) = 0`
  exactly when $`a \circ J = a \circ J_0`.
* {forward}`TauCeti.AlmostComplexStructure.comp_cayley_eq_zero`: if $`a \circ J = a \circ J_0`, the
  Cayley transform of $`J` relative to $`J_0` is killed by $`a`.
* {forward}`TauCeti.AlmostComplexStructure.comp_cayley_eq_zero_iff`: the converse, when $`1 - J_0 J`
  is invertible.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Section 2.5 (the Cayley chart on tame and compatible complex structures).
-/

public section

noncomputable section

namespace TauCeti.AlmostComplexStructure

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {J₀ J : AlmostComplexStructure V} {a : V →ₗ[ℝ] W}

/-- A linear map {lean}`a` kills $`1 + J_0 J` exactly when $`a \circ J = a \circ J_0`. -/
theorem comp_one_add_mul_eq_zero_iff :
    a ∘ₗ (1 + J₀.toLinearMap * J.toLinearMap) = 0 ↔
      a ∘ₗ J.toLinearMap = a ∘ₗ J₀.toLinearMap := by
  have key (v : V) : (a ∘ₗ (1 + J₀.toLinearMap * J.toLinearMap)) v = a v + a (J₀ (J v)) := by
    simp
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · -- Evaluate at `v = J w`, where `J₀ J v = -J₀ w`.
    have hw := key (J w)
    rw [h, apply_apply, map_neg, map_neg, LinearMap.zero_apply] at hw
    exact add_neg_eq_zero.1 hw.symm
  · -- At `J v`, the hypothesis reads `a (J (J v)) = a (J₀ (J v))`, that is `-a v = a (J₀ J v)`.
    have hv := LinearMap.congr_fun h (J v)
    simp only [LinearMap.comp_apply, apply_apply, map_neg] at hv
    rw [key, LinearMap.zero_apply, ← hv, add_neg_cancel]

/-- *Structures with a prescribed composite have Cayley coordinates killed by it.* If
$`a \circ J = a \circ J_0`, then {lean}`a` kills the Cayley transform $`C`, that is
{lean}`J₀.cayley J`. -/
theorem comp_cayley_eq_zero (h : a ∘ₗ J.toLinearMap = a ∘ₗ J₀.toLinearMap) :
    a ∘ₗ J₀.cayley J = 0 := by
  rw [cayley_def, LinearMap.comp_neg, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    comp_one_add_mul_eq_zero_iff.2 h, LinearMap.zero_comp, neg_zero]

/-- *Prescribed composites in the Cayley chart.* When $`1 - J_0 J` is invertible, as for two
structures tamed by a common symplectic form, a linear map {lean}`a` kills the Cayley transform
{lean}`J₀.cayley J` exactly when $`a \circ J = a \circ J_0`. -/
theorem comp_cayley_eq_zero_iff (hu : IsUnit (1 - J₀.toLinearMap * J.toLinearMap)) :
    a ∘ₗ J₀.cayley J = 0 ↔ a ∘ₗ J.toLinearMap = a ∘ₗ J₀.toLinearMap := by
  refine ⟨fun h ↦ comp_one_add_mul_eq_zero_iff.1 ?_, comp_cayley_eq_zero⟩
  -- `C (1 - J₀ J) = -(1 + J₀ J)`, so `a ∘ (1 + J₀ J) = -(a ∘ C) ∘ (1 - J₀ J) = 0`.
  rw [← neg_neg (1 + J₀.toLinearMap * J.toLinearMap), ← cayley_mul_one_sub_mul hu,
    LinearMap.comp_neg, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h, LinearMap.zero_comp,
    neg_zero]

end TauCeti.AlmostComplexStructure
