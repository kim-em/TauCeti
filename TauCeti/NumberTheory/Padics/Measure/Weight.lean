/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighting measures by continuous functions

For a continuous function $`g : C(X, R)` and a measure $`\mu` on $`X` (Mathlib's
{name}`AbstractMeasure`, an $`R`-linear functional on $`C(X, R)`), the _weighted measure_
$`\operatorname{weight}(g, \mu)` integrates $`f` to $`\mu(g \cdot f)`; informally,
$`d(\operatorname{weight}(g, \mu)) = g \, d\mu`. This is an operator on the existing measure
carrier, not a new kind of measure. Weighting by the coordinate function $`x` on $`\mathbb{Z}_p` is
the operation whose Amice transform is the Mahler derivation, and weighting by the characteristic
function of a clopen set is restriction to that set followed by extension by zero.

Weighting needs multiplication on $`C(X, R)` to be continuous for the compact-open topology, which
the hypothesis {name}`ContinuousMul` on $`C(X, R)` records; instance search supplies it when $`X` is
locally compact and $`R` is a topological ring, and also when $`X` is compact and $`R` is a normed
ring.

## Main definitions

* {forward}`AbstractMeasure.weight` applied to $`g`: the $`R`-linear operator
  $`\mu \mapsto (f \mapsto \mu(g \cdot f))`.

## Main results

* {forward}`AbstractMeasure.weight_mul`:
  $`\operatorname{weight}(g \cdot h) = \operatorname{weight}(g) \circ \operatorname{weight}(h)`.
* {forward}`AbstractMeasure.weight_dirac`:
  $`\operatorname{weight}(g, \delta_x) = g(x) \bullet \delta_x`.
* {forward}`AbstractMeasure.map_weight`: weighting is natural for pushforward.
* {forward}`AbstractMeasure.iterate_weight_apply`: the $`k`-th iterate of
  {forward}`AbstractMeasure.weight` applied to $`g` integrates $`f` to $`\mu(g^k \cdot f)`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.2.
-/

public noncomputable section

open scoped AbstractMeasure

namespace AbstractMeasure

variable {X Y R E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E] [ContinuousSMul R E]
  [ContinuousMul C(X, R)]

/-- The measure $`\mu` weighted by the continuous function {lean}`g`, which integrates $`f` to
$`\mu(g \cdot f)`. -/
def weight (g : C(X, R)) : AbstractMeasure X R E →ₗ[R] AbstractMeasure X R E where
  toFun μ := μ ∘L
    { toLinearMap := LinearMap.mulLeft R g, cont := continuous_const.mul continuous_id }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem weight_apply (g : C(X, R)) (μ : AbstractMeasure X R E) (f : C(X, R)) :
    weight g μ f = μ (g * f) := (rfl)

@[simp]
theorem weight_one (μ : AbstractMeasure X R E) : weight 1 μ = μ := by
  ext; simp

theorem weight_mul (g h : C(X, R)) (μ : AbstractMeasure X R E) :
    weight (g * h) μ = weight g (weight h μ) := by
  ext f; simp [mul_left_comm, mul_assoc]

theorem weight_add (g h : C(X, R)) (μ : AbstractMeasure X R E) :
    weight (g + h) μ = weight g μ + weight h μ := by
  ext f; simp [add_mul]

/-- Weighting by a constant function is scalar multiplication. -/
@[simp]
theorem weight_const (r : R) (μ : AbstractMeasure X R E) :
    weight (ContinuousMap.const X r) μ = r • μ := by
  ext f
  have hf : ContinuousMap.const X r * f = r • f := by ext; simp
  simp [hf]

@[simp]
theorem weight_zero (μ : AbstractMeasure X R E) : weight 0 μ = 0 := by
  simpa using weight_const (X := X) (0 : R) μ

@[simp]
theorem weight_dirac (g : C(X, R)) (x : X) : weight g (dirac R x) = g x • dirac R x := by
  ext f; simp

/-- The {lean}`k`-th iterate of weighting by {lean}`g` is weighting by $`g^k`, evaluated on test
functions. -/
theorem iterate_weight_apply (g : C(X, R)) (k : ℕ) (μ : AbstractMeasure X R E) (f : C(X, R)) :
    ((weight g)^[k] μ) f = μ (g ^ k * f) := by
  induction k generalizing μ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, weight_apply, pow_succ', mul_assoc]

/-- Weighting is natural for pushforward: pushing forward {lean}`μ` weighted by $`g \circ h` along
{lean}`h` is the pushforward of {lean}`μ` weighted by {lean}`g`. -/
theorem map_weight [ContinuousMul C(Y, R)] (h : C(X, Y)) (g : C(Y, R))
    (μ : AbstractMeasure X R E) :
    map h (weight (g.comp h) μ) = weight g (map h μ) := by
  ext f; simp

end AbstractMeasure
