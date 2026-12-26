/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Bundling families of continuous maps into {name}`PiLp`

Since {forward_lean}`PiLp p E` carries the product topology for any index type $`\iota` and exponent
$`p : \mathbb{R}\ge0\infty`, a family of continuous maps $`f : \forall i,\ C(X, E(i))` bundles into
the continuous map in $`C(X, \operatorname{PiLp}(p, E))` given by {forward}`ContinuousMap.piLp`
applied to $`p` and $`f`, via {forward_lean}`WithLp.toLp p`.
Coordinate projection gives the inverse map, identifying $`(\forall i,\ C(X, E(i)))` with
$`C(X, \operatorname{PiLp}(p, E))` ({forward}`ContinuousMap.piLpEquiv`), and
{forward}`ContinuousMap.piLp` commutes with pointwise $`0`, $`+`, $`-`, subtraction, and scalar
multiplication whenever the coordinate spaces carry the corresponding continuous operations;
{forward_lean}`PiLp p E` then carries them too ({module}`TauCeti.Analysis.Normed.Lp.PiLp.Topology`).

## Main declarations

* {forward}`ContinuousMap.piLp`: bundle $`\forall i,\ C(X, E(i))` into
  $`C(X, \operatorname{PiLp}(p, E))`.
* {forward}`ContinuousMap.piLpEquiv`: the equivalence
  $`(\forall i,\ C(X, E(i))) \simeq C(X, \operatorname{PiLp}(p, E))`.
-/

public section

open scoped ENNReal

namespace ContinuousMap

variable {X ι : Type*} [TopologicalSpace X] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]

/-- Bundle a family of continuous maps {lean}`∀ i, C(X, E i)` into a continuous map into
{lean}`PiLp p E`. -/
def piLp (p : ℝ≥0∞) (f : ∀ i, C(X, E i)) : C(X, PiLp p E) where
  toFun x := WithLp.toLp p fun i ↦ f i x
  continuous_toFun := (PiLp.continuous_toLp p E).comp (ContinuousMap.pi f).continuous

/-- Evaluating {name}`ContinuousMap.piLp` collects the pointwise values in {name}`PiLp`. -/
@[simp]
theorem piLp_apply (p : ℝ≥0∞) (f : ∀ i, C(X, E i)) (x : X) :
    piLp p f x = WithLp.toLp p fun i ↦ f i x :=
  (rfl)

/-- Bundling a family of continuous maps {lean}`∀ i, C(X, E i)` into {lean}`C(X, PiLp p E)` as an
equivalence. -/
def piLpEquiv (p : ℝ≥0∞) : (∀ i, C(X, E i)) ≃ C(X, PiLp p E) where
  toFun := piLp p
  invFun g i := ⟨fun x ↦ g x i, (PiLp.continuous_apply p E i).comp g.continuous⟩
  left_inv _ := funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ PiLp.ext fun _ ↦ rfl

/-- Applying {name}`ContinuousMap.piLpEquiv` applies {name}`ContinuousMap.piLp`. -/
@[simp]
theorem piLpEquiv_apply (p : ℝ≥0∞) (f : ∀ i, C(X, E i)) :
    piLpEquiv p f = piLp p f :=
  (rfl)

/-- Evaluating {lean}`(ContinuousMap.piLpEquiv (X := X) (E := E) p).symm` projects onto the
{lean}`i`-th coordinate. -/
@[simp]
theorem piLpEquiv_symm_apply (p : ℝ≥0∞) (g : C(X, PiLp p E)) (i : ι) (x : X) :
    (piLpEquiv p).symm g i x = g x i :=
  (rfl)

/-- {name}`ContinuousMap.piLp` sends the zero family to $`0`. -/
@[simp]
theorem piLp_zero (p : ℝ≥0∞) [∀ i, AddCommGroup (E i)] :
    piLp p (0 : ∀ i, C(X, E i)) = 0 :=
  ContinuousMap.ext fun _ ↦ rfl

/-- {name}`ContinuousMap.piLp` preserves addition. -/
@[simp]
theorem piLp_add (p : ℝ≥0∞) [∀ i, AddCommGroup (E i)] [∀ i, ContinuousAdd (E i)]
    (f g : ∀ i, C(X, E i)) :
    piLp p (f + g) = piLp p f + piLp p g :=
  ContinuousMap.ext fun _ ↦ rfl

/-- {name}`ContinuousMap.piLp` commutes with negation. -/
@[simp]
theorem piLp_neg (p : ℝ≥0∞) [∀ i, AddCommGroup (E i)] [∀ i, ContinuousNeg (E i)]
    (f : ∀ i, C(X, E i)) :
    piLp p (-f) = -piLp p f :=
  ContinuousMap.ext fun _ ↦ rfl

/-- {name}`ContinuousMap.piLp` preserves subtraction. -/
@[simp]
theorem piLp_sub (p : ℝ≥0∞) [∀ i, AddCommGroup (E i)] [∀ i, ContinuousSub (E i)]
    (f g : ∀ i, C(X, E i)) :
    piLp p (f - g) = piLp p f - piLp p g :=
  ContinuousMap.ext fun _ ↦ rfl

/-- {name}`ContinuousMap.piLp` commutes with scalar multiplication. -/
@[simp]
theorem piLp_smul {R : Type*} (p : ℝ≥0∞) [∀ i, SMul R (E i)] [∀ i, ContinuousConstSMul R (E i)]
    (c : R) (f : ∀ i, C(X, E i)) :
    piLp p (c • f) = c • piLp p f :=
  ContinuousMap.ext fun _ ↦ rfl

end ContinuousMap
