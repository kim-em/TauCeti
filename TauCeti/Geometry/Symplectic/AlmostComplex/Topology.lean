/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Geometry.Symplectic.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The topology on linear complex structures

The complex structures of a finite-dimensional real normed space carry the topology induced by
the operator norm of their endomorphisms. Since all norms on a finite-dimensional space are
equivalent, it does not depend on the choice of the norm of $`V`.

## Main declarations

* The instance $`\operatorname{TopologicalSpace}(\operatorname{AlmostComplexStructure}(V))`: the
  topology induced from the operator norm on the continuous $`\mathbb{R}`-linear endomorphisms of
  $`V`.
* {forward}`TauCeti.AlmostComplexStructure.isEmbedding_toContinuousLinearMap`: sending a complex
  structure to its continuous endomorphism is a topological embedding.
* {forward}`TauCeti.AlmostComplexStructure.continuous_iff`: continuity of maps into the complex
  structures is continuity of their endomorphisms in the operator norm.
* {forward}`TauCeti.AlmostComplexStructure.toContinuousLinearMap_mul_self`: in the operator-norm
  algebra a complex structure squares to $`-1`.
* {forward}`TauCeti.AlmostComplexStructure.toContinuousLinearMap_ofContinuousLinearMap`: conversely,
  the complex structure {name}`TauCeti.AlmostComplexStructure.ofContinuousLinearMap` of a continuous
  endomorphism squaring to $`-1` has that endomorphism.
* {forward}`TauCeti.AlmostComplexStructure.toContinuousLinearMap_cayley`: in operator-norm
  coordinates the Cayley transform is the rational expression $`-(1 + J_0 J_1)(1 - J_0 J_1)^{-1}`.
* {forward}`TauCeti.AlmostComplexStructure.mul_norm_le_mul_norm_smul_sub_smul`: if
  $`a^2 + b^2 = r^2 > 0`, then $`r \|v\| \le (1 + \|J\|) \|a v - b J v\|` for every vector $`v`.
* {forward}`TauCeti.AlmostComplexStructure.mul_opNorm_le_of_eq_smul_sub_smul`: if $`B = (a - b J) A`
  with $`a^2 + b^2 = r^2 > 0`, then $`r \|A\| \le (1 + \|J\|) \|B\|`, inverting $`a - b J` through
  $`(a + b J) (a - b J) = a^2 + b^2`.
* {forward}`TauCeti.AlmostComplexStructure.mul_opNorm_le_opNorm_comp_smul_add_smul`: the same
  inversion on covectors, $`r \|\theta\| \le (1 + \|J\|) \|\theta \circ (a + b J)\|`.
* {forward}`TauCeti.AlmostComplexStructure.isInvertible_smul_id_add_smul`: $`a + b J` is invertible
  whenever $`a^2 + b^2 \ne 0`, with inverse $`(a^2 + b^2)^{-1} (a - b J)`.
* {forward}`TauCeti.AlmostComplexStructure.rotation`: the rotation $`a + b J` by a vector $`(a, b)`
  of the plane. It is invertible for a nonzero vector
  ({forward}`TauCeti.AlmostComplexStructure.isInvertible_rotation`) and continuous in $`J` and the
  vector ({forward}`TauCeti.AlmostComplexStructure.continuous_rotation`). For a unit vector it has
  the inverse the rotation of $`-J`
  ({forward}`TauCeti.AlmostComplexStructure.rotation_comp_rotation_neg`), so that it is a continuous
  linear equivalence ({forward}`TauCeti.AlmostComplexStructure.rotationEquiv`), has norm at most
  $`1 + \|J\|` ({forward}`TauCeti.AlmostComplexStructure.norm_rotation_le`) and depends
  $`1`-Lipschitz on $`J` ({forward}`TauCeti.AlmostComplexStructure.norm_rotation_sub_rotation_le`).
  Its composites with maps $`F`, $`F'` differ by at most
  $`(1 + \|J\|) \|F - F'\| + \|J - J'\| \|F'\|`
  ({forward}`TauCeti.AlmostComplexStructure.norm_rotation_comp_sub_comp_le`).
* {forward}`TauCeti.AlmostComplexStructure.continuous_toContinuousLinearMap_of_apply_eq`: a family
  of structures carried by an invertible linear map $`L` from a continuous family,
  $`L \circ J'(x) = J(L(x)) \circ L`, is continuous.
* {forward}`TauCeti.SymplecticForm.Tames.eventually_of_continuousAt`: tameness is an open condition
  along families that are continuous in the operator norm.
* {forward}`TauCeti.SymplecticForm.tames_of_mul_norm_sq_le`: a uniform lower bound
  $`c \|v\|^2 \le \omega(v, J v)` with $`c > 0` makes $`J` tame.
* {forward}`TauCeti.SymplecticForm.exists_pos_forall_mul_norm_sq_le_associatedBilinForm`: along a
  family of tame structures continuous on a compact set, the forms $`\omega(\cdot, J \cdot)` are
  uniformly equivalent to the square of the norm.
* {forward}`TauCeti.SymplecticForm.continuousOn_associatedBilinForm_apply_self`: the forms
  $`\omega(\cdot, J \cdot)` of a continuous family of structures, evaluated along a continuous map,
  vary continuously.
* {forward}`ContDiffOn.associatedBilinForm`, {forward}`DifferentiableAt.associatedBilinForm`: the
  forms $`\omega(\cdot, J \cdot)` of a family of structures are as smooth as their endomorphisms in
  the operator norm.
-/

public noncomputable section

open Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace AlmostComplexStructure

/-- The topology on the complex structures of a finite-dimensional real normed space induced by
the operator norm of their endomorphisms. Since all norms on a finite-dimensional space are
equivalent, it does not depend on the choice of the norm of {lean}`V`. -/
instance : TopologicalSpace (AlmostComplexStructure V) :=
  .induced (fun J ↦ LinearMap.toContinuousLinearMap J.toLinearMap) inferInstance

/-- Sending a complex structure to its endomorphism is a topological embedding into the
continuous endomorphisms. -/
theorem isEmbedding_toContinuousLinearMap :
    IsEmbedding fun J : AlmostComplexStructure V ↦ LinearMap.toContinuousLinearMap J.toLinearMap :=
  ⟨⟨rfl⟩, LinearMap.toContinuousLinearMap.injective.comp toLinearMap_injective⟩

/-- A map into the complex structures is continuous exactly when its endomorphisms are
continuous in the operator norm. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → AlmostComplexStructure V} :
    Continuous f ↔ Continuous fun x ↦ LinearMap.toContinuousLinearMap (f x).toLinearMap :=
  isEmbedding_toContinuousLinearMap.continuous_iff

/-- In the operator-norm algebra, an almost complex structure squares to $`-1`. -/
@[simp]
theorem toContinuousLinearMap_mul_self (J : AlmostComplexStructure V) :
    LinearMap.toContinuousLinearMap J.toLinearMap * LinearMap.toContinuousLinearMap J.toLinearMap =
      -1 := by
  ext v
  simp

/-- The continuous endomorphism of the complex structure of a continuous endomorphism {lean}`J` is
{lean}`J`. -/
@[simp]
theorem toContinuousLinearMap_ofContinuousLinearMap (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v) :
    LinearMap.toContinuousLinearMap (ofContinuousLinearMap J hJ).toLinearMap = J := by
  ext v
  simp

/-- In operator-norm coordinates, the Cayley transform is the rational expression
$`-(1 + J_0 J_1)(1 - J_0 J_1)^{-1}` of the continuous endomorphisms {lean}`J₀` and {lean}`J₁`, with
the junk inverse $`0` when $`1 - J_0 J_1` is not invertible on either side. -/
theorem toContinuousLinearMap_cayley (J₀ J₁ : AlmostComplexStructure V) {A B : V →L[ℝ] V}
    (hA : A.toLinearMap = J₀.toLinearMap) (hB : B.toLinearMap = J₁.toLinearMap) :
    LinearMap.toContinuousLinearMap (J₀.cayley J₁) = cayleyFormula A B := by
  have hA' : LinearMap.toContinuousLinearMap J₀.toLinearMap = A :=
    ContinuousLinearMap.coe_injective (by rw [LinearMap.coe_toContinuousLinearMap, hA])
  have hB' : LinearMap.toContinuousLinearMap J₁.toLinearMap = B :=
    ContinuousLinearMap.coe_injective (by rw [LinearMap.coe_toContinuousLinearMap, hB])
  rw [← hA', ← hB', cayley_eq_cayleyFormula]
  exact map_cayleyFormula (Module.End.toContinuousLinearMap V) J₀.toLinearMap J₁.toLinearMap

/-- The norm estimate shared by the inversions of $`a \pm b J`: if $`a^2 + b^2 = r^2` with
$`r \ge 0`, then $`\|a x\| + \|b J x\| \le r (1 + \|J\|) \|x\|`, since $`|a|, |b| \le r`. -/
private theorem norm_smul_add_norm_smul_apply_le (J : AlmostComplexStructure V) {a b r : ℝ}
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hr : 0 ≤ r) (x : V) :
    ‖a • x‖ + ‖b • J x‖ ≤ r * ((1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖x‖) := by
  have ha : |a| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hr
  have hb : |b| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hr
  have hJx : ‖J x‖ ≤ ‖J.toLinearMap.toContinuousLinearMap‖ * ‖x‖ :=
    J.toLinearMap.toContinuousLinearMap.le_opNorm x
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a| * ‖x‖ + |b| * ‖J x‖ ≤ r * ‖x‖ + r * (‖J.toLinearMap.toContinuousLinearMap‖ * ‖x‖) := by
        gcongr
    _ = r * ((1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖x‖) := by ring

/-- The operator-norm step shared by the inversions of $`a \pm b J`: a pointwise bound
$`r^2 \|A v\| \le r (C \|v\|)` with $`r > 0` and $`C \ge 0` gives $`r \|A\| \le C`. -/
private theorem mul_opNorm_le_of_sq_mul_norm_apply_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ v, r ^ 2 * ‖A v‖ ≤ r * (C * ‖v‖)) : r * ‖A‖ ≤ C := by
  rw [← abs_of_pos hr, ← Real.norm_eq_abs, ← norm_smul]
  refine (r • A).opNorm_le_bound hC fun v ↦ ?_
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine le_of_mul_le_mul_left ?_ hr
  rw [← mul_assoc, ← pow_two]
  exact h v

/-- *Inverting $`a - b J` on vectors.* For an almost complex structure {lean}`J` and
$`a^2 + b^2 = r^2` with $`r > 0`, every vector satisfies $`r \|v\| \le (1 + \|J\|) \|a v - b J v\|`,
since $`(a + b J) (a - b J) = a^2 + b^2`. -/
theorem mul_norm_le_mul_norm_smul_sub_smul (J : AlmostComplexStructure V) {a b r : ℝ}
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hr : 0 < r) (v : V) :
    r * ‖v‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖a • v - b • J v‖ := by
  refine le_of_mul_le_mul_left ?_ hr
  -- Taking norms in `(a² + b²) v = a w + b J w` for `w = a v - b J v`.
  calc r * (r * ‖v‖) = ‖(a ^ 2 + b ^ 2) • v‖ := by
        rw [norm_smul, hab, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
        ring
    _ = ‖a • (a • v - b • J v) + b • J (a • v - b • J v)‖ := by
        rw [J.smul_add_smul_apply_smul_sub_smul]
    _ ≤ ‖a • (a • v - b • J v)‖ + ‖b • J (a • v - b • J v)‖ := norm_add_le _ _
    _ ≤ _ := J.norm_smul_add_norm_smul_apply_le hab hr.le _

/-- Inverting $`a - b J`, as for the complex derivative $`a + i b` of a holomorphic chart:
$`|b| \|v\| \le (1 + \|J\|) \|a v - b J v\|`, since $`|b| \le \sqrt{a^2 + b^2}`. -/
theorem abs_mul_norm_le_mul_norm_smul_sub_smul (J : AlmostComplexStructure V) (a b : ℝ) (v : V) :
    |b| * ‖v‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖a • v - b • J v‖ := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) with h | hpos
  · -- For `a = b = 0` there is nothing to invert.
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a, sq_nonneg b])
    rw [hb, abs_zero, zero_mul]
    positivity
  · exact (mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by nlinarith)) (norm_nonneg v)).trans
      (J.mul_norm_le_mul_norm_smul_sub_smul (Real.sq_sqrt hpos.le).symm (Real.sqrt_pos.2 hpos) v)

/-- Inverting $`a - b J` for an almost complex structure {lean}`J`: if $`B = (a - b J) A` and
$`a^2 + b^2 = r^2` with $`r > 0`, then $`r \|A\| \le (1 + \|J\|) \|B\|`, since
$`(a + b J) (a - b J) = a^2 + b^2`. -/
theorem mul_opNorm_le_of_eq_smul_sub_smul (J : AlmostComplexStructure V)
    {A B : V →L[ℝ] V} {a b r : ℝ} (hAB : ∀ v, B v = a • A v - b • J (A v))
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hr : 0 < r) :
    r * ‖A‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖B‖ := by
  refine mul_opNorm_le_of_sq_mul_norm_apply_le A hr (by positivity) fun v ↦ ?_
  calc r ^ 2 * ‖A v‖ = r * (r * ‖A v‖) := by ring
    _ ≤ r * ((1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖B v‖) := by
        rw [hAB v]
        exact mul_le_mul_of_nonneg_left (J.mul_norm_le_mul_norm_smul_sub_smul hab hr _) hr.le
    _ ≤ r * ((1 + ‖J.toLinearMap.toContinuousLinearMap‖) * (‖B‖ * ‖v‖)) := by
        gcongr
        exact B.le_opNorm v
    _ = r * ((1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖B‖ * ‖v‖) := by ring

/-- *Inverting $`a + b J` on covectors.* For an almost complex structure {lean}`J` and
$`a^2 + b^2 = r^2` with $`r > 0`, every continuous linear map {lean}`θ` out of {lean}`V`, such as a
covector, satisfies $`r \|\theta\| \le (1 + \|J\|) \|\theta \circ (a + b J)\|`, since
$`(a + b J) (a - b J) = a^2 + b^2`. This is the covector counterpart of
{name}`mul_opNorm_le_of_eq_smul_sub_smul`. -/
theorem mul_opNorm_le_opNorm_comp_smul_add_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (J : AlmostComplexStructure V) (θ : V →L[ℝ] F) {a b r : ℝ}
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hr : 0 < r) :
    r * ‖θ‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) *
      ‖θ.comp (a • (1 : V →L[ℝ] V) + b • J.toLinearMap.toContinuousLinearMap)‖ := by
  set NJ := ‖J.toLinearMap.toContinuousLinearMap‖
  set θ' := θ.comp (a • (1 : V →L[ℝ] V) + b • J.toLinearMap.toContinuousLinearMap)
  refine mul_opNorm_le_of_sq_mul_norm_apply_le θ hr (by positivity) fun v ↦ ?_
  -- `θ' (a v - b J v) = θ ((a² + b²) v) = r² θ v`.
  have hθ' : θ' (a • v - b • J v) = r ^ 2 • θ v := by
    have h := J.smul_add_smul_apply_smul_sub_smul a b v
    simp only [θ', ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, one_apply_eq_self, LinearMap.coe_toContinuousLinearMap']
    rw [h, map_smul, hab]
  calc r ^ 2 * ‖θ v‖ = ‖θ' (a • v - b • J v)‖ := by
        rw [hθ', norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    _ ≤ ‖θ'‖ * ‖a • v - b • J v‖ := θ'.le_opNorm _
    _ ≤ ‖θ'‖ * (‖a • v‖ + ‖b • J v‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖θ'‖ * (r * ((1 + NJ) * ‖v‖)) := by
        gcongr; exact J.norm_smul_add_norm_smul_apply_le hab hr.le v
    _ = r * ((1 + NJ) * ‖θ'‖ * ‖v‖) := by ring

/-- For an almost complex structure {lean}`J`, $`a + b J` is invertible whenever $`a^2 + b^2 \ne 0`,
with inverse $`(a^2 + b^2)^{-1} (a - b J)`, since
$`(a + b J) (a - b J) = (a - b J) (a + b J) = a^2 + b^2`. -/
theorem isInvertible_smul_id_add_smul (J : AlmostComplexStructure V) {a b : ℝ}
    (h : a ^ 2 + b ^ 2 ≠ 0) :
    (a • ContinuousLinearMap.id ℝ V + b • J.toLinearMap.toContinuousLinearMap).IsInvertible := by
  refine .of_inverse (g := (a ^ 2 + b ^ 2)⁻¹ •
      (a • ContinuousLinearMap.id ℝ V - b • J.toLinearMap.toContinuousLinearMap))
    (ContinuousLinearMap.ext fun v ↦ ?_) (ContinuousLinearMap.ext fun v ↦ ?_) <;>
    conv_rhs => rw [ContinuousLinearMap.id_apply, ← inv_smul_smul₀ h v]
  all_goals
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, add_apply,
      sub_apply, LinearMap.coe_toContinuousLinearMap', map_add, map_sub, map_smul, J.apply_apply]
    module

/-- An almost complex structure is invertible as a bounded operator: the case $`a = 0`, $`b = 1` of
{name}`TauCeti.AlmostComplexStructure.isInvertible_smul_id_add_smul`, with inverse $`-J`. -/
theorem isInvertible_toContinuousLinearMap (J : AlmostComplexStructure V) :
    J.toLinearMap.toContinuousLinearMap.IsInvertible := by
  simpa using J.isInvertible_smul_id_add_smul (a := 0) (b := 1) (by norm_num)

/-! ### Rotations by unit vectors -/

/-- The *rotation* $`a + b J` of {lean}`V` by a vector $`c = (a, b)` of the plane, for an almost
complex structure {lean}`J`: the action of the complex number $`a + i b` on {lean}`V` through
{lean}`J`. For a unit vector {lean}`c` it has the inverse the rotation of $`-J` by {lean}`c`
({forward}`TauCeti.AlmostComplexStructure.rotation_comp_rotation_neg`). -/
def rotation (J : AlmostComplexStructure V) (c : ℝ × ℝ) : V →L[ℝ] V :=
  c.1 • ContinuousLinearMap.id ℝ V + c.2 • J.toLinearMap.toContinuousLinearMap

theorem rotation_def (J : AlmostComplexStructure V) (c : ℝ × ℝ) :
    J.rotation c = c.1 • ContinuousLinearMap.id ℝ V + c.2 • J.toLinearMap.toContinuousLinearMap :=
  (rfl)

@[simp]
theorem rotation_apply (J : AlmostComplexStructure V) (c : ℝ × ℝ) (v : V) :
    J.rotation c v = c.1 • v + c.2 • J v := by
  simp [rotation_def]

/-- The rotation of {lean}`J` by a unit vector {lean}`c` has the right inverse the rotation of $`-J`
by {lean}`c`. -/
theorem rotation_comp_rotation_neg (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) :
    (J.rotation c).comp ((-J).rotation c) = ContinuousLinearMap.id ℝ V := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, rotation_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, map_neg, J.apply_apply]
  linear_combination (norm := module) hc • v

/-- The rotation of {lean}`J` by a unit vector {lean}`c` has the left inverse the rotation of $`-J`
by {lean}`c`. -/
theorem rotation_neg_comp_rotation (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) :
    ((-J).rotation c).comp (J.rotation c) = ContinuousLinearMap.id ℝ V := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, rotation_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, J.apply_apply]
  linear_combination (norm := module) hc • v

/-- The rotation of {lean}`J` by a unit vector {lean}`c` undoes the rotation of $`-J` by {lean}`c`.
-/
theorem rotation_rotation_neg_apply (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) (v : V) : J.rotation c ((-J).rotation c v) = v :=
  congrArg (· v) (J.rotation_comp_rotation_neg hc)

/-- The rotation of $`-J` by a unit vector {lean}`c` undoes the rotation of {lean}`J` by {lean}`c`.
-/
theorem rotation_neg_rotation_apply (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) (v : V) : (-J).rotation c (J.rotation c v) = v :=
  congrArg (· v) (J.rotation_neg_comp_rotation hc)

/-- The rotation of {lean}`J` by a unit vector {lean}`c`, as a continuous linear equivalence of
{lean}`V`. Its inverse is the rotation of $`-J` by {lean}`c`
({forward}`TauCeti.AlmostComplexStructure.coe_rotationEquiv_symm`). -/
def rotationEquiv (J : AlmostComplexStructure V) {c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 = 1) :
    V ≃L[ℝ] V :=
  .ofContinuousLinearMap (J.rotation c) ((-J).rotation c) (J.rotation_comp_rotation_neg hc)
    (J.rotation_neg_comp_rotation hc)

/-- The equivalence {name}`TauCeti.AlmostComplexStructure.rotationEquiv` is the rotation of
{lean}`J`. -/
@[simp]
theorem coe_rotationEquiv (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) : (J.rotationEquiv hc : V →L[ℝ] V) = J.rotation c :=
  (rfl)

/-- The inverse of {name}`TauCeti.AlmostComplexStructure.rotationEquiv` is the rotation of $`-J`. -/
@[simp]
theorem coe_rotationEquiv_symm (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) : ((J.rotationEquiv hc).symm : V →L[ℝ] V) = (-J).rotation c :=
  (rfl)

/-- The equivalence {name}`TauCeti.AlmostComplexStructure.rotationEquiv` applies the rotation of
{lean}`J`. -/
@[simp]
theorem rotationEquiv_apply (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) (v : V) : J.rotationEquiv hc v = J.rotation c v :=
  (rfl)

/-- The inverse of {name}`TauCeti.AlmostComplexStructure.rotationEquiv` applies the rotation of
$`-J`. -/
@[simp]
theorem rotationEquiv_symm_apply (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) (v : V) : (J.rotationEquiv hc).symm v = (-J).rotation c v :=
  (rfl)

/-- The rotation of {lean}`J` by a unit vector has norm at most $`1 + \|J\|`. -/
theorem norm_rotation_le (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) :
    ‖J.rotation c‖ ≤ 1 + ‖J.toLinearMap.toContinuousLinearMap‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact (mul_le_mul ((sq_le_one_iff_abs_le_one _).1 (by nlinarith))
      ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact mul_le_of_le_one_left (norm_nonneg _) ((sq_le_one_iff_abs_le_one _).1 (by nlinarith))

/-- The rotations of {lean}`J` and {lean}`J'` by a unit vector differ by at most $`\|J - J'\|`. -/
theorem norm_rotation_sub_rotation_le (J J' : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) :
    ‖J.rotation c - J'.rotation c‖ ≤
      ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ := by
  rw [rotation_def, rotation_def, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((sq_le_one_iff_abs_le_one _).1 (by nlinarith))

/-- *Comparing rotated maps.* The composites of the rotations of {lean}`J` and {lean}`J'` by a unit
vector with maps {lean}`F` and {lean}`F'` differ by at most
$`(1 + \|J\|) \|F - F'\| + \|J - J'\| \|F'\|`. -/
theorem norm_rotation_comp_sub_comp_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J J' : AlmostComplexStructure V) {c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 = 1)
    (F F' : W →L[ℝ] V) :
    ‖(J.rotation c).comp F - (J'.rotation c).comp F'‖ ≤
      (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖F - F'‖ +
        ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ *
          ‖F'‖ := by
  rw [show (J.rotation c).comp F - (J'.rotation c).comp F' =
      (J.rotation c).comp (F - F') + (J.rotation c - J'.rotation c).comp F' by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)) <;>
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  · exact J.norm_rotation_le hc
  · exact J.norm_rotation_sub_rotation_le J' hc

/-- The rotation $`a + b J` of {lean}`J` by a nonzero vector $`c = (a, b)` is invertible, with
inverse $`(a^2 + b^2)^{-1} (a - b J)`
({name}`TauCeti.AlmostComplexStructure.isInvertible_smul_id_add_smul`). -/
theorem isInvertible_rotation (J : AlmostComplexStructure V) {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 ≠ 0) : (J.rotation c).IsInvertible := by
  rw [rotation_def]
  exact J.isInvertible_smul_id_add_smul hc

/-- The rotation $`a + b J` depends continuously on the structure {lean}`J`, in the operator norm,
and on the vector $`(a, b)`. -/
theorem continuous_rotation {X : Type*} [TopologicalSpace X] {J : X → AlmostComplexStructure V}
    {c : X → ℝ × ℝ} (hJ : Continuous fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    (hc : Continuous c) : Continuous fun x ↦ (J x).rotation (c x) := by
  simp only [rotation_def]
  fun_prop

/-- If an invertible linear map {lean}`L` carries a continuous family {lean}`J'` of almost complex
structures to the family {lean}`J`, in the sense that $`L \circ J'(x) = J(L x) \circ L`, then
{lean}`J` is continuous: it is $`J(y) = L \circ J'(L^{-1} y) \circ L^{-1}`. -/
theorem continuous_toContinuousLinearMap_of_apply_eq {J J' : V → AlmostComplexStructure V}
    {L : V →L[ℝ] V} (hL : LinearMap.det (L : V →ₗ[ℝ] V) ≠ 0)
    (hLJ : ∀ x v, L (J' x v) = J (L x) (L v))
    (hJ' : Continuous fun x ↦ LinearMap.toContinuousLinearMap (J' x).toLinearMap) :
    Continuous fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap := by
  set L' := L.toContinuousLinearEquivOfDetNeZero hL
  have hLL' (y : V) : L (L'.symm y) = y := L'.apply_symm_apply y
  -- `J(y) = L ∘ J'(L⁻¹ y) ∘ L⁻¹`.
  have h (y : V) : LinearMap.toContinuousLinearMap (J y).toLinearMap =
      L ∘L LinearMap.toContinuousLinearMap (J' (L'.symm y)).toLinearMap ∘L
        (L'.symm : V →L[ℝ] V) := by
    ext v
    simpa [hLL'] using (hLJ (L'.symm y) (L'.symm v)).symm
  simp_rw [h]
  exact continuous_const.clm_comp ((hJ'.comp L'.symm.continuous).clm_comp continuous_const)

end AlmostComplexStructure

namespace SymplecticForm

/-- Tameness is an open condition: if a family of complex structures is continuous at {lean}`x` in
the operator-norm topology and {lean}`ω`-tame there, it is {lean}`ω`-tame near {lean}`x`. -/
theorem Tames.eventually_of_continuousAt {X : Type*} [TopologicalSpace X] {ω : SymplecticForm V}
    {J : X → AlmostComplexStructure V} {x : X}
    (hJ : ContinuousAt (fun y => LinearMap.toContinuousLinearMap (J y).toLinearMap) x)
    (h : ω.Tames (J x)) : ∀ᶠ y in 𝓝 x, ω.Tames (J y) := by
  -- The endomorphisms tamed by the fixed form `ω` form an open set.
  filter_upwards [hJ.eventually ((isOpen_setOf_forall_endomorphism_pos
    ω.toBilinForm.toContinuousBilinearMap).mem_nhds fun v hv ↦ by simpa using h v hv)]
    with y hy v hv
  simpa using hy v hv

omit [FiniteDimensional ℝ V] in
/-- A uniform lower bound $`c \|v\|^2 \le \omega(v, J v)` with $`c > 0` makes {lean}`J` tame.
Conversely, a family of tame structures that is continuous on a compact set satisfies such a bound
uniformly ({forward}`TauCeti.SymplecticForm.exists_pos_forall_mul_norm_sq_le_associatedBilinForm`).
-/
theorem tames_of_mul_norm_sq_le {ω : SymplecticForm V} {J : AlmostComplexStructure V} {c : ℝ}
    (hc : 0 < c) (h : ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J v)) : ω.Tames J :=
  fun v hv ↦ (mul_pos hc (pow_pos (norm_pos_iff.2 hv) 2)).trans_le (h v)

/-- *Uniform equivalence of tame metrics.* If a family of complex structures $`J_x` is continuous in
the operator norm on a compact set {lean}`K` and {lean}`ω`-tame there, the forms
$`g_x = \omega(\cdot, J_x \cdot)` are uniformly equivalent to the square of the norm over {lean}`K`:
there are constants $`a > 0` and $`b \ge 0` with $`a \|v\|^2 \le g_x(v, v) \le b \|v\|^2` for every
$`x \in K` and every vector $`v`. -/
theorem exists_pos_forall_mul_norm_sq_le_associatedBilinForm (ω : SymplecticForm V)
    {X : Type*} [TopologicalSpace X] {J : X → AlmostComplexStructure V} {K : Set X}
    (hK : IsCompact K)
    (hJ : ContinuousOn (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) K)
    (hJt : ∀ x ∈ K, ω.Tames (J x)) :
    ∃ a > 0, ∃ b ≥ 0, ∀ x ∈ K, ∀ v,
      a * ‖v‖ ^ 2 ≤ ω.associatedBilinForm (J x) v v ∧
        ω.associatedBilinForm (J x) v v ≤ b * ‖v‖ ^ 2 := by
  set e : X → V →L[ℝ] V := fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap
  set ωc := ω.toBilinForm.toContinuousBilinearMap
  obtain ⟨a, ha, hlow⟩ := (hK.image_of_continuousOn hJ).exists_pos_forall_mul_norm_sq_le_compRight
    ωc (by
      rintro _ ⟨x, hx, rfl⟩ v hv
      simpa [e, ωc] using hJt x hx v hv)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  refine ⟨a, ha, ‖ωc‖ * max M 0, by positivity, fun x hx v ↦
    ⟨by simpa [e, ωc] using hlow _ ⟨x, hx, rfl⟩ v, ?_⟩⟩
  have h₁ : ω.associatedBilinForm (J x) v v = ωc v (e x v) := by simp [e, ωc]
  rw [h₁]
  calc ωc v (e x v) ≤ ‖ωc v (e x v)‖ := Real.le_norm_self _
    _ ≤ ‖ωc‖ * ‖v‖ * ‖e x v‖ := ωc.le_opNorm₂ _ _
    _ ≤ ‖ωc‖ * ‖v‖ * (max M 0 * ‖v‖) := by
        gcongr
        exact (e x).le_opNorm v |>.trans
          (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _))
    _ = ‖ωc‖ * max M 0 * ‖v‖ ^ 2 := by ring

/-- The map $`x \mapsto g_x(f x, f x)` for $`g_x = \omega(\cdot, J(x) \cdot)` is continuous on a set
when {lean}`J` and {lean}`f` are. -/
theorem continuousOn_associatedBilinForm_apply_self {ω : SymplecticForm V} {X : Type*}
    [TopologicalSpace X] {J : X → AlmostComplexStructure V} {s : Set X}
    (hJc : ContinuousOn (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s) {f : X → V}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ ω.associatedBilinForm (J x) (f x) (f x)) s := by
  simpa using ω.continuousOn_apply_comp hf (hJc.clm_apply hf)

variable (ω : SymplecticForm V)

/-- The metric $`\omega(\cdot, J \cdot)` is the image of the endomorphism {lean}`J` under a
continuous linear map. -/
theorem toContinuousBilinearMap_associatedBilinForm (J : AlmostComplexStructure V) :
    (ω.associatedBilinForm J).toContinuousBilinearMap =
      (ContinuousLinearMap.compL ℝ V V ℝ).flip (LinearMap.toContinuousLinearMap J.toLinearMap) ∘L
        ω.toBilinForm.toContinuousBilinearMap := by
  ext u v
  simp [associatedBilinForm_apply]

/-- The metrics $`\omega(\cdot, J x \cdot)` of a family of complex structures depend $`C^n` on
$`x \in s` when the endomorphisms {lean}`J x` do, in the operator norm. -/
theorem _root_.ContDiffOn.associatedBilinForm {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {s : Set P} {n : WithTop ℕ∞} {J : P → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ n (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) s) :
    ContDiffOn ℝ n (fun x ↦ (ω.associatedBilinForm (J x)).toContinuousBilinearMap) s := by
  have h := ((ContinuousLinearMap.compL ℝ V V ℝ).flip.contDiff.comp_contDiffOn hJ).clm_comp
    (contDiffOn_const (c := ω.toBilinForm.toContinuousBilinearMap))
  exact h.congr fun x _ ↦ ω.toContinuousBilinearMap_associatedBilinForm (J x)

/-- The metrics $`\omega(\cdot, J x \cdot)` of a family of complex structures are differentiable at
every point where the endomorphisms {lean}`J x` are, in the operator norm. -/
theorem _root_.DifferentiableAt.associatedBilinForm {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {x : P} {J : P → AlmostComplexStructure V}
    (hJ : DifferentiableAt ℝ (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) x) :
    DifferentiableAt ℝ (fun x ↦ (ω.associatedBilinForm (J x)).toContinuousBilinearMap) x :=
  (((ContinuousLinearMap.compL ℝ V V ℝ).flip.differentiableAt.comp x hJ).clm_comp
    (differentiableAt_const ω.toBilinForm.toContinuousBilinearMap)).congr_of_eventuallyEq
      (.of_forall fun y ↦ ω.toContinuousBilinearMap_associatedBilinForm (J y))

end SymplecticForm

end TauCeti
