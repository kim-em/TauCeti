/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Central.Quaternion
public import TauCeti.Analysis.Calculus.FDeriv.Remainder
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Algebra.Quaternion.Basic
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# One-sided quotient derivatives of quaternionic functions

A function $`f : \mathbb{H} \to \mathbb{H}` has _left quotient derivative_ (or _left slope_) $`b` at
$`q` when $`h^{-1} \cdot (f(q + h) - f(q)) \to b` as $`h \to 0`, and _right quotient derivative_
$`a` at $`q` when $`(f(q + h) - f(q)) \cdot h^{-1} \to a`. Since $`\mathbb{H}` is not commutative
these are different notions, and neither is the real Fréchet derivative: a left slope $`b` means
that the real derivative of $`f` at $`q` is right multiplication $`h \mapsto h \cdot b`, and a right
slope $`a` means that it is left multiplication $`h \mapsto a \cdot h`.

We take the Fréchet form as the definition and prove the limit characterisations as theorems.
The order of multiplication is part of every statement.

## Main declarations

* {forward_lean}`TauCeti.HasLeftQuotientFDerivAt f q b`: the real derivative of $`f` at $`q` is
  $`h \mapsto h \cdot b`.
* {forward_lean}`TauCeti.HasRightQuotientFDerivAt f q a`: the real derivative of $`f` at $`q` is
  $`h \mapsto a \cdot h`.
* {forward}`TauCeti.LeftQuotientDifferentiableAt`, {forward}`TauCeti.LeftQuotientDifferentiableOn`
  and their right counterparts: some slope exists at the point, respectively at every point of the
  set.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.unique`: a left slope is unique, and likewise on the
  right.
* {forward}`TauCeti.LeftQuotientDifferentiableAt.hasLeftQuotientFDerivAt` and its right counterpart:
  when a slope exists, it is $`\operatorname{fderiv}(\mathbb{R}, f, q)(1)`.
* {forward}`TauCeti.hasLeftQuotientFDerivAt_iff_tendsto_inv_mul` and
  {forward}`TauCeti.hasRightQuotientFDerivAt_iff_tendsto_mul_inv`: the quotient limits
  $`h^{-1} \cdot (f(q + h) - f(q)) \to b` and $`(f(q + h) - f(q)) \cdot h^{-1} \to a` along
  $`\mathcal{N}[\ne] 0`.
* {forward}`TauCeti.hasLeftQuotientFDerivAt_iff_tendsto_norm_div` and its right counterpart: the
  remainder form $`\|f(q + h) - f(q) - h \cdot b\| / \|h\| \to 0`.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.eq_of_hasRightQuotientFDerivAt` and
  {forward}`TauCeti.HasLeftQuotientFDerivAt.im_eq_zero_of_hasRightQuotientFDerivAt`: a left and a
  right slope at the same point coincide and are real.
* {forward}`TauCeti.not_hasLeftQuotientFDerivAt_const_mul`: for nonreal $`a`, the map
  $`x \mapsto a \cdot x` has no left slope at any point, although it has right slope $`a`
  everywhere; dually for $`x \mapsto x \cdot b`.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.mul_iff` and
  {forward}`TauCeti.HasRightQuotientFDerivAt.mul_iff`: the product of two functions with left slopes
  $`b`, $`c` has left slope $`b \cdot g(q) + f(q) \cdot c` exactly when $`c = 0` or $`f(q)` is real;
  the product of two functions with right slopes $`a`, $`c` has right slope
  $`a \cdot g(q) + f(q) \cdot c` exactly when $`a = 0` or $`g(q)` is real.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.inv_iff` and
  {forward}`TauCeti.HasRightQuotientFDerivAt.inv_iff`: the pointwise inverse of a nonvanishing
  function with slope $`b` has slope {forward_lean (ns := TauCeti)}`-((f q)⁻¹ * b * (f q)⁻¹)` on the
  same side exactly when $`b = 0` or {forward_lean (ns := TauCeti)}`f q` is real.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.leftQuotientDifferentiableAt_mul_iff` and its siblings:
  the same criteria for the existence of some slope, since a slope is forced to be the value of the
  real derivative at $`1`.
* {forward}`TauCeti.HasLeftQuotientFDerivAt.comp` and
  {forward}`TauCeti.HasRightQuotientFDerivAt.comp`: the chain rules, with left slope $`c \cdot b`
  and right slope $`a \cdot c` for an inner slope $`c`.
* {forward}`TauCeti.HasRightQuotientFDerivAt.star_star` and
  {forward}`TauCeti.leftQuotientDifferentiableOn_star_star_iff`: the reflection
  $`x \mapsto \operatorname{star}(f(\operatorname{star}(x)))` turns a right slope $`a` at $`q` into
  the left slope $`\operatorname{star}(a)` at $`\operatorname{star}(q)`, and exchanges right
  quotient differentiability on $`s` with left quotient differentiability on
  $`\operatorname{star}(s)`; dually from left to right.

## References

* O. Dzagnidze, _On the differentiability of quaternion functions_, arXiv:1203.5619v1, §1, p. 2,
  for the two one-sided quotient limits.
* A. Sudbery, _Quaternionic analysis_, Math. Proc. Cambridge Philos. Soc. *85* (1979),
  199–225, Theorem 1 and the one-sided quaternion derivatives it concerns.
* I. Frenkel and M. Libine, _Quaternionic analysis, representation theory and physics_,
  Adv. Math. *218* (2008), §2.1 (arXiv:0711.2699v5), for the multiplicative norm used in the
  remainder estimates.
-/

public section

open Filter Topology
open scoped Quaternion Pointwise

namespace TauCeti

variable {f g : ℍ → ℍ} {q a b c : ℍ}

/-! # Definitions -/

/-- {lean}`f` has _left quotient derivative_ {lean}`b` at {lean}`q`: the real Fréchet derivative of
{lean}`f` at {lean}`q` is right multiplication $`h \mapsto h \cdot b`. Equivalently
$`h^{-1} \cdot (f(q + h) - f(q)) \to b` as $`h \to 0`, see
{forward}`TauCeti.hasLeftQuotientFDerivAt_iff_tendsto_inv_mul`. -/
def HasLeftQuotientFDerivAt (f : ℍ → ℍ) (q b : ℍ) : Prop :=
  HasFDerivAt f ((ContinuousLinearMap.mul ℝ ℍ).flip b) q

/-- {lean}`f` has _right quotient derivative_ {lean}`a` at {lean}`q`: the real Fréchet derivative of
{lean}`f` at {lean}`q` is left multiplication $`h \mapsto a \cdot h`. Equivalently
$`(f(q + h) - f(q)) \cdot h^{-1} \to a` as $`h \to 0`, see
{forward}`TauCeti.hasRightQuotientFDerivAt_iff_tendsto_mul_inv`. -/
def HasRightQuotientFDerivAt (f : ℍ → ℍ) (q a : ℍ) : Prop :=
  HasFDerivAt f (ContinuousLinearMap.mul ℝ ℍ a) q

/-- {lean}`f` is _left quotient differentiable_ at {lean}`q` when it has some left quotient
derivative there. -/
def LeftQuotientDifferentiableAt (f : ℍ → ℍ) (q : ℍ) : Prop :=
  ∃ b, HasLeftQuotientFDerivAt f q b

/-- {lean}`f` is _right quotient differentiable_ at {lean}`q` when it has some right quotient
derivative there. -/
def RightQuotientDifferentiableAt (f : ℍ → ℍ) (q : ℍ) : Prop :=
  ∃ a, HasRightQuotientFDerivAt f q a

/-- {lean}`f` is _left quotient differentiable_ on {lean}`s` when it is left quotient differentiable
at every point of {lean}`s`. -/
def LeftQuotientDifferentiableOn (f : ℍ → ℍ) (s : Set ℍ) : Prop :=
  ∀ q ∈ s, LeftQuotientDifferentiableAt f q

/-- {lean}`f` is _right quotient differentiable_ on {lean}`s` when it is right quotient
differentiable at every point of {lean}`s`. -/
def RightQuotientDifferentiableOn (f : ℍ → ℍ) (s : Set ℍ) : Prop :=
  ∀ q ∈ s, RightQuotientDifferentiableAt f q

theorem hasLeftQuotientFDerivAt_iff_hasFDerivAt :
    HasLeftQuotientFDerivAt f q b ↔ HasFDerivAt f ((ContinuousLinearMap.mul ℝ ℍ).flip b) q :=
  Iff.rfl

theorem hasRightQuotientFDerivAt_iff_hasFDerivAt :
    HasRightQuotientFDerivAt f q a ↔ HasFDerivAt f (ContinuousLinearMap.mul ℝ ℍ a) q :=
  Iff.rfl

theorem leftQuotientDifferentiableAt_iff :
    LeftQuotientDifferentiableAt f q ↔ ∃ b, HasLeftQuotientFDerivAt f q b :=
  Iff.rfl

theorem rightQuotientDifferentiableAt_iff :
    RightQuotientDifferentiableAt f q ↔ ∃ a, HasRightQuotientFDerivAt f q a :=
  Iff.rfl

theorem leftQuotientDifferentiableOn_iff {s : Set ℍ} :
    LeftQuotientDifferentiableOn f s ↔ ∀ q ∈ s, LeftQuotientDifferentiableAt f q :=
  Iff.rfl

theorem rightQuotientDifferentiableOn_iff {s : Set ℍ} :
    RightQuotientDifferentiableOn f s ↔ ∀ q ∈ s, RightQuotientDifferentiableAt f q :=
  Iff.rfl

/-! # Relation with the real derivative -/

namespace HasLeftQuotientFDerivAt

theorem hasFDerivAt (hf : HasLeftQuotientFDerivAt f q b) :
    HasFDerivAt f ((ContinuousLinearMap.mul ℝ ℍ).flip b) q :=
  hf

theorem differentiableAt (hf : HasLeftQuotientFDerivAt f q b) : DifferentiableAt ℝ f q :=
  hf.hasFDerivAt.differentiableAt

theorem leftQuotientDifferentiableAt (hf : HasLeftQuotientFDerivAt f q b) :
    LeftQuotientDifferentiableAt f q :=
  ⟨b, hf⟩

theorem fderiv (hf : HasLeftQuotientFDerivAt f q b) :
    fderiv ℝ f q = (ContinuousLinearMap.mul ℝ ℍ).flip b :=
  hf.hasFDerivAt.fderiv

theorem fderiv_apply (hf : HasLeftQuotientFDerivAt f q b) (h : ℍ) :
    _root_.fderiv ℝ f q h = h * b := by
  simp [hf.fderiv]

/-- A left quotient derivative is unique: it is the value of the real derivative at $`1`. -/
theorem unique (hb : HasLeftQuotientFDerivAt f q b) (hc : HasLeftQuotientFDerivAt f q c) :
    b = c := by
  simpa using DFunLike.congr_fun (hb.hasFDerivAt.unique hc.hasFDerivAt) 1

/-- A left slope depends only on the germ of the function at the point. -/
theorem congr_of_eventuallyEq (hf : HasLeftQuotientFDerivAt f q b) (h : g =ᶠ[𝓝 q] f) :
    HasLeftQuotientFDerivAt g q b :=
  hf.hasFDerivAt.congr_of_eventuallyEq h

end HasLeftQuotientFDerivAt

namespace HasRightQuotientFDerivAt

theorem hasFDerivAt (hf : HasRightQuotientFDerivAt f q a) :
    HasFDerivAt f (ContinuousLinearMap.mul ℝ ℍ a) q :=
  hf

theorem differentiableAt (hf : HasRightQuotientFDerivAt f q a) : DifferentiableAt ℝ f q :=
  hf.hasFDerivAt.differentiableAt

theorem rightQuotientDifferentiableAt (hf : HasRightQuotientFDerivAt f q a) :
    RightQuotientDifferentiableAt f q :=
  ⟨a, hf⟩

theorem fderiv (hf : HasRightQuotientFDerivAt f q a) :
    fderiv ℝ f q = ContinuousLinearMap.mul ℝ ℍ a :=
  hf.hasFDerivAt.fderiv

theorem fderiv_apply (hf : HasRightQuotientFDerivAt f q a) (h : ℍ) :
    _root_.fderiv ℝ f q h = a * h := by
  simp [hf.fderiv]

/-- A right quotient derivative is unique: it is the value of the real derivative at $`1`. -/
theorem unique (ha : HasRightQuotientFDerivAt f q a) (hc : HasRightQuotientFDerivAt f q c) :
    a = c := by
  simpa using DFunLike.congr_fun (ha.hasFDerivAt.unique hc.hasFDerivAt) 1

/-- A right slope depends only on the germ of the function at the point. -/
theorem congr_of_eventuallyEq (hf : HasRightQuotientFDerivAt f q a) (h : g =ᶠ[𝓝 q] f) :
    HasRightQuotientFDerivAt g q a :=
  hf.hasFDerivAt.congr_of_eventuallyEq h

end HasRightQuotientFDerivAt

theorem LeftQuotientDifferentiableAt.differentiableAt (hf : LeftQuotientDifferentiableAt f q) :
    DifferentiableAt ℝ f q :=
  hf.elim fun _ hb ↦ hb.differentiableAt

theorem RightQuotientDifferentiableAt.differentiableAt (hf : RightQuotientDifferentiableAt f q) :
    DifferentiableAt ℝ f q :=
  hf.elim fun _ ha ↦ ha.differentiableAt

/-- If {lean}`f` has some left slope at {lean}`q`, then that slope is {lean}`fderiv ℝ f q 1`. -/
theorem LeftQuotientDifferentiableAt.hasLeftQuotientFDerivAt
    (hf : LeftQuotientDifferentiableAt f q) : HasLeftQuotientFDerivAt f q (fderiv ℝ f q 1) := by
  obtain ⟨b, hb⟩ := hf
  rwa [hb.fderiv_apply, one_mul]

/-- If {lean}`f` has some right slope at {lean}`q`, then that slope is {lean}`fderiv ℝ f q 1`. -/
theorem RightQuotientDifferentiableAt.hasRightQuotientFDerivAt
    (hf : RightQuotientDifferentiableAt f q) : HasRightQuotientFDerivAt f q (fderiv ℝ f q 1) := by
  obtain ⟨a, ha⟩ := hf
  rwa [ha.fderiv_apply, mul_one]

theorem leftQuotientDifferentiableAt_iff_hasLeftQuotientFDerivAt_fderiv :
    LeftQuotientDifferentiableAt f q ↔ HasLeftQuotientFDerivAt f q (fderiv ℝ f q 1) :=
  ⟨LeftQuotientDifferentiableAt.hasLeftQuotientFDerivAt,
    HasLeftQuotientFDerivAt.leftQuotientDifferentiableAt⟩

theorem rightQuotientDifferentiableAt_iff_hasRightQuotientFDerivAt_fderiv :
    RightQuotientDifferentiableAt f q ↔ HasRightQuotientFDerivAt f q (fderiv ℝ f q 1) :=
  ⟨RightQuotientDifferentiableAt.hasRightQuotientFDerivAt,
    HasRightQuotientFDerivAt.rightQuotientDifferentiableAt⟩

theorem LeftQuotientDifferentiableOn.mono {s t : Set ℍ} (hf : LeftQuotientDifferentiableOn f t)
    (hst : s ⊆ t) : LeftQuotientDifferentiableOn f s :=
  fun q hq ↦ hf q (hst hq)

theorem RightQuotientDifferentiableOn.mono {s t : Set ℍ} (hf : RightQuotientDifferentiableOn f t)
    (hst : s ⊆ t) : RightQuotientDifferentiableOn f s :=
  fun q hq ↦ hf q (hst hq)

theorem LeftQuotientDifferentiableOn.differentiableOn {s : Set ℍ}
    (hf : LeftQuotientDifferentiableOn f s) : DifferentiableOn ℝ f s :=
  fun q hq ↦ (hf q hq).differentiableAt.differentiableWithinAt

theorem RightQuotientDifferentiableOn.differentiableOn {s : Set ℍ}
    (hf : RightQuotientDifferentiableOn f s) : DifferentiableOn ℝ f s :=
  fun q hq ↦ (hf q hq).differentiableAt.differentiableWithinAt

/-! # Linear combinations and elementary examples -/

namespace HasLeftQuotientFDerivAt

theorem add (hf : HasLeftQuotientFDerivAt f q b) (hg : HasLeftQuotientFDerivAt g q c) :
    HasLeftQuotientFDerivAt (fun x ↦ f x + g x) q (b + c) := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

theorem sub (hf : HasLeftQuotientFDerivAt f q b) (hg : HasLeftQuotientFDerivAt g q c) :
    HasLeftQuotientFDerivAt (fun x ↦ f x - g x) q (b - c) := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

theorem neg (hf : HasLeftQuotientFDerivAt f q b) :
    HasLeftQuotientFDerivAt (fun x ↦ -f x) q (-b) := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

theorem const_smul (hf : HasLeftQuotientFDerivAt f q b) (r : ℝ) :
    HasLeftQuotientFDerivAt (fun x ↦ r • f x) q (r • b) := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_smul r

theorem const_add (hf : HasLeftQuotientFDerivAt f q b) (a : ℍ) :
    HasLeftQuotientFDerivAt (fun x ↦ a + f x) q b :=
  hf.hasFDerivAt.const_add a

theorem add_const (hf : HasLeftQuotientFDerivAt f q b) (a : ℍ) :
    HasLeftQuotientFDerivAt (fun x ↦ f x + a) q b :=
  hf.hasFDerivAt.add_const a

end HasLeftQuotientFDerivAt

namespace HasRightQuotientFDerivAt

theorem add (hf : HasRightQuotientFDerivAt f q a) (hg : HasRightQuotientFDerivAt g q c) :
    HasRightQuotientFDerivAt (fun x ↦ f x + g x) q (a + c) := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

theorem sub (hf : HasRightQuotientFDerivAt f q a) (hg : HasRightQuotientFDerivAt g q c) :
    HasRightQuotientFDerivAt (fun x ↦ f x - g x) q (a - c) := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

theorem neg (hf : HasRightQuotientFDerivAt f q a) :
    HasRightQuotientFDerivAt (fun x ↦ -f x) q (-a) := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

theorem const_smul (hf : HasRightQuotientFDerivAt f q a) (r : ℝ) :
    HasRightQuotientFDerivAt (fun x ↦ r • f x) q (r • a) := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_smul r

theorem const_add (hf : HasRightQuotientFDerivAt f q a) (b : ℍ) :
    HasRightQuotientFDerivAt (fun x ↦ b + f x) q a :=
  hf.hasFDerivAt.const_add b

theorem add_const (hf : HasRightQuotientFDerivAt f q a) (b : ℍ) :
    HasRightQuotientFDerivAt (fun x ↦ f x + b) q a :=
  hf.hasFDerivAt.add_const b

end HasRightQuotientFDerivAt

/-- A constant has left slope $`0`. -/
theorem hasLeftQuotientFDerivAt_const (c q : ℍ) : HasLeftQuotientFDerivAt (fun _ ↦ c) q 0 := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_const c q

/-- A constant has right slope $`0`. -/
theorem hasRightQuotientFDerivAt_const (c q : ℍ) : HasRightQuotientFDerivAt (fun _ ↦ c) q 0 := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_const c q

/-- Right multiplication $`x \mapsto x \cdot b` has left slope {lean}`b` at every point. -/
theorem hasLeftQuotientFDerivAt_mul_const (b q : ℍ) :
    HasLeftQuotientFDerivAt (fun x ↦ x * b) q b := by
  have hfun : ⇑((ContinuousLinearMap.mul ℝ ℍ).flip b) = fun x ↦ x * b := by
    funext x; simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, ← hfun]
  exact ((ContinuousLinearMap.mul ℝ ℍ).flip b).hasFDerivAt

/-- Left multiplication $`x \mapsto a \cdot x` has right slope {lean}`a` at every point. -/
theorem hasRightQuotientFDerivAt_const_mul (a q : ℍ) :
    HasRightQuotientFDerivAt (fun x ↦ a * x) q a := by
  have hfun : ⇑(ContinuousLinearMap.mul ℝ ℍ a) = fun x ↦ a * x := by
    funext x; simp only [ContinuousLinearMap.mul_apply']
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, ← hfun]
  exact (ContinuousLinearMap.mul ℝ ℍ a).hasFDerivAt

/-- The identity has left slope $`1`. -/
theorem hasLeftQuotientFDerivAt_id (q : ℍ) : HasLeftQuotientFDerivAt id q 1 := by
  rw [show (id : ℍ → ℍ) = fun x ↦ x * 1 from funext fun x ↦ (mul_one x).symm]
  exact hasLeftQuotientFDerivAt_mul_const 1 q

/-- The identity has right slope $`1`. -/
theorem hasRightQuotientFDerivAt_id (q : ℍ) : HasRightQuotientFDerivAt id q 1 := by
  rw [show (id : ℍ → ℍ) = fun x ↦ 1 * x from funext fun x ↦ (one_mul x).symm]
  exact hasRightQuotientFDerivAt_const_mul 1 q

/-! # Limit characterisations -/

/-- *Remainder form of the left quotient derivative.* {lean}`f` has left slope {lean}`b` at
{lean}`q` exactly when $`\|f(q + h) - f(q) - h \cdot b\| / \|h\| \to 0` as $`h \to 0`, $`h \ne 0`.
-/
theorem hasLeftQuotientFDerivAt_iff_tendsto_norm_div :
    HasLeftQuotientFDerivAt f q b ↔
      Tendsto (fun h ↦ ‖f (q + h) - f q - h * b‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto_norm_div_nhdsNE]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

/-- *Remainder form of the right quotient derivative.* {lean}`f` has right slope {lean}`a` at
{lean}`q` exactly when $`\|f(q + h) - f(q) - a \cdot h\| / \|h\| \to 0` as $`h \to 0`, $`h \ne 0`.
-/
theorem hasRightQuotientFDerivAt_iff_tendsto_norm_div :
    HasRightQuotientFDerivAt f q a ↔
      Tendsto (fun h ↦ ‖f (q + h) - f q - a * h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto_norm_div_nhdsNE]
  simp only [ContinuousLinearMap.mul_apply']

/-- *The left quotient limit.* {lean}`f` has left slope {lean}`b` at {lean}`q` exactly when
$`h^{-1} \cdot (f(q + h) - f(q)) \to b` as $`h \to 0`, $`h \ne 0`. The increment stands on the left
of the difference quotient. -/
theorem hasLeftQuotientFDerivAt_iff_tendsto_inv_mul :
    HasLeftQuotientFDerivAt f q b ↔
      Tendsto (fun h ↦ h⁻¹ * (f (q + h) - f q)) (𝓝[≠] 0) (𝓝 b) := by
  rw [hasLeftQuotientFDerivAt_iff_tendsto_norm_div]
  refine Iff.trans (tendsto_congr' ?_) tendsto_iff_norm_sub_tendsto_zero.symm
  refine eventually_nhdsWithin_of_forall fun (h : ℍ) hh ↦ ?_
  replace hh : h ≠ 0 := hh
  dsimp only
  -- `h⁻¹ * Δ - b = h⁻¹ * (Δ - h * b)`, and the norm is multiplicative.
  rw [div_eq_inv_mul, ← norm_inv, ← norm_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]

/-- *The right quotient limit.* {lean}`f` has right slope {lean}`a` at {lean}`q` exactly when
$`(f(q + h) - f(q)) \cdot h^{-1} \to a` as $`h \to 0`, $`h \ne 0`. The increment stands on the right
of the difference quotient. -/
theorem hasRightQuotientFDerivAt_iff_tendsto_mul_inv :
    HasRightQuotientFDerivAt f q a ↔
      Tendsto (fun h ↦ (f (q + h) - f q) * h⁻¹) (𝓝[≠] 0) (𝓝 a) := by
  rw [hasRightQuotientFDerivAt_iff_tendsto_norm_div]
  refine Iff.trans (tendsto_congr' ?_) tendsto_iff_norm_sub_tendsto_zero.symm
  refine eventually_nhdsWithin_of_forall fun (h : ℍ) hh ↦ ?_
  replace hh : h ≠ 0 := hh
  dsimp only
  -- `Δ * h⁻¹ - a = (Δ - a * h) * h⁻¹`, and the norm is multiplicative.
  rw [div_eq_mul_inv, ← norm_inv, ← norm_mul, sub_mul, mul_assoc, mul_inv_cancel₀ hh, mul_one]

/-! # Simultaneous left and right slopes -/

namespace HasLeftQuotientFDerivAt

/-- If {lean}`f` has left slope {lean}`b` and right slope {lean}`a` at the same point, then
$`b = a`: both are the value of the real derivative at $`1`. -/
theorem eq_of_hasRightQuotientFDerivAt (hb : HasLeftQuotientFDerivAt f q b)
    (ha : HasRightQuotientFDerivAt f q a) : b = a := by
  simpa using DFunLike.congr_fun (hb.hasFDerivAt.unique ha.hasFDerivAt) 1

/-- If {lean}`f` has left slope {lean}`b` and right slope {lean}`a` at the same point, then the
slope is real: $`h \mapsto h \cdot b` and $`h \mapsto a \cdot h` are the same map, so {lean}`b` is
central in $`\mathbb{H}`. -/
theorem im_eq_zero_of_hasRightQuotientFDerivAt (hb : HasLeftQuotientFDerivAt f q b)
    (ha : HasRightQuotientFDerivAt f q a) : b.im = 0 := by
  have hD := hb.hasFDerivAt.unique ha.hasFDerivAt
  obtain rfl := hb.eq_of_hasRightQuotientFDerivAt ha
  exact (Quaternion.forall_mul_comm_iff_im_eq_zero fun _ _ h ↦ mul_left_cancel₀ two_ne_zero h).mp
    fun h ↦ (by simpa using DFunLike.congr_fun hD h : h * b = b * h).symm

end HasLeftQuotientFDerivAt

/-- For nonreal {lean}`a`, the map $`x \mapsto a \cdot x` has no left slope at any point, although
it has right slope {lean}`a` everywhere ({name}`TauCeti.hasRightQuotientFDerivAt_const_mul`). -/
theorem not_hasLeftQuotientFDerivAt_const_mul (ha : a.im ≠ 0) (q c : ℍ) :
    ¬HasLeftQuotientFDerivAt (fun x ↦ a * x) q c := fun hc ↦ by
  have hra := hasRightQuotientFDerivAt_const_mul a q
  obtain rfl := hc.eq_of_hasRightQuotientFDerivAt hra
  exact ha (hc.im_eq_zero_of_hasRightQuotientFDerivAt hra)

/-- For nonreal {lean}`b`, the map $`x \mapsto x \cdot b` has no right slope at any point, although
it has left slope {lean}`b` everywhere ({name}`TauCeti.hasLeftQuotientFDerivAt_mul_const`). -/
theorem not_hasRightQuotientFDerivAt_mul_const (hb : b.im ≠ 0) (q c : ℍ) :
    ¬HasRightQuotientFDerivAt (fun x ↦ x * b) q c := fun hc ↦
  hb ((hasLeftQuotientFDerivAt_mul_const b q).im_eq_zero_of_hasRightQuotientFDerivAt hc)


/-! # Products, inverses and compositions -/

/-- A real derivative {lean}`D` of {lean}`f` at {lean}`q` identifies the left slopes of {lean}`f` at
{lean}`q`: {lean}`c` is one exactly when $`D(h) = h \cdot c` for every $`h`. -/
theorem _root_.HasFDerivAt.hasLeftQuotientFDerivAt_iff {D : ℍ →L[ℝ] ℍ} (hD : HasFDerivAt f D q) :
    HasLeftQuotientFDerivAt f q c ↔ ∀ h, D h = h * c := by
  refine ⟨fun hc h ↦ by simp [hD.unique hc.hasFDerivAt], fun H ↦ ?_⟩
  rw [hasLeftQuotientFDerivAt_iff_hasFDerivAt]
  exact hD.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [H])

/-- A real derivative {lean}`D` of {lean}`f` at {lean}`q` identifies the right slopes of {lean}`f`
at {lean}`q`: {lean}`c` is one exactly when $`D(h) = c \cdot h` for every $`h`. -/
theorem _root_.HasFDerivAt.hasRightQuotientFDerivAt_iff {D : ℍ →L[ℝ] ℍ} (hD : HasFDerivAt f D q) :
    HasRightQuotientFDerivAt f q c ↔ ∀ h, D h = c * h := by
  refine ⟨fun hc h ↦ by simp [hD.unique hc.hasFDerivAt], fun H ↦ ?_⟩
  rw [hasRightQuotientFDerivAt_iff_hasFDerivAt]
  exact hD.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [H])

/-- If {lean}`D` is the real derivative of {lean}`f` at {lean}`q`, then {lean}`f` has some left
slope at {lean}`q` exactly when {lean}`D 1` is one. -/
theorem _root_.HasFDerivAt.leftQuotientDifferentiableAt_iff {D : ℍ →L[ℝ] ℍ}
    (hD : HasFDerivAt f D q) :
    LeftQuotientDifferentiableAt f q ↔ HasLeftQuotientFDerivAt f q (D 1) := by
  rw [← hD.fderiv]
  exact leftQuotientDifferentiableAt_iff_hasLeftQuotientFDerivAt_fderiv

/-- If {lean}`D` is the real derivative of {lean}`f` at {lean}`q`, then {lean}`f` has some right
slope at {lean}`q` exactly when {lean}`D 1` is one. -/
theorem _root_.HasFDerivAt.rightQuotientDifferentiableAt_iff {D : ℍ →L[ℝ] ℍ}
    (hD : HasFDerivAt f D q) :
    RightQuotientDifferentiableAt f q ↔ HasRightQuotientFDerivAt f q (D 1) := by
  rw [← hD.fderiv]
  exact rightQuotientDifferentiableAt_iff_hasRightQuotientFDerivAt_fderiv

namespace HasLeftQuotientFDerivAt

/-- *Left product criterion.* If {lean}`f` and {lean}`g` have left slopes {lean}`b` and {lean}`c` at
{lean}`q`, their product has left slope {lean}`b * g q + f q * c` at {lean}`q` exactly when $`c = 0`
or {lean}`f q` is real. -/
theorem mul_iff (hf : HasLeftQuotientFDerivAt f q b) (hg : HasLeftQuotientFDerivAt g q c) :
    HasLeftQuotientFDerivAt (fun x ↦ f x * g x) q (b * g q + f q * c) ↔
      c = 0 ∨ (f q).im = 0 := by
  rw [(hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).hasLeftQuotientFDerivAt_iff,
    ← Quaternion.forall_sub_mul_eq_zero_iff]
  refine forall_congr' fun h ↦ ?_
  rw [← sub_eq_zero, iff_iff_eq]
  congr 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  noncomm_ring

/-- If {lean}`f` and {lean}`g` have left slopes {lean}`b` and {lean}`c` at {lean}`q`, their product
has some left slope at {lean}`q` exactly when $`c = 0` or {lean}`f q` is real. -/
theorem leftQuotientDifferentiableAt_mul_iff (hf : HasLeftQuotientFDerivAt f q b)
    (hg : HasLeftQuotientFDerivAt g q c) :
    LeftQuotientDifferentiableAt (fun x ↦ f x * g x) q ↔ c = 0 ∨ (f q).im = 0 := by
  rw [(hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).leftQuotientDifferentiableAt_iff,
    ← hf.mul_iff hg]
  refine iff_of_eq (congrArg (HasLeftQuotientFDerivAt _ q) ?_)
  simp [add_comm]

/-- *Left inverse criterion.* If {lean}`f` has left slope {lean}`b` at {lean}`q` and
{lean}`f q ≠ 0`, the pointwise inverse of {lean}`f` has left slope {lean}`-((f q)⁻¹ * b * (f q)⁻¹)`
at {lean}`q` exactly when $`b = 0` or {lean}`f q` is real. -/
theorem inv_iff (hf : HasLeftQuotientFDerivAt f q b) (hq : f q ≠ 0) :
    HasLeftQuotientFDerivAt (fun x ↦ (f x)⁻¹) q (-((f q)⁻¹ * b * (f q)⁻¹)) ↔
      b = 0 ∨ (f q).im = 0 := by
  have hD : HasFDerivAt (fun x ↦ (f x)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℍ (f q)⁻¹ (f q)⁻¹).comp
        ((ContinuousLinearMap.mul ℝ ℍ).flip b)) q :=
    (hasFDerivAt_inv' hq).comp q hf.hasFDerivAt
  rw [hD.hasLeftQuotientFDerivAt_iff, ← Quaternion.im_inv_eq_zero_iff,
    ← Quaternion.forall_sub_mul_eq_zero_iff]
  refine forall_congr' fun h ↦ ?_
  have key : (-ContinuousLinearMap.mulLeftRight ℝ ℍ (f q)⁻¹ (f q)⁻¹).comp
        ((ContinuousLinearMap.mul ℝ ℍ).flip b) h - h * -((f q)⁻¹ * b * (f q)⁻¹) =
      -(((f q)⁻¹ * h - h * (f q)⁻¹) * b * (f q)⁻¹) := by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    noncomm_ring
  rw [← sub_eq_zero, key, neg_eq_zero, mul_eq_zero, or_iff_left (inv_ne_zero hq)]

/-- If {lean}`f` has left slope {lean}`b` at {lean}`q` and {lean}`f q ≠ 0`, the pointwise inverse of
{lean}`f` has some left slope at {lean}`q` exactly when $`b = 0` or {lean}`f q` is real. -/
theorem leftQuotientDifferentiableAt_inv_iff (hf : HasLeftQuotientFDerivAt f q b) (hq : f q ≠ 0) :
    LeftQuotientDifferentiableAt (fun x ↦ (f x)⁻¹) q ↔ b = 0 ∨ (f q).im = 0 := by
  have hD : HasFDerivAt (fun x ↦ (f x)⁻¹) _ q := (hasFDerivAt_inv' hq).comp q hf.hasFDerivAt
  rw [hD.leftQuotientDifferentiableAt_iff, ← hf.inv_iff hq]
  refine iff_of_eq (congrArg (HasLeftQuotientFDerivAt _ q) ?_)
  simp

/-- *Chain rule for left slopes.* If {lean}`g` has left slope {lean}`c` at {lean}`q` and {lean}`f`
has left slope {lean}`b` at {lean}`g q`, then $`f \circ g` has left slope $`c \cdot b` at {lean}`q`.
-/
theorem comp (q : ℍ) (hf : HasLeftQuotientFDerivAt f (g q) b)
    (hg : HasLeftQuotientFDerivAt g q c) : HasLeftQuotientFDerivAt (f ∘ g) q (c * b) :=
  (hf.hasFDerivAt.comp q hg.hasFDerivAt).hasLeftQuotientFDerivAt_iff.mpr fun h ↦ by
    simp [mul_assoc]

end HasLeftQuotientFDerivAt

namespace HasRightQuotientFDerivAt

/-- *Right product criterion.* If {lean}`f` and {lean}`g` have right slopes {lean}`a` and {lean}`c`
at {lean}`q`, their product has right slope {lean}`a * g q + f q * c` at {lean}`q` exactly when
$`a = 0` or {lean}`g q` is real. -/
theorem mul_iff (hf : HasRightQuotientFDerivAt f q a) (hg : HasRightQuotientFDerivAt g q c) :
    HasRightQuotientFDerivAt (fun x ↦ f x * g x) q (a * g q + f q * c) ↔
      a = 0 ∨ (g q).im = 0 := by
  rw [(hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).hasRightQuotientFDerivAt_iff,
    ← Quaternion.forall_mul_sub_eq_zero_iff]
  refine forall_congr' fun h ↦ ?_
  rw [← sub_eq_zero, iff_iff_eq]
  congr 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  noncomm_ring

/-- If {lean}`f` and {lean}`g` have right slopes {lean}`a` and {lean}`c` at {lean}`q`, their product
has some right slope at {lean}`q` exactly when $`a = 0` or {lean}`g q` is real. -/
theorem rightQuotientDifferentiableAt_mul_iff (hf : HasRightQuotientFDerivAt f q a)
    (hg : HasRightQuotientFDerivAt g q c) :
    RightQuotientDifferentiableAt (fun x ↦ f x * g x) q ↔ a = 0 ∨ (g q).im = 0 := by
  rw [(hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).rightQuotientDifferentiableAt_iff,
    ← hf.mul_iff hg]
  refine iff_of_eq (congrArg (HasRightQuotientFDerivAt _ q) ?_)
  simp [add_comm]

/-- *Right inverse criterion.* If {lean}`f` has right slope {lean}`a` at {lean}`q` and
{lean}`f q ≠ 0`, the pointwise inverse of {lean}`f` has right slope {lean}`-((f q)⁻¹ * a * (f q)⁻¹)`
at {lean}`q` exactly when $`a = 0` or {lean}`f q` is real. -/
theorem inv_iff (hf : HasRightQuotientFDerivAt f q a) (hq : f q ≠ 0) :
    HasRightQuotientFDerivAt (fun x ↦ (f x)⁻¹) q (-((f q)⁻¹ * a * (f q)⁻¹)) ↔
      a = 0 ∨ (f q).im = 0 := by
  have hD : HasFDerivAt (fun x ↦ (f x)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℍ (f q)⁻¹ (f q)⁻¹).comp
        (ContinuousLinearMap.mul ℝ ℍ a)) q :=
    (hasFDerivAt_inv' hq).comp q hf.hasFDerivAt
  rw [hD.hasRightQuotientFDerivAt_iff, ← Quaternion.im_inv_eq_zero_iff,
    ← Quaternion.forall_mul_sub_eq_zero_iff]
  refine forall_congr' fun h ↦ ?_
  have key : (-ContinuousLinearMap.mulLeftRight ℝ ℍ (f q)⁻¹ (f q)⁻¹).comp
        (ContinuousLinearMap.mul ℝ ℍ a) h - -((f q)⁻¹ * a * (f q)⁻¹) * h =
      -((f q)⁻¹ * (a * (h * (f q)⁻¹ - (f q)⁻¹ * h))) := by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.mul_apply']
    noncomm_ring
  rw [← sub_eq_zero, key, neg_eq_zero, mul_eq_zero, or_iff_right (inv_ne_zero hq)]

/-- If {lean}`f` has right slope {lean}`a` at {lean}`q` and {lean}`f q ≠ 0`, the pointwise inverse
of {lean}`f` has some right slope at {lean}`q` exactly when $`a = 0` or {lean}`f q` is real. -/
theorem rightQuotientDifferentiableAt_inv_iff (hf : HasRightQuotientFDerivAt f q a)
    (hq : f q ≠ 0) :
    RightQuotientDifferentiableAt (fun x ↦ (f x)⁻¹) q ↔ a = 0 ∨ (f q).im = 0 := by
  have hD : HasFDerivAt (fun x ↦ (f x)⁻¹) _ q := (hasFDerivAt_inv' hq).comp q hf.hasFDerivAt
  rw [hD.rightQuotientDifferentiableAt_iff, ← hf.inv_iff hq]
  refine iff_of_eq (congrArg (HasRightQuotientFDerivAt _ q) ?_)
  simp

/-- *Chain rule for right slopes.* If {lean}`g` has right slope {lean}`c` at {lean}`q` and {lean}`f`
has right slope {lean}`a` at {lean}`g q`, then $`f \circ g` has right slope $`a \cdot c` at
{lean}`q`. -/
theorem comp (q : ℍ) (hf : HasRightQuotientFDerivAt f (g q) a)
    (hg : HasRightQuotientFDerivAt g q c) : HasRightQuotientFDerivAt (f ∘ g) q (a * c) :=
  (hf.hasFDerivAt.comp q hg.hasFDerivAt).hasRightQuotientFDerivAt_iff.mpr fun h ↦ by
    simp [mul_assoc]

end HasRightQuotientFDerivAt

/-! # Reflection -/

/-- *Reflection of a right slope.* Conjugating {lean}`f` in both argument and value turns a right
slope {lean}`a` at {lean}`q` into the left slope {lean}`star a` at {lean}`star q`, since
$`\operatorname{star}(a \cdot \operatorname{star}(h)) = h \cdot \operatorname{star}(a)`. -/
theorem HasRightQuotientFDerivAt.star_star (hf : HasRightQuotientFDerivAt f q a) :
    HasLeftQuotientFDerivAt (fun x ↦ star (f (star x))) (star q) (star a) :=
  hf.hasFDerivAt.star_star.hasLeftQuotientFDerivAt_iff.mpr fun h ↦ by simp

/-- *Reflection of a left slope.* Conjugating {lean}`f` in both argument and value turns a left
slope {lean}`b` at {lean}`q` into the right slope {lean}`star b` at {lean}`star q`, since
$`\operatorname{star}(\operatorname{star}(h) \cdot b) = \operatorname{star}(b) \cdot h`. -/
theorem HasLeftQuotientFDerivAt.star_star (hf : HasLeftQuotientFDerivAt f q b) :
    HasRightQuotientFDerivAt (fun x ↦ star (f (star x))) (star q) (star b) :=
  hf.hasFDerivAt.star_star.hasRightQuotientFDerivAt_iff.mpr fun h ↦ by simp

/-- The reflection of {lean}`f` has left slope {lean}`star a` at {lean}`star q` exactly when
{lean}`f` has right slope {lean}`a` at {lean}`q`. -/
@[simp]
theorem hasLeftQuotientFDerivAt_star_star_iff :
    HasLeftQuotientFDerivAt (fun x ↦ star (f (star x))) (star q) (star a) ↔
      HasRightQuotientFDerivAt f q a :=
  ⟨fun hf ↦ by simpa using hf.star_star, HasRightQuotientFDerivAt.star_star⟩

/-- The reflection of {lean}`f` has right slope {lean}`star b` at {lean}`star q` exactly when
{lean}`f` has left slope {lean}`b` at {lean}`q`. -/
@[simp]
theorem hasRightQuotientFDerivAt_star_star_iff :
    HasRightQuotientFDerivAt (fun x ↦ star (f (star x))) (star q) (star b) ↔
      HasLeftQuotientFDerivAt f q b :=
  ⟨fun hf ↦ by simpa using hf.star_star, HasLeftQuotientFDerivAt.star_star⟩

/-- The reflection of {lean}`f` is left quotient differentiable at {lean}`star q` exactly when
{lean}`f` is right quotient differentiable at {lean}`q`. -/
@[simp]
theorem leftQuotientDifferentiableAt_star_star_iff :
    LeftQuotientDifferentiableAt (fun x ↦ star (f (star x))) (star q) ↔
      RightQuotientDifferentiableAt f q := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨star b, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨star a, ha.star_star⟩⟩
  rwa [← hasLeftQuotientFDerivAt_star_star_iff, star_star]

/-- The reflection of {lean}`f` is right quotient differentiable at {lean}`star q` exactly when
{lean}`f` is left quotient differentiable at {lean}`q`. -/
@[simp]
theorem rightQuotientDifferentiableAt_star_star_iff :
    RightQuotientDifferentiableAt (fun x ↦ star (f (star x))) (star q) ↔
      LeftQuotientDifferentiableAt f q := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨star a, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨star b, hb.star_star⟩⟩
  rwa [← hasRightQuotientFDerivAt_star_star_iff, star_star]

/-- The reflection of {lean}`f` is left quotient differentiable on {lean}`star s` exactly when
{lean}`f` is right quotient differentiable on {lean}`s`. -/
@[simp]
theorem leftQuotientDifferentiableOn_star_star_iff {s : Set ℍ} :
    LeftQuotientDifferentiableOn (fun x ↦ star (f (star x))) (star s) ↔
      RightQuotientDifferentiableOn f s := by
  refine ⟨fun hf q hq ↦ ?_, fun hf q hq ↦ ?_⟩
  · exact leftQuotientDifferentiableAt_star_star_iff.mp (hf (star q) (Set.star_mem_star.mpr hq))
  · simpa only [star_star] using leftQuotientDifferentiableAt_star_star_iff.mpr (hf (star q) hq)

/-- The reflection of {lean}`f` is right quotient differentiable on {lean}`star s` exactly when
{lean}`f` is left quotient differentiable on {lean}`s`. -/
@[simp]
theorem rightQuotientDifferentiableOn_star_star_iff {s : Set ℍ} :
    RightQuotientDifferentiableOn (fun x ↦ star (f (star x))) (star s) ↔
      LeftQuotientDifferentiableOn f s := by
  refine ⟨fun hf q hq ↦ ?_, fun hf q hq ↦ ?_⟩
  · exact rightQuotientDifferentiableAt_star_star_iff.mp (hf (star q) (Set.star_mem_star.mpr hq))
  · simpa only [star_star] using rightQuotientDifferentiableAt_star_star_iff.mpr (hf (star q) hq)

end TauCeti
