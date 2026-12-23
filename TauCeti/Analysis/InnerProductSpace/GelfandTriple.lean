/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gelfand triple $`V \hookrightarrow H \hookrightarrow V^*`

Let $`\iota` be a continuous linear map from a real seminormed space $`V` into a real inner
product space $`H`, which need only be seminormed. Pairing with $`H` through $`\iota` gives the
continuous linear map

$`\iota^* : H \to V^*`, the continuous linear map {forward}`ContinuousLinearMap.gelfandDual` of
$`\iota`, $`h \mapsto (x \mapsto \langle h, \iota(x) \rangle)`.

When $`H` is normed and $`\iota` is injective with dense range,
$`V \hookrightarrow H \hookrightarrow V^*` is a *Gelfand triple* (also called an evolution triple,
with $`H` the pivot space): the map {forward}`ContinuousLinearMap.gelfandDual` of $`\iota` is then
injective as well ({forward}`ContinuousLinearMap.gelfandDual_injective`), so $`H` sits inside
$`V^*`, and the pairing of $`V^*` with $`V` restricts on $`H \times V` to the inner product of $`H`.
The standard example is $`H^1_0(\Omega) \hookrightarrow L^2(\Omega) \hookrightarrow H^{-1}(\Omega)`.
Evolution equations $`u' + A u = f` are posed in such a triple: the solution takes values in $`V`,
while its time derivative takes values in $`V^*`.

The composite $`\iota^* \circ \iota : V \to V^*`, with $`\iota^*` the map
{forward}`ContinuousLinearMap.gelfandDual` of $`\iota`, is the symmetric bilinear form
$`(x, y) \mapsto \langle \iota(x), \iota(y) \rangle`
({forward}`ContinuousLinearMap.flip_gelfandDual_comp`).

## Main declarations

* {forward}`ContinuousLinearMap.gelfandDual`: the map $`H \to V^*`,
  $`h \mapsto \langle h, \iota(\cdot) \rangle`.
* {forward}`ContinuousLinearMap.gelfandDual_apply`: its defining formula.
* {forward}`ContinuousLinearMap.norm_gelfandDual`: its norm is $`\|\iota\|`.
* {forward}`ContinuousLinearMap.gelfandDual_injective`: for normed $`H`, it is injective when
  $`\iota` has dense range.
* {forward}`ContinuousLinearMap.flip_gelfandDual_comp`: the form
  $`\langle \iota(x), \iota(y) \rangle` on $`V` is symmetric.
* {forward}`ContinuousLinearMap.gelfandDual_apply_map_eq_comp`: an operator $`m` on $`V` symmetric
  for this form moves from $`\iota(m(w))` to the test argument,
  $`\iota^*(\iota(m(w))) = \iota^*(\iota(w)) \circ m`.
* {forward}`ContinuousLinearMap.isCoercive_add_smul_gelfandDual_comp`: Gårding's inequality for $`A`
  makes $`A + \beta \iota^* \iota` coercive, where $`\iota^*` is the map
  {forward}`ContinuousLinearMap.gelfandDual` of $`\iota`.
* {forward}`IsCoercive.exists_garding`: conversely, coercivity of
  $`B + \beta \langle \iota(\cdot), \iota(\cdot) \rangle` gives Gårding's inequality for $`B`.
* {forward}`ContinuousLinearMap.gelfandDual_comp_injective_iff`: for normed $`H`, the composite
  $`V \to V^*` is injective exactly when $`\iota` is.
* {forward}`ContinuousLinearMap.isInvertible_gelfandDual_comp`: an injective pivot map from a
  finite-dimensional normed space has an invertible Gram map.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.9.2 and §7.1.
* E. Zeidler, _Nonlinear Functional Analysis and its Applications II/A_, Chapter 23.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

section Seminormed

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H)

/-- The map $`H \to V^*`, $`h \mapsto (x \mapsto \langle h, \iota(x) \rangle)`, induced by a
continuous linear map {lean}`ι : V →L[ℝ] H` into a real inner product space. When {lean}`H` is
normed and {lean}`ι` is injective with dense range, this is the second embedding of the Gelfand
triple $`V \hookrightarrow H \hookrightarrow V^*`. -/
def gelfandDual : H →L[ℝ] StrongDual ℝ V :=
  ((compL ℝ V H ℝ).flip ι).comp (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)

/-- The defining formula of {name}`ContinuousLinearMap.gelfandDual`. -/
@[simp]
theorem gelfandDual_apply (h : H) (x : V) : ι.gelfandDual h x = ⟪h, ι x⟫_ℝ := by
  simp [gelfandDual]

/-- The map $`H \to V^*` of a Gelfand triple has the same norm as {lean}`ι`. -/
@[simp]
theorem norm_gelfandDual : ‖ι.gelfandDual‖ = ‖ι‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun h ↦
    opNorm_le_bound _ (by positivity) fun x ↦ ?_)
    (opNorm_le_bound ι (norm_nonneg ι.gelfandDual) fun x ↦ ?_)
  · rw [gelfandDual_apply, mul_right_comm]
    grw [norm_inner_le_norm, ι.le_opNorm x]
    exact (mul_comm _ _).le
  · -- Test `ι.gelfandDual (ι x)` on `x`: it returns `⟪ι x, ι x⟫ = ‖ι x‖²`.
    have h := ι.gelfandDual.le_opNorm₂ (ι x) x
    rw [gelfandDual_apply, real_inner_self_eq_norm_mul_norm, norm_mul, norm_norm,
      mul_right_comm] at h
    rcases (norm_nonneg (ι x)).eq_or_lt with hx | hx
    · rw [← hx]
      positivity
    exact le_of_mul_le_mul_right h hx

/-- The bilinear form $`(x, y) \mapsto \langle \iota(x), \iota(y) \rangle` that the composite
$`V \to H \to V^*` defines on {lean}`V` is symmetric. -/
@[simp]
theorem flip_gelfandDual_comp : (ι.gelfandDual.comp ι).flip = ι.gelfandDual.comp ι := by
  ext x y
  simp [real_inner_comm]

/-- If {lean}`m : V →L[ℝ] V` is symmetric for the pairing $`\langle \iota(v), \iota(w) \rangle`,
then the functional of {lean}`ι (m w)` is that of {lean}`ι w` precomposed with {lean}`m`. This moves
{lean}`m` from the {lean}`H` argument to the {lean}`V` argument of the pairing of $`V^*` with
{lean}`V`. -/
theorem gelfandDual_apply_map_eq_comp {m : V →L[ℝ] V}
    (hm : ∀ v w, ⟪ι (m v), ι w⟫_ℝ = ⟪ι v, ι (m w)⟫_ℝ) (w : V) :
    ι.gelfandDual (ι (m w)) = (ι.gelfandDual (ι w)).comp m := by
  ext v
  simpa using hm w v

/-- *Gårding's inequality* $`\alpha \|v\|^2 - \beta \|\iota(v)\|^2 \le A(v, v)` makes the form
{lean}`fun x y ↦ A x y + β * ⟪ι x, ι y⟫_ℝ` coercive. -/
theorem isCoercive_add_smul_gelfandDual_comp {A : V →L[ℝ] StrongDual ℝ V} {α β : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A v v) :
    IsCoercive (A + β • ι.gelfandDual.comp ι) := by
  refine ⟨α, hα, fun v ↦ ?_⟩
  simp only [add_apply, smul_apply, comp_apply, gelfandDual_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  linarith [hA v]

end Seminormed

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H)

/-- If {lean}`ι` has dense range, the map $`H \to V^*` is injective: an element of {lean}`H`
orthogonal to the dense subspace $`\iota(V)` is zero. Together with an injective {lean}`ι`, this
makes $`V \hookrightarrow H \hookrightarrow V^*` a chain of continuous embeddings. -/
theorem gelfandDual_injective (hι : DenseRange ι) : Function.Injective ι.gelfandDual := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ hι.eq_zero_of_inner_left ℝ fun x ↦ ?_
  simpa using congr($hh x)

/-- The composite {lean}`(ι.gelfandDual.comp ι : V →L[ℝ] StrongDual ℝ V)` is injective exactly when
{lean}`ι` is: testing the functional {lean}`ι.gelfandDual` applied to $`\iota(x)` on $`x` returns
$`\|\iota(x)\|^2`. -/
theorem gelfandDual_comp_injective_iff :
    Function.Injective (ι.gelfandDual.comp ι) ↔ Function.Injective ι := by
  refine ⟨fun h ↦ (coe_comp ι.gelfandDual ι ▸ h).of_comp, fun hι ↦ ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ (injective_iff_map_eq_zero ι).1 hι x ?_
  simpa using congr($hx x)

/-- For an injective pivot map on a finite-dimensional normed space, the Gram map
{lean}`j.gelfandDual.comp j` is invertible. -/
theorem isInvertible_gelfandDual_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (j : F →L[ℝ] H) (hj : Function.Injective j) :
    (j.gelfandDual.comp j).IsInvertible :=
  isInvertible_of_injective (j.gelfandDual_comp_injective_iff.2 hj)

end ContinuousLinearMap

namespace IsCoercive

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the shifted form $`B' = B + \beta \langle \iota(\cdot), \iota(\cdot) \rangle` is coercive,
then {lean}`B` satisfies *Gårding's inequality* $`\alpha \|v\|^2 - \beta \|\iota(v)\|^2 \le B(v, v)`
for some $`\alpha > 0`. This is the converse of
{name}`ContinuousLinearMap.isCoercive_add_smul_gelfandDual_comp`. -/
theorem exists_garding {B B' : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {β : ℝ} (hB : IsCoercive B')
    (hBB' : ∀ v, B' v v = B v v + β * ‖ι v‖ ^ 2) :
    ∃ α, 0 < α ∧ ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ B v v := by
  obtain ⟨α, hα, hcoer⟩ := hB
  refine ⟨α, hα, fun v ↦ ?_⟩
  have h := hcoer v
  rw [hBB'] at h
  rw [sq, ← mul_assoc]
  linarith

end IsCoercive
