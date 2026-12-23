/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.Abel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives under composition and changes of coordinates

By the chain rule, the differential of $`f \circ \varphi` at $`b` is the differential of $`f` at
$`\varphi b` precomposed with that of $`\varphi` at $`b`. When the latter is invertible, one
vanishes exactly when the other does, so criticality does not depend on the coordinates. When
$`\varphi` is $`C^1`, its differential is locally bounded, so near a point the differential of
$`f \circ \varphi` is at most a fixed multiple of that of $`f`, and estimates bounding a function by
its differential survive changes of coordinates. If moreover the differential of $`\varphi` has a
continuous right inverse at the point, as for a submersion, the differential of $`f` is near the
point at most a fixed multiple of that of $`f \circ \varphi`, so estimates bounding a function from
above by its differential, such as Łojasiewicz's gradient inequality, pass from $`f` to
$`f \circ \varphi`.

If a map $`\varphi` fixes a point $`x` and $`f \circ \varphi = \psi \circ f` near $`x`, then the
chain rule applied to both sides shows that the derivatives intertwine as well:
$`f' \circ \varphi' = \psi' \circ f'`, where $`f'`, $`\varphi'` and $`\psi'` are the derivatives of
$`f` at $`x`, of $`\varphi` at $`x` and of $`\psi` at $`f(x)`. For instance, the linearization of a
map commuting with a symmetry at a symmetric point commutes with the linearized symmetry, so the
symmetry preserves its kernel and its range. In the case $`\psi = id`, where $`\varphi` preserves
the germ of $`f`, the derivative of $`f` is unchanged by precomposition with that of $`\varphi`.

For precomposition with an affine change of variables $`w \mapsto c + a \cdot w`, or with the
multiplication $`w \mapsto c \cdot w` by a fixed scalar $`c` of a division semiring $`\mathbb{k}'`
over which the domain $`E` is a module, the chain rule holds as an identity between values of
{name}`fderiv` for every $`f`, differentiable or not: if $`f` is not differentiable at the image
$`c + a \cdot w`, respectively $`c \cdot w`, of the point $`w`, both sides are $`0`, the value of
{name}`fderiv` at points of nondifferentiability. For the latter, the map $`w \mapsto c \cdot w`
must be continuous and commute with the scalars $`\mathbb{k}`; for instance, for $`f` on
$`\mathbb{C}`,
$`\operatorname{fderiv}(\mathbb{R}, w \mapsto f(c w), w, v) = \operatorname{fderiv}(\mathbb{R}, f, c w, c v)`.

## Main results

* {forward}`HasFDerivAt.comp_eq_comp_of_eventuallyEq`: the derivative of an equivariant map at a
  fixed point intertwines the derivatives of the symmetries.
* {forward}`HasFDerivAt.comp_eq_of_eventuallyEq`: invariance of a germ at a fixed point implies
  invariance of its derivative.
* {forward}`HasFDerivAt.injective_of_eventuallyEq_id`: a map with a differentiable local left
  inverse has injective derivative.
* {forward}`HasFDerivAt.comp_self_of_apply_eq`: at a fixed point $`x` of $`f`, the second iterate
  $`f \circ f` has derivative $`f' \circ f'`.
* {forward}`HasFDerivAt.iterate_two_mul_of_iterate`: at a fixed point $`x` of $`f^n`, where $`f^n`
  has derivative $`f'`, the iterate {forward_lean}`f^[2 * n]` has derivative $`f' \circ f'`.
* {forward}`TauCeti.differentiableAt_iterate`: an iterate is differentiable at a point where the map
  is differentiable along its orbit.
* {forward}`TauCeti.differentiableAt_iterate_iterate_apply`: every iterate is differentiable at
  every point of an orbit along which the map is differentiable.
* {forward}`TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible`: $`b` is a critical point of
  $`f \circ \varphi` exactly when $`\varphi b` is a critical point of $`f`, if the differential of
  $`\varphi` at $`b` is invertible.
* {forward}`TauCeti.ker_fderiv_comp_of_injective`: postcomposing $`f` with a map whose differential
  at $`f(x)` is injective does not change the kernel of the differential of $`f` at $`x`.
* {forward}`TauCeti.exists_norm_fderiv_comp_le_mul_norm_fderiv`: near a point where $`\varphi` is
  $`C^1`, the differential of $`f \circ \varphi` is at most a fixed multiple of that of $`f`.
* {forward}`TauCeti.exists_norm_fderiv_le_mul_norm_fderiv_comp`: conversely, if moreover the
  differential of $`\varphi` there has a continuous right inverse, the differential of $`f` is at
  most a fixed multiple of that of $`f \circ \varphi`.
* {forward}`TauCeti.eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp`: hence near such a point
  $`y` is a critical point of $`f \circ \varphi` exactly when $`\varphi y` is a critical point of
  $`f`.
* {forward}`ContinuousLinearMap.fderiv_comp_right_of_rightInverse`,
  {forward}`ContinuousLinearMap.fderiv_comp_left_of_leftInverse`: the chain rule for precomposition
  with a split surjection and postcomposition with a split injection, with no differentiability
  assumption.
* {forward}`ContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding`,
  {forward}`ContinuousLinearMap.comp_comp_eq_of_hasFDerivAt_comp_left`: postcomposition with an
  embedding $`\Phi` turns the derivatives of $`k` into those of $`\Phi \circ k`, and every
  derivative of $`\Phi \circ k` arises this way when $`\Phi` is a split injection.
* {forward}`TauCeti.norm_fderiv_comp_smul`, {forward}`TauCeti.norm_fderiv_comp_smul_sub`:
  precomposition with $`w \mapsto a \cdot w` scales the norm of a Fréchet derivative, and the
  distance between two of them, by $`|a|`.
* {forward}`TauCeti.fderiv_comp_add_smul`: $`\operatorname{fderiv}(\mathbb{k})` of
  $`w \mapsto f (c + a \cdot w)` at $`w` is $`a` times
  $`\operatorname{fderiv}(\mathbb{k}, f, c + a \cdot w)`, for every $`f`.
* {forward}`TauCeti.fderivWithin_comp_add_smul`: the same identity for derivatives within sets, when
  $`w \mapsto c + a \cdot w` maps $`s` into $`t` and $`f` is differentiable within $`t` at
  $`c + a \cdot w`.
* {forward}`TauCeti.fderiv_comp_neg`: the derivative of the reflection $`w \mapsto f (-w)` at $`z`
  is minus the derivative of $`f` at $`-z`, for every $`f`.
* {forward}`TauCeti.fderiv_comp_smul_apply`:
  $`\operatorname{fderiv}(\mathbb{k}, w \mapsto f(c \cdot w), x, v)` equals
  $`\operatorname{fderiv}(\mathbb{k}, f, c \cdot x, c \cdot v)`, for every $`f` and a scalar $`c` of
  a division semiring $`\mathbb{k}'` over which $`E` is a module, with each $`w \mapsto c \cdot w`
  continuous and commuting with $`\mathbb{k}`.
* {forward}`TauCeti.fderiv_comp_inv_apply`, {forward}`TauCeti.norm_fderiv_comp_inv`: for a map $`u`
  out of a normed field $`\mathbb{k}'` over $`\mathbb{k}` and $`w \ne 0`, the derivative of
  $`w \mapsto u w^{-1}` at $`w` is the derivative of $`u` at $`w^{-1}` precomposed with
  multiplication by $`-(w^2)^{-1}`, and its norm is that of
  $`\operatorname{fderiv}(\mathbb{k}, u, w^{-1})` divided by $`\|w\|^2`, with no differentiability
  assumption on $`u`.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Derivatives of equivariant maps.* If {lean}`φ` fixes {lean}`x` and
$`f \circ \varphi = \psi \circ f` near {lean}`x`, then the derivative {lean}`f'` of {lean}`f` at
{lean}`x` intertwines the derivative {lean}`φ'` of {lean}`φ` at {lean}`x` with the derivative
{lean}`ψ'` of {lean}`ψ` at {lean}`f x`: $`f' \circ \varphi' = \psi' \circ f'`. -/
theorem _root_.HasFDerivAt.comp_eq_comp_of_eventuallyEq {f : E → F} {f' : E →L[𝕜] F}
    {φ : E → E} {φ' : E →L[𝕜] E} {ψ : F → F} {ψ' : F →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x)
    (hφ : HasFDerivAt φ φ' x) (hψ : HasFDerivAt ψ ψ' (f x)) (hfix : φ x = x)
    (h : f ∘ φ =ᶠ[nhds x] ψ ∘ f) : f'.comp φ' = ψ'.comp f' := by
  have hfφ : HasFDerivAt f f' (φ x) := by rwa [hfix]
  exact (hfφ.comp x hφ).unique ((hψ.comp x hf).congr_of_eventuallyEq h)

/-- If a map fixes {lean}`x` and preserves the germ of {lean}`f` there, its derivative preserves the
derivative of {lean}`f` by precomposition. -/
theorem _root_.HasFDerivAt.comp_eq_of_eventuallyEq {f : E → F} {f' : E →L[𝕜] F}
    {φ : E → E} {φ' : E →L[𝕜] E} {x : E} (hf : HasFDerivAt f f' x)
    (hφ : HasFDerivAt φ φ' x) (hfix : φ x = x)
    (hinv : f ∘ φ =ᶠ[nhds x] f) : f'.comp φ' = f' :=
  (hf.comp_eq_comp_of_eventuallyEq hφ (hasFDerivAt_id _) hfix hinv).trans f'.id_comp

/-- If $`g \circ f` is the identity near {lean}`x` and {lean}`g` is differentiable at {lean}`f x`,
the derivative of {lean}`f` at {lean}`x` is injective. -/
theorem _root_.HasFDerivAt.injective_of_eventuallyEq_id {f : E → F} {g : F → E}
    {f' : E →L[𝕜] F} {g' : F →L[𝕜] E} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' (f x)) (hgf : g ∘ f =ᶠ[nhds x] id) : Function.Injective f' := by
  have hcomp := ((hg.comp x hf).congr_of_eventuallyEq hgf.symm).unique (hasFDerivAt_id x)
  exact Function.LeftInverse.injective fun a => by
    simpa using congrArg (fun L : E →L[𝕜] E => L a) hcomp

/-- *The chain rule for a second iterate at a fixed point.* If {lean}`f` fixes {lean}`x` and has
derivative {lean}`f'` there, then $`f \circ f` has derivative $`f' \circ f'` at {lean}`x`. This is
the case $`n = 2` of {name}`HasFDerivAt.iterate`, written with composition rather than iterates and
powers. -/
theorem _root_.HasFDerivAt.comp_self_of_apply_eq {f : E → E} {f' : E →L[𝕜] E} {x : E}
    (hf : HasFDerivAt f f' x) (hx : f x = x) : HasFDerivAt (f ∘ f) (f' ∘L f') x :=
  (hx.symm ▸ hf).comp x hf

/-- *The chain rule for a doubled iterate at a periodic point.* If $`f^n` fixes {lean}`x` and has
derivative {lean}`f'` there, then {lean}`f^[2 * n]` has derivative $`f' \circ f'` at {lean}`x`. -/
theorem _root_.HasFDerivAt.iterate_two_mul_of_iterate {f : E → E} {f' : E →L[𝕜] E} {x : E}
    {n : ℕ} (hf : HasFDerivAt f^[n] f' x) (hx : f^[n] x = x) :
    HasFDerivAt f^[2 * n] (f' ∘L f') x := by
  rw [two_mul, Function.iterate_add]
  exact hf.comp_self_of_apply_eq hx

/-- *Iterates are differentiable along differentiable orbits.* If {lean}`f` is differentiable at the
first {lean}`n` points $`f^j x`, $`j < n`, of the orbit of {lean}`x`, then $`f^n` is differentiable
at {lean}`x`. Unlike {name}`DifferentiableAt.iterate`, the point {lean}`x` need not be fixed. -/
theorem differentiableAt_iterate {f : E → E} {x : E} :
    ∀ {n : ℕ}, (∀ j < n, DifferentiableAt 𝕜 f (f^[j] x)) → DifferentiableAt 𝕜 f^[n] x
  | 0, _ => differentiableAt_id
  | n + 1, h => by
    rw [Function.iterate_succ']
    exact (h n (by omega)).comp x (differentiableAt_iterate fun j hj ↦ h j (by omega))

/-- *Iterates are differentiable along a differentiable orbit.* If {lean}`f` is differentiable at
every point $`f^j x` of the orbit of {lean}`x`, then every iterate $`f^k` is differentiable at every
point $`f^i x` of that orbit. -/
theorem differentiableAt_iterate_iterate_apply {f : E → E} {x : E}
    (h : ∀ j, DifferentiableAt 𝕜 f (f^[j] x)) (k i : ℕ) : DifferentiableAt 𝕜 f^[k] (f^[i] x) :=
  differentiableAt_iterate fun j _ ↦ by rw [← Function.iterate_add_apply]; exact h (j + i)

/-- *Criticality does not depend on the coordinates.* If {lean}`f` is differentiable at {lean}`φ b`
and the differential of {lean}`φ` at {lean}`b` is invertible, then {lean}`b` is a critical point of
$`f \circ \varphi` exactly when {lean}`φ b` is a critical point of {lean}`f`. -/
theorem fderiv_comp_eq_zero_iff_of_isInvertible {f : E → G} {φ : F → E} {b : F}
    (hf : DifferentiableAt 𝕜 f (φ b)) (hinv : (fderiv 𝕜 φ b).IsInvertible) :
    fderiv 𝕜 (f ∘ φ) b = 0 ↔ fderiv 𝕜 f (φ b) = 0 := by
  have hφ := differentiableAt_of_isInvertible_fderiv hinv
  obtain ⟨e, he⟩ := hinv
  -- The differential of `f ∘ φ` at `b` is that of `f` at `φ b` precomposed with the equivalence
  -- `e`, so one vanishes exactly when the other does.
  rw [fderiv_comp (x := b) hf hφ, ← he]
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ e

/-- *Reparametrizing the values keeps the kernel.* If {lean}`g` is differentiable at {lean}`f x`
with injective differential there, the differential of $`g \circ f` at {lean}`x` has the same kernel
as that of {lean}`f`. -/
theorem ker_fderiv_comp_of_injective {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hD : Function.Injective (fderiv 𝕜 g (f x)))
    (hf : DifferentiableAt 𝕜 f x) : (fderiv 𝕜 (g ∘ f) x).ker = (fderiv 𝕜 f x).ker := by
  rw [fderiv_comp x hg hf]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hD)

/-- *A change of coordinates distorts the differential by a locally bounded factor.* If {lean}`g`
agrees near {lean}`x` with $`f \circ \varphi`, where {lean}`φ` is differentiable near {lean}`x` with
derivative continuous at {lean}`x`, and {lean}`f` is differentiable at $`\varphi y` for $`y` near
{lean}`x`, then near {lean}`x` the differential of {lean}`g` at $`y` has norm at most a fixed
multiple of that of {lean}`f` at $`\varphi y`. -/
theorem exists_norm_fderiv_comp_le_mul_norm_fderiv {f : E → G} {φ : F → E} {g : F → G} {x : F}
    (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hf : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 f (φ y)) :
    ∃ K > 0, ∀ᶠ y in nhds x, ‖fderiv 𝕜 g y‖ ≤ K * ‖fderiv 𝕜 f (φ y)‖ := by
  refine ⟨‖fderiv 𝕜 φ x‖ + 1, by positivity, ?_⟩
  filter_upwards [hg.eventuallyEq_nhds, hφ, hf,
    hφ'.norm.eventually (eventually_le_nhds (lt_add_one _))] with y hgy hφy hfy hKy
  rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  calc ‖fderiv 𝕜 f (φ y) ∘L fderiv 𝕜 φ y‖ ≤ ‖fderiv 𝕜 f (φ y)‖ * ‖fderiv 𝕜 φ y‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖fderiv 𝕜 φ x‖ + 1) * ‖fderiv 𝕜 f (φ y)‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hKy (norm_nonneg _)

/-- *A submersive change of coordinates distorts the differential by a locally bounded factor.* If
{lean}`g` agrees near {lean}`x` with $`f \circ \varphi`, where {lean}`φ` is differentiable near
{lean}`x` with derivative continuous at {lean}`x` and having a continuous right inverse {lean}`R`
there, then near {lean}`x` the differential of {lean}`f` at $`\varphi y` has norm at most a fixed
multiple of that of {lean}`g` at $`y`. No differentiability of {lean}`f` is needed: where {lean}`f`
is not differentiable at $`\varphi y`, its differential there is $`0`. This is the reverse of
{name}`TauCeti.exists_norm_fderiv_comp_le_mul_norm_fderiv`. -/
theorem exists_norm_fderiv_le_mul_norm_fderiv_comp {f : E → G} {φ : F → E} {g : F → G} {x : F}
    {R : E →L[𝕜] F} (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hR : fderiv 𝕜 φ x ∘L R = .id 𝕜 E) :
    ∃ K > 0, ∀ᶠ y in nhds x, ‖fderiv 𝕜 f (φ y)‖ ≤ K * ‖fderiv 𝕜 g y‖ := by
  refine ⟨2 * ‖R‖ + 1, by positivity, ?_⟩
  -- Near `x`, `fderiv 𝕜 φ y` stays within `1 / (2 ‖R‖)` of `fderiv 𝕜 φ x`.
  have hδ : ∀ᶠ y in nhds x, ‖fderiv 𝕜 φ y - fderiv 𝕜 φ x‖ * ‖R‖ ≤ 1 / 2 := by
    have h : Filter.Tendsto (fun y ↦ ‖fderiv 𝕜 φ y - fderiv 𝕜 φ x‖ * ‖R‖) (nhds x) (nhds 0) := by
      simpa using ((hφ'.sub (continuousAt_const (y := fderiv 𝕜 φ x))).norm.tendsto.mul_const ‖R‖)
    exact h.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hg.eventuallyEq_nhds, hφ, hδ] with y hgy hφy hδy
  by_cases hfy : DifferentiableAt 𝕜 f (φ y)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hfy, norm_zero]
    positivity
  rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  -- Write `A = fderiv 𝕜 f (φ y)` and `L = fderiv 𝕜 φ y`. Then `A = (A ∘ L - A ∘ (L - L₀)) ∘ R`
  -- with `L₀ = fderiv 𝕜 φ x`, so `‖A‖ ≤ (‖A ∘ L‖ + ‖A‖ / (2 ‖R‖)) ‖R‖`.
  set A := fderiv 𝕜 f (φ y)
  set L := fderiv 𝕜 φ y
  have hA : A = (A ∘L L - A ∘L (L - fderiv 𝕜 φ x)) ∘L R := by
    rw [ContinuousLinearMap.comp_sub, sub_sub_cancel, ContinuousLinearMap.comp_assoc, hR,
      ContinuousLinearMap.comp_id]
  have h₁ : ‖A‖ ≤ (‖A ∘L L‖ + ‖A‖ * ‖L - fderiv 𝕜 φ x‖) * ‖R‖ := by
    conv_lhs => rw [hA]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg R))
    linarith [ContinuousLinearMap.opNorm_comp_le A (L - fderiv 𝕜 φ x)]
  nlinarith [norm_nonneg A, norm_nonneg R, norm_nonneg (A ∘L L)]

/-- *Critical points correspond under a submersive change of coordinates.* If {lean}`g` agrees near
{lean}`x` with $`f \circ \varphi`, where {lean}`φ` is differentiable near {lean}`x` with derivative
continuous at {lean}`x` and having a continuous right inverse {lean}`R` there, and {lean}`f` is
differentiable near {lean}`φ x`, then near {lean}`x` the point $`y` is a critical point of {lean}`g`
exactly when $`\varphi y` is a critical point of {lean}`f`. -/
theorem eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp {f : E → G} {φ : F → E} {g : F → G}
    {x : F} {R : E →L[𝕜] F} (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hR : fderiv 𝕜 φ x ∘L R = .id 𝕜 E)
    (hf : ∀ᶠ y in nhds (φ x), DifferentiableAt 𝕜 f y) :
    ∀ᶠ y in nhds x, fderiv 𝕜 g y = 0 ↔ fderiv 𝕜 f (φ y) = 0 := by
  obtain ⟨K, -, hK⟩ := exists_norm_fderiv_le_mul_norm_fderiv_comp hg hφ hφ' hR
  have hφx : ContinuousAt φ x := hφ.self_of_nhds.continuousAt
  filter_upwards [hK, hg.eventuallyEq_nhds, hφ, hφx.eventually hf] with y hKy hgy hφy hfy
  have hcomp : fderiv 𝕜 g y = fderiv 𝕜 f (φ y) ∘L fderiv 𝕜 φ y := by
    rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  refine ⟨fun h ↦ norm_le_zero_iff.1 ?_, fun h ↦ by rw [hcomp, h, ContinuousLinearMap.zero_comp]⟩
  simpa [h] using hKy

/-- Precomposing a function between real normed spaces with scalar multiplication scales the
norm of its Fréchet derivative by the absolute value of the scalar. -/
theorem norm_fderiv_comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (a : ℝ) (x : E) :
    ‖fderiv ℝ (fun y ↦ f (a • y)) x‖ = |a| * ‖fderiv ℝ f (a • x)‖ := by
  rw [_root_.fderiv_comp_smul a, norm_smul, Real.norm_eq_abs]

/-- Precomposing two functions between real normed spaces with the same scalar multiplication
scales the distance between their Fréchet derivatives, at any two points, by the absolute value of
the scalar. -/
theorem norm_fderiv_comp_smul_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (a : ℝ) (x y : E) :
    ‖fderiv ℝ (fun z ↦ f (a • z)) x - fderiv ℝ (fun z ↦ g (a • z)) y‖ =
      |a| * ‖fderiv ℝ f (a • x) - fderiv ℝ g (a • y)‖ := by
  rw [_root_.fderiv_comp_smul, _root_.fderiv_comp_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- *The chain rule for an affine change of variables.* $`\operatorname{fderiv}(\mathbb{k})` of
$`w \mapsto f (c + a \cdot w)` at {lean}`w` is {lean}`a` times {lean}`fderiv 𝕜 f (c + a • w)`. Like
{name}`fderiv_comp_smul`, this holds for every {lean}`f`: if {lean}`f` is not differentiable at
$`c + a \cdot w`, both sides are $`0`. -/
theorem fderiv_comp_add_smul (f : E → F) (c : E) (a : 𝕜) (w : E) :
    fderiv 𝕜 (fun w ↦ f (c + a • w)) w = a • fderiv 𝕜 f (c + a • w) := by
  rw [_root_.fderiv_comp_smul (f := fun y ↦ f (c + y)), fderiv_comp_add_left]

/-- *The chain rule for an affine change of variables within a set.* If $`w \mapsto c + a \cdot w`
maps {lean}`s` into {lean}`t`, {lean}`s` has unique derivatives at {lean}`w` and {lean}`f` is
differentiable within {lean}`t` at $`c + a \cdot w`, then the derivative within {lean}`s` of
$`w \mapsto f (c + a \cdot w)` at {lean}`w` is {lean}`a` times the derivative within {lean}`t` of
{lean}`f` at $`c + a \cdot w`. -/
theorem fderivWithin_comp_add_smul {f : E → F} {s t : Set E} {c : E} {a : 𝕜} {w : E}
    (hf : DifferentiableWithinAt 𝕜 f t (c + a • w)) (hs : Set.MapsTo (fun w ↦ c + a • w) s t)
    (hw : UniqueDiffWithinAt 𝕜 s w) :
    fderivWithin 𝕜 (fun w ↦ f (c + a • w)) s w = a • fderivWithin 𝕜 f t (c + a • w) := by
  have hg : HasFDerivAt (fun w : E ↦ c + a • w) (a • ContinuousLinearMap.id 𝕜 E) w :=
    ((hasFDerivAt_id w).const_smul a).const_add c
  refine (fderivWithin_comp w hf hg.differentiableAt.differentiableWithinAt hs hw).trans ?_
  rw [hg.hasFDerivWithinAt.fderivWithin hw, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id]

/-- The derivative of the reflection $`w \mapsto f (-w)` at {lean}`z` is minus the derivative of
{lean}`f` at $`-z`. Like {name}`fderiv_comp_smul`, this holds for every {lean}`f`. -/
theorem fderiv_comp_neg (f : E → F) (z : E) :
    fderiv 𝕜 (fun w ↦ f (-w)) z = -fderiv 𝕜 f (-z) := by
  simpa only [neg_one_smul] using _root_.fderiv_comp_smul (f := f) (x := z) (-1 : 𝕜)

/-- *The chain rule for precomposition with a scalar multiplication.* Let {lean}`𝕜'` be a division
semiring and {lean}`E` a {lean}`𝕜'`-module such that multiplication $`w \mapsto c \cdot w` by each
fixed scalar $`c : \mathbb{k}'` is continuous and commutes with the action of {lean}`𝕜`. Then
{lean}`fderiv 𝕜 (fun w ↦ f (c • w)) x` sends {lean}`v` to {lean}`fderiv 𝕜 f (c • x) (c • v)`.
Multiplication by {lean}`c` is {lean}`𝕜`-linear and, unless $`c = 0`, invertible, so this holds for
every {lean}`f`, with no norm or additive inverses on {lean}`𝕜'`: if {lean}`f` is not differentiable
at $`c \cdot x`, both sides are $`0`, the value of {name}`fderiv` at points of nondifferentiability.
When $`\mathbb{k}' = \mathbb{k}` and the action is the given normed-space action, this is the
pointwise form of {name}`fderiv_comp_smul`; for $`\mathbb{k} = \mathbb{R}` and
$`\mathbb{k}' = \mathbb{C}` it computes the real {name}`fderiv` of $`w \mapsto f(c w)` on
$`\mathbb{C}`, and for $`\mathbb{k}' = \mathbb{R}\ge0` it covers nonnegative dilations. -/
theorem fderiv_comp_smul_apply {𝕜' : Type*} [DivisionSemiring 𝕜'] [Module 𝕜' E]
    [ContinuousConstSMul 𝕜' E] [SMulCommClass 𝕜' 𝕜 E] (f : E → F) (c : 𝕜') (x v : E) :
    fderiv 𝕜 (fun w ↦ f (c • w)) x v = fderiv 𝕜 f (c • x) (c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h := (ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (Units.mk0 c hc)).comp_right_fderiv
      (f := f) (x := x)
    simpa [Function.comp_def] using DFunLike.congr_fun h v

section CompInv

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- The derivative of $`w \mapsto u w^{-1}` at $`w \ne 0` is the derivative of {lean}`u` at
$`w^{-1}` precomposed with multiplication by $`-(w^2)^{-1}`. -/
theorem fderiv_comp_inv_apply {u : 𝕜' → F} {w : 𝕜'} (hw : w ≠ 0) (h : 𝕜') :
    fderiv 𝕜 (fun w ↦ u w⁻¹) w h = fderiv 𝕜 u w⁻¹ (-(w ^ 2)⁻¹ * h) := by
  by_cases hu : DifferentiableAt 𝕜 u w⁻¹
  · have hinv : HasFDerivAt (fun w : 𝕜' ↦ w⁻¹)
        ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (-(w ^ 2)⁻¹)).restrictScalars 𝕜) w :=
      (hasDerivAt_inv hw).hasFDerivAt.restrictScalars 𝕜
    have hv : HasFDerivAt (fun w ↦ u w⁻¹) ((fderiv 𝕜 u w⁻¹).comp
        ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (-(w ^ 2)⁻¹)).restrictScalars 𝕜)) w :=
      hu.hasFDerivAt.comp w hinv
    rw [hv.fderiv]
    simp [mul_comm]
  · -- `u` is `w ↦ u w⁻¹` precomposed with the inversion, so neither map is differentiable.
    have hv : ¬DifferentiableAt 𝕜 (fun w ↦ u w⁻¹) w := fun hv ↦ hu <| by
      have hinv : DifferentiableAt 𝕜 (fun w : 𝕜' ↦ w⁻¹) w⁻¹ :=
        ((hasDerivAt_inv (inv_ne_zero hw)).hasFDerivAt.restrictScalars 𝕜).differentiableAt
      rw [← inv_inv w] at hv
      simpa [Function.comp_def] using hv.comp w⁻¹ hinv
    simp [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hv]

/-- The operator norm of the derivative of $`w \mapsto u w^{-1}` at $`w \ne 0` is that of the
derivative of {lean}`u` at $`w^{-1}`, divided by $`\|w\|^2`: the derivative of the inversion
multiplies every vector by $`-(w^2)^{-1}`, which scales all norms by the same factor. -/
theorem norm_fderiv_comp_inv {u : 𝕜' → F} {w : 𝕜'} (hw : w ≠ 0) :
    ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ = ‖fderiv 𝕜 u w⁻¹‖ / ‖w‖ ^ 2 := by
  have hc0 : -(w ^ 2)⁻¹ ≠ 0 := by simp [hw]
  have hc : ‖-(w ^ 2)⁻¹‖ = (‖w‖ ^ 2)⁻¹ := by rw [norm_neg, norm_inv, norm_pow]
  rw [div_eq_mul_inv, ← hc]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_) ?_
  · rw [fderiv_comp_inv_apply hw, mul_assoc, ← norm_mul]
    exact (fderiv 𝕜 u w⁻¹).le_opNorm _
  · -- Every value of `fderiv u w⁻¹` is a value of the derivative of `w ↦ u w⁻¹`.
    have hle : ‖fderiv 𝕜 u w⁻¹‖ ≤ ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ * ‖-(w ^ 2)⁻¹‖⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
      have h' := fderiv_comp_inv_apply (𝕜 := 𝕜) (u := u) hw ((-(w ^ 2)⁻¹)⁻¹ * h)
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at h'
      rw [← h', mul_assoc, ← norm_inv, ← norm_mul]
      exact (fderiv 𝕜 (fun w ↦ u w⁻¹) w).le_opNorm _
    calc ‖fderiv 𝕜 u w⁻¹‖ * ‖-(w ^ 2)⁻¹‖
        ≤ ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ * ‖-(w ^ 2)⁻¹‖⁻¹ * ‖-(w ^ 2)⁻¹‖ := by gcongr
      _ = ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ := by field_simp

end CompInv

/-- For a continuous linear map {lean}`g` with a continuous linear right inverse {lean}`s`, the
derivative of $`h \circ g` at {lean}`x` is the derivative of {lean}`h` at {lean}`g x` composed with
{lean}`g`, for every {lean}`h` (no differentiability assumption). -/
theorem _root_.ContinuousLinearMap.fderiv_comp_right_of_rightInverse (g : G →L[𝕜] E) (s : E →L[𝕜] G)
    (hgs : Function.RightInverse s g) (h : E → F) (x : G) :
    fderiv 𝕜 (h ∘ g) x = (fderiv 𝕜 h (g x)).comp g := by
  by_cases hd : DifferentiableAt 𝕜 h (g x)
  · rw [fderiv_comp x hd g.differentiableAt, g.fderiv]
  · have hnd : ¬ DifferentiableAt 𝕜 (h ∘ g) x := fun hd' ↦ hd (by
      have hx : (fun u ↦ s u + (x - s (g x))) (g x) = x := by simp
      have hcomp : h = (h ∘ g) ∘ fun u ↦ s u + (x - s (g x)) := by
        funext u
        simp [hgs _]
      have := (hx ▸ hd').comp (g x)
        (by fun_prop : DifferentiableAt 𝕜 (fun u ↦ s u + (x - s (g x))) (g x))
      rwa [← hcomp] at this)
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

/-- For a continuous linear map {lean}`Φ` with a continuous linear left inverse {lean}`Ψ`, the
derivative of $`\Phi \circ k` at {lean}`y` is {lean}`Φ` composed with the derivative of {lean}`k` at
{lean}`y`, for every {lean}`k` (no differentiability assumption). -/
theorem _root_.ContinuousLinearMap.fderiv_comp_left_of_leftInverse {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Φ : E →L[𝕜] F) (Ψ : F →L[𝕜] E) (hΨΦ : Function.LeftInverse Ψ Φ) (k : X → E) (y : X) :
    fderiv 𝕜 (Φ ∘ k) y = Φ.comp (fderiv 𝕜 k y) := by
  by_cases hd : DifferentiableAt 𝕜 k y
  · rw [fderiv_comp y Φ.differentiableAt hd, Φ.fderiv]
  · have hnd : ¬ DifferentiableAt 𝕜 (Φ ∘ k) y := fun hd' ↦ hd (by
      have : k = Ψ ∘ (Φ ∘ k) := by
        funext u
        simp [hΨΦ _]
      rw [this]
      exact Ψ.differentiableAt.comp y hd')
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

/-- For a continuous linear map {lean}`Φ` that is an embedding, $`\Phi \circ k` has derivative
$`\Phi \circ k'` at {lean}`y` exactly when {lean}`k` has derivative {lean}`k'` at {lean}`y`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Φ : E →L[𝕜] F) (hΦ : Topology.IsEmbedding Φ)
    {k : X → E} {k' : X →L[𝕜] E} {y : X} :
    HasFDerivAt (Φ ∘ k) (Φ.comp k') y ↔ HasFDerivAt k k' y :=
  ⟨fun h ↦ HasFDerivAt.of_comp_of_isEmbedding (hΦ.isInducing.continuousAt_iff.mpr h.continuousAt)
    Φ.hasFDerivAt hΦ h .rfl, fun h ↦ Φ.hasFDerivAt.comp y h⟩

/-- For a continuous linear map {lean}`Φ` with a continuous linear left inverse {lean}`Ψ`, every
derivative {lean}`D` of $`\Phi \circ k` takes values in the range of {lean}`Φ`: it is {lean}`Φ`
composed with the derivative $`\Psi \circ D` of {lean}`k`. -/
theorem _root_.ContinuousLinearMap.comp_comp_eq_of_hasFDerivAt_comp_left {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Φ : E →L[𝕜] F) (Ψ : F →L[𝕜] E) (hΨΦ : Function.LeftInverse Ψ Φ) {k : X → E}
    {D : X →L[𝕜] F} {y : X} (hD : HasFDerivAt (Φ ∘ k) D y) : Φ.comp (Ψ.comp D) = D := by
  rw [← hD.fderiv, Φ.fderiv_comp_left_of_leftInverse Ψ hΨΦ k y]
  ext v
  simp [hΨΦ _]

end TauCeti

namespace ContinuousLinearMap

open Function
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
  [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]

/-- A critical point of a map yields a critical point of its slice along a level set of a functional
{lean}`φ`. Precisely, let $`(\varphi, \rho)` be jointly injective on {lean}`F`, let {lean}`γ`
parametrize a family of points along which $`\varphi \circ f` is locally constant, and let
$`\varphi \circ Df` be nonzero at {lean}`γ z`. If $`\rho \circ f \circ \gamma` has surjective
derivative at {lean}`z`, then $`Df` is surjective at {lean}`γ z`; equivalently, if {lean}`γ z` is
critical for {lean}`f`, then {lean}`z` is critical for the slice $`\rho \circ f \circ \gamma`. -/
theorem surjective_fderiv_of_surjective_fderiv_comp {f : E → F} {γ : G₁ → E} {z : G₁} {c : 𝕜}
    (φ : F →L[𝕜] 𝕜) (ρ : F →L[𝕜] G₂) (hφρ : Injective fun w ↦ (φ w, ρ w))
    (hγ : DifferentiableAt 𝕜 γ z) (hf : DifferentiableAt 𝕜 f (γ z))
    (hconst : (fun w ↦ φ (f (γ w))) =ᶠ[𝓝 z] fun _ ↦ c)
    (hne : ∃ v, φ (fderiv 𝕜 f (γ z) v) ≠ 0)
    (hs : Surjective (fderiv 𝕜 (fun w ↦ ρ (f (γ w))) z)) : Surjective (fderiv 𝕜 f (γ z)) := by
  set T : G₁ →L[𝕜] E := fderiv 𝕜 γ z
  set A : E →L[𝕜] F := fderiv 𝕜 f (γ z)
  have hT : HasFDerivAt γ T z := hγ.hasFDerivAt
  have hA : HasFDerivAt f A (γ z) := hf.hasFDerivAt
  have hGd : HasFDerivAt (fun w ↦ ρ (f (γ w))) (ρ.comp (A.comp T)) z :=
    ρ.hasFDerivAt.comp z (hA.comp z hT)
  have hzero : ∀ w : G₁, φ (A (T w)) = 0 := by
    have hd : HasFDerivAt (fun w ↦ φ (f (γ w))) (φ.comp (A.comp T)) z :=
      φ.hasFDerivAt.comp z (hA.comp z hT)
    have hzero' : φ.comp (A.comp T) = 0 :=
      (hd.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const c z)
    intro w
    simpa using congrArg (fun B : G₁ →L[𝕜] 𝕜 ↦ B w) hzero'
  have hker : ∀ y, φ y = 0 → ∃ u, A u = y := by
    intro y hy
    obtain ⟨w, hw⟩ := hs (ρ y)
    rw [hGd.fderiv] at hw
    refine ⟨T w, hφρ ?_⟩
    exact Prod.ext (by simp only [hzero w, hy]) hw
  obtain ⟨v, hv⟩ := hne
  intro w
  obtain ⟨u, hu⟩ := hker (w - (φ w / φ (A v)) • A v) (by simp [div_mul_cancel₀ _ hv])
  refine ⟨u + (φ w / φ (A v)) • v, ?_⟩
  rw [map_add, map_smul, hu]
  abel

end ContinuousLinearMap
