/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# The distance to a point: level sets concave from the superlevel sets

Let $`E` be a real inner product space with its flat metric and $`z_0 \in E`. Away from $`z_0`, the
distance $`r(z) = \|z - z_0\|` is smooth, with differential
$`dr = \langle z - z_0, \cdot \rangle / r` ({name}`TauCeti.mvfderiv_norm_sub_model_space_apply`, in
{module}`TauCeti.Geometry.Manifold.MFDeriv.Inner`) and Hessian
$`\operatorname{Hess} r = (g - dr \otimes dr) / r`
({name}`TauCeti.Manifold.hessian_norm_sub_model_space`, in
{module}`TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq`). On $`\ker dr` the Hessian is
$`g / r`, which is positive definite, so the level set of $`r` through every $`y \ne z_0` is
strictly concave from the superlevel sets ({forward}`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub`).
The same holds for the squared distance $`r^2`, exactly away from $`z_0`
({forward}`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub_sq_iff`); for $`z_0 = 0` its level sets are
strictly concave from the superlevel sets on $`E \setminus \{0\}` but not on $`E`
({forward}`TauCeti.isStrictlyConcaveLevelSetOn_norm_sq`,
{forward}`TauCeti.not_isStrictlyConcaveLevelSetOn_norm_sq`).

Stefanov–Uhlmann–Vasy's example is $`x(z) = \|z - z_0\| - s` on $`E \setminus \{z_0\}`, for the
constant $`s = \sup_M \|\cdot - z_0\|` of a compact $`M`: it has the same differential and Hessian
as $`r` ({name}`TauCeti.mvfderiv_sub_const`, {name}`TauCeti.Manifold.hessian_sub_const`), and its
level sets are strictly concave from the superlevel sets on $`E \setminus \{z_0\}`
({forward}`TauCeti.isStrictlyConcaveLevelSetOn_norm_sub_sub`). Only the constant $`s` depends on
$`M`, so the statements here are for an arbitrary $`s : \mathbb{R}`.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

open TauCeti.Manifold

section LevelSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Check: the squared distance to {lean}`c`.* In the flat metric, the level set of
$`\|\cdot - c\|^2` through {lean}`y` is strictly concave from the superlevel sets iff $`y \ne c`:
its differential $`2 \langle y - c, \cdot \rangle` vanishes only at {lean}`c`, and its Hessian is
$`2 g`. -/
theorem isStrictlyConcaveLevelSetAt_norm_sub_sq_iff {c y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - c‖ ^ (2 : ℕ)) y ↔ y ≠ c := by
  refine ⟨fun h hy ↦ h.mvfderiv_ne_zero (mvfderiv_norm_sub_sq_model_space_eq_zero_iff.2 hy),
    fun hy ↦ isStrictlyConcaveLevelSetAt_iff.2
      ⟨fun h0 ↦ hy (mvfderiv_norm_sub_sq_model_space_eq_zero_iff.1 h0), fun v hv0 _ ↦ ?_⟩⟩
  rw [hessian_norm_sub_sq_model_space]
  exact mul_pos two_pos (real_inner_self_pos.2
    ((map_ne_zero_iff _ (NormedSpace.fromTangentSpace y).injective).2 hv0))

/-- *Check: the squared norm.* In the flat metric, the level set of $`\|\cdot\|^2` through {lean}`y`
is strictly concave from the superlevel sets iff $`y \ne 0`: the case $`c = 0` of
{name}`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub_sq_iff`. -/
theorem isStrictlyConcaveLevelSetAt_norm_sq_iff {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) y ↔ y ≠ 0 := by
  simpa using isStrictlyConcaveLevelSetAt_norm_sub_sq_iff (c := (0 : E)) (y := y)

/-- *Check: the squared norm away from $`0`.* The level sets of $`\|\cdot\|^2` are strictly concave
from the superlevel sets on the complement of $`0`. -/
theorem isStrictlyConcaveLevelSetOn_norm_sq :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) {0}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.2 hy

/-- *Check: the squared norm on the whole space.* The level sets of $`\|\cdot\|^2` are not strictly
concave from the superlevel sets on all of {lean}`E`, since $`d\|\cdot\|^2` vanishes at $`0`. -/
theorem not_isStrictlyConcaveLevelSetOn_norm_sq :
    ¬IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) univ :=
  fun h ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.1 (isStrictlyConcaveLevelSetOn_iff.1 h 0
    (mem_univ _)) rfl

/-- *Check: the distance to {lean}`c`.* In the flat metric, the level set of $`\|\cdot - c\|`
through every $`y \ne c` is strictly concave from the superlevel sets:
$`\operatorname{Hess} \|\cdot - c\| = g / \|y - c\|` on the kernel of its differential. -/
theorem isStrictlyConcaveLevelSetAt_norm_sub {c y : E} (hy : y ≠ c) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - c‖) y := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  refine isStrictlyConcaveLevelSetAt_iff.2
    ⟨fun h0 ↦ hy (mvfderiv_norm_sub_model_space_eq_zero_iff.1 h0), fun v hv0 hv ↦ ?_⟩
  rw [hessian_norm_sub_model_space hy, hv, zero_mul, sub_zero]
  exact div_pos (real_inner_self_pos.2
    ((map_ne_zero_iff _ (NormedSpace.fromTangentSpace y).injective).2 hv0)) hr

/-- *Check: Stefanov–Uhlmann–Vasy's function.* For every $`s : \mathbb{R}`, the level set of
$`x = \|\cdot - z_0\| - s` through every $`y \ne z_0` is strictly concave from the superlevel sets.
-/
theorem isStrictlyConcaveLevelSetAt_norm_sub_sub {z₀ y : E} (hy : y ≠ z₀) (s : ℝ) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - z₀‖ - s) y :=
  (isStrictlyConcaveLevelSetAt_sub_const_iff _ s y).2 (isStrictlyConcaveLevelSetAt_norm_sub hy)

/-- *Check: Stefanov–Uhlmann–Vasy's function on $`E \setminus \{z_0\}`.* For every
$`s : \mathbb{R}`, the level sets of $`x = \|\cdot - z_0\| - s` are strictly concave from the
superlevel sets on the complement of {lean}`z₀`. -/
theorem isStrictlyConcaveLevelSetOn_norm_sub_sub (z₀ : E) (s : ℝ) :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z - z₀‖ - s) {z₀}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦ isStrictlyConcaveLevelSetAt_norm_sub_sub hy s

end LevelSet

end TauCeti
