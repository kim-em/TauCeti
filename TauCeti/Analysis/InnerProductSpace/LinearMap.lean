/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The inner product as a continuous sesquilinear map

Forgetting the continuity of the inner product {name}`innerSL` 𝕜, a continuous conjugate-linear map
from $`E` to the continuous linear functionals on $`E`, gives the sesquilinear map {name}`innerₛₗ` 𝕜
({forward}`ContinuousLinearMap.toLinearMap₁₂_innerSL`); over
$`\mathbb{R}` this is the bilinear form {name}`innerₗ` E, which is defined as {name}`innerₛₗ` ℝ.
Together with the conversion rules of
{module -checked}`TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap`, this turns metric
lowerings, the compositions ({name}`ContinuousLinearMap.comp`) of {name}`innerSL` ℝ with an
operator $`T`, into the bilinear forms obtained by composing ({name}`LinearMap.comp`) {name}`innerₗ`
E with $`T`, to which the algebraic API of bilinear forms applies.

An operator $`T` whose matrix coefficients satisfy
$`\|\langle \eta, T(\xi) \rangle\| \le C \|\xi\| \|\eta\|` has norm at most $`C`
({forward}`ContinuousLinearMap.opNorm_le_of_norm_inner_le`), and the coefficients of a bilinear map
$`T` into a real inner product space satisfy
$`|\langle T(a, b), c \rangle| \le \|T\| \|a\| \|b\| \|c\|`
({forward}`ContinuousLinearMap.abs_inner_apply₂_le`). An operator $`D` with
$`\langle D(f), g \rangle = \langle H(T(f)), T(g) \rangle + \langle w, S(f, g) \rangle` has norm at
most $`\|T\|^2 \|H\| + \|S\| \|w\|` ({forward}`ContinuousLinearMap.opNorm_le_of_forall_inner_eq`);
this is the pointwise bound for the Hessian of a composition $`u \circ \Phi`, with $`T = D\Phi` and
$`S = D^2\Phi`.

A linear map multiplying all norms by $`c` multiplies inner products by $`c^2`
({forward}`LinearMap.inner_map_map_of_norm_map_eq_mul`); this generalises the case $`c = 1` of
{name}`LinearIsometry.inner_map_map`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- Forgetting continuity of the inner product gives the sesquilinear map {name}`innerₛₗ` 𝕜. -/
@[simp]
theorem toLinearMap₁₂_innerSL {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    toLinearMap₁₂ (innerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜) = innerₛₗ 𝕜 :=
  LinearMap.ext₂ fun _ _ ↦ by
    rw [toLinearMap₁₂_apply_apply_apply, innerSL_apply_apply, innerₛₗ_apply_apply]

/-- An operator whose matrix coefficients satisfy
$`\|\langle \eta, T(\xi) \rangle\| \le C \|\xi\| \|\eta\|` has norm at most {lean}`C`. This is
{name}`ContinuousLinearMap.opNorm_le_of_re_inner_le` with the bound on all vectors. -/
theorem opNorm_le_of_norm_inner_le {𝕜 G G' : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G']
    {T : G →L[𝕜] G'} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ η, ‖⟪η, T ξ⟫_𝕜‖ ≤ C * ‖ξ‖ * ‖η‖) : ‖T‖ ≤ C :=
  opNorm_le_of_re_inner_le hC fun ξ η hξ hη ↦ by
    rw [← inner_conj_symm, RCLike.conj_re]
    simpa [hξ, hη] using (RCLike.re_le_norm _).trans (h ξ η)

/-- The coefficients of a continuous bilinear map {lean}`T` into a real inner product space satisfy
$`|\langle T(a, b), c \rangle| \le \|T\| \|a\| \|b\| \|c\|`. -/
theorem abs_inner_apply₂_le {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : E →L[ℝ] F →L[ℝ] G) (a : E) (b : F) (c : G) :
    |⟪T a b, c⟫_ℝ| ≤ ‖T‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
  (abs_real_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm₂ a b)

/-- If $`\langle D(f), g \rangle = \langle H(T(f)), T(g) \rangle + \langle w, S(f, g) \rangle` for
all $`f` and $`g`, with $`\|T\| \le L` and $`\|S\| \le M`, then $`\|D\| \le L^2 \|H\| + M \|w\|`.
For {lean}`D` the Hessian of $`u \circ \Phi`, {lean}`H` and {lean}`w` the Hessian and gradient of
$`u`, $`T = D\Phi` and $`S = D^2\Phi`, this is the pointwise bound for the Hessian under a change of
variables. -/
theorem opNorm_le_of_forall_inner_eq {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {D : E →L[ℝ] E} {H : F →L[ℝ] F} {T : E →L[ℝ] F}
    {S : E →L[ℝ] E →L[ℝ] G} {w : G} {L M : ℝ}
    (hD : ∀ f g : E, ⟪D f, g⟫_ℝ = ⟪H (T f), T g⟫_ℝ + ⟪w, S f g⟫_ℝ) (hT : ‖T‖ ≤ L)
    (hS : ‖S‖ ≤ M) :
    ‖D‖ ≤ L ^ 2 * ‖H‖ + M * ‖w‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hT
  have hM : 0 ≤ M := (norm_nonneg S).trans hS
  refine opNorm_le_of_re_inner_le (by positivity) fun f g hf hg => ?_
  rw [RCLike.re_to_real, hD f g]
  have hTv (v : E) (hv : ‖v‖ = 1) : ‖T v‖ ≤ L :=
    (T.le_opNorm v).trans (by rw [hv, mul_one]; exact hT)
  have h1 : ⟪H (T f), T g⟫_ℝ ≤ L ^ 2 * ‖H‖ :=
    calc _ ≤ ‖H (T f)‖ * ‖T g‖ := real_inner_le_norm _ _
      _ ≤ (‖H‖ * L) * L := by
        gcongr
        · exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hTv f hf) (norm_nonneg _))
        · exact hTv g hg
      _ = L ^ 2 * ‖H‖ := by ring
  have h2 : ⟪w, S f g⟫_ℝ ≤ M * ‖w‖ :=
    calc _ ≤ ‖w‖ * ‖S f g‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * M := by
        gcongr
        refine (S.le_opNorm₂ f g).trans ?_
        rw [hf, hg, mul_one, mul_one]
        exact hS
      _ = M * ‖w‖ := mul_comm _ _
  linarith

end ContinuousLinearMap

namespace LinearMap

/-- A linear map multiplying norms by {lean}`c` multiplies inner products by $`c^2`, by
polarization. -/
theorem inner_map_map_of_norm_map_eq_mul {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ[𝕜] F)
    {c : ℝ} (hT : ∀ x, ‖T x‖ = c * ‖x‖) (x y : E) :
    ⟪T x, T y⟫_𝕜 = ((c ^ 2 : ℝ) : 𝕜) * ⟪x, y⟫_𝕜 := by
  rw [inner_eq_sum_norm_sq_div_four (T x), inner_eq_sum_norm_sq_div_four x y]
  simp only [← map_add, ← map_sub, ← map_smul, hT]
  push_cast
  ring

end LinearMap
