/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Surface
import scripts.DocRoles

set_option doc.verso true

/-!
# The strip reparametrization keeps a product form positive on the coordinate planes

Let $`\sigma` be a two-form on a surface $`M` and $`\omega = pr_1\cdot\sigma + pr_2\cdot\sigma` the
product form on $`M \times M` ({name}`TauCeti.SmoothTwoForm.prod`). Let $`F` be a self-map of
$`M \times M` and $`U \subseteq M` open. On the horizontal strip $`M \times U` the strip
reparametrization {forward_lean}`F' = TauCeti.stripReparam U ρ F` is
$`F'(z, w) = (\varphi(z, \rho(w)), w)` for the first component $`\varphi` of $`F`, and on the
vertical strip $`U \times M`, when $`F` preserves the strip leaves, it is
$`F'(z, w) = (z, \theta(\rho(z), w))` for the second component $`\theta` of $`F`. This file computes
the pullback $`F'^* \omega` on the two coordinate planes $`T_z M \times 0` and $`0 \times T_w M` of
a point $`(z, w)` of a strip, and shows that it stays positive there under the hypotheses of the
recognition argument.

On the horizontal strip the derivative of $`F'` is
$`(v, b) \mapsto (\partial_1\varphi(v) + \partial_2\varphi(d\rho(b)), b)`
({name}`TauCeti.mfderiv_stripReparam_of_mem_right`), so

* on the first plane $`F'^* \omega(v, v') = \sigma(\partial_1\varphi(v), \partial_1\varphi(v'))`
  ({forward}`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inl_of_mem_right`), which is
  positive when the leaf map $`\varphi(\cdot, \rho(w))` preserves the orientation of $`\sigma`;
* on the second plane
  $`F'^* \omega(b, b') = \sigma(\partial_2\varphi(d\rho(b)), \partial_2\varphi(d\rho(b'))) + \sigma(b, b')`
  ({forward}`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inr_of_mem_right`). In dimension
  two, if $`\sigma` tames an almost complex structure $`J` for which $`\varphi (z, \cdot)` is
  holomorphic at $`\rho w`, its derivative pulls $`\sigma` back to a nonnegative multiple of
  $`\sigma` ({name}`TauCeti.SmoothTwoForm.Tames.exists_nonneg_eval₂_map_eq_mul`). If moreover
  $`\rho` has nonnegative Jacobian for the orientation of $`\sigma`, the first term is nonnegative
  and the sum is positive.

Together these give positivity on both planes
({forward}`TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_right`). The vertical
strip is symmetric, with the roles of the two planes exchanged
({forward}`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inl_of_mem_left`,
{forward}`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inr_of_mem_left` and
{forward}`TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_left`). On
$`U \times U` both descriptions apply.

This is the positivity step of the relative adjustment in Gromov's recognition of the standard
symplectic $`\mathbb{R}^4` among symplectic four-manifolds standard at infinity: $`M = S^2`, $`F` is
the diffeomorphism of $`S^2 \times S^2` built from the two families of holomorphic spheres, $`\rho`
is a radial map collapsing a small disc about $`\infty`
({name (scope := "TauCeti.Analysis.InnerProductSpace.Radial.Rescale")}`TauCeti.radialRescale`), and
the positivity of $`F'^* \omega` on both coordinate planes is the pair of hypotheses hβ₁, hβ₂ of
{name (scope := "TauCeti.Geometry.Symplectic.MixedWedge")}`ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`
and
{name (scope := "TauCeti.Geometry.Symplectic.MixedWedge")}`ContinuousAlternatingMap.nondegenerate_of_mem_segment`
for $`\beta = F'^* \omega`. Together with $`\beta \land \beta > 0` and the cross conditions, they
make every form on the segment from $`\omega` to $`F'^* \omega` nondegenerate.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Set M} {F : M × M → M × M} {ρ : M → M} {z w : M}

/-! ### The horizontal strip -/

section Right

variable (hU : IsOpen U) (hw : w ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w))
  (hρ : MDifferentiableAt I I ρ w)
include hU hw hF hρ

/-- On the horizontal strip, the reparametrization pulls the product form back on the first
coordinate plane to the pullback of {lean}`σ` along the horizontal leaf map
$`\varphi(\cdot, \rho(w))`. -/
theorem eval₂_prod_mfderiv_stripReparam_inl_of_mem_right (v v' : TangentSpace I z) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0)) =
      σ.eval₂ (F (z, ρ w)).1 (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v)
        (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v') := by
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    mfderiv_stripReparam_inl_of_mem_right hU hw hF hρ,
    mfderiv_stripReparam_inl_of_mem_right hU hw hF hρ, SmoothBundleForm.eval₂_self, add_zero,
    stripReparam_of_mem_right hw]

/-- On the horizontal strip, the reparametrization pulls the product form back on the second
coordinate plane to {lean}`σ` plus the pullback of {lean}`σ` along the derivative of
$`\varphi (z, \cdot) \circ \rho`. -/
theorem eval₂_prod_mfderiv_stripReparam_inr_of_mem_right (b b' : TangentSpace I w) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b')) =
      σ.eval₂ (F (z, ρ w)).1
          (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b))
          (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b')) +
        σ.eval₂ w b b' := by
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    mfderiv_stripReparam_inr_of_mem_right hU hw hF hρ,
    mfderiv_stripReparam_inr_of_mem_right hU hw hF hρ, stripReparam_of_mem_right hw]

omit hU hw hF hρ in
/-- *Positivity on the horizontal strip.* Let $`F'` be the reparametrization of {lean}`F` by
{lean}`ρ`, and $`(z, w)` a point with {lean}`w` in the open set {lean}`U`. Suppose that the
horizontal leaf map $`\varphi(\cdot, \rho(w))` preserves the orientation of {lean}`σ` at {lean}`z`,
that {lean}`σ` tames an almost complex structure {lean}`J` on the surface {lean}`M` for which
$`\varphi (z, \cdot)` is holomorphic at {lean}`ρ w`, and that {lean}`ρ` has nonnegative Jacobian at
{lean}`w` for the orientation of {lean}`σ`. Then $`F'^* \omega`, for the product form
$`\omega = \sigma \oplus \sigma`, is positive on both coordinate planes at $`(z, w)`: on pairs
$`(v, 0), (v', 0)` and $`(0, b), (0, b')` whose components are positively oriented for {lean}`σ`. -/
theorem eval₂_mpullback_prod_stripReparam_pos_of_mem_right
    {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J) (hE : Module.finrank ℝ E = 2)
    (hU : IsOpen U) (hw : w ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w))
    (hρ : MDifferentiableAt I I ρ w)
    (hF' : ContMDiff (I.prod I) (I.prod I) ∞ (stripReparam U ρ F))
    (hφ₁ : ∀ v v', 0 < σ.eval₂ z v v' → 0 < σ.eval₂ (F (z, ρ w)).1
      (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v) (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v'))
    (hφ₂ : ∀ u, mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (J (ρ w) u) =
      J (F (z, ρ w)).1 (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) u))
    (hρσ : ∀ b b', 0 < σ.eval₂ w b b' →
      0 ≤ σ.eval₂ (ρ w) (mfderiv I I ρ w b) (mfderiv I I ρ w b')) :
    (∀ v v' : TangentSpace I z, 0 < σ.eval₂ z v v' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (v, 0) (v', 0)) ∧
    ∀ b b' : TangentSpace I w, 0 < σ.eval₂ w b b' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (0, b) (0, b') := by
  refine ⟨fun v v' hv ↦ ?_, fun b b' hb ↦ ?_⟩
  -- `erw`: the vectors `(v, 0)` are elaborated in `E × E` rather than in the tangent space.
  · erw [SmoothForm.eval₂_mpullback, eval₂_prod_mfderiv_stripReparam_inl_of_mem_right hU hw hF hρ]
    exact hφ₁ v v' hv
  · erw [SmoothForm.eval₂_mpullback, eval₂_prod_mfderiv_stripReparam_inr_of_mem_right hU hw hF hρ]
    -- The holomorphic derivative pulls `σ` back to a nonnegative multiple of `σ`.
    obtain ⟨c, hc, hcσ⟩ := hσ.exists_nonneg_eval₂_map_eq_mul hE _ hφ₂
    rw [hcσ]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc (hρσ b b' hb)) hb

end Right

/-! ### The vertical strip -/

section Left

variable (hFU : PreservesStripLeaves U F) (hU : IsOpen U) (hz : z ∈ U)
  (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w)) (hρ : MDifferentiableAt I I ρ z)
include hFU hU hz hF hρ

/-- On the vertical strip, the reparametrization pulls the product form back on the first coordinate
plane to {lean}`σ` plus the pullback of {lean}`σ` along the derivative of
$`\theta (\cdot, w) \circ \rho`. -/
theorem eval₂_prod_mfderiv_stripReparam_inl_of_mem_left (v v' : TangentSpace I z) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0)) =
      σ.eval₂ z v v' +
        σ.eval₂ (F (ρ z, w)).2
          (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v))
          (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v')) := by
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    mfderiv_stripReparam_inl_of_mem_left hFU hU hz hF hρ,
    mfderiv_stripReparam_inl_of_mem_left hFU hU hz hF hρ, stripReparam_of_mem_left hFU hz]

/-- On the vertical strip, the reparametrization pulls the product form back on the second
coordinate plane to the pullback of {lean}`σ` along the vertical leaf map $`\theta(\rho(z), \cdot)`.
-/
theorem eval₂_prod_mfderiv_stripReparam_inr_of_mem_left (b b' : TangentSpace I w) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b')) =
      σ.eval₂ (F (ρ z, w)).2 (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b)
        (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b') := by
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    mfderiv_stripReparam_inr_of_mem_left hFU hU hz hF hρ,
    mfderiv_stripReparam_inr_of_mem_left hFU hU hz hF hρ, SmoothBundleForm.eval₂_self, zero_add,
    stripReparam_of_mem_left hFU hz]

omit hFU hU hz hF hρ in
/-- *Positivity on the vertical strip.* Let {lean}`F` preserve the strip leaves over the open set
{lean}`U`, let $`F'` be its reparametrization by {lean}`ρ`, and $`(z, w)` a point with $`z \in U`.
Suppose that the vertical leaf map $`\theta(\rho(z), \cdot)` preserves the orientation of {lean}`σ`
at {lean}`w`, that {lean}`σ` tames an almost complex structure {lean}`J` on the surface {lean}`M`
for which $`\theta (\cdot, w)` is holomorphic at {lean}`ρ z`, and that {lean}`ρ` has nonnegative
Jacobian at {lean}`z` for the orientation of {lean}`σ`. Then $`F'^* \omega`, for the product form
$`\omega = \sigma \oplus \sigma`, is positive on both coordinate planes at $`(z, w)`. -/
theorem eval₂_mpullback_prod_stripReparam_pos_of_mem_left
    {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J) (hE : Module.finrank ℝ E = 2)
    (hFU : PreservesStripLeaves U F) (hU : IsOpen U) (hz : z ∈ U)
    (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w)) (hρ : MDifferentiableAt I I ρ z)
    (hF' : ContMDiff (I.prod I) (I.prod I) ∞ (stripReparam U ρ F))
    (hθ₁ : ∀ u, mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (J (ρ z) u) =
      J (F (ρ z, w)).2 (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) u))
    (hθ₂ : ∀ b b', 0 < σ.eval₂ w b b' → 0 < σ.eval₂ (F (ρ z, w)).2
      (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b) (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b'))
    (hρσ : ∀ v v', 0 < σ.eval₂ z v v' →
      0 ≤ σ.eval₂ (ρ z) (mfderiv I I ρ z v) (mfderiv I I ρ z v')) :
    (∀ v v' : TangentSpace I z, 0 < σ.eval₂ z v v' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (v, 0) (v', 0)) ∧
    ∀ b b' : TangentSpace I w, 0 < σ.eval₂ w b b' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (0, b) (0, b') := by
  refine ⟨fun v v' hv ↦ ?_, fun b b' hb ↦ ?_⟩
  -- `erw`: the vectors `(v, 0)` are elaborated in `E × E` rather than in the tangent space.
  · erw [SmoothForm.eval₂_mpullback,
      eval₂_prod_mfderiv_stripReparam_inl_of_mem_left hFU hU hz hF hρ]
    -- The holomorphic derivative pulls `σ` back to a nonnegative multiple of `σ`.
    obtain ⟨c, hc, hcσ⟩ := hσ.exists_nonneg_eval₂_map_eq_mul hE _ hθ₁
    rw [hcσ]
    exact add_pos_of_pos_of_nonneg hv (mul_nonneg hc (hρσ v v' hv))
  · erw [SmoothForm.eval₂_mpullback,
      eval₂_prod_mfderiv_stripReparam_inr_of_mem_left hFU hU hz hF hρ]
    exact hθ₂ b b' hb

end Left

end TauCeti.SmoothTwoForm
