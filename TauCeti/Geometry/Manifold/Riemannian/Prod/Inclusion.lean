/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Continuous
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Inclusion
public import TauCeti.Topology.VectorBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector fields along the factors of a Riemannian product

Let $`M` and $`N` be Riemannian manifolds and give $`M \times N` the product metric
({name}`TauCeti.Manifold.instRiemannianBundleProd`). The inclusions $`v \mapsto (v, 0)` and
$`w \mapsto (0, w)` of the tangent spaces of the factors are linear isometries with orthogonal
ranges ({name}`TauCeti.Manifold.tangentSpaceProdInl`, {name}`TauCeti.Manifold.tangentSpaceProdInr`,
{name}`TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`). This file adds the
orthogonality in the other order, shows that a unit vector field $`\tau` on $`M` gives the unit
vector field $`(\tau, 0)` on $`M \times N`, and that both inclusions are continuous on total spaces
({forward}`TauCeti.Manifold.continuous_mk_tangentSpaceProdInl`,
{forward}`TauCeti.Manifold.continuous_mk_tangentSpaceProdInr`), the second on the total space of
$`\operatorname{pr}_2^* T N`.

On a product $`(\mathbb{R} / \mathbb{Z})_s \times Y` with a three-manifold $`Y`, the first inclusion
carries the unit vector field $`\partial_s` of the circle and the second identifies the tangent
spaces of $`Y` with the orthogonal complement of $`\partial_s`. This is the splitting
$`T X = \mathbb{R} \partial_s \oplus \operatorname{pr}_2^* T Y` along which the canonical
$`\operatorname{Spin}^c` structure of an almost complex structure on $`X` is compared with a
structure pulled back from $`Y`.

## Main results

* {forward}`TauCeti.Manifold.inner_tangentSpaceProdInr_tangentSpaceProdInl`: the two inclusions have
  orthogonal ranges, in the order $`(0, w)`, $`(v, 0)`.
* {forward}`TauCeti.Manifold.norm_tangentSpaceProdInl_eq_one`: $`(\tau, 0)` is a unit field when
  $`\tau` is.
* {forward}`TauCeti.Manifold.continuous_mk_tangentSpaceProdInl`,
  {forward}`TauCeti.Manifold.continuous_mk_tangentSpaceProdInr`: the two inclusions are continuous
  on total spaces, the second on the total space of $`\operatorname{pr}_2^* T N`.
* {forward}`TauCeti.Manifold.tangentSpaceProdInrOfInner`,
  {forward}`TauCeti.Manifold.continuous_totalSpaceMk_tangentSpaceProdInrOfInner`: the inclusion
  $`w \mapsto (0, w)` is a linear isometry, continuous on the total space of
  $`\operatorname{pr}_2^* T N`, for any metric of $`M \times N` that induces the metric of $`N` on
  the slices $`\{x\} \times N`, such as a metric on $`S^1 \times Y` that is not a product.
-/

public section

noncomputable section

open Bundle Manifold
open scoped Manifold TauCeti

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- *The tangent spaces of the two factors are orthogonal* in the product metric, in the other
order. -/
theorem inner_tangentSpaceProdInr_tangentSpaceProdInl (p : M × N) (w : TangentSpace J p.2)
    (v : TangentSpace I p.1) :
    inner ℝ (tangentSpaceProdInr p w) (tangentSpaceProdInl p v) = 0 := by
  rw [real_inner_comm]
  exact inner_tangentSpaceProdInl_tangentSpaceProdInr p v w

/-- A unit vector field {lean}`τ` along the first factor gives the unit vector field $`(\tau, 0)`
along the product. -/
theorem norm_tangentSpaceProdInl_eq_one {τ : ∀ x, TangentSpace I x} (hτ₁ : ∀ x, ‖τ x‖ = 1)
    (p : M × N) : ‖tangentSpaceProdInl (J := J) p (τ p.1)‖ = 1 :=
  ((tangentSpaceProdInl p).norm_map (τ p.1)).trans (hτ₁ p.1)

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- *A vector field along the first factor is a vector field along the product.* If
$`x \mapsto (x, \tau x)` is continuous into the tangent bundle of {lean}`M`, then
$`p \mapsto (p, (\tau(p_1), 0))` is continuous into the tangent bundle of $`M \times N`. -/
theorem continuous_mk_tangentSpaceProdInl {τ : ∀ x, TangentSpace I x}
    (hτ : Continuous fun x ↦ (⟨x, τ x⟩ : TangentBundle I M)) :
    Continuous fun p : M × N ↦
      (⟨p, tangentSpaceProdInl p (τ p.1)⟩ : TangentBundle (I.prod J) (M × N)) := by
  simp only [tangentSpaceProdInl_apply]
  exact continuous_mk_tangentSpaceProdEquiv_symm (f := id) (hτ.comp continuous_fst)
    ((Trivialization.continuous_zeroSection ℝ (E := TangentSpace J)).comp continuous_snd)

/-- *The tangent bundle of the second factor, pulled back to $`M \times N`, includes continuously
into the tangent bundle of $`M \times N`*: $`(p, w) \mapsto (p, (0, w))` is continuous on the total
space of $`\operatorname{pr}_2^* T N`. -/
theorem continuous_mk_tangentSpaceProdInr :
    Continuous fun v : TotalSpace F (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) ↦
      (⟨v.proj, tangentSpaceProdInr v.proj v.snd⟩ : TangentBundle (I.prod J) (M × N)) :=
  -- The metric-free inclusion `w ↦ (0, w)` is continuous; it is stated on the pullback along
  -- `Prod.snd`, which is the pullback along `ContinuousMap.snd` by unfolding the coercion. Rewrite
  -- `tangentSpaceProdInr` pointwise: the fibre of `pr₂^* T N` at `v.proj` is `T N` at `v.proj.2`
  -- only after unfolding the pullback, so `simp` cannot rewrite it under the binder.
  continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk.congr fun v ↦
    congrArg (TotalSpace.mk v.proj) (tangentSpaceProdInr_apply (I := I) v.proj v.snd).symm

/-! ### The second inclusion for a metric inducing that of the second factor -/

section OfInner

variable [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  (hY : ∀ (p : M × N) (w w' : TangentSpace J p.2), inner ℝ w w' =
    inner ℝ ((tangentSpaceProdEquiv (I := I) p).symm (0, w))
      ((tangentSpaceProdEquiv p).symm (0, w')))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The inclusion $`w \mapsto (0, w)` of the fibre of $`\operatorname{pr}_2^* T N` at {lean}`p` into
the tangent space of $`M \times N`, for any metric of $`M \times N` inducing the metric of {lean}`N`
on the slices $`\{x\} \times N`: a linear isometry, which is
{name}`TauCeti.Manifold.tangentSpaceProdInr` for the product metric. -/
def tangentSpaceProdInrOfInner (p : M × N) :
    (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) p →ₗᵢ[ℝ]
      TangentSpace (I.prod J) p :=
  ((tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _).isometryOfInner
    fun w w' ↦ (hY p w w').symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The isometry {name}`tangentSpaceProdInrOfInner` sends {lean}`w` to $`(0, w)`. -/
@[simp]
theorem tangentSpaceProdInrOfInner_apply (p : M × N)
    (w : (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) p) :
    tangentSpaceProdInrOfInner hY p w = (tangentSpaceProdEquiv p).symm (0, w) :=
  (rfl)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The inclusion {name}`tangentSpaceProdInrOfInner` is continuous on the total space of
$`\operatorname{pr}_2^* T N`. -/
theorem continuous_totalSpaceMk_tangentSpaceProdInrOfInner :
    Continuous fun v : TotalSpace F (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) ↦
      (⟨v.proj, tangentSpaceProdInrOfInner hY v.proj v.snd⟩ : TangentBundle (I.prod J) (M × N)) :=
  -- As for `continuous_mk_tangentSpaceProdInr`, from the metric-free inclusion `w ↦ (0, w)`.
  continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk.congr fun v ↦
    congrArg (TotalSpace.mk v.proj) (tangentSpaceProdInrOfInner_apply hY v.proj v.snd).symm

end OfInner

end TauCeti.Manifold
