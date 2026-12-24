/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent bundles of the factors inside the tangent bundle of a product

At a point $`p = (x, y)` of a product manifold $`M \times N` the tangent space is the product of the
tangent spaces of the factors ({name}`TauCeti.Manifold.tangentSpaceProdEquiv`). As $`p` varies, the
tangent space $`T_x M` is the fibre at $`p` of the pullback $`\operatorname{pr}_1^* TM` of the
tangent bundle of $`M` along the first projection, and $`T_y N` that of $`\operatorname{pr}_2^* TN`.
This file shows that the factor inclusions

$`v \mapsto (v, 0)`, $`\operatorname{pr}_1^* TM \to T(M \times N)`, $`w \mapsto (0, w)`,
$`\operatorname{pr}_2^* TN \to T(M \times N)`

are continuous maps of total spaces
({forward}`TauCeti.Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_mk_zero`,
{forward}`TauCeti.Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk`): a point of
the tangent bundle of $`M \times N` is the image under Mathlib's {name}`equivTangentBundleProd` of a
pair of points of the tangent bundles of the factors, and each inclusion pairs a pulled-back vector
with the zero section of the other factor.

So the tangent bundle of a product $`S^1 \times Y` contains the pullback of the tangent bundle of
$`Y` as a subbundle complementary to the line $`\mathbb{R} \partial_s`, the splitting along which
structures on $`Y` are stabilized to structures on $`S^1 \times Y`. For the product metric the
inclusions are isometric
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Basic")}`TauCeti.Manifold.tangentSpaceProdInl`,
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Basic")}`TauCeti.Manifold.tangentSpaceProdInr`).
-/

public section

open Bundle Manifold

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The inclusion $`v \mapsto (v, 0)` of the pullback $`\operatorname{pr}_1^* TM` of the tangent
bundle of the first factor into the tangent bundle of $`M \times N` is continuous on total spaces.
-/
theorem continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_mk_zero :
    Continuous fun v : TotalSpace E ((Prod.fst : M × N → M) *ᵖ (TangentSpace I)) ↦
      (⟨v.proj, (tangentSpaceProdEquiv v.proj).symm (v.snd, 0)⟩ :
        TangentBundle (I.prod J) (M × N)) := by
  have h : Continuous fun v : TotalSpace E ((Prod.fst : M × N → M) *ᵖ (TangentSpace I)) ↦
      (equivTangentBundleProd I M J N).symm
        (Pullback.lift Prod.fst v, zeroSection F (TangentSpace J) v.proj.2) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((Pullback.continuous_lift E (TangentSpace I) _).prodMk
        ((Trivialization.continuous_zeroSection 𝕜).comp
          (continuous_snd.comp (Pullback.continuous_proj E (TangentSpace I) Prod.fst))))
  refine h.congr fun v ↦ ?_
  -- Both sides are `⟨v.proj, (v.snd, 0)⟩` once the base point is split into its two coordinates.
  exact (mk_tangentSpaceProdEquiv_symm v.proj v.snd 0).symm

/-- The inclusion $`w \mapsto (0, w)` of the pullback $`\operatorname{pr}_2^* TN` of the tangent
bundle of the second factor into the tangent bundle of $`M \times N` is continuous on total spaces.
-/
theorem continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk :
    Continuous fun w : TotalSpace F ((Prod.snd : M × N → N) *ᵖ (TangentSpace J)) ↦
      (⟨w.proj, (tangentSpaceProdEquiv w.proj).symm (0, w.snd)⟩ :
        TangentBundle (I.prod J) (M × N)) := by
  have h : Continuous fun w : TotalSpace F ((Prod.snd : M × N → N) *ᵖ (TangentSpace J)) ↦
      (equivTangentBundleProd I M J N).symm
        (zeroSection E (TangentSpace I) w.proj.1, Pullback.lift Prod.snd w) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((Trivialization.continuous_zeroSection 𝕜).comp
          (continuous_fst.comp (Pullback.continuous_proj F (TangentSpace J) Prod.snd))).prodMk
        (Pullback.continuous_lift F (TangentSpace J) _))
  refine h.congr fun w ↦ ?_
  -- Both sides are `⟨w.proj, (0, w.snd)⟩` once the base point is split into its two coordinates.
  exact (mk_tangentSpaceProdEquiv_symm w.proj 0 w.snd).symm


end TauCeti.Manifold
