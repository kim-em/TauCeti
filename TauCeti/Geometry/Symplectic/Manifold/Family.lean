/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth families of nondegenerate two-forms

A smooth family of two-forms on a manifold $`M`, parametrized by a manifold $`N`, is represented by
a single smooth two-form $`\sigma` on $`N \times M`, whose _slice_ at $`t \in N` is the form
$`\sigma_t = \iota_t^* \sigma` on $`M`, pulled back along the inclusion
$`\iota_t : x \mapsto (t, x)`. This file shows that when every slice is nondegenerate, the inverse
flat maps of the slices depend smoothly on the parameter: for a second smooth one-form $`\alpha` on
$`N \times M`, the vector fields $`(\sigma_t^\flat)^{-1} \alpha_t`, the solutions of
$`\iota_X \sigma_t = \alpha_t`, form a smooth map
$`(t, x) \mapsto (x, (\sigma_t^\flat)^{-1} \alpha_t(x))` from $`N \times M` to the tangent bundle of
$`M` ({forward}`TauCeti.SmoothTwoForm.contMDiff_interiorEquiv_symm_mpullback_prodMk`).

For $`N = \mathbb{R}` this is the form in which time-dependent vector fields enter the
time-dependent flow
{name (scope := "TauCeti.Geometry.Manifold.Flow.TimeDependent")}`TauCeti.timeDependentFlowOf`; with
$`\alpha_t` a primitive of the velocity of $`\sigma_t`, these are the Moser vector fields of Moser's
stability theorem.

The proof reads the slices as families of forms along the projection $`N \times M \to M`. The slices
of a smooth form are jointly smooth ({name}`TauCeti.SmoothForm.contMDiff_mpullback_prodMk`), hence
so are their flat maps ({name}`TauCeti.SmoothTwoForm.contMDiffAt_sectionAlong_flat`) and, by
{name}`ContMDiffAt.clm_bundle_inverse`, the inverses of these.

## Main results

* {forward}`TauCeti.SmoothTwoForm.contMDiff_interiorEquiv_symm_mpullback_prodMk`: the vector fields
  $`(\sigma_t^\flat)^{-1} \alpha_t` of a smooth family of nondegenerate two-forms and a smooth
  family of one-forms depend smoothly on the parameter.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *Inverse flat maps of a smooth family of nondegenerate two-forms.* Let {lean}`σ` be a smooth
two-form on $`N \times M` whose slices $`\sigma_t = \iota_t^* \sigma` are all nondegenerate, and let
{lean}`α` be a smooth one-form on $`N \times M` with slices $`\alpha_t`. Then the vector fields
$`(\sigma_t^\flat)^{-1} \alpha_t`, the solutions of $`\iota_X \sigma_t = \alpha_t`, depend smoothly
on $`t`: the map $`(t, x) \mapsto (x, (\sigma_t^\flat)^{-1} \alpha_t(x))` is smooth. -/
theorem contMDiff_interiorEquiv_symm_mpullback_prodMk {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold J ∞ N] [FiniteDimensional ℝ E]
    (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (hσ : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (α : SmoothForm (J.prod I) (N × M) ℝ 1) :
    ContMDiff (J.prod I) I.tangent ∞ (fun p : N × M ↦ (⟨p.2, (hσ p.1).interiorEquiv.symm
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α) p.2⟩ :
        TangentBundle I M)) := by
  intro p
  simp only [IsNondegenerate.interiorEquiv_symm_apply]
  have hflat := contMDiffAt_sectionAlong_flat (b := Prod.snd) (σ := fun q : N × M ↦
    SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) σ)
    (SmoothForm.contMDiff_mpullback_prodMk σ p)
  have hα := (SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := Prod.snd)
    (α := fun q : N × M ↦
      SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α)).2
    (SmoothForm.contMDiff_mpullback_prodMk α p)
  have hinv := ContMDiffAt.clm_bundle_inverse (x := p) (b := Prod.snd)
    (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (ϕ := fun q : N × M ↦
    flat (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) σ) q.2) hflat
    ((hσ p.1).isInvertible_flat p.2)
  exact hinv.clm_bundle_apply hα

end SmoothTwoForm

end TauCeti
