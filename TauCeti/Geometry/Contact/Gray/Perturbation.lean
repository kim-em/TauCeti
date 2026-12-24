/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Diffeotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Gray stability for small perturbations of a contact form

Let $`\alpha` be a contact form on a compact manifold $`M` without boundary, and let $`\beta` be any
smooth one-form on $`M`. This file shows that the straight-line perturbations $`\alpha + t \beta` of
$`\alpha` behave as Gray's stability theorem predicts.

* *Gray stability along a segment.* If $`\alpha + t \beta` is a contact form for every
  $`t \in [0, 1]`, then there are a diffeotopy $`\Phi` of $`M` and a positive function $`g` with
  $`\Phi_t^* (\alpha + t \beta) = g_t \alpha` for every $`t \in [0, 1]`
  ({forward}`TauCeti.SmoothForm.exists_diffeotopy_mpullback_add_smul_eq_pos_smul`). This is Gray's
  theorem {name}`TauCeti.SmoothForm.exists_diffeotopy_mpullback_eq_pos_smul` for the family
  $`\alpha + t \beta`.
* *Small perturbations.* Since being contact is open along the line $`\alpha + t \beta`
  ({name}`TauCeti.SmoothForm.IsContactForm.eventually_isContactForm_add_smul`, in
  {module}`TauCeti.Geometry.Contact.Family`), for every one-form $`\beta` and every small enough
  $`\varepsilon`, the family $`\alpha_t = \alpha + t \varepsilon \beta`, $`t \in [0, 1]`, is carried
  to $`\alpha` by a diffeotopy up to a positive multiplier
  ({forward}`TauCeti.SmoothForm.IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul`).
  In particular every contact form $`\alpha + \varepsilon \beta` close enough to $`\alpha` along
  this line defines a contact structure isotopic to $`\ker \alpha`.

The positive multiplier cannot be dropped: for $`\beta = \alpha` the forms
$`\alpha + t \alpha = (1 + t) \alpha` have the same kernel, but their contact volumes differ
({name (scope := "TauCeti.Geometry.Contact.Volume.Integral")}`TauCeti.SmoothForm.IsContactForm.contactVolume_smul`).
Compactness of $`M` is used both for the openness and for the completeness of the Gray vector field.

## Main results

* {forward}`TauCeti.SmoothForm.exists_diffeotopy_mpullback_add_smul_eq_pos_smul`: Gray stability
  along a segment of contact forms.
* {forward}`TauCeti.SmoothForm.IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul`:
  Gray stability for small perturbations.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability).
* J. W. Gray, _Some global properties of contact structures_, Annals of Mathematics 69 (1959),
  421–450.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α β : SmoothForm I M ℝ 1}

variable [FiniteDimensional ℝ E] [CompactSpace M]

variable [I.Boundaryless] [T2Space M]

/-- *Gray's stability theorem along a segment.* Let {lean}`M` be compact, Hausdorff and without
boundary, and let {lean}`α` and {lean}`β` be smooth one-forms on {lean}`M` such that
$`\alpha + t \beta` is a contact form for every $`t \in [0, 1]`. Then there are a diffeotopy $`\Phi`
of {lean}`M` and a positive function $`g` with $`\Phi_t^* (\alpha + t \beta) = g_t \alpha` for every
$`t \in [0, 1]`.
-/
theorem exists_diffeotopy_mpullback_add_smul_eq_pos_smul
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (α + t • β).IsContactForm) :
    ∃ Φ : Diffeotopy I ∞ M, ∃ g : unitInterval → M → ℝ, (∀ t x, 0 < g t x) ∧
      ∀ (t : unitInterval) (x : M),
        TauCeti.mpullback I I (fun y ↦ Φ (t, y)) (α + (t : ℝ) • β).val x = g t x • α.val x := by
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (lineMapFamily α (α + β) contDiff_id)).IsContactForm := by
    rw [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id]
    exact h t ht
  simpa only [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id, zero_smul, add_zero] using
    exists_diffeotopy_mpullback_eq_pos_smul hc

/-- *Gray stability for small perturbations of a contact form.* Let {lean}`α` be a contact form on a
compact Hausdorff manifold {lean}`M` without boundary and {lean}`β` any smooth one-form on
{lean}`M`. For every small enough $`\varepsilon`, there are a diffeotopy $`\Phi` of {lean}`M` and a
positive function $`g` with $`\Phi_t^* (\alpha + t \varepsilon \beta) = g_t \alpha` for every
$`t \in [0, 1]`: the family $`\alpha + t \varepsilon \beta` is carried to {lean}`α` up to a positive
multiplier. -/
theorem IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul
    (hα : α.IsContactForm) (β : SmoothForm I M ℝ 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : Diffeotopy I ∞ M, ∃ g : unitInterval → M → ℝ, (∀ t x, 0 < g t x) ∧
      ∀ (t : unitInterval) (x : M),
        TauCeti.mpullback I I (fun y ↦ Φ (t, y)) (α + ((t : ℝ) * ε) • β).val x =
          g t x • α.val x := by
  obtain ⟨δ, hδ, hcontact⟩ := Metric.eventually_nhds_iff.1 (hα.eventually_isContactForm_add_smul β)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
  -- For `t ∈ [0, 1]`, the parameter `t ε` is at most `|ε| < δ` away from `0`.
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (α + t • ε • β).IsContactForm := by
    rw [smul_smul]
    refine hcontact ?_
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg ht.1]
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hε
    nlinarith [abs_nonneg ε, ht.2]
  simpa only [smul_smul] using exists_diffeotopy_mpullback_add_smul_eq_pos_smul h

end TauCeti.SmoothForm
