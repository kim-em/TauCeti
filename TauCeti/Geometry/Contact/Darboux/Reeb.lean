/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import scripts.DocRoles

set_option doc.verso true

/-!
# Darboux charts straighten the Reeb field

Let $`\alpha` be a one-form on a manifold $`M`, and let $`\mathit{chart}` be a *strict Darboux
chart* for $`\alpha`: a smooth partial diffeomorphism from $`M` to $`V \times V \times \mathbb{R}`,
for a finite-dimensional real inner product space $`V`, which pulls the standard contact form
$`dz - \langle p, dq \rangle` ({name}`TauCeti.innerProductContactForm`) back to $`\alpha` on its
source. When $`\alpha` is a contact form on a boundaryless manifold, such charts exist around every
point, with $`V = \mathbb{R}^n`
({name (scope := "TauCeti.Geometry.Contact.Darboux.Strict")}`TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart`).

The Reeb vector field of the standard form is the constant field $`\partial_z = (0, 0, 1)`
({name}`TauCeti.reebVectorField_innerProductContactForm`), and a partial diffeomorphism pulling a
contact form back to $`\alpha` carries the Reeb vectors of $`\alpha` to those of that form
({name}`PartialDiffeomorph.mfderiv_reebVectorField_of_mpullback_eq`). Hence a strict Darboux chart
carries the Reeb vector field $`R_{\alpha}` to $`\partial_z`
({forward}`PartialDiffeomorph.mvfderiv_reebVectorField_of_innerProductContactForm`). A Darboux chart
of the contact structure $`\ker \alpha`, which pulls $`dz - \langle p, dq \rangle` back only to a
multiple $`g \alpha`
({name (scope := "TauCeti.Geometry.Contact.Darboux.Manifold")}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart`),
carries $`R_{g \alpha}` rather than $`R_{\alpha}` to $`\partial_z`.

Integrating, the Reeb trajectories of $`\alpha` inside a strict Darboux chart are the vertical lines
$`t \mapsto (q, p, z + t)`. If $`\gamma` is an integral curve of $`R_{\alpha}` on an interval
$`s \subseteq \mathbb{R}` whose image lies in the source of the chart, then
$`\operatorname{chart}(\gamma(t)) = \operatorname{chart}(\gamma(t_0)) + (t - t_0) \cdot (0, 0, 1)`
for all $`t_0, t \in s`
({forward}`PartialDiffeomorph.apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField`).

## Main results

* {forward}`PartialDiffeomorph.mvfderiv_reebVectorField_of_innerProductContactForm`: a strict
  Darboux chart carries the Reeb vector field to $`\partial_z`.
* {forward}`PartialDiffeomorph.apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField`: in a strict
  Darboux chart, Reeb trajectories are vertical lines traversed at unit speed.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.5 (Darboux's theorem, in whose coordinates the Reeb vector field is $`\partial_z`).
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {α : SmoothForm I M ℝ 1} (chart : PartialDiffeomorph I 𝓘(ℝ, V × V × ℝ) M (V × V × ℝ) ∞)

/-- *A strict Darboux chart carries the Reeb field to $`\partial_z`.* Let {lean}`chart` be a partial
diffeomorphism from {lean}`M` to $`V \times V \times \mathbb{R}` which pulls the standard contact
form $`dz - \langle p, dq \rangle` back to a one-form {lean}`α` on its source. Then at every point
of the source its differential carries the Reeb vector field of {lean}`α` to
$`\partial_z = (0, 0, 1)`. -/
theorem mvfderiv_reebVectorField_of_innerProductContactForm
    (hchart : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm V).val (chart x) ![mvfderiv I chart x v] = α.val x ![v])
    {x : M} (hx : x ∈ chart.source) :
    mvfderiv I chart x (α.reebVectorField x) = ((0, 0, 1) : V × V × ℝ) := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    ← reebVectorField_innerProductContactForm V (chart x)]
  refine chart.mfderiv_reebVectorField_of_mpullback_eq (fun y hy ↦ ?_) hx
    (SmoothForm.isContactForm_iff_forall_isContactFormAt.1
      (isContactForm_innerProductContactForm V) _)
  ext v
  -- A one-form only sees the single entry `v 0` of `v`.
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.mpullback_apply_one, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    hchart y hy]

/-- *Reeb trajectories are vertical lines in a strict Darboux chart.* Let {lean}`chart` be a partial
diffeomorphism from {lean}`M` to $`V \times V \times \mathbb{R}` which pulls the standard contact
form $`dz - \langle p, dq \rangle` back to a one-form {lean}`α` on its source, and let {lean}`γ` be
an integral curve of the Reeb vector field of {lean}`α` on a preconnected set
$`s \subseteq \mathbb{R}`, such as an interval, with $`\gamma '' s` in the source. Then, read in the
chart, {lean}`γ` moves along the $`z`-axis at unit speed:
$`\operatorname{chart}(\gamma(t)) = \operatorname{chart}(\gamma(t_0)) + (t - t_0) \cdot \partial_z`
for $`t_0, t \in s`. -/
theorem apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField
    (hchart : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm V).val (chart x) ![mvfderiv I chart x v] = α.val x ![v])
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ α.reebVectorField s)
    (hs : IsPreconnected s) (hγs : MapsTo γ s chart.source) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) :
    chart (γ t) = chart (γ t₀) + (t - t₀) • ((0, 0, 1) : V × V × ℝ) :=
  hγ.apply_eq_add_smul_of_mvfderiv_apply_eq hs
    (fun _ hu ↦ (chart.contMDiffOn.contMDiffAt
      (chart.open_source.mem_nhds (hγs hu))).mdifferentiableAt (by simp))
    (fun _ hu ↦ mvfderiv_reebVectorField_of_innerProductContactForm chart hchart (hγs hu)) ht₀ ht

end PartialDiffeomorph
