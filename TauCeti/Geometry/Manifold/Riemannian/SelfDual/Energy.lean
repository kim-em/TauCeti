/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrated energies of self-dual and anti-self-dual forms

On an oriented Riemannian manifold of dimension $`k + k`, write $`\alpha^+` and $`\alpha^-` for the
two parts $`(\alpha \pm \star\alpha) / 2` of a smooth $`k`-form. A compactly supported form has
$`\int_M |\alpha|^2 \operatorname{vol} = \int_M |\alpha^+|^2 \operatorname{vol} + \int_M |\alpha^-|^2 \operatorname{vol}`
in every middle degree, and
$`\int_M \alpha \land \alpha = \int_M |\alpha^+|^2 \operatorname{vol} - \int_M |\alpha^-|^2 \operatorname{vol}`.
In odd degree the wedge square vanishes. In even degree on a boundaryless manifold, Stokes' theorem
makes $`\int_M \psi \land \psi` depend only on the de Rham class of a compactly supported closed
form $`\psi` ({name}`TauCeti.integralTopForm_wedge_self_eq_of_sub_mem_exactForms`). For compactly
supported $`\varphi` and $`\psi`, if $`\varphi` is closed and $`\psi - \varphi` is exact, then
$`\psi` is closed. This gives
$`\int_M |\psi^+|^2 \operatorname{vol} - \int_M |\psi^-|^2 \operatorname{vol} = \int_M |\varphi^+|^2 \operatorname{vol} - \int_M |\varphi^-|^2 \operatorname{vol}`
and
$`\int_M |\psi|^2 \operatorname{vol} = 2 \int_M |\psi^+|^2 \operatorname{vol} - \left(\int_M |\varphi^+|^2 \operatorname{vol} - \int_M |\varphi^-|^2 \operatorname{vol}\right)`.
For the curvature forms of two connections on a line bundle over a closed four-manifold, the
difference is the exact form $`da` of the difference of the connections. This is the Chern–Weil step
in the $`L^2` curvature bounds of gauge theory: an equation prescribing the self-dual part $`F^+`,
such as the curvature equation of the Seiberg–Witten equations, controls the whole energy of $`F`.
For a compactly supported exact form $`\beta = d\alpha`, comparison with $`\varphi = 0` gives equal
energies, $`\int_M |\beta^+|^2 \operatorname{vol} = \int_M |\beta^-|^2 \operatorname{vol}`. Hence
$`\beta^+ = 0` or $`\beta^- = 0` forces $`\beta = 0`: on a closed four-manifold a one-form $`a` with
$`(da)^+ = 0` is closed.

## Main results

* {forward}`TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add`,
  {forward}`TauCeti.SmoothForm.integralTopForm_wedge_self`:
  $`\int_M |\alpha|^2 \operatorname{vol} = \int_M |\alpha^+|^2 \operatorname{vol} + \int_M |\alpha^-|^2 \operatorname{vol}`
  and
  $`\int_M \alpha \land \alpha = \int_M |\alpha^+|^2 \operatorname{vol} - \int_M |\alpha^-|^2 \operatorname{vol}`
  in every middle degree for compactly supported forms.
* {forward (full := TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_sub_inner_antiSelfDualPart_eq_of_sub_mem_exactForms)}`integralTopForm_inner_selfDualPart_sub_inner_antiSelfDualPart_eq_of_sub_mem_exactForms`
  (in the namespace {name}`TauCeti.SmoothForm`):
  $`\int_M |\psi^+|^2 \operatorname{vol} - \int_M |\psi^-|^2 \operatorname{vol}` agrees for
  compactly supported forms $`\varphi`, $`\psi` when $`\varphi` is closed and their difference is
  exact.
* {forward}`TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_two_mul_sub`:
  the energy of such a form is twice its self-dual energy, minus the invariant of its class.
* {forward}`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart`: a
  compactly supported exact form has
  $`\int_M |\beta^+|^2 \operatorname{vol} = \int_M |\beta^-|^2 \operatorname{vol}`.
* {forward}`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_zero`,
  {forward}`TauCeti.SmoothForm.integralTopForm_inner_antiSelfDualPart_eq_zero`: the self-dual, or
  anti-self-dual, part of an exact form is $`L^2`-orthogonal to the compactly supported closed
  self-dual, or anti-self-dual, forms.
* {forward}`TauCeti.SmoothForm.eq_zero_of_selfDualPart_eq_zero`,
  {forward}`TauCeti.SmoothForm.eq_zero_of_antiSelfDualPart_eq_zero`: a compactly supported exact
  form with vanishing self-dual, or anti-self-dual, part is zero.
* {forward}`TauCeti.SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing`:
  for a closed form $`\varphi` and a compactly supported closed self-dual form $`\gamma`,
  $`\int_M \langle\varphi, \gamma\rangle \operatorname{vol}` is the Poincaré pairing of their de
  Rham classes, so it depends only on the class of $`\varphi`.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §1.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University
  Press (1990), §1.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} (o : Manifold.Orientation I M (Fin (k + k)))

/-! ### Integrated energies -/

/-- *$`L^2` energy identity under $`(1 \pm \star) / 2`*: on an oriented Riemannian manifold of
dimension $`k + k`, a compactly supported smooth {lean}`k`-form {lean}`α` has
$`\int_M |\alpha|^2 \operatorname{vol} = \int_M |\alpha^+|^2 \operatorname{vol} + \int_M |\alpha^-|^2 \operatorname{vol}`
(the orthogonal $`L^2` splitting across $`\Omega^+ \oplus \Omega^-` when {lean}`k` is even). -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o α).val x) ((selfDualPart o α).val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o α).val x) ((antiSelfDualPart o α).val x) • riemannianVolumeForm o x)
            := by
  have hsplit : (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) =
      (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o α).val x) ((selfDualPart o α).val x) • riemannianVolumeForm o x) +
      fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o α).val x) ((antiSelfDualPart o α).val x) • riemannianVolumeForm o x
            := by
    funext x
    rw [RoughForm.alternatingFormInner_self_eq_add o, add_smul, Pi.add_apply,
      coe_selfDualPart, coe_antiSelfDualPart]
  rw [hsplit, integralTopForm_add o
    ((isSmoothForm_inner_smul_riemannianVolumeForm o rfl _ _).of_le bot_le)
    ((isSmoothForm_inner_smul_riemannianVolumeForm o rfl _ _).of_le bot_le)
    (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o _ _
      ((mem_compactlySupportedForms I).mp (selfDualPart_mem_compactlySupportedForms o hα)))
    (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o _ _
      ((mem_compactlySupportedForms I).mp (antiSelfDualPart_mem_compactlySupportedForms o hα)))]

/-- *The integral of a wedge square*: on an oriented Riemannian manifold of dimension $`k + k`, a
compactly supported smooth {lean}`k`-form {lean}`α` has
$`\int_M \alpha \land \alpha = \int_M |\alpha^+|^2 \operatorname{vol} - \int_M |\alpha^-|^2 \operatorname{vol}`.
-/
theorem integralTopForm_wedge_self {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (RoughForm.wedge α.val α.val) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o α).val x) ((selfDualPart o α).val x) • riemannianVolumeForm o x) -
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o α).val x) ((antiSelfDualPart o α).val x) • riemannianVolumeForm o x)
            := by
  -- `|α⁺|² vol = α ∧ α + |α⁻|² vol` pointwise.
  have hsplit : (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o α).val x) ((selfDualPart o α).val x) • riemannianVolumeForm o x) =
      RoughForm.wedge α.val α.val + fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o α).val x) ((antiSelfDualPart o α).val x) • riemannianVolumeForm o x
            := by
    funext x
    ext v
    simp only [RoughForm.wedge_self_apply o, coe_selfDualPart, coe_antiSelfDualPart,
      Pi.add_apply, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    ring
  have hw := (mem_compactlySupportedForms I).mp (wedge_mem_compactlySupportedForms α hα)
  rw [coe_wedge] at hw
  have hsw : IsSmoothForm I 0 (RoughForm.wedge α.val α.val) := by
    simpa only [coe_wedge] using (wedge α α).isSmoothForm.of_le (by simp)
  rw [hsplit, integralTopForm_add o hsw
      ((isSmoothForm_inner_smul_riemannianVolumeForm o rfl _ _).of_le bot_le) hw
      (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o _ _
        ((mem_compactlySupportedForms I).mp (antiSelfDualPart_mem_compactlySupportedForms o hα))),
    add_sub_cancel_right]

/-! ### Closed and exact forms on a boundaryless manifold -/

section Exact

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- *Chern–Weil invariance of the energy difference*: on an oriented boundaryless Riemannian
manifold of dimension $`k + k`, compactly supported {lean}`k`-forms {lean}`φ` and {lean}`ψ` with
{lean}`φ` closed and $`\psi - \varphi` exact satisfy
$`\int_M |\psi^+|^2 \operatorname{vol} - \int_M |\psi^-|^2 \operatorname{vol} = \int_M |\varphi^+|^2 \operatorname{vol} - \int_M |\varphi^-|^2 \operatorname{vol}`.
Both sides are the topological quantities $`\int_M \psi \land \psi = \int_M \varphi \land \varphi`.
For the curvature forms of two connections on a line bundle over a closed four-manifold, this fixes
the anti-self-dual energy of either curvature by its self-dual energy and a characteristic number.
-/
theorem integralTopForm_inner_selfDualPart_sub_inner_antiSelfDualPart_eq_of_sub_mem_exactForms
    {φ ψ : SmoothForm I M ℝ k} (hφ : φ ∈ compactlySupportedClosedForms I M k)
    (hψ : ψ ∈ compactlySupportedForms I M k) (hψφ : ψ - φ ∈ exactForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o ψ).val x) ((selfDualPart o ψ).val x) • riemannianVolumeForm o x) -
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o ψ).val x) ((antiSelfDualPart o ψ).val x) • riemannianVolumeForm o x) =
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o φ).val x) ((selfDualPart o φ).val x) • riemannianVolumeForm o x) -
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o φ).val x) ((antiSelfDualPart o φ).val x) • riemannianVolumeForm o x)
            := by
  rw [← integralTopForm_wedge_self o hψ,
    ← integralTopForm_wedge_self o ((mem_compactlySupportedClosedForms I).mp hφ).1]
  exact integralTopForm_wedge_self_eq_of_sub_mem_exactForms o hφ hψ hψφ

/-- *The energy of a closed form from its self-dual energy*: on an oriented boundaryless Riemannian
manifold of dimension $`k + k`, compactly supported {lean}`k`-forms {lean}`φ` and {lean}`ψ` with
{lean}`φ` closed and $`\psi - \varphi` exact satisfy
$`\int_M |\psi|^2 \operatorname{vol} = 2 \int_M |\psi^+|^2 \operatorname{vol} - \left(\int_M |\varphi^+|^2 \operatorname{vol} - \int_M |\varphi^-|^2 \operatorname{vol}\right)`.
With {lean}`φ` a fixed reference curvature, a bound on the self-dual energy of the curvature
{lean}`ψ` of a connection on the same line bundle therefore bounds its whole energy. -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_eq_two_mul_sub
    {φ ψ : SmoothForm I M ℝ k} (hφ : φ ∈ compactlySupportedClosedForms I M k)
    (hψ : ψ ∈ compactlySupportedForms I M k) (hψφ : ψ - φ ∈ exactForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (ψ.val x) (ψ.val x) •
        riemannianVolumeForm o x) =
      2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o ψ).val x) ((selfDualPart o ψ).val x) • riemannianVolumeForm o x) -
      (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o φ).val x) ((selfDualPart o φ).val x) • riemannianVolumeForm o x) -
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o φ).val x) ((antiSelfDualPart o φ).val x) • riemannianVolumeForm o x))
            := by
  rw [integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add o hψ,
    ← integralTopForm_inner_selfDualPart_sub_inner_antiSelfDualPart_eq_of_sub_mem_exactForms
      o hφ hψ hψφ]
  ring

/-- *The self-dual and anti-self-dual parts of an exact form have equal energy*: on an oriented
boundaryless Riemannian manifold of dimension $`k + k`, a compactly supported exact {lean}`k`-form
{lean}`β` satisfies
$`\int_M |\beta^+|^2 \operatorname{vol} = \int_M |\beta^-|^2 \operatorname{vol}`. -/
theorem integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart
    {β : SmoothForm I M ℝ k} (hβ : β ∈ exactForms I M k)
    (hc : β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((selfDualPart o β).val x) ((selfDualPart o β).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((antiSelfDualPart o β).val x) ((antiSelfDualPart o β).val x) • riemannianVolumeForm o x)
            := by
  -- Compare `β` with the zero form, whose energies vanish.
  have h := integralTopForm_inner_selfDualPart_sub_inner_antiSelfDualPart_eq_of_sub_mem_exactForms
    o (zero_mem _) hc (by rwa [sub_zero])
  simpa only [coe_selfDualPart, coe_antiSelfDualPart, map_zero, ZeroMemClass.coe_zero,
    Pi.zero_apply, LinearMap.zero_apply, zero_smul, sub_self, sub_eq_zero] using h

/-- On an oriented boundaryless Riemannian manifold of dimension $`k + k`, a compactly
supported exact {lean}`k`-form whose self-dual part vanishes is zero. In particular on a
closed four-manifold a one-form $`a` with $`(da)^+ = 0` is closed. -/
theorem eq_zero_of_selfDualPart_eq_zero
    {β : SmoothForm I M ℝ k} (hβ : β ∈ exactForms I M k)
    (hc : β ∈ compactlySupportedForms I M k) (h : selfDualPart o β = 0) : β = 0 := by
  -- In degree zero only the zero form is exact.
  obtain rfl | hk₀ := k.eq_zero_or_pos
  · simpa using hβ
  have : NeZero (k + k) := ⟨by omega⟩
  have h0 := (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl
    (h ▸ Submodule.zero_mem _)).mpr h
  rw [integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart o hβ hc,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl
      (antiSelfDualPart_mem_compactlySupportedForms o hc)] at h0
  rw [← selfDualPart_add_antiSelfDualPart o β, h, h0, add_zero]

/-- On an oriented boundaryless Riemannian manifold of dimension $`k + k`, a compactly
supported exact {lean}`k`-form whose anti-self-dual part vanishes is zero. -/
theorem eq_zero_of_antiSelfDualPart_eq_zero
    {β : SmoothForm I M ℝ k} (hβ : β ∈ exactForms I M k)
    (hc : β ∈ compactlySupportedForms I M k) (h : antiSelfDualPart o β = 0) : β = 0 :=
  eq_zero_of_selfDualPart_eq_zero (-o) hβ hc (by rwa [selfDualPart_neg_orientation])

/-- *The self-dual part of an exact form is orthogonal to the closed self-dual forms*: on an
oriented boundaryless Riemannian manifold of dimension $`k + k`, for an exact
{lean}`k`-form {lean}`β` and a compactly supported closed self-dual {lean}`k`-form {lean}`γ`,
$`\int_M \langle\beta^+, \gamma\rangle \operatorname{vol} = 0`. -/
theorem integralTopForm_inner_selfDualPart_eq_zero {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) {γ : SmoothForm I M ℝ k}
    (hγ : γ ∈ compactlySupportedClosedForms I M k) (hγ' : γ ∈ selfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((selfDualPart o β).val x) (γ.val x) • riemannianVolumeForm o x) = 0 := by
  simp only [coe_selfDualPart, RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _
    (coe_mem_selfDualForms_iff.2 hγ')]
  rw [RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms o _
    (coe_mem_selfDualForms_iff.2 hγ')]
  simpa only [coe_wedge] using integralTopForm_wedge_eq_zero_of_mem_exactForms o hβ hγ

/-- *The anti-self-dual part of an exact form is orthogonal to the closed anti-self-dual forms*:
on an oriented boundaryless Riemannian manifold of dimension $`k + k`, for an exact
{lean}`k`-form {lean}`β` and a compactly supported closed anti-self-dual {lean}`k`-form {lean}`γ`,
$`\int_M \langle\beta^-, \gamma\rangle \operatorname{vol} = 0`. -/
theorem integralTopForm_inner_antiSelfDualPart_eq_zero {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) {γ : SmoothForm I M ℝ k}
    (hγ : γ ∈ compactlySupportedClosedForms I M k) (hγ' : γ ∈ antiSelfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((antiSelfDualPart o β).val x) (γ.val x) • riemannianVolumeForm o x) = 0 := by
  simp only [coe_antiSelfDualPart,
    RoughForm.alternatingFormInner_antiSelfDualPart_of_mem_antiSelfDualForms o _
      (coe_mem_antiSelfDualForms_iff.2 hγ')]
  rw [RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_neg_of_mem_antiSelfDualForms o _
    (coe_mem_antiSelfDualForms_iff.2 hγ')]
  simpa only [coe_wedge, Submodule.coe_neg] using
    integralTopForm_wedge_eq_zero_of_mem_exactForms o hβ (neg_mem hγ)

/-- *Pairings with a closed self-dual form are cohomological*: on an oriented boundaryless
Riemannian manifold of dimension $`k + k`, for a closed {lean}`k`-form {lean}`φ` and a compactly
supported closed self-dual {lean}`k`-form {lean}`γ`, the integral
$`\int_M \langle\varphi, \gamma\rangle \operatorname{vol}` is the Poincaré pairing of the de Rham
classes $`[\varphi]` and $`[\gamma]`. In particular it depends only on the class of {lean}`φ`: for
the curvature $`F_A` of a connection on a line bundle over a four-manifold,
$`\int_M \langle i F_A, \gamma\rangle \operatorname{vol}` depends only on the bundle, by Chern–Weil
theory. -/
theorem integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) {γ : SmoothForm I M ℝ k}
    (hγ : γ ∈ compactlySupportedClosedForms I M k) (hγ' : γ ∈ selfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (φ.val x) (γ.val x) •
      riemannianVolumeForm o x) =
      poincarePairing I M o (deRhamCohomology.mk I k ⟨φ, hφ⟩)
        (compactlySupportedDeRhamCohomology.mk I k ⟨γ, hγ⟩) := by
  rw [RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms o _
    (coe_mem_selfDualForms_iff.2 hγ'), poincarePairing_mk]

end Exact

end TauCeti.SmoothForm
