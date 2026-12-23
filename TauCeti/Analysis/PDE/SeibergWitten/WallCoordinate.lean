/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The wall coordinate of Taubes's large-parameter perturbation

On a closed oriented Riemannian four-manifold with $`b_2^+ = 1`, the Seiberg–Witten moduli space of
a $`\operatorname{Spin}^c` structure with determinant line $`L` has reducible solutions exactly on
the wall of perturbations $`\eta` with $`w(g, \eta) = 0`, where

$`w(g, \eta) = \langle \operatorname{harm}^+(F_A - \eta), i \omega_g\rangle_{L^2} = -2\pi (c_1(L) - [i \eta / 2\pi]) \cdot [\omega_g]`

for a reference connection $`A` on $`L` and a self-dual harmonic form $`\omega_g`. The two sides
$`w > 0` and $`w < 0` are the chambers in which the invariant is defined. As elsewhere in this
directory, imaginary forms are indexed by real ones: the real curvature $`i F_A` and the real
perturbation $`i \eta` are smooth real two-forms. Since $`\omega_g` is self-dual harmonic, taking
the self-dual harmonic part does not change the $`L^2` pairing with $`\omega_g`, so in these terms

$`w(g, \eta) = \int_M \langle i \eta - i F_A, \omega_g\rangle \operatorname{vol}`.

For a closed form $`F = i F_A` this is
$`\int_M \langle i \eta, \omega_g\rangle \operatorname{vol} - \langle[F], [\omega_g]\rangle`, where
$`\langle[F], [\omega_g]\rangle = \int_M F \land \omega_g` is the Poincaré pairing of de Rham
classes ({forward}`TauCeti.SeibergWitten.integralTopForm_inner_sub_eq_sub_poincarePairing`). With
$`[F] = 2\pi c_1(L)` this is the identity $`w = -2\pi \Delta` for the real cohomological coordinate
$`\Delta = (c_1(L) - [i \eta / 2\pi]) \cdot [\omega_g]`, where the class of the possibly nonclosed
form $`i \eta` is read through its $`L^2` pairing with $`\omega_g`.

On a symplectic four-manifold with compatible metric, Taubes perturbs the curvature equation of the
twisted canonical $`\operatorname{Spin}^c` structure by $`\eta_r + \rho`, with
$`\eta_r = F_{A_0}^+ - i r \omega / 4`. Here $`A_0` is the canonical connection on the anticanonical
line $`K^{-1}`, $`\omega` is the symplectic form, which is self-dual and closed, $`r` is a large
parameter and $`\rho` a small imaginary self-dual forcing. The determinant connection is
$`A_0 + 2 a` for a connection $`a` on the twisting line $`E`. In real terms,
$`i \eta_r = F_0^+ + (r / 4) \omega` with $`F_0 = i F_{A_0}`, and the reference curvature is
$`F_0 + 2 F` with $`F = i F_a`. Since $`F_0 - F_0^+` is anti-self-dual, it is orthogonal to
$`\omega` at every point, so the wall coordinate is

$`w(g, \eta_r + \rho) = (r / 4) \|\omega\|_2^2 - 2 \langle[F], [\omega]\rangle + \langle i \rho, \omega\rangle_2`

({forward}`TauCeti.SeibergWitten.integralTopForm_inner_selfDualPart_add_smul_add_sub_eq`). With
$`[F] = 2\pi c_1(E)` the middle term is $`-4\pi \langle c_1(E) \cup [\omega], [X]\rangle`. In
particular the canonical connection enters only through the self-dual part that $`\eta_r` already
contains, and $`F_0` need not be closed.

The first term grows linearly in $`r` while the others are bounded in terms of $`\|\omega\|_2`, the
pairing $`\langle[F], [\omega]\rangle` and $`\|\rho\|_2`. On a compact manifold this gives a uniform
wall gap
({forward}`TauCeti.SeibergWitten.mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub`):
if $`a \le \|\omega\|_2^2`, $`|\langle[F], [\omega]\rangle| \le b` and $`\|\rho\|_2^2 \le c` with
$`a > 0`, then $`w(g, \eta_r + \rho) \ge r a / 8` as soon as $`r a \ge 4 a + 16 b + 4 c`. The
constants $`a`, $`b`, $`c` are all that the threshold depends on, so the bound is uniform over any
family of metrics, symplectic forms and forcings with such bounds. In particular the large-parameter
perturbations lie in the chamber $`w > 0`. For a forcing with pointwise bound $`|\rho| \le K` the
forcing term is at least $`-K \int_M |\omega| \operatorname{vol}`, and then
$`w(g, \eta_r + \rho) \ge r \|\omega\|_2^2 / 8` as soon as
$`16 |\langle[F], [\omega]\rangle| + 8 K \int_M |\omega| \operatorname{vol} \le r \|\omega\|_2^2`
({forward}`TauCeti.SeibergWitten.mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub_of_sqrt_le`).

## Main results

* {forward}`TauCeti.SeibergWitten.integralTopForm_inner_sub_eq_sub_poincarePairing`:
  $`\int_M \langle\eta - F, \omega\rangle \operatorname{vol} = \int_M \langle\eta, \omega\rangle \operatorname{vol} - \langle[F], [\omega]\rangle`
  for closed $`F` and closed self-dual $`\omega`.
* {forward}`TauCeti.SeibergWitten.integralTopForm_inner_selfDualPart_add_smul_add_sub_eq`: the value
  $`(r / 4) \|\omega\|_2^2 - 2 \langle[F], [\omega]\rangle + \langle\rho, \omega\rangle_2` of the
  wall coordinate at $`\eta_r + \rho`.
* {forward}`TauCeti.SeibergWitten.mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub`:
  the uniform wall gap $`w(g, \eta_r + \rho) \ge r a / 8`.
* {forward}`TauCeti.SeibergWitten.mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub_of_sqrt_le`:
  the uniform wall gap $`w(g, \eta_r + \rho) \ge r \|\omega\|_2^2 / 8` for forcings of pointwise
  norm at most $`K`, valid once
  $`16 |\langle[F], [\omega]\rangle| + 8 K \int_M |\omega| \operatorname{vol} \le r \|\omega\|_2^2`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [BoundarylessManifold I M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) {ω F : SmoothForm I M ℝ 2}

/-- *The wall coordinate is a cohomological coordinate.* On an oriented boundaryless Riemannian
four-manifold, let {lean}`ω` be a compactly supported closed self-dual two-form, {lean}`F` a closed
two-form and {lean}`η` any two-form. Then

$`\int_M \langle\eta - F, \omega\rangle \operatorname{vol} = \int_M \langle\eta, \omega\rangle \operatorname{vol} - \langle[F], [\omega]\rangle`.

For $`F = i F_A` the real curvature of a connection on the determinant line $`L`, {lean}`η` the real
form of the perturbation and $`\omega = \omega_g` the self-dual harmonic form, the left side is the
wall coordinate $`w(g, \eta)` and the right side is
$`-2\pi (c_1(L) - [\eta / 2\pi]) \cdot [\omega_g]`. -/
theorem integralTopForm_inner_sub_eq_sub_poincarePairing [SigmaCompactSpace M]
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2) (η : SmoothForm I M ℝ 2) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 ((η - F).val x) (ω.val x) •
        riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (η.val x) (ω.val x) •
        riemannianVolumeForm o x) -
      poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
        (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) := by
  have hc : ω ∈ compactlySupportedForms I M 2 :=
    compactlySupportedClosedForms_le_compactlySupportedForms I 2 hω
  have h := SmoothForm.integralTopForm_inner_add_left o rfl (η - F) F ω (.inr hc)
  rw [sub_add_cancel,
    SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing o hF hω hω'] at h
  linarith

/-- *The wall coordinate of Taubes's perturbation.* On an oriented boundaryless Riemannian
four-manifold, let {lean}`ω` be a compactly supported closed self-dual two-form and {lean}`F` a
closed two-form, and let {lean}`F₀`, {lean}`ρ` be any two-forms and {lean}`r` a real number. Then

$`\int_M \langle(F_0^+ + (r / 4) \omega + \rho) - (F_0 + 2 F), \omega\rangle \operatorname{vol} = (r / 4) \|\omega\|_2^2 - 2 \langle[F], [\omega]\rangle + \langle\rho, \omega\rangle_2`.

With $`F_0 = i F_{A_0}` for the canonical connection $`A_0`, $`F = i F_a` for a connection $`a` on
the twisting line and {lean}`ρ` the real form of the forcing, the left side is the wall coordinate
of the perturbation $`F_{A_0}^+ - i r \omega / 4 + \rho` relative to the reference connection
$`A_0 + 2 a`: the anti-self-dual part of {lean}`F₀` is orthogonal to {lean}`ω` at every point and
does not contribute. -/
theorem integralTopForm_inner_selfDualPart_add_smul_add_sub_eq [SigmaCompactSpace M]
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2) (F₀ ρ : SmoothForm I M ℝ 2) (r : ℝ) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o F₀ + (r / 4) • ω + ρ - (F₀ + (2 : ℝ) • F)).val x) (ω.val x) •
        riemannianVolumeForm o x) =
      r / 4 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ω.val x)
          (ω.val x) • riemannianVolumeForm o x) -
        2 * poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
          (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) +
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ρ.val x) (ω.val x) •
          riemannianVolumeForm o x) := by
  have hc : ω ∈ compactlySupportedForms I M 2 :=
    compactlySupportedClosedForms_le_compactlySupportedForms I 2 hω
  -- The anti-self-dual part `F₀⁺ - F₀ = -F₀⁻` pairs to zero with `ω` at every point.
  have h₀ : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      ((SmoothForm.selfDualPart o F₀ - F₀).val x) (ω.val x) • riemannianVolumeForm o x) = 0 := by
    have hω'' := (SmoothForm.coe_mem_selfDualForms_iff (o := o)).mpr hω'
    convert integralTopForm_zero o using 2
    funext x
    rw [Submodule.coe_sub, Pi.sub_apply, LinearMap.map_sub₂, SmoothForm.coe_selfDualPart,
      RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _ hω'' x,
      sub_self, zero_smul, Pi.zero_apply]
  have hsplit : SmoothForm.selfDualPart o F₀ + (r / 4) • ω + ρ - (F₀ + (2 : ℝ) • F) =
      (r / 4) • ω + ρ + (-2 : ℝ) • F + (SmoothForm.selfDualPart o F₀ - F₀) := by
    module
  rw [hsplit, SmoothForm.integralTopForm_inner_add_left o rfl _ _ _ (.inr hc), h₀,
    SmoothForm.integralTopForm_inner_add_left o rfl _ _ _ (.inr hc),
    SmoothForm.integralTopForm_inner_add_left o rfl _ _ _ (.inr hc),
    SmoothForm.integralTopForm_inner_smul_left, SmoothForm.integralTopForm_inner_smul_left,
    SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing o hF hω hω']
  ring

/-- *The uniform wall gap at large parameter.* On a closed oriented Riemannian four-manifold, let
{lean}`ω` be a closed self-dual two-form and {lean}`F` a closed two-form, and let {lean}`F₀`,
{lean}`ρ` be any two-forms. Suppose $`a \le \|\omega\|_2^2` with $`a > 0`,
$`|\langle[F], [\omega]\rangle| \le b` and $`\|\rho\|_2^2 \le c`. Then the wall coordinate of
Taubes's perturbation satisfies

$`r a / 8 \le \int_M \langle(F_0^+ + (r / 4) \omega + \rho) - (F_0 + 2 F), \omega\rangle \operatorname{vol}`

as soon as $`4 a + 16 b + 4 c \le r a`. The threshold and the gap depend only on {lean}`a`,
{lean}`b` and {lean}`c`, so the large-parameter perturbations lie in the chamber $`w > 0`, uniformly
over any family of data with such bounds. -/
theorem mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub [CompactSpace M]
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2) (F₀ ρ : SmoothForm I M ℝ 2) {r a b c : ℝ} (ha : 0 < a)
    (haω : a ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ω.val x)
      (ω.val x) • riemannianVolumeForm o x))
    (hb : |poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩)| ≤ b)
    (hc : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ρ.val x)
      (ρ.val x) • riemannianVolumeForm o x) ≤ c)
    (hr : 4 * a + 16 * b + 4 * c ≤ r * a) :
    r * a / 8 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o F₀ + (r / 4) • ω + ρ - (F₀ + (2 : ℝ) • F)).val x) (ω.val x) •
        riemannianVolumeForm o x) := by
  rw [integralTopForm_inner_selfDualPart_add_smul_add_sub_eq o hω hω' hF]
  set A := integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ω.val x)
    (ω.val x) • riemannianVolumeForm o x)
  set R := integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ρ.val x)
    (ρ.val x) • riemannianVolumeForm o x)
  set Q := integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ρ.val x)
    (ω.val x) • riemannianVolumeForm o x)
  set P := poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
    (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩)
  -- Young's inequality `-2 ⟨ρ, ω⟩₂ ≤ ‖ρ‖₂² + ‖ω‖₂²`.
  have hQ : -(R + A) ≤ 2 * Q :=
    SmoothForm.neg_add_le_two_mul_integralTopForm_inner o rfl
      (by simp [compactlySupportedForms_eq_top])
      (compactlySupportedClosedForms_le_compactlySupportedForms I 2 hω)
  have hR₀ : 0 ≤ R := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o ρ.val
  have hP : P ≤ b := (le_abs_self P).trans hb
  -- `r ≥ 4` from `4 a ≤ r a`, so the coefficient `r / 4 - 1 / 2` of `A ≥ a` is positive. Then
  -- `r A / 4 - 2 P + Q ≥ (r / 4 - 1 / 2) A - 2 b - c / 2 ≥ (r / 4 - 1 / 2) a - 2 b - c / 2`,
  -- which is at least `r a / 8` exactly when `4 a + 16 b + 4 c ≤ r a`.
  have hr₄ : 4 ≤ r := le_of_mul_le_mul_right (by linarith [(abs_nonneg P).trans hb]) ha
  have hA : (r / 4 - 1 / 2) * a ≤ (r / 4 - 1 / 2) * A :=
    mul_le_mul_of_nonneg_left haω (by linarith)
  linarith

/-- *The uniform wall gap for a pointwise bounded forcing.* On a closed oriented Riemannian
four-manifold, let {lean}`ω` be a closed self-dual two-form and {lean}`F` a closed two-form, and let
{lean}`F₀` be any two-form and {lean}`ρ` a two-form of pointwise norm
$`|\rho| = \sqrt{\langle}\rho, \rho\rangle \le K`. If

$`16 |\langle[F], [\omega]\rangle| + 8 K \int_M |\omega| \operatorname{vol} \le r \|\omega\|_2^2`,

then the wall coordinate of Taubes's perturbation is at least $`r \|\omega\|_2^2 / 8`. The threshold
does not depend on {lean}`F₀` or on {lean}`ρ` beyond {lean}`K`, so the gap is uniform over all
forcings of norm at most {lean}`K`.
-/
theorem mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub_of_sqrt_le
    [CompactSpace M] (hω : ω ∈ compactlySupportedClosedForms I M 2)
    (hω' : ω ∈ SmoothForm.selfDualForms o) (hF : F ∈ closedForms I M 2) (F₀ ρ : SmoothForm I M ℝ 2)
    {r K : ℝ} (hρ : ∀ x, √(alternatingFormInner (TangentSpace I x) 2 (ρ.val x) (ρ.val x)) ≤ K)
    (hr : 16 * |poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
          (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩)| +
        8 * K * integralTopForm o (fun x ↦
          √(alternatingFormInner (TangentSpace I x) 2 (ω.val x) (ω.val x)) •
            riemannianVolumeForm o x) ≤
      r * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) 2 (ω.val x) (ω.val x) • riemannianVolumeForm o x)) :
    r * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ω.val x) (ω.val x) •
        riemannianVolumeForm o x) / 8 ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o F₀ + (r / 4) • ω + ρ - (F₀ + (2 : ℝ) • F)).val x) (ω.val x) •
        riemannianVolumeForm o x) := by
  rw [integralTopForm_inner_selfDualPart_add_smul_add_sub_eq o hω hω' hF]
  have h₁ := le_abs_self (poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
    (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩))
  have h₂ := neg_le_of_abs_le (abs_integralTopForm_inner_smul_riemannianVolumeForm_le o
    (ρ.isSmoothForm.of_le bot_le) (ω.isSmoothForm.of_le bot_le) hρ)
  linarith

end TauCeti.SeibergWitten
