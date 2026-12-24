/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import scripts.DocRoles

set_option doc.verso true

/-!
# Transverse shifts in a flow box

In a flow box a nonvanishing vector field is a constant field $`u` on a real normed space $`E`. Fix
a continuous linear functional $`\mathcal{l}` with $`\mathcal{l} u = 1`, so that
$`s = \mathcal{l} z` is the time coordinate along $`u` and $`P z = z - \mathcal{l} z \cdot u` is the
transverse coordinate, in $`\ker \mathcal{l}`. For a function $`\Psi : \mathbb{R} \to \mathbb{R}`
and a vector $`w : E`, the *transverse shift field*

$`V_w(z) = u + \Psi'(\mathcal{l} z) \cdot (w - \mathcal{l} w \cdot u)`
($`\operatorname{transverseShiftField}(u, \ell, \Psi, w)`)

keeps the speed $`1` in the time coordinate and pushes the transverse coordinate in the direction
$`P w` at the rate $`\Psi'(s)`. Its flow is explicit
({forward}`TauCeti.flowOf_transverseShiftField`):

$`\varphi_t(z) = z + t \cdot u + (\Psi(\mathcal{l} z + t) - \Psi(\mathcal{l} z)) \cdot (w - \mathcal{l} w \cdot u)`

($`\operatorname{transverseShift}(u, \ell, \Psi, w, t, z)`). The time coordinate advances by $`t`
and the transverse coordinate is translated by
$`(\Psi(\mathcal{l} z + t) - \Psi(\mathcal{l} z)) \cdot P w`. In particular the field is complete
({forward}`TauCeti.isCompleteVectorField_transverseShiftField`), and for a step $`\Psi` from $`0` to
$`1` the time map across the slab where $`\Psi' \ne 0` is the translation by $`P w` followed by the
flow of $`u` ({forward}`TauCeti.transverseShift_eq_add_add`). The field depends linearly on $`w` up
to the constant $`u`, and its time maps are smooth jointly in $`w`, the time and the point
({forward}`TauCeti.contDiff_transverseShift_uncurry`), with derivative
$`(\Psi(\mathcal{l} z + t) - \Psi(\mathcal{l} z)) \cdot P` in $`w`
({forward}`TauCeti.hasFDerivAt_transverseShift_param`). Only the field near a trajectory segment
matters: any $`C^1` field agreeing with the shift field on an open set containing the segment from
$`z` to $`\varphi_t(z)` has the same time-$`t` map near $`z`
({forward}`TauCeti.flowOf_eventuallyEq_transverseShift_of_eqOn`).

*Cut-off shifts along an axis segment.* Let $`v` be a $`C^1` field on a finite-dimensional space
equal to $`u` on an open set $`U` containing the axis segment $`[0, \sigma] \cdot u`, as in a chart
straightening a vector field along a trajectory. There is a smooth compactly supported family of
continuous linear maps $`Z : E \to (E \to_{L[\mathbb{R}]} E)`,
supported in $`U` and in the middle third
$`\sigma / 3 < \mathcal{l} z < 2 \sigma / 3` of the slab, such that for all small $`w` and $`z` the
trajectory of $`z` under the field $`x \mapsto v x + Z x w` stays in $`U` up to time $`\sigma`, and
its time-$`\sigma` map is

$`z \mapsto z + \sigma \cdot u + (w - \mathcal{l} w \cdot u)`

({forward}`TauCeti.exists_contDiff_flowOf_add_apply_eq`). The family is linear in the parameter
$`w`, equal to $`v` at $`w = 0`, and its time-$`\sigma` map is the time-$`\sigma` map of $`u`
followed by a translation in the transverse direction $`P w`. Its derivative in $`w` is the
projection $`P`, given by $`P(x) = x - \ell(x) \cdot u` onto $`\ker \mathcal{l}`, which is onto
$`\ker \mathcal{l}`: these variations move the time-$`\sigma` image of a point in every direction
transverse to the field. This is the property used in the Kupka–Smale theorem to make the
fixed-point equation of the return map of a closed orbit transverse by a finite-dimensional family
of perturbations, whereas the dilations of
{module -checked}`TauCeti.Geometry.Manifold.Flow.Transverse.Dilation` keep the orbit and rescale its
linearized return map.

## Main definitions

* $`\operatorname{transverseShiftField}(u, \ell, \Psi, w)`: the field
  $`z \mapsto u + \Psi'(\mathcal{l} z) \cdot (w - \mathcal{l} w \cdot u)`.
* $`\operatorname{transverseShift}(u, \ell, \Psi, w, t)`: its explicit time-$`t` map.

## Main results

* {forward}`TauCeti.flowOf_transverseShiftField`: the maximal flow of the shift field is
  {forward (full := TauCeti.transverseShift)}`transverseShift`.
* {forward}`TauCeti.isCompleteVectorField_transverseShiftField`: the shift field is complete.
* {forward}`TauCeti.hasFDerivAt_transverseShift`,
  {forward}`TauCeti.hasFDerivAt_transverseShift_param`,
  {forward}`TauCeti.contDiff_transverseShift_uncurry`: the derivatives of the time maps in the point
  and in the parameter, and their joint smoothness.
* {forward}`TauCeti.flowOf_eq_transverseShift_of_eqOn`,
  {forward}`TauCeti.flowOf_eventuallyEq_transverseShift_of_eqOn`: the same time map for every $`C^1`
  field agreeing with the shift field near a trajectory segment.
* {forward}`TauCeti.exists_contDiff_flowOf_add_apply_eq`: a smooth compactly supported family,
  linear in the parameter $`w`, of variations of a field equal to $`u` near an axis segment, whose
  time-$`\sigma` maps near $`0` are $`z \mapsto z + \sigma \cdot u + (w - \mathcal{l} w \cdot u)`.

## References

* M. M. Peixoto, _On an approximation theorem of Kupka and Smale_, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, _Geometric Theory of Dynamical Systems_, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Definitions

variable (u : E) (ℓ : E →L[ℝ] ℝ) (Ψ : ℝ → ℝ)

/-- The *transverse shift field*
$`z \mapsto u + \Psi'(\mathcal{l} z) \cdot (w - \mathcal{l} w \cdot u)`. When {lean}`ℓ u = 1` it
moves the time coordinate {lean}`ℓ z` at speed $`1` and pushes the transverse coordinate
{lean}`z - ℓ z • u` in the direction {lean}`w - ℓ w • u` at the rate $`\Psi'(\mathcal{l} z)`; where
$`\Psi' = 0` it is the constant field {lean}`u`. -/
def transverseShiftField (w z : E) : E :=
  u + deriv Ψ (ℓ z) • (w - ℓ w • u)

theorem transverseShiftField_apply (w z : E) :
    transverseShiftField u ℓ Ψ w z = u + deriv Ψ (ℓ z) • (w - ℓ w • u) :=
  (rfl)

/-- The explicit time-{lean}`t` map
$`z \mapsto z + t \cdot u + (\Psi(\mathcal{l} z + t) - \Psi(\mathcal{l} z)) \cdot (w - \mathcal{l} w \cdot u)`
of the transverse shift field ({forward}`TauCeti.flowOf_transverseShiftField`). -/
def transverseShift (w : E) (t : ℝ) (z : E) : E :=
  z + t • u + (Ψ (ℓ z + t) - Ψ (ℓ z)) • (w - ℓ w • u)

theorem transverseShift_apply (w : E) (t : ℝ) (z : E) :
    transverseShift u ℓ Ψ w t z = z + t • u + (Ψ (ℓ z + t) - Ψ (ℓ z)) • (w - ℓ w • u) :=
  (rfl)

end Definitions

variable {u : E} {ℓ : E →L[ℝ] ℝ} {Ψ : ℝ → ℝ}

section Field

/-- Where $`\Psi'` vanishes, the transverse shift field is the constant field {lean}`u`. -/
theorem transverseShiftField_eq_of_deriv_eq_zero (w : E) {z : E} (h : deriv Ψ (ℓ z) = 0) :
    transverseShiftField u ℓ Ψ w z = u := by
  simp [transverseShiftField_apply, h]

/-- The shift field in the direction $`0` is the constant field {lean}`u`. -/
@[simp]
theorem transverseShiftField_zero (z : E) : transverseShiftField u ℓ Ψ 0 z = u := by
  simp [transverseShiftField_apply]

/-- A $`C^{n+1}` profile gives a transverse shift field that is $`C^n` jointly in the direction and
the point. -/
theorem contDiff_transverseShiftField_uncurry {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) :
    ContDiff ℝ n fun p : E × E ↦ transverseShiftField u ℓ Ψ p.1 p.2 :=
  contDiff_const.add ((hΨ.deriv'.comp (ℓ.contDiff.comp contDiff_snd)).smul
    (contDiff_fst.sub ((ℓ.contDiff.comp contDiff_fst).smul contDiff_const)))

/-- A $`C^{n+1}` profile gives a $`C^n` transverse shift field. -/
theorem contDiff_transverseShiftField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) (w : E) :
    ContDiff ℝ n (transverseShiftField u ℓ Ψ w) :=
  (contDiff_transverseShiftField_uncurry hΨ).comp (contDiff_const.prodMk contDiff_id)

/-- A $`C^{n+1}` profile gives a $`C^n` transverse shift field, as a section of the tangent
bundle. -/
theorem contMDiff_transverseShiftField {n : WithTop ℕ∞} (hΨ : ContDiff ℝ (n + 1) Ψ) (w : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun z : E ↦ (⟨z, (transverseShiftField u ℓ Ψ w z : E)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff (V := transverseShiftField u ℓ Ψ w) |>.mpr
    (contDiff_transverseShiftField hΨ w)

end Field

section Map

/-- The time-{lean}`t` map advances the time coordinate by {lean}`t`. -/
@[simp]
theorem apply_transverseShift (hu : ℓ u = 1) (w : E) (t : ℝ) (z : E) :
    ℓ (transverseShift u ℓ Ψ w t z) = ℓ z + t := by
  simp [transverseShift_apply, hu]

/-- The shift in the direction $`0` is the flow of the constant field {lean}`u`. -/
@[simp]
theorem transverseShift_zero (t : ℝ) (z : E) : transverseShift u ℓ Ψ 0 t z = z + t • u := by
  simp [transverseShift_apply]

/-- If {lean}`Ψ` takes the same value at {lean}`ℓ z` and {lean}`ℓ z + t`, the time-{lean}`t` map
translates {lean}`z` by $`t \cdot u`, as the flow of the constant field {lean}`u` does. -/
theorem transverseShift_eq_add_smul (w : E) {t : ℝ} {z : E} (h : Ψ (ℓ z + t) = Ψ (ℓ z)) :
    transverseShift u ℓ Ψ w t z = z + t • u := by
  simp [transverseShift_apply, h]

/-- At time $`0` the map {name}`transverseShift` is the identity. -/
@[simp]
theorem transverseShift_time_zero (w z : E) : transverseShift u ℓ Ψ w 0 z = z :=
  (transverseShift_eq_add_smul w (by simp)).trans (by simp)

/-- *Crossing the slab.* If {lean}`Ψ` is $`0` at {lean}`ℓ z` and $`1` at {lean}`ℓ z + t`, the
time-{lean}`t` map is the flow of {lean}`u` followed by the translation by {lean}`w - ℓ w • u`. -/
theorem transverseShift_eq_add_add (w : E) {t : ℝ} {z : E} (h₀ : Ψ (ℓ z) = 0)
    (h₁ : Ψ (ℓ z + t) = 1) :
    transverseShift u ℓ Ψ w t z = z + t • u + (w - ℓ w • u) := by
  simp [transverseShift_apply, h₀, h₁]

/-- Each orbit {lean}`fun t ↦ transverseShift u ℓ Ψ w t z` of a differentiable profile is an
integral curve of the transverse shift field. -/
theorem isMIntegralCurve_transverseShift (hu : ℓ u = 1) (hΨ : Differentiable ℝ Ψ) (w z : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ transverseShift u ℓ Ψ w t z)
      (transverseShiftField u ℓ Ψ w) := by
  intro t
  have hc : HasDerivAt (fun t ↦ Ψ (ℓ z + t) - Ψ (ℓ z)) (deriv Ψ (ℓ z + t)) t := by
    simpa using ((hΨ _).hasDerivAt.comp t ((hasDerivAt_id t).const_add (ℓ z))).sub_const (Ψ (ℓ z))
  have h : HasDerivAt (fun t ↦ transverseShift u ℓ Ψ w t z)
      (u + deriv Ψ (ℓ z + t) • (w - ℓ w • u)) t := by
    have h₁ := ((hasDerivAt_id t).smul_const u).const_add z
    convert h₁.add (hc.smul_const (w - ℓ w • u)) using 1
    · funext t
      simp [transverseShift_apply, add_assoc]
    · simp
  refine (h.congr_deriv ?_).hasFDerivAt.hasMFDerivAt
  rw [transverseShiftField_apply, apply_transverseShift hu]

/-- *The derivative in the point.* The time-{lean}`t` map of a profile differentiable at {lean}`ℓ z`
and {lean}`ℓ z + t` has derivative
$`\zeta \mapsto \zeta + (\Psi'(\mathcal{l} z + t) - \Psi'(\mathcal{l} z)) \mathcal{l} \zeta \cdot (w - \mathcal{l} w \cdot u)`
at {lean}`z`. -/
theorem hasFDerivAt_transverseShift (w : E) {t : ℝ} {z : E} (hΨz : DifferentiableAt ℝ Ψ (ℓ z))
    (hΨzt : DifferentiableAt ℝ Ψ (ℓ z + t)) :
    HasFDerivAt (transverseShift u ℓ Ψ w t)
      (1 + (deriv Ψ (ℓ z + t) - deriv Ψ (ℓ z)) • ℓ.smulRight (w - ℓ w • u)) z := by
  have hc : HasFDerivAt (fun x : E ↦ Ψ (ℓ x + t) - Ψ (ℓ x))
      ((deriv Ψ (ℓ z + t) - deriv Ψ (ℓ z)) • ℓ) z := by
    have h := (hΨzt.hasDerivAt.comp_hasFDerivAt z (ℓ.hasFDerivAt.add_const t)).sub
      (hΨz.hasDerivAt.comp_hasFDerivAt z ℓ.hasFDerivAt)
    rwa [← sub_smul] at h
  convert ((hasFDerivAt_id z).add_const (t • u)).add (hc.smul_const (w - ℓ w • u)) using 1
  · funext x
    simp [transverseShift_apply]
  · ext ζ
    simp [mul_smul]

/-- Where $`\Psi'` vanishes at both ends, the time-{lean}`t` map has derivative the identity. -/
theorem hasFDerivAt_transverseShift_of_deriv_eq_zero (w : E) {t : ℝ} {z : E}
    (hΨz : DifferentiableAt ℝ Ψ (ℓ z)) (hΨzt : DifferentiableAt ℝ Ψ (ℓ z + t))
    (h₀ : deriv Ψ (ℓ z) = 0) (h₁ : deriv Ψ (ℓ z + t) = 0) :
    HasFDerivAt (transverseShift u ℓ Ψ w t) (1 : E →L[ℝ] E) z := by
  simpa [h₀, h₁] using hasFDerivAt_transverseShift w hΨz hΨzt

/-- *The derivative in the direction.* The time-{lean}`t` map is affine in the direction {lean}`w`,
with linear part {lean}`(Ψ (ℓ z + t) - Ψ (ℓ z)) • (1 - ℓ.smulRight u)`. -/
theorem hasFDerivAt_transverseShift_param (w : E) (t : ℝ) (z : E) :
    HasFDerivAt (fun w ↦ transverseShift u ℓ Ψ w t z)
      ((Ψ (ℓ z + t) - Ψ (ℓ z)) • (1 - ℓ.smulRight u)) w := by
  have h := ((1 - ℓ.smulRight u).hasFDerivAt (x := w)).const_smul (Ψ (ℓ z + t) - Ψ (ℓ z))
  convert h.const_add (z + t • u) using 1
  funext w
  simp [transverseShift_apply]

/-- A $`C^n` profile gives time maps that are $`C^n` jointly in the direction, the time and the
point. -/
theorem contDiff_transverseShift_uncurry {n : WithTop ℕ∞} (hΨ : ContDiff ℝ n Ψ) :
    ContDiff ℝ n fun p : E × ℝ × E ↦ transverseShift u ℓ Ψ p.1 p.2.1 p.2.2 := by
  have hz : ContDiff ℝ n fun p : E × ℝ × E ↦ p.2.2 := contDiff_snd.comp contDiff_snd
  have ht : ContDiff ℝ n fun p : E × ℝ × E ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  exact (hz.add (ht.smul contDiff_const)).add
    (((hΨ.comp ((ℓ.contDiff.comp hz).add ht)).sub (hΨ.comp (ℓ.contDiff.comp hz))).smul
      (contDiff_fst.sub ((ℓ.contDiff.comp contDiff_fst).smul contDiff_const)))

end Map

section Flow

/-- *The flow of the transverse shift field* of a $`C^2` profile is the explicit map
$`z \mapsto z + t \cdot u + (\Psi(\mathcal{l} z + t) - \Psi(\mathcal{l} z)) \cdot (w - \mathcal{l} w \cdot u)`.
-/
@[simp]
theorem flowOf_transverseShiftField (hu : ℓ u = 1) (hΨ : ContDiff ℝ 2 Ψ) (w : E) (t : ℝ)
    (z : E) :
    flowOf (I := 𝓘(ℝ, E)) (transverseShiftField u ℓ Ψ w) t z = transverseShift u ℓ Ψ w t z := by
  simpa using flowOf_eq_of_isMIntegralCurve (contMDiff_transverseShiftField hΨ w)
    (isMIntegralCurve_transverseShift hu (hΨ.differentiable two_ne_zero) w z) t

/-- The transverse shift field of a $`C^2` profile is complete. -/
theorem isCompleteVectorField_transverseShiftField (hu : ℓ u = 1) (hΨ : ContDiff ℝ 2 Ψ) (w : E) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (transverseShiftField u ℓ Ψ w) :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve (contMDiff_transverseShiftField hΨ w)).mpr
    fun z ↦ ⟨_, transverseShift_time_zero w z,
      isMIntegralCurve_transverseShift hu (hΨ.differentiable two_ne_zero) w z⟩

variable [CompleteSpace E] {W : E → E} {U : Set E}

/-- A $`C^1` field agreeing with the transverse shift field of a $`C^2` profile on an open set
containing the trajectory segment of the shift field from {lean}`z` to its time-{lean}`t` image has,
near $`(t, z)`, the same flow as the transverse shift field. -/
private theorem eventually_flowOf_eq_transverseShiftField_of_eqOn (hu : ℓ u = 1)
    (hΨ : ContDiff ℝ 2 Ψ) {w : E}
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, W z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hU : IsOpen U) (hWU : EqOn W (transverseShiftField u ℓ Ψ w) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseShift u ℓ Ψ w τ z ∈ U) :
    ∀ᶠ y in 𝓝 (t, z), y ∈ flowDomain (I := 𝓘(ℝ, E)) W ∧
      flowOf (I := 𝓘(ℝ, E)) W y.1 y.2 =
        flowOf (I := 𝓘(ℝ, E)) (transverseShiftField u ℓ Ψ w) y.1 y.2 :=
  eventually_flowOf_eq_of_eqOn (contMDiff_transverseShiftField hΨ w) hW hU hWU
    ((isCompleteVectorField_transverseShiftField hu hΨ w).mem_flowDomain t z)
    fun τ hτ ↦ by simpa [flowOf_transverseShiftField hu hΨ] using hzU τ hτ

/-- *Locality at a point.* Let {lean}`W` be a $`C^1` field agreeing with the transverse shift field
of a $`C^2` profile on an open set {lean}`U` containing the trajectory segment of the shift field
from {lean}`z` to its time-{lean}`t` image. Then the flow of {lean}`W` is defined at $`(t, z)` and
carries {lean}`z` to the same point {lean}`transverseShift u ℓ Ψ w t z`. -/
theorem flowOf_eq_transverseShift_of_eqOn (hu : ℓ u = 1) (hΨ : ContDiff ℝ 2 Ψ) {w : E}
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, W z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hU : IsOpen U) (hWU : EqOn W (transverseShiftField u ℓ Ψ w) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseShift u ℓ Ψ w τ z ∈ U) :
    (t, z) ∈ flowDomain (I := 𝓘(ℝ, E)) W ∧
      flowOf (I := 𝓘(ℝ, E)) W t z = transverseShift u ℓ Ψ w t z := by
  obtain ⟨hdom, heq⟩ :=
    (eventually_flowOf_eq_transverseShiftField_of_eqOn hu hΨ hW hU hWU hzU).self_of_nhds
  exact ⟨hdom, heq.trans (flowOf_transverseShiftField hu hΨ w t z)⟩

/-- *Locality near a point.* Let {lean}`W` be a $`C^1` field agreeing with the transverse shift
field of a $`C^2` profile on an open set {lean}`U` containing the trajectory segment of the shift
field from {lean}`z` to its time-{lean}`t` image. Then near {lean}`z` the time-{lean}`t` map of
{lean}`W` is the explicit map {lean}`transverseShift u ℓ Ψ w t`. -/
theorem flowOf_eventuallyEq_transverseShift_of_eqOn (hu : ℓ u = 1) (hΨ : ContDiff ℝ 2 Ψ) {w : E}
    (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, W z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hU : IsOpen U) (hWU : EqOn W (transverseShiftField u ℓ Ψ w) U) {t : ℝ} {z : E}
    (hzU : ∀ τ ∈ uIcc 0 t, transverseShift u ℓ Ψ w τ z ∈ U) :
    flowOf (I := 𝓘(ℝ, E)) W t =ᶠ[𝓝 z] transverseShift u ℓ Ψ w t := by
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto z).eventually
    (eventually_flowOf_eq_transverseShiftField_of_eqOn hu hΨ hW hU hWU hzU)] with x hx
  exact hx.2.trans (flowOf_transverseShiftField hu hΨ w t x)

end Flow

section Realization

variable [FiniteDimensional ℝ E] {U : Set E}

omit [FiniteDimensional ℝ E] in
/-- The points of the trajectory segments of the shift field starting near the axis stay near the
axis: {lean}`transverseShift u ℓ Ψ w τ z` is within $`\|z\| + 2 \|P\| \|w\|` of $`\tau \cdot u` when
$`|\Psi| \le 1`, for the transverse projection $`P`, that is {lean}`1 - ℓ.smulRight u`. -/
private theorem dist_transverseShift_smul_le (hΨb : ∀ r, |Ψ r| ≤ 1) (w : E) (τ : ℝ) (z : E) :
    dist (transverseShift u ℓ Ψ w τ z) (τ • u) ≤ ‖z‖ + 2 * ‖1 - ℓ.smulRight u‖ * ‖w‖ := by
  have hc : |Ψ (ℓ z + τ) - Ψ (ℓ z)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hΨb (ℓ z + τ), hΨb (ℓ z)])
  have h : transverseShift u ℓ Ψ w τ z - τ • u =
      z + (Ψ (ℓ z + τ) - Ψ (ℓ z)) • (1 - ℓ.smulRight u) w := by
    have hP : (1 - ℓ.smulRight u) w = w - ℓ w • u := by simp
    rw [hP, transverseShift_apply]
    abel
  rw [dist_eq_norm, h]
  calc ‖z + (Ψ (ℓ z + τ) - Ψ (ℓ z)) • (1 - ℓ.smulRight u) w‖
      ≤ ‖z‖ + |Ψ (ℓ z + τ) - Ψ (ℓ z)| * ‖(1 - ℓ.smulRight u) w‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ ‖z‖ + 2 * (‖1 - ℓ.smulRight u‖ * ‖w‖) := by
        gcongr
        exact (1 - ℓ.smulRight u).le_opNorm w
    _ = ‖z‖ + 2 * ‖1 - ℓ.smulRight u‖ * ‖w‖ := by ring

omit [FiniteDimensional ℝ E] in
/-- Where $`v = u`, the field
$`x \mapsto v x + \chi x \cdot \Psi'(\mathcal{l} x) \cdot (w - \mathcal{l} w \cdot u)` is the shift
field of {lean}`Ψ` in the direction {lean}`w` at the points near which $`\chi = 1`, and at the
points outside the closed slab $`a \le \mathcal{l} x \le b` when $`\Psi'` vanishes outside
$`(a, b)`. -/
private theorem eqOn_add_apply_transverseShiftField {v : E → E} (hvU : ∀ z ∈ U, v z = u)
    {a b : ℝ} (hΨ' : ∀ r ∉ Ioo a b, deriv Ψ r = 0) (χ : E → ℝ) (w : E) :
    EqOn (fun x ↦ v x + (χ x • (deriv Ψ (ℓ x) • (1 - ℓ.smulRight u))) w)
      (transverseShiftField u ℓ Ψ w) (U ∩ (interior (χ ⁻¹' {1}) ∪ ℓ ⁻¹' (Icc a b)ᶜ)) := by
  rintro x ⟨hxU, hx⟩
  simp only [transverseShiftField_apply, hvU x hxU, add_right_inj]
  rcases hx with hx | hx
  · simp [show χ x = 1 from interior_subset hx]
  · simp [hΨ' _ fun h ↦ hx (Ioo_subset_Icc_self h)]

omit [FiniteDimensional ℝ E] in
/-- A trajectory segment of the shift field staying within {lean}`min ε₀ ε₁` of the axis lies in a
set {lean}`A` containing the {lean}`ε₀`-thickening of the axis segment $`[0, \sigma] \cdot u`, and
lies near the axis segment $`[a - \mathcal{l} z, b - \mathcal{l} z] \cdot u` while it crosses the
slab $`a \le \mathcal{l} x \le b`. -/
private theorem transverseShift_mem_inter_union (hu : ℓ u = 1) {w z : E} {σ a b ε₀ ε₁ : ℝ}
    {A B : Set E} (hA : thickening ε₀ ((fun s : ℝ ↦ s • u) '' Icc 0 σ) ⊆ A)
    (hB : thickening ε₁ ((fun s : ℝ ↦ s • u) '' Icc (a - ℓ z) (b - ℓ z)) ⊆ B)
    (hnear : ∀ τ, dist (transverseShift u ℓ Ψ w τ z) (τ • u) < min ε₀ ε₁) {τ : ℝ}
    (hτ : τ ∈ Icc 0 σ) :
    transverseShift u ℓ Ψ w τ z ∈ A ∩ (B ∪ ℓ ⁻¹' (Icc a b)ᶜ) := by
  refine ⟨hA (mem_thickening_iff.2 ⟨τ • u, ⟨τ, hτ, rfl⟩, (hnear τ).trans_le (min_le_left _ _)⟩),
    ?_⟩
  by_cases hs : ℓ (transverseShift u ℓ Ψ w τ z) ∈ Icc a b
  · rw [apply_transverseShift hu] at hs
    exact Or.inl (hB (mem_thickening_iff.2 ⟨τ • u, ⟨τ, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      rfl⟩, (hnear τ).trans_le (min_le_right _ _)⟩))
  · exact Or.inr hs

/-- *Realizing transverse shifts.* Let {lean}`v` be a $`C^1` field on a finite-dimensional space,
equal to the constant field {lean}`u` on an open set {lean}`U` containing the axis segment
$`[0, \sigma] \cdot u`, with {lean}`ℓ u = 1` and $`\sigma > 0`. There is a smooth compactly
supported family $`Z`, a map from $`E` to the continuous $`\mathbb{R}`-linear maps from $`E` to
$`E`, of linear maps, supported in {lean}`U` and vanishing outside the middle third
$`\sigma / 3 < \mathcal{l} z < 2 \sigma / 3` of the slab, such that for all $`w` and $`z` of norm
less than some $`\delta > 0` the time-{lean}`σ` map of the field $`x \mapsto v x + Z x w` is defined
at $`z`, the trajectory of $`z` stays in {lean}`U` up to time {lean}`σ`, and the time-{lean}`σ` map
carries $`z` to $`z + \sigma \cdot u + (w - \mathcal{l} w \cdot u)`. -/
theorem exists_contDiff_flowOf_add_apply_eq (hu : ℓ u = 1) {v : E → E}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun z : E ↦ (⟨z, v z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hU : IsOpen U) (hvU : ∀ z ∈ U, v z = u) {σ : ℝ} (hσ : 0 < σ)
    (hσU : ∀ τ ∈ Icc 0 σ, τ • u ∈ U) :
    ∃ Z : E → E →L[ℝ] E, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ U ∧
      (∀ z, ℓ z ∉ Ioo (σ / 3) (2 * σ / 3) → Z z = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (σ, z) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) ∧
          (∀ τ ∈ Icc 0 σ, flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) τ z ∈ U) ∧
          flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) σ z = z + σ • u + (w - ℓ w • u) := by
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  -- A smooth step `Ψ` from `0` to `1` across the middle third `[σ / 3, 2σ / 3]` of the segment, and
  -- a cutoff `χ`, supported in `U`, equal to `1` near the axis segment `[σ / 6, 5σ / 6] • u`.
  obtain ⟨Ψ, hΨ, hΨb, hΨ₀, hΨ₁, -, hΨ'⟩ := exists_contDiff_step (by linarith : σ / 3 < 2 * σ / 3)
  have hseg (c d : ℝ) : IsCompact ((fun s : ℝ ↦ s • u) '' Icc c d) :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hK₁U : (fun s : ℝ ↦ s • u) '' Icc (σ / 6) (5 * σ / 6) ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hσU s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨χ, hχ, -, hχ1, hχc, hχU⟩ := (hseg _ _).exists_contDiff_cutoff hU hK₁U
  set Z : E → E →L[ℝ] E := fun x ↦ χ x • (deriv Ψ (ℓ x) • P)
  have hZ : ContDiff ℝ ∞ Z :=
    hχ.smul ((((contDiff_infty_iff_deriv.1 hΨ).2).comp ℓ.contDiff).smul contDiff_const)
  -- Thickenings of the axis segments `[0, σ] • u` inside `U` and `[σ / 6, 5σ / 6] • u` inside the
  -- region where `χ = 1`, and the size `δ` of the parameters and points.
  obtain ⟨ε₀, hε₀, h₀⟩ := (hseg 0 σ).exists_thickening_subset_open hU (by
    rintro _ ⟨s, hs, rfl⟩
    exact hσU s hs)
  obtain ⟨ε₁, hε₁, h₁⟩ := (hseg _ _).exists_thickening_subset_open isOpen_interior hχ1
  set δ : ℝ := min (min ε₀ ε₁ / (1 + 2 * ‖P‖)) (σ / 6 / (‖ℓ‖ + 1))
  have hδ : 0 < δ := lt_min (div_pos (lt_min hε₀ hε₁) (by positivity)) (by positivity)
  refine ⟨Z, hZ, hχc.smul_right, (tsupport_smul_subset_left _ _).trans hχU,
    fun z hz ↦ by simp [Z, hΨ' (ℓ z) hz], δ, hδ, fun w z hw hz ↦ ?_⟩
  -- The time coordinate of `z` is less than `σ / 6` in absolute value, and the trajectory segment
  -- of the shift field from `z` stays within `min ε₀ ε₁` of the axis.
  have hℓz : |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := by simpa using ℓ.le_opNorm z
  have hzσ : ‖z‖ * (‖ℓ‖ + 1) < σ / 6 :=
    (lt_div_iff₀ (by positivity)).1 (hz.trans_le (min_le_right _ _))
  obtain ⟨hℓz₁, hℓz₂⟩ : -(σ / 6) < ℓ z ∧ ℓ z < σ / 6 :=
    abs_lt.1 (by nlinarith [norm_nonneg ℓ, norm_nonneg z])
  have hnear (τ : ℝ) : dist (transverseShift u ℓ Ψ w τ z) (τ • u) < min ε₀ ε₁ := by
    refine (dist_transverseShift_smul_le hΨb w τ z).trans_lt ?_
    calc ‖z‖ + 2 * ‖P‖ * ‖w‖ < (1 + 2 * ‖P‖) * δ := by
          nlinarith [norm_nonneg P, mul_le_mul_of_nonneg_left hw.le (norm_nonneg P)]
      _ ≤ min ε₀ ε₁ := (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  -- Up to every time `τ ∈ [0, σ]` the field agrees with the shift field along the trajectory, so
  -- the trajectory is that of the shift field, which stays within `ε₀` of the axis, hence in `U`.
  have hτ (τ : ℝ) (hτσ : τ ∈ Icc 0 σ) :
      (τ, z) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) ∧
        flowOf (I := 𝓘(ℝ, E)) (fun x ↦ v x + Z x w) τ z = transverseShift u ℓ Ψ w τ z :=
    flowOf_eq_transverseShift_of_eqOn hu (hΨ.of_le (by simp))
      (contMDiff_vectorSpace_iff_contDiff.2 ((contMDiff_vectorSpace_iff_contDiff.1 hv).add
        ((hZ.clm_apply contDiff_const).of_le (by simp))))
      (hU.inter (isOpen_interior.union (isClosed_Icc.preimage ℓ.continuous).isOpen_compl))
      (eqOn_add_apply_transverseShiftField hvU hΨ' χ w) fun s hs ↦
        transverseShift_mem_inter_union hu h₀ ((thickening_subset_of_subset _ (image_mono
          (Icc_subset_Icc (by linarith) (by linarith)))).trans h₁) hnear
          (by rw [uIcc_of_le hτσ.1] at hs; exact ⟨hs.1, hs.2.trans hτσ.2⟩)
  have hσσ : σ ∈ Icc 0 σ := ⟨hσ.le, le_rfl⟩
  refine ⟨(hτ σ hσσ).1, fun τ hτ' ↦ ?_, (hτ σ hσσ).2.trans (transverseShift_eq_add_add w
    (hΨ₀ _ (by linarith)) (hΨ₁ _ (by linarith)))⟩
  rw [(hτ τ hτ').2]
  exact h₀ (mem_thickening_iff.2 ⟨τ • u, ⟨τ, hτ', rfl⟩, (hnear τ).trans_le (min_le_left _ _)⟩)

end Realization

end TauCeti
