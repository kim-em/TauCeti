/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Calibrated.Basic
public import TauCeti.Geometry.Calibrated.Immersion
public import TauCeti.Geometry.Calibrated.SpecialLagrangian
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Unitary
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized holomorphic volume forms and special Lagrangian calibrations

Let $`M` be a manifold with a smooth Riemannian metric $`g` and a smooth almost complex structure
$`J` preserving $`g`, for instance a Kähler manifold. A _normalized holomorphic volume form_ is a
smooth closed complex-valued $`n`-form $`\Omega` of type $`(n, 0)` for $`J` at every point, that is
complex-linear in each argument, $`\Omega_x(\ldots, J v, \ldots) = i \Omega_x(\ldots, v, \ldots)`,
which has modulus one on every unitary frame $`u` of a tangent space: $`u` is $`g`-orthonormal and
$`g(J u_i, u_j) = 0` for all $`i` and $`j` ({forward}`TauCeti.IsNormalizedHolomorphicVolumeForm`).
The predicate is meant for $`n` the complex dimension; for larger $`n` there are no unitary
$`n`-frames and the zero form qualifies. On flat $`\mathbb{C}^n` this is
$`dz_1 \land \cdots \land dz_n`. On a complex manifold a closed form of type $`(n, 0)` is
holomorphic, and when $`n` is the complex dimension the modulus condition is the pointwise form of
the normalization
$`\omega^n / n! = (-1)^{n(n-1)/2} (i/2)^n \, \Omega \land \operatorname{conj}(\Omega)` for the
Kähler form $`\omega` of $`g`.

The _special Lagrangian form_ of phase $`\theta` is the real $`n`-form
$`\operatorname{Re}(e^{-i\theta} \Omega)` ({forward}`TauCeti.specialLagrangianForm`). It is a
calibration ({forward}`TauCeti.isCalibration_specialLagrangianForm`). It is closed because $`\Omega`
is, and its comass is at most one at every point. Indeed, a complex-linear form has its comass
tested on unitary frames ({name}`ContinuousAlternatingMap.opNorm_le_iff_le_unitary`), so
$`\|\Omega_x\| \le 1`, and taking the real part of $`e^{-i\theta} \Omega_x` does not increase it.
The submanifolds it calibrates are the special Lagrangians of phase $`\theta`. Integrability of $`J`
and closedness of the Kähler form play no role.

On an orthonormal frame, $`\|\Omega_x v\| = 1` holds exactly when the frame is unitary
({forward}`TauCeti.IsNormalizedHolomorphicVolumeForm.norm_apply_eq_one_iff`), since a complex-linear
form stays strictly below any positive bound on its comass on orthonormal frames which are not
unitary ({name}`ContinuousAlternatingMap.norm_apply_lt_of_inner_ne_zero`). Hence an orthonormal
frame is calibrated by $`\operatorname{Re}(e^{-i\theta} \Omega)` exactly when it spans a Lagrangian
plane, $`\operatorname{Im}(e^{-i\theta} \Omega)` vanishes on it, and
$`\operatorname{Re}(e^{-i\theta} \Omega)` is positive on it. For an oriented immersion $`f` of an
$`n`-manifold with $`n > 0` this gives the *special Lagrangian equations*
({forward}`TauCeti.isCalibratedImmersion_specialLagrangianForm_iff`): $`f` is calibrated by
$`\operatorname{Re}(e^{-i\theta} \Omega)` exactly when $`f^* \omega = 0` for the Kähler form
$`\omega(u, w) = g(J u, w)`, $`f^* \operatorname{Im}(e^{-i\theta} \Omega) = 0`, and
$`f^* \operatorname{Re}(e^{-i\theta} \Omega)` is positive for the orientation. Combined with the
fundamental theorem of calibrations
({name (scope := "TauCeti.Geometry.Calibrated.FundamentalTheorem")}`TauCeti.immersionVolume_le_of_isCalibratedImmersion`)
and {forward}`TauCeti.isCalibration_specialLagrangianForm`, this shows that an immersion of a
compact oriented manifold satisfying these equations has Riemannian volume at most that of every
compact oriented competitor with the same periods.

## Main definitions

* {forward_lean}`TauCeti.IsNormalizedHolomorphicVolumeForm g J Ω`: $`\Omega` is a normalized
  holomorphic volume form for the metric $`g` and the almost complex structure $`J`.
* {forward_lean}`TauCeti.specialLagrangianForm Ω θ`: the real $`n`-form
  $`\operatorname{Re}(e^{-i\theta} \Omega)`.

## Main results

* {forward}`TauCeti.IsNormalizedHolomorphicVolumeForm.opNorm_le_one`: a normalized holomorphic
  volume form has comass at most one at every point.
* {forward}`TauCeti.isCalibration_specialLagrangianForm`: the special Lagrangian forms of a
  normalized holomorphic volume form are calibrations.
* {forward}`TauCeti.IsNormalizedHolomorphicVolumeForm.norm_apply_eq_one_iff`: on an orthonormal
  frame, a normalized holomorphic volume form has modulus one exactly when the frame is unitary.
* {forward}`TauCeti.IsNormalizedHolomorphicVolumeForm.specialLagrangianForm_apply_eq_one_iff`: the
  orthonormal frames calibrated by $`\operatorname{Re}(e^{-i\theta} \Omega)` are those spanning a
  Lagrangian plane on which $`\operatorname{Im}(e^{-i\theta} \Omega)` vanishes and
  $`\operatorname{Re}(e^{-i\theta} \Omega)` is positive.
* {forward}`TauCeti.isCalibratedImmersion_specialLagrangianForm_iff`: an oriented immersion is
  special Lagrangian of phase $`\theta` exactly when it satisfies the special Lagrangian equations.
* {forward}`TauCeti.IsSmoothForm.specialLagrangianForm`,
  {forward}`TauCeti.mextDeriv_specialLagrangianForm`: the special Lagrangian form inherits the
  regularity of $`\Omega`, and $`d` commutes with it.
* {forward}`TauCeti.specialLagrangianForm_add_pi`,
  {forward}`TauCeti.specialLagrangianForm_add_pi_div_two_apply`: shifting the phase by $`\pi`
  negates the form, and by $`\pi / 2` gives $`\operatorname{Im}(e^{-i\theta} \Omega)`;
  {forward}`TauCeti.specialLagrangianForm_add_two_pi`: the form is $`2\pi`-periodic in the phase.
* {forward}`TauCeti.isNormalizedHolomorphicVolumeForm_standardComplexVolume`: on flat
  $`\mathbb{C}^n`, $`dz_1 \land \cdots \land dz_n` is a normalized holomorphic volume form, and
  {forward}`TauCeti.specialLagrangianForm_const_standardComplexVolume` identifies its special
  Lagrangian forms with the constant forms
  {forward_lean}`TauCeti.standardSpecialLagrangianForm n θ`.

## References

* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. *148* (1982), 47–157,
  Theorem III.1.10 and Corollary III.1.11.
* R. C. McLean, _Deformations of calibrated submanifolds_, Comm. Anal. Geom. *6* (1998),
  705–747, Section 3.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### Special Lagrangian forms -/

/-- The special Lagrangian form $`\operatorname{Re}(e^{-i\theta} \Omega)` of phase {lean}`θ` of a
complex-valued form {lean}`Ω`. -/
def specialLagrangianForm (Ω : RoughForm I M ℂ n) (θ : ℝ) : RoughForm I M ℝ n :=
  RoughForm.mapCoeff (phaseRe θ) Ω

/-- The special Lagrangian form is {lean}`Ω` with its coefficients mapped by {lean}`phaseRe θ`. -/
theorem specialLagrangianForm_eq_mapCoeff (Ω : RoughForm I M ℂ n) (θ : ℝ) :
    specialLagrangianForm Ω θ = RoughForm.mapCoeff (phaseRe θ) Ω :=
  (rfl)

/-- Pointwise formula for {name}`specialLagrangianForm`:
$`\varphi_\theta(v) = \operatorname{Re}(e^{-i\theta} \Omega(v))`. -/
@[simp]
theorem specialLagrangianForm_apply (Ω : RoughForm I M ℂ n) (θ : ℝ) (x : M)
    (v : Fin n → TangentSpace I x) :
    specialLagrangianForm Ω θ x v = (Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v).re := by
  simp [specialLagrangianForm_eq_mapCoeff, RoughForm.mapCoeff_apply]

/-- The special Lagrangian form of a form of class $`C^r` is of class $`C^r`. -/
theorem IsSmoothForm.specialLagrangianForm [IsManifold I 1 M] {r : WithTop ℕ∞}
    {Ω : RoughForm I M ℂ n} (hΩ : IsSmoothForm I r Ω) (θ : ℝ) :
    IsSmoothForm I r (specialLagrangianForm Ω θ) := by
  rw [specialLagrangianForm_eq_mapCoeff]
  exact hΩ.mapCoeff _

/-- The exterior derivative of the special Lagrangian form of a $`C^1` form {lean}`Ω` is the special
Lagrangian form of $`d\Omega`. -/
theorem mextDeriv_specialLagrangianForm [IsManifold I 1 M] {Ω : RoughForm I M ℂ n}
    (hΩ : IsSmoothForm I 1 Ω) (θ : ℝ) :
    mextDeriv (specialLagrangianForm Ω θ) = specialLagrangianForm (mextDeriv Ω) θ := by
  rw [specialLagrangianForm_eq_mapCoeff, specialLagrangianForm_eq_mapCoeff,
    mextDeriv_mapCoeff _ hΩ]

/-- Shifting the phase by $`\pi` negates the special Lagrangian form: a special Lagrangian of phase
{lean}`θ` with the opposite orientation has phase $`\theta + \pi`. -/
@[simp]
theorem specialLagrangianForm_add_pi (Ω : RoughForm I M ℂ n) (θ : ℝ) :
    specialLagrangianForm Ω (θ + Real.pi) = -specialLagrangianForm Ω θ := by
  funext x
  ext v
  simp only [Pi.neg_apply, neg_apply, specialLagrangianForm_eq_mapCoeff, RoughForm.mapCoeff_apply,
    phaseRe_add_pi]

/-- The special Lagrangian form is $`2\pi`-periodic in the phase {lean}`θ`. -/
@[simp]
theorem specialLagrangianForm_add_two_pi (Ω : RoughForm I M ℂ n) (θ : ℝ) :
    specialLagrangianForm Ω (θ + 2 * Real.pi) = specialLagrangianForm Ω θ := by
  rw [specialLagrangianForm_eq_mapCoeff, phaseRe_add_two_pi, specialLagrangianForm_eq_mapCoeff]

/-- Shifting the phase by $`\pi / 2` turns the real part into the imaginary part:
$`\operatorname{Re}(e^{-i(\theta + \pi/2)} \Omega) = \operatorname{Im}(e^{-i\theta} \Omega)`. -/
theorem specialLagrangianForm_add_pi_div_two_apply (Ω : RoughForm I M ℂ n) (θ : ℝ) (x : M)
    (v : Fin n → TangentSpace I x) :
    specialLagrangianForm Ω (θ + Real.pi / 2) x v =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v).im := by
  rw [specialLagrangianForm_eq_mapCoeff, RoughForm.mapCoeff_apply, phaseRe_add_pi_div_two_apply]

/-! ### Normalized holomorphic volume forms -/

variable [IsManifold I ∞ M]

/-- A normalized holomorphic volume form for the smooth Riemannian metric {lean}`g` and the smooth
almost complex structure {lean}`J`: a smooth closed complex-valued {lean}`n`-form {lean}`Ω` of type
$`(n, 0)` for {lean}`J` at every point, that is complex-linear in each argument
($`\Omega_x(\ldots, J v, \ldots) = i \Omega_x(\ldots, v, \ldots)`), with $`\|\Omega_x u\| = 1` for
every unitary frame $`u`, that is every $`g_x`-orthonormal frame with $`g_x(J u_i, u_j) = 0` for all
$`i` and $`j`.

It is intended for {lean}`n` the complex dimension, where it is a volume form. Nothing ties
{lean}`n` to the dimension: for larger {lean}`n` there are no unitary {lean}`n`-frames and a form of
type $`(n, 0)` vanishes, so $`\Omega = 0` qualifies. -/
def IsNormalizedHolomorphicVolumeForm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (Ω : RoughForm I M ℂ n) : Prop :=
  IsSmoothForm I ∞ Ω ∧ mextDeriv Ω = 0 ∧
    (∀ x, (Ω x).IsOfType (J.toEndomorphism x) n 0) ∧
    ∀ x (u : Fin n → TangentSpace I x),
      (∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0) →
      (∀ i j, g.inner x (J x (u i)) (u j) = 0) → ‖Ω x u‖ = 1

/-- Unfolding characterization of {name}`IsNormalizedHolomorphicVolumeForm`. -/
theorem isNormalizedHolomorphicVolumeForm_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (Ω : RoughForm I M ℂ n) :
    IsNormalizedHolomorphicVolumeForm g J Ω ↔
      IsSmoothForm I ∞ Ω ∧ mextDeriv Ω = 0 ∧
        (∀ x, (Ω x).IsOfType (J.toEndomorphism x) n 0) ∧
        ∀ x (u : Fin n → TangentSpace I x),
          (∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0) →
          (∀ i j, g.inner x (J x (u i)) (u j) = 0) → ‖Ω x u‖ = 1 :=
  Iff.rfl

namespace IsNormalizedHolomorphicVolumeForm

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {J : SmoothAlmostComplexStructure I M} {Ω : RoughForm I M ℂ n}

/-- A normalized holomorphic volume form is smooth. -/
theorem isSmoothForm (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) : IsSmoothForm I ∞ Ω :=
  hΩ.1

/-- A normalized holomorphic volume form is closed. -/
theorem mextDeriv_eq_zero (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) : mextDeriv Ω = 0 :=
  hΩ.2.1

/-- A normalized holomorphic volume form has type $`(n, 0)` at every point. -/
theorem isOfType (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M) :
    (Ω x).IsOfType (J.toEndomorphism x) n 0 :=
  hΩ.2.2.1 x

/-- A normalized holomorphic volume form is complex-linear in each argument. -/
theorem apply_update_eq_I_smul (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M)
    (v : Fin n → TangentSpace I x) (i : Fin n) :
    Ω x (Function.update v i (J x (v i))) = Complex.I • Ω x v :=
  (hΩ.isOfType x).apply_update_eq_I_smul (J.apply_apply x) v i

/-- A normalized holomorphic volume form has modulus one on unitary frames. -/
theorem norm_apply_eq_one (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M)
    (u : Fin n → TangentSpace I x) (hu : ∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0)
    (huJ : ∀ i j, g.inner x (J x (u i)) (u j) = 0) : ‖Ω x u‖ = 1 :=
  hΩ.2.2.2 x u hu huJ

/-- With {lean}`g` installed as the bundle metric, the pointwise structure $`J_x` preserves the
inner product of $`T_x M` when {lean}`J` preserves {lean}`g`. -/
private theorem inner_almostComplexStructureAt_almostComplexStructureAt
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w) (x : M)
    (u w : TangentSpace I x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    inner ℝ (J.almostComplexStructureAt x u) (J.almostComplexStructureAt x w) = inner ℝ u w := by
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffRiemannianMetric.inner_riemannianBundle g] using hJ x u w

/-- With {lean}`g` installed as the bundle metric, a frame is $`J_x`-isotropic for the bundle inner
product exactly when $`g_x(J v_i, v_j) = 0` for all $`i` and $`j`. -/
private theorem forall_inner_almostComplexStructureAt_eq_zero_iff (x : M)
    (v : Fin n → TangentSpace I x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    (∀ i j, inner ℝ (J.almostComplexStructureAt x (v i)) (v j) = 0) ↔
      ∀ i j, g.inner x (J x (v i)) (v j) = 0 := by
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffRiemannianMetric.inner_riemannianBundle g]

/-- With {lean}`g` installed as the bundle metric, a frame is orthonormal for the bundle inner
product exactly when it is $`g_x`-orthonormal. -/
private theorem orthonormal_iff_forall_inner_eq_ite (x : M) (u : Fin n → TangentSpace I x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Orthonormal ℝ u ↔ ∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0 := by
  simp only [orthonormal_iff_ite, ContMDiffRiemannianMetric.inner_riemannianBundle g]

/-- A normalized holomorphic volume form is complex-linear in each argument for the pointwise
structure $`J_x`. -/
private theorem apply_update_almostComplexStructureAt
    (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M) (v : Fin n → TangentSpace I x)
    (i : Fin n) :
    Ω x (Function.update v i (J.almostComplexStructureAt x (v i))) = Complex.I • Ω x v := by
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    hΩ.apply_update_eq_I_smul x v i

/-- *A normalized holomorphic volume form has comass at most one.* With {lean}`g` installed as the
Riemannian bundle metric and {lean}`J` preserving it, $`\|\Omega_x\| \le 1` at every point: by
complex linearity the comass is tested on unitary frames, where {lean}`Ω` has modulus one. -/
theorem opNorm_le_one (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω)
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w) (x : M) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    ‖Ω x‖ ≤ 1 := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  refine (ContinuousAlternatingMap.opNorm_le_iff_le_unitary
    (inner_almostComplexStructureAt_almostComplexStructureAt hJ x)
    (hΩ.apply_update_almostComplexStructureAt x) zero_le_one).2 fun u hu huJ ↦ ?_
  exact (hΩ.norm_apply_eq_one x u ((orthonormal_iff_forall_inner_eq_ite x u).1 hu)
    ((forall_inner_almostComplexStructureAt_eq_zero_iff x u).1 huJ)).le

/-- On a $`g_x`-orthonormal frame {lean}`v`, a normalized holomorphic volume form has modulus one
exactly when {lean}`v` is unitary, $`g_x(J v_i, v_j) = 0` for all $`i` and $`j`. Together with
{name}`opNorm_le_one`, its modulus is therefore less than one on the other orthonormal frames. -/
theorem norm_apply_eq_one_iff (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω)
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w) (x : M)
    {v : Fin n → TangentSpace I x} (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    ‖Ω x v‖ = 1 ↔ ∀ i j, g.inner x (J x (v i)) (v j) = 0 := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [← forall_inner_almostComplexStructureAt_eq_zero_iff x v]
  exact ContinuousAlternatingMap.norm_apply_eq_iff_forall_inner_eq_zero
    (inner_almostComplexStructureAt_almostComplexStructureAt hJ x)
    (hΩ.apply_update_almostComplexStructureAt x) one_pos
    (fun u hu huJ ↦ hΩ.norm_apply_eq_one x u ((orthonormal_iff_forall_inner_eq_ite x u).1 hu)
      ((forall_inner_almostComplexStructureAt_eq_zero_iff x u).1 huJ))
    ((orthonormal_iff_forall_inner_eq_ite x v).2 hv)

/-- *Special Lagrangian frames.* A $`g_x`-orthonormal frame {lean}`v` of $`T_x M` is calibrated by
the special Lagrangian form $`\operatorname{Re}(e^{-i\theta} \Omega)` exactly when it spans a
Lagrangian plane, $`g_x(J v_i, v_j) = 0` for all $`i` and $`j`, the imaginary part
$`\operatorname{Im}(e^{-i\theta} \Omega(v))`, which is the special Lagrangian form of phase
$`\theta + \pi / 2`, vanishes, and the real part $`\operatorname{Re}(e^{-i\theta} \Omega(v))` is
positive (Harvey–Lawson 1982, Corollary III.1.11). -/
theorem specialLagrangianForm_apply_eq_one_iff (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω)
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w) (θ : ℝ)
    (x : M) {v : Fin n → TangentSpace I x}
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    specialLagrangianForm Ω θ x v = 1 ↔
      (∀ i j, g.inner x (J x (v i)) (v j) = 0) ∧
        specialLagrangianForm Ω (θ + Real.pi / 2) x v = 0 ∧ 0 < specialLagrangianForm Ω θ x v := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hle : ‖Ω x v‖ ≤ 1 :=
    (ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal zero_le_one).1 (hΩ.opNorm_le_one hJ x)
      v ((orthonormal_iff_forall_inner_eq_ite x v).2 hv)
  rw [specialLagrangianForm_add_pi_div_two_apply, specialLagrangianForm_apply,
    ← hΩ.norm_apply_eq_one_iff hJ x hv]
  -- `z = e^(-iθ) Ω v` has the modulus of `Ω v`, at most one.
  set z := Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v
  have hz : ‖z‖ = ‖Ω x v‖ := by simp [z, Complex.norm_exp]
  rw [← hz]
  refine ⟨fun h ↦ ?_, fun ⟨h1, him, hre⟩ ↦ ?_⟩
  · have h1 : ‖z‖ = 1 := le_antisymm (hz ▸ hle) (h ▸ Complex.re_le_norm z)
    exact ⟨h1, Complex.abs_re_eq_norm.1 (by rw [h, h1, abs_one]), h ▸ one_pos⟩
  · rw [← h1, ← Complex.abs_re_eq_norm.2 him, abs_of_pos hre]

end IsNormalizedHolomorphicVolumeForm

/-- *Special Lagrangian calibrations.* For a smooth almost complex structure {lean}`J` preserving
the metric {lean}`g` and a normalized holomorphic volume form {lean}`Ω`, the special Lagrangian form
$`\operatorname{Re}(e^{-i\theta} \Omega)` is a calibration for every phase {lean}`θ`. -/
theorem isCalibration_specialLagrangianForm
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {J : SmoothAlmostComplexStructure I M} {Ω : RoughForm I M ℂ n}
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w)
    (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (θ : ℝ) :
    IsCalibration g (specialLagrangianForm Ω θ) := by
  refine (isCalibration_iff_opNorm_le_one g _).2
    ⟨hΩ.isSmoothForm.specialLagrangianForm θ, ?_, fun x ↦ ?_⟩
  · rw [mextDeriv_specialLagrangianForm (hΩ.isSmoothForm.of_le (by simp)), hΩ.mextDeriv_eq_zero,
      specialLagrangianForm_eq_mapCoeff, RoughForm.mapCoeff_zero]
  · let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    refine (specialLagrangianForm Ω θ x).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [Real.norm_eq_abs, one_mul, specialLagrangianForm_eq_mapCoeff, RoughForm.mapCoeff_apply]
    calc |phaseRe θ (Ω x v)| ≤ ‖Ω x v‖ := abs_phaseRe_apply_le_norm θ (Ω x v)
      _ ≤ ‖Ω x‖ * ∏ i, ‖v i‖ := (Ω x).le_opNorm v
      _ ≤ ∏ i, ‖v i‖ := mul_le_of_le_one_left (by positivity) (hΩ.opNorm_le_one hJ x)

/-! ### Special Lagrangian immersions -/

section Immersion

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]

/-- *The special Lagrangian equations.* Let {lean}`J` be a smooth almost complex structure
preserving the metric {lean}`g` and {lean}`Ω` a normalized holomorphic volume form of positive
degree {lean}`n`. An oriented immersion {lean}`f` of an {lean}`n`-manifold is calibrated by the
special Lagrangian form $`\operatorname{Re}(e^{-i\theta} \Omega)`, that is, it is special Lagrangian
of phase {lean}`θ`, exactly when

* it is Lagrangian: the Kähler form $`\omega(u, w) = g(J u, w)` pulls back to zero,
  $`g(J \, df(u), df(w)) = 0` for all tangent vectors $`u` and $`w`;
* $`f^* \operatorname{Im}(e^{-i\theta} \Omega) = 0`, where $`\operatorname{Im}(e^{-i\theta} \Omega)`
  is the special Lagrangian form of phase $`\theta + \pi / 2`;
* $`f^* \operatorname{Re}(e^{-i\theta} \Omega)` is positive on every positively oriented tangent
  basis.

(Harvey–Lawson 1982, Corollary III.1.11; McLean 1998, Proposition 3.2.) -/
theorem isCalibratedImmersion_specialLagrangianForm_iff [NeZero n]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {J : SmoothAlmostComplexStructure I M} {Ω : RoughForm I M ℂ n}
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w)
    (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (θ : ℝ) {f : N → M}
    (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin n)) :
    IsCalibratedImmersion g (specialLagrangianForm Ω θ) f hf hinj o ↔
      (∀ x (u w : TangentSpace I' x),
        g.inner (f x) (J (f x) (mfderiv I' I f x u)) (mfderiv I' I f x w) = 0) ∧
      mpullback I' I f (specialLagrangianForm Ω (θ + Real.pi / 2)) = 0 ∧
      ∀ x (c : Module.Basis (Fin n) ℝ (TangentSpace I' x)), c.orientation = o.orientationAt x →
        0 < specialLagrangianForm Ω θ (f x) (mfderiv I' I f x ∘ c) := by
  constructor
  · intro h
    choose b hb horth hval using
      (isCalibratedImmersion_iff_exists_orthonormal_basis g _ f hf hinj o).1 h
    have hframe (x : N) :=
      (hΩ.specialLagrangianForm_apply_eq_one_iff hJ θ (f x) (horth x)).1 (hval x)
    -- A top-degree form on `T_x N` is its value on the basis `b x` times a determinant.
    have hdet {φ : RoughForm I M ℝ n} (x : N) (c : Fin n → TangentSpace I' x) :
        φ (f x) (fun i ↦ mfderiv I' I f x (c i)) =
          (b x).det c * φ (f x) (fun i ↦ mfderiv I' I f x (b x i)) := by
      simpa only [mpullback_apply] using
        ContinuousAlternatingMap.apply_eq_det_mul (mpullback I' I f φ x) (b x) c
    refine ⟨fun x u w ↦ ?_, ?_, fun x c hc ↦ ?_⟩
    · rw [← (b x).sum_repr u, ← (b x).sum_repr w]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, (hframe x).1, smul_zero,
        Finset.sum_const_zero]
    · funext x
      ext c
      simp [mpullback_apply, hdet x c, (hframe x).2.1]
    · have hval' := hval x
      rw [Function.comp_def] at hval' ⊢
      rw [hdet x c, hval', mul_one]
      exact (Module.Basis.orientation_eq_iff_det_pos _ _).1 ((hb x).trans hc.symm)
  · rintro ⟨hlag, him, hpos⟩
    refine (isCalibratedImmersion_iff_forall_orthonormal_basis g _ f hf hinj o).2
      fun x b hb horth ↦ (hΩ.specialLagrangianForm_apply_eq_one_iff hJ θ (f x) horth).2
        ⟨fun i j ↦ hlag x (b i) (b j), ?_, hpos x b hb⟩
    simpa [mpullback_apply] using congrArg (fun φ : RoughForm I' N ℝ n ↦ φ x b) him

end Immersion

/-! ### Flat complex space -/

section Flat

variable (n : ℕ)

/-- *$`dz_1 \land \cdots \land dz_n` is a normalized holomorphic volume form on flat
$`\mathbb{C}^n`*: the constant form {lean}`standardComplexVolume n`, for any smooth metric equal to
the Euclidean inner product at every point and the almost complex structure of multiplication by
$`i`. -/
theorem isNormalizedHolomorphicVolumeForm_standardComplexVolume
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ (EuclideanSpace ℂ (Fin n))
      (fun x : EuclideanSpace ℂ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x)}
    (hg : ∀ x (u w : EuclideanSpace ℂ (Fin n)), g.inner x u w = inner ℝ u w) :
    IsNormalizedHolomorphicVolumeForm g
      (SmoothAlmostComplexStructure.ofComplexManifold (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)))
      (SmoothForm.const (standardComplexVolume n)).val := by
  refine ⟨(SmoothForm.const _).isSmoothForm,
    (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const _), fun x ↦ ?_,
    fun x u hu huJ ↦ ?_⟩
  · rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    refine ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul fun v i ↦ ?_
    simp only [SmoothForm.const_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ), smul_eq_mul]
    exact (standardComplexVolume_update_smul n v i Complex.I (v i)).trans
      (congrArg (fun w ↦ Complex.I * standardComplexVolume n w) (Function.update_eq_self i v))
  · let u' : Fin n → EuclideanSpace ℂ (Fin n) := u
    have hu' : Orthonormal ℝ u' := orthonormal_iff_ite.2 fun i j ↦ (hg x _ _).symm.trans (hu i j)
    have huc : Orthonormal ℂ u' := hu'.complex_iff_forall_real_inner_I_smul_eq_zero.2 fun i j ↦ by
      -- State the lemma at the model space `ℂⁿ`, so that `I • u i` is a scalar multiple there.
      have h := huJ i j
      rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := EuclideanSpace ℂ (Fin n)) x
        (u i)] at h
      exact (hg x _ _).symm.trans h
    simpa [SmoothForm.const_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)] using
      (norm_standardComplexVolume_apply_eq_one_iff_orthonormal_complex n
        fun i ↦ (hu'.1 i).le).2 huc

/-- On flat $`\mathbb{C}^n` the special Lagrangian forms of $`dz_1 \land \cdots \land dz_n` are the
constant forms {lean}`standardSpecialLagrangianForm n θ`. -/
theorem specialLagrangianForm_const_standardComplexVolume (θ : ℝ) :
    specialLagrangianForm (SmoothForm.const (standardComplexVolume n)).val θ =
      (SmoothForm.const (standardSpecialLagrangianForm n θ)).val := by
  funext x
  ext v
  simp [SmoothForm.const_apply, standardSpecialLagrangianForm_apply]

end Flat

end TauCeti
