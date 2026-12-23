/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane-wave derivatives and Laplacian eigenvalues

A plane wave on a real inner product space $`F` is a function $`x \mapsto g(\langle w, x\rangle)` of
one linear coordinate, constant on the hyperplanes orthogonal to $`w`. Its derivative is
$`v \mapsto \langle w, v\rangle \cdot g'(\langle w, x\rangle)` for every $`g`: when $`w \ne 0`, the
map $`x \mapsto \langle w, x\rangle` has a continuous linear right inverse, so the plane wave is
differentiable at $`x` exactly when $`g` is differentiable at $`\langle w, x\rangle`. Its second
derivative is $`g''(\langle w, x\rangle) \langle w, v\rangle \langle w, v'\rangle`, and on a
finite-dimensional space its Laplacian is $`\|w\|^2 \cdot g''(\langle w, x\rangle)`, again for every
$`g`, with values in any real normed space. For $`g = \cos` and $`g = \sin` these are the Fourier
modes $`\cos \langle w, x\rangle` and $`\sin \langle w, x\rangle`, satisfying
$`\Delta f = -\|w\|^2 f`. The cosine mode is an eigenfunction of $`-\Delta` with eigenvalue
$`\|w\|^2`, so $`\Delta^r` multiplies it by $`(-\|w\|^2)^r`; the sine mode is one when $`w \ne 0`.
Each derivative of the cosine mode brings out one factor $`\langle w, \cdot\rangle` and a derivative
of $`\cos`, bounded by $`1`, so its $`m`-th derivative has norm at most $`\|w\|^m`. The hyperbolic
mode $`\cosh \langle w, x - x_0\rangle` is an eigenfunction of $`\Delta` with eigenvalue $`\|w\|^2`.

Adapted from Giada Franz's formalization in
[ForTauCeti/Analysis/Fourier/Torus/PlaneWave.lean](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/master/ForTauCeti/Analysis/Fourier/Torus/PlaneWave.lean).

## Main results

* {forward}`HasDerivAt.hasFDerivAt_comp_inner`, {forward}`TauCeti.fderiv_comp_inner`: the derivative
  of a plane wave.
* {forward}`TauCeti.hasFDerivAt_sin_inner_smul_add_cos_inner_smul` and
  {forward}`TauCeti.laplacian_sin_inner_smul_add_cos_inner_smul`: the derivative and the Laplacian
  of the vector-valued mode
  $`x \mapsto \sin \langle w, x\rangle \cdot a + \cos \langle w, x\rangle \cdot b`.
* {forward}`TauCeti.iteratedFDeriv_two_comp_inner`: the second derivative of a plane wave.
* {forward}`TauCeti.iteratedFDeriv_two_inner_sq_apply`,
  {forward}`TauCeti.iteratedFDeriv_two_inner_sq_eq`: the second derivative of
  $`\langle w, \cdot\rangle^2` is the constant
  $`(v, v') \mapsto 2 \langle w, v\rangle \langle w, v'\rangle`.
* {forward}`TauCeti.norm_iteratedFDeriv_cos_inner_le`:
  $`\|D^m \cos \langle w, \cdot\rangle\| \le \|w\|^m`.
* {forward}`TauCeti.laplacian_comp_inner`: the Laplacian of a plane wave
  $`x \mapsto g(\langle w, x\rangle)` is $`\|w\|^2 \cdot g''`;
  {forward}`TauCeti.laplacian_comp_inner_sub` is its shifted form
  $`x \mapsto g(\langle w, x - x_0\rangle)`.
* {forward}`TauCeti.laplacian_cos_inner`, {forward}`TauCeti.laplacian_sin_inner`: the Laplacian
  identities for the Fourier modes, with the sine eigenfunction interpretation requiring $`w \ne 0`.
* {forward}`TauCeti.iterate_laplacian_cos_inner`:
  $`\Delta^{r} \cos \langle w, \cdot\rangle = (-\|w\|^2)^r \cdot \cos \langle w, \cdot\rangle`.
* {forward}`TauCeti.laplacian_cosh_inner_sub`: the shifted hyperbolic mode is an eigenfunction of
  $`\Delta`.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- If {lean}`g` has derivative {lean}`g'` at {lean}`⟪w, y⟫_ℝ`, the plane wave
{lean}`fun z ↦ g ⟪w, z⟫_ℝ` has derivative {lean}`fun v ↦ ⟪w, v⟫_ℝ • g'` at {lean}`y`. -/
theorem _root_.HasDerivAt.hasFDerivAt_comp_inner {g : ℝ → G} {g' : G} {w y : F}
    (hg : HasDerivAt g g' ⟪w, y⟫_ℝ) :
    HasFDerivAt (fun z ↦ g ⟪w, z⟫_ℝ) ((innerSL ℝ w).smulRight g') y := by
  refine (hg.hasFDerivAt.comp y (innerSL ℝ w).hasFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- The derivative of a plane wave {lean}`fun z ↦ g ⟪w, z⟫_ℝ` is
$`v \mapsto \langle w, v\rangle \cdot g'(\langle w, y\rangle)`, with no differentiability hypothesis
on {lean}`g`. -/
theorem fderiv_comp_inner (g : ℝ → G) (w y : F) :
    fderiv ℝ (fun z ↦ g ⟪w, z⟫_ℝ) y = (innerSL ℝ w).smulRight (deriv g ⟪w, y⟫_ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · ext v
    simp
  -- `t ↦ t • w / ‖w‖²` is a continuous linear right inverse of `z ↦ ⟪w, z⟫`.
  have hs : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℝ ((‖w‖ ^ 2)⁻¹ • w))
      (innerSL ℝ w) := fun t ↦ by
    simp [hw]
  have h := (innerSL ℝ w).fderiv_comp_right_of_rightInverse _ hs g y
  simp only [Function.comp_def, coe_innerSL_apply] at h
  ext v
  simp [h, fderiv_eq_smul_deriv]

/-- The profile $`s \mapsto \sin s \cdot a + \cos s \cdot b` has derivative
$`\sin s \cdot -b + \cos s \cdot a`, the profile with coefficients $`(-b, a)`. -/
theorem hasDerivAt_sin_smul_add_cos_smul (a b : G) (s : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t • a + Real.cos t • b) (Real.sin s • -b + Real.cos s • a) s := by
  refine (((Real.hasDerivAt_sin s).smul_const a).fun_add
    ((Real.hasDerivAt_cos s).smul_const b)).congr_deriv ?_
  module

/-- The derivative of the vector-valued mode
{lean}`fun y ↦ Real.sin ⟪w, y⟫_ℝ • a + Real.cos ⟪w, y⟫_ℝ • b` at {lean}`x` is
{lean}`fun v ↦ ⟪w, v⟫_ℝ • (Real.sin ⟪w, x⟫_ℝ • -b + Real.cos ⟪w, x⟫_ℝ • a)`. -/
theorem hasFDerivAt_sin_inner_smul_add_cos_inner_smul (a b : G) (w x : F) :
    HasFDerivAt (fun y ↦ Real.sin ⟪w, y⟫_ℝ • a + Real.cos ⟪w, y⟫_ℝ • b)
      ((innerSL ℝ w).smulRight (Real.sin ⟪w, x⟫_ℝ • -b + Real.cos ⟪w, x⟫_ℝ • a)) x :=
  (hasDerivAt_sin_smul_add_cos_smul a b _).hasFDerivAt_comp_inner

/-- The vector-valued mode {lean}`fun y ↦ Real.sin ⟪w, y⟫_ℝ • a + Real.cos ⟪w, y⟫_ℝ • b` is smooth.
-/
theorem contDiff_sin_inner_smul_add_cos_inner_smul (a b : G) (w : F) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y ↦ Real.sin ⟪w, y⟫_ℝ • a + Real.cos ⟪w, y⟫_ℝ • b) :=
  ((Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)).comp
    (innerSL ℝ w).contDiff

/-- The second derivative of the plane wave $`x \mapsto g(\langle w, x\rangle)` is
$`g''(\langle w, x\rangle) \langle w, v\rangle \langle w, v'\rangle`. -/
theorem iteratedFDeriv_two_comp_inner {g : ℝ → ℝ} (w x : F)
    (hg : ContDiffAt ℝ 2 g ⟪w, x⟫_ℝ) (v v' : F) :
    iteratedFDeriv ℝ 2 (fun y ↦ g ⟪w, y⟫_ℝ) x ![v, v'] =
      iteratedDeriv 2 g ⟪w, x⟫_ℝ * ⟪w, v⟫_ℝ * ⟪w, v'⟫_ℝ := by
  obtain ⟨s, hs, hgs⟩ := hg.contDiffOn le_rfl (by norm_num)
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have h := (innerSL ℝ w).iteratedFDerivWithin_comp_right (hgs.mono hus)
    hu.uniqueDiffOn (hu.preimage (innerSL ℝ w).continuous).uniqueDiffOn hxu (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ (hu.preimage (innerSL ℝ w).continuous) hxu] at h
  simp only [innerSL_apply_apply] at h
  rw [iteratedFDerivWithin_of_isOpen _ hu hxu] at h
  have hcomp : (fun y ↦ g ⟪w, y⟫_ℝ) = g ∘ innerSL ℝ w := by
    simp only [Function.comp_def, innerSL_apply_apply]
  rw [hcomp, h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [innerSL_apply_apply, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring

/-- The second derivative of the squared linear form $`\langle w, \cdot\rangle^2` is
$`(v, v') \mapsto 2 \langle w, v\rangle \langle w, v'\rangle` at every point. -/
@[simp]
theorem iteratedFDeriv_two_inner_sq_apply (w x : F) (m : Fin 2 → F) :
    iteratedFDeriv ℝ 2 (fun y ↦ ⟪w, y⟫_ℝ ^ 2) x m = 2 * ⟪w, m 0⟫_ℝ * ⟪w, m 1⟫_ℝ := by
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  have hg : ContDiff ℝ 2 fun t : ℝ ↦ t ^ 2 := contDiff_id.pow 2
  conv_lhs => rw [hm, iteratedFDeriv_two_comp_inner (g := fun t ↦ t ^ 2) w x hg.contDiffAt]
  simp

/-- The second derivative of the squared linear form $`\langle w, \cdot\rangle^2` is the same at
every point. -/
theorem iteratedFDeriv_two_inner_sq_eq (w x y : F) :
    iteratedFDeriv ℝ 2 (fun z ↦ ⟪w, z⟫_ℝ ^ 2) x = iteratedFDeriv ℝ 2 (fun z ↦ ⟪w, z⟫_ℝ ^ 2) y := by
  ext m
  simp

/-- The cosine mode {lean}`fun y ↦ Real.cos ⟪w, y⟫_ℝ` is $`\cos` composed with the linear form
$`\langle w, \cdot\rangle`. -/
private theorem cos_inner_eq_comp (w : F) :
    (fun y ↦ Real.cos ⟪w, y⟫_ℝ) = Real.cos ∘ innerSL ℝ w :=
  funext fun y ↦ by rw [Function.comp_apply, innerSL_apply_apply]

/-- The {lean}`m`-th derivative of the cosine mode {lean}`fun y ↦ Real.cos ⟪w, y⟫_ℝ` has norm at
most $`\|w\|^m`. -/
theorem norm_iteratedFDeriv_cos_inner_le (w x : F) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y ↦ Real.cos ⟪w, y⟫_ℝ) x‖ ≤ ‖w‖ ^ m := by
  rw [cos_inner_eq_comp]
  refine ((innerSL ℝ w).norm_iteratedFDeriv_comp_right_le Real.contDiff_cos x (i := m)
    le_rfl).trans ?_
  rw [innerSL_apply_norm]
  have hcos : ‖iteratedFDeriv ℝ m Real.cos (innerSL ℝ w x)‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one m _
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) m) hcos

variable [FiniteDimensional ℝ F]

/-- *The Laplacian of a plane wave.* For a vector {lean}`w` and a function $`g : \mathbb{R} \to G`,
the function {lean}`fun z ↦ g ⟪w, z⟫_ℝ`, constant on the hyperplanes orthogonal to {lean}`w`, has
Laplacian $`\|w\|^2 g''(\langle w, y\rangle)` at {lean}`y`, with no differentiability hypothesis on
{lean}`g`. -/
theorem laplacian_comp_inner (g : ℝ → G) (w y : F) :
    Δ (fun z ↦ g ⟪w, z⟫_ℝ) y = ‖w‖ ^ 2 • deriv (deriv g) ⟪w, y⟫_ℝ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  set Ψ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ F G (innerSL ℝ w)
  have hD : fderiv ℝ (fun z ↦ g ⟪w, z⟫_ℝ) = fun z ↦ Ψ (deriv g ⟪w, z⟫_ℝ) := by
    funext z
    rw [fderiv_comp_inner, ContinuousLinearMap.smulRightL_apply_apply]
  -- `Ψ` has the left inverse given by evaluation at `w / ‖w‖²`, so it commutes with `fderiv`.
  have hΨ : Function.LeftInverse (ContinuousLinearMap.apply ℝ G ((‖w‖ ^ 2)⁻¹ • w)) Ψ :=
    fun a ↦ by simp [Ψ, hw]
  have hD2 := Ψ.fderiv_comp_left_of_leftInverse _ hΨ (fun z ↦ deriv g ⟪w, z⟫_ℝ) y
  rw [Function.comp_def] at hD2
  rw [laplacian_eq_traceL, ContinuousLinearMap.traceL_apply, hD, hD2, fderiv_comp_inner]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Ψ, ContinuousLinearMap.smulRightL_apply_apply,
    smul_smul, ← Finset.sum_smul]
  rw [← (stdOrthonormalBasis ℝ F).sum_sq_inner_left w]
  simp_rw [sq]

/-- *The Laplacian of a shifted plane wave.* For vectors {lean}`w` and {lean}`x` and a function
$`g : \mathbb{R} \to G`, the function {lean}`fun z ↦ g ⟪w, z - x⟫_ℝ` has Laplacian
$`\|w\|^2 g''(\langle w, y - x\rangle)` at {lean}`y`. -/
theorem laplacian_comp_inner_sub (g : ℝ → G) (w x y : F) :
    Δ (fun z ↦ g ⟪w, z - x⟫_ℝ) y = ‖w‖ ^ 2 • deriv (deriv g) ⟪w, y - x⟫_ℝ := by
  have h := congrFun (laplacian_comp_add_right (fun z ↦ g ⟪w, z⟫_ℝ) (-x)) y
  simp only [← sub_eq_add_neg] at h
  rw [h, laplacian_comp_inner]

/-- The cosine mode {lean}`fun y ↦ Real.cos ⟪w, y⟫_ℝ` is an eigenfunction of $`-\Delta` with
eigenvalue $`\|w\|^2`. -/
theorem laplacian_cos_inner (w x : F) :
    Δ (fun y ↦ Real.cos ⟪w, y⟫_ℝ) x = -‖w‖ ^ 2 * Real.cos ⟪w, x⟫_ℝ := by
  simp [laplacian_comp_inner, Real.deriv_cos']

/-- *The iterated Laplacians of the cosine mode.* For $`w \in F` and $`r : \mathbb{N}`,
{lean}`Δ^[r] (fun y ↦ Real.cos ⟪w, y⟫_ℝ) = (-‖w‖ ^ 2) ^ r • fun y ↦ Real.cos ⟪w, y⟫_ℝ`. -/
theorem iterate_laplacian_cos_inner (w : F) (r : ℕ) :
    Δ^[r] (fun y ↦ Real.cos ⟪w, y⟫_ℝ) = (-‖w‖ ^ 2) ^ r • fun y ↦ Real.cos ⟪w, y⟫_ℝ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [laplacian_smul _ (by rw [cos_inner_eq_comp]; fun_prop), Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, laplacian_cos_inner]
    ring

/-- The sine mode satisfies
$`\Delta (\sin \langle w, \cdot\rangle) = -\|w\|^2 \sin \langle w, \cdot\rangle`. When $`w \ne 0`,
it is an eigenfunction of $`-\Delta` with eigenvalue $`\|w\|^2`. -/
theorem laplacian_sin_inner (w x : F) :
    Δ (fun y ↦ Real.sin ⟪w, y⟫_ℝ) x = -‖w‖ ^ 2 * Real.sin ⟪w, x⟫_ℝ := by
  simp [laplacian_comp_inner, Real.deriv_cos']

/-- The vector-valued mode
$`f(y) = \sin \langle w, y\rangle \cdot a + \cos \langle w, y\rangle \cdot b` satisfies
$`\Delta f = -\|w\|^2 \cdot f`. -/
theorem laplacian_sin_inner_smul_add_cos_inner_smul (a b : G) (w x : F) :
    Δ (fun y ↦ Real.sin ⟪w, y⟫_ℝ • a + Real.cos ⟪w, y⟫_ℝ • b) x =
      -‖w‖ ^ 2 • (Real.sin ⟪w, x⟫_ℝ • a + Real.cos ⟪w, x⟫_ℝ • b) := by
  have hd (a b : G) : deriv (fun s ↦ Real.sin s • a + Real.cos s • b) =
      fun s ↦ Real.sin s • -b + Real.cos s • a :=
    funext fun s ↦ (hasDerivAt_sin_smul_add_cos_smul a b s).deriv
  rw [laplacian_comp_inner (fun s ↦ Real.sin s • a + Real.cos s • b), hd, hd]
  module

/-- The shifted hyperbolic mode {lean}`fun z ↦ Real.cosh ⟪w, z - x⟫_ℝ` is an eigenfunction of
$`\Delta` with eigenvalue $`\|w\|^2`. -/
theorem laplacian_cosh_inner_sub (w x y : F) :
    Δ (fun z ↦ Real.cosh ⟪w, z - x⟫_ℝ) y = ‖w‖ ^ 2 * Real.cosh ⟪w, y - x⟫_ℝ := by
  simp [laplacian_comp_inner_sub]

end TauCeti
