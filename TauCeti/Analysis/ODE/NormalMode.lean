/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal-mode solutions of $`u'' = A u`

Let $`A` be a bounded linear operator on a real normed space $`E`, for instance the linearized force
operator of a system of springs divided by the masses. A _normal mode_ of the equation $`u'' = A u`
is an eigenvector $`x` of $`A` for an eigenvalue $`-\omega^2`, $`\omega \ge 0`; along such a vector
the equation decouples into the scalar oscillator $`f'' = -\omega^2 f`. The motion with initial
position $`x` and initial velocity $`y`, both in this eigenspace, is

$`\operatorname{normalModeMotion}(\omega, x, y, t) = \cos(\omega t) \cdot x + (t \operatorname{sinc}(\omega t)) \cdot y`,

which is $`\cos(\omega(t)) \cdot x + (\sin(\omega(t)) / \omega) \cdot y` when $`\omega \ne 0` and
the uniform motion $`x + t \cdot y` when $`\omega = 0`, so that zero modes need no separate
treatment.

The solutions of $`u'' = A u` are determined by their initial position and velocity
({forward}`TauCeti.eq_of_hasDerivAt_of_hasDerivAt_apply`), since the equation is the first-order
linear system $`(u, u')' = (u', A u)` on $`E \times E`. Consequently, if the initial data are sums
of eigenvectors, the solution is the corresponding superposition of normal-mode motions
({forward}`TauCeti.eq_sum_normalModeMotion`), with angular frequencies $`\omega`.

## Main definitions

* $`\operatorname{normalModeMotion}(\omega, x, y)`: the motion
  $`t \mapsto \cos(\omega t) \cdot x + (t \operatorname{sinc}(\omega t)) \cdot y`.

## Main results

* {forward}`TauCeti.hasDerivAt_normalModeMotion`: the velocity of
  $`\operatorname{normalModeMotion}(\omega, x, y)` is
  $`\operatorname{normalModeMotion}(\omega, y, -\omega^2 \cdot x)`.
* {forward}`TauCeti.hasDerivAt_normalModeMotion_of_apply_eq`: for eigenvectors $`x`, $`y` of $`A`
  with eigenvalue $`-\omega^2`, the acceleration of $`\operatorname{normalModeMotion}(\omega, x, y)`
  is $`A` applied to it.
* {forward}`TauCeti.eq_of_hasDerivAt_of_hasDerivAt_apply`: uniqueness for $`u'' = A u`.
* {forward}`TauCeti.eq_sum_normalModeMotion`: the solution with initial data a sum of eigenvectors
  is the superposition of the normal-mode motions.

## References

* H. Goldstein, C. Poole, J. Safko, _Classical Mechanics_, 3rd ed., Addison-Wesley, 2002,
  Section 6.2.
-/

public section

namespace TauCeti

open Real

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *normal-mode motion* of angular frequency {lean}`ω` with initial position {lean}`x` and
initial velocity {lean}`y`:
$`t \mapsto \cos(\omega t) \cdot x + (t \operatorname{sinc}(\omega t)) \cdot y`. For $`\omega \ne 0`
this is $`\cos(\omega(t)) \cdot x + (\sin(\omega(t)) / \omega) \cdot y`
({forward}`TauCeti.normalModeMotion_of_ne_zero`), and for $`\omega = 0` it is the uniform motion
$`x + t \cdot y` ({forward}`TauCeti.normalModeMotion_zero_left`). When {lean}`x` and {lean}`y` are
eigenvectors of $`A` for $`-\omega^2` it solves $`u'' = A u`
({forward}`TauCeti.hasDerivAt_normalModeMotion_of_apply_eq`). -/
noncomputable def normalModeMotion (ω : ℝ) (x y : E) (t : ℝ) : E :=
  cos (ω * t) • x + (t * sinc (ω * t)) • y

theorem normalModeMotion_def (ω : ℝ) (x y : E) (t : ℝ) :
    normalModeMotion ω x y t = cos (ω * t) • x + (t * sinc (ω * t)) • y :=
  (rfl)

/-- At angular frequency $`0` the normal-mode motion is the uniform motion $`x + t \cdot y`. -/
@[simp]
theorem normalModeMotion_zero_left (x y : E) (t : ℝ) : normalModeMotion 0 x y t = x + t • y := by
  simp [normalModeMotion_def]

theorem normalModeMotion_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (x y : E) (t : ℝ) :
    normalModeMotion ω x y t = cos (ω * t) • x + (sin (ω * t) / ω) • y := by
  rw [normalModeMotion_def, mul_sinc_mul_of_ne_zero hω]

/-- The normal-mode motion starts at its initial position {lean}`x`. -/
@[simp]
theorem normalModeMotion_apply_zero (ω : ℝ) (x y : E) : normalModeMotion ω x y 0 = x := by
  simp [normalModeMotion_def]

/-- The normal-mode motion does not depend on the sign of the angular frequency. -/
@[simp]
theorem normalModeMotion_neg_left (ω : ℝ) (x y : E) (t : ℝ) :
    normalModeMotion (-ω) x y t = normalModeMotion ω x y t := by
  simp [normalModeMotion_def]

theorem normalModeMotion_add (ω : ℝ) (x y x' y' : E) (t : ℝ) :
    normalModeMotion ω (x + x') (y + y') t = normalModeMotion ω x y t + normalModeMotion ω x' y' t
    := by
  simp only [normalModeMotion_def, smul_add]
  abel

theorem normalModeMotion_smul (ω c : ℝ) (x y : E) (t : ℝ) :
    normalModeMotion ω (c • x) (c • y) t = c • normalModeMotion ω x y t := by
  simp only [normalModeMotion_def, smul_add, smul_comm c]

/-- A linear map commutes with the normal-mode motion. -/
theorem map_normalModeMotion {F G : Type*} [AddCommGroup F] [Module ℝ F] [FunLike G E F]
    [LinearMapClass G ℝ E F] (L : G) (ω : ℝ) (x y : E) (t : ℝ) :
    L (normalModeMotion ω x y t) = normalModeMotion ω (L x) (L y) t := by
  simp [normalModeMotion_def]

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of the normal-mode motion with initial data $`(x, y)` is the normal-mode motion
with initial data $`(y, -\omega^2 x)`. -/
theorem hasDerivAt_normalModeMotion (ω : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (normalModeMotion ω x y) (normalModeMotion ω y (-(ω ^ 2) • x) t) t := by
  have hcos : HasDerivAt (fun s ↦ cos (ω * s)) (-(ω * sin (ω * t))) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).cos
  have hfun : normalModeMotion ω x y = fun s ↦ cos (ω * s) • x + (s * sinc (ω * s)) • y :=
    funext (normalModeMotion_def ω x y)
  rw [hfun]
  convert (hcos.smul_const x).fun_add ((hasDerivAt_mul_sinc_mul ω t).smul_const y) using 1
  rw [normalModeMotion_def, ← mul_sinc (ω * t)]
  module

/-- If {lean}`x` and {lean}`y` are eigenvectors of {lean}`A` for the eigenvalue $`-\omega^2`, the
acceleration of the normal-mode motion {lean}`normalModeMotion ω x y` is {lean}`A` applied to its
position: it solves $`u'' = A u`, with velocity given by
{name}`TauCeti.hasDerivAt_normalModeMotion`.
-/
theorem hasDerivAt_normalModeMotion_of_apply_eq {A : E →L[ℝ] E} {ω : ℝ} {x y : E}
    (hx : A x = -(ω ^ 2) • x) (hy : A y = -(ω ^ 2) • y) (t : ℝ) :
    HasDerivAt (normalModeMotion ω y (-(ω ^ 2) • x)) (A (normalModeMotion ω x y t)) t := by
  convert hasDerivAt_normalModeMotion ω y (-(ω ^ 2) • x) t using 1
  rw [map_normalModeMotion, hx, hy]

/-- *Uniqueness for $`u'' = A u`.* Two solutions of $`u'' = A u`, given with their velocities
{lean}`u'` and {lean}`w'`, that have the same position and velocity at one time agree at all times.
-/
theorem eq_of_hasDerivAt_of_hasDerivAt_apply {A : E →L[ℝ] E} {u u' w w' : ℝ → E}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (A (u t)) t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (A (w t)) t) {t₀ : ℝ}
    (h₀ : u t₀ = w t₀) (h₀' : u' t₀ = w' t₀) : u = w := by
  -- The equation is the first-order linear system `(u, u')' = (u', A u)` on `E × E`.
  let V : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod (A.comp (.fst ℝ E E))
  have h := ODE_solution_unique_univ (v := fun _ ↦ V) (s := fun _ ↦ Set.univ)
    (f := fun t ↦ (u t, u' t)) (g := fun t ↦ (w t, w' t)) (t₀ := t₀)
    (fun _ ↦ V.lipschitzWith.lipschitzOnWith) (fun t ↦ ⟨(hu t).prodMk (hu' t), trivial⟩)
    (fun t ↦ ⟨(hw t).prodMk (hw' t), trivial⟩) (Prod.ext h₀ h₀')
  exact funext fun t ↦ congrArg Prod.fst (congrFun h t)

/-- *Superposition of normal modes.* If the initial position and velocity of a solution of
$`u'' = A u` are sums {lean}`∑ i, x i` and {lean}`∑ i, y i` of eigenvectors $`x(i)`, $`y(i)` of
{lean}`A` for the eigenvalues $`-(\omega i)^2`, then the solution is the sum of the normal-mode
motions of angular frequencies $`\omega i`. -/
theorem eq_sum_normalModeMotion {ι : Type*} [Fintype ι] {A : E →L[ℝ] E} {ω : ι → ℝ}
    {x y : ι → E} (hx : ∀ i, A (x i) = -(ω i ^ 2) • x i) (hy : ∀ i, A (y i) = -(ω i ^ 2) • y i)
    {u u' : ℝ → E} (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (A (u t)) t)
    (h₀ : u 0 = ∑ i, x i) (h₀' : u' 0 = ∑ i, y i) :
    u = fun t ↦ ∑ i, normalModeMotion (ω i) (x i) (y i) t := by
  refine eq_of_hasDerivAt_of_hasDerivAt_apply hu hu'
    (w' := fun t ↦ ∑ i, normalModeMotion (ω i) (y i) (-(ω i ^ 2) • x i) t)
    (fun t ↦ HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_normalModeMotion _ _ _ t)
    (fun t ↦ ?_) (t₀ := 0) (by simpa using h₀) (by simpa using h₀')
  rw [map_sum]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_normalModeMotion_of_apply_eq (hx i) (hy i) t

end Normed

end TauCeti
