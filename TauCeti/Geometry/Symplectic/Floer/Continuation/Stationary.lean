/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.HoferNorm
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Normalization
public import TauCeti.Geometry.Symplectic.Floer.Stationary
import scripts.DocRoles

set_option doc.verso true

/-!
# Stationary continuation cylinders and the sharpness of the action estimates

Let $`\omega` be a two-form on a manifold $`M`, $`H` a time-dependent Hamiltonian and
$`f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}` a function of the domain coordinates
$`z = (s, t)` alone. The homotopy $`G_z = H_t + f(z)` changes $`H` only by a function of $`(s, t)`,
so it has the same Hamiltonian vector fields as $`H`. If $`x` is a periodic orbit of $`H`, the
stationary cylinder $`u(s, t) = x(t)` therefore solves the continuation Floer equation
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` for every almost complex structure
({forward}`TauCeti.SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions`); this
includes the continuation homotopy from $`H` to $`H + c(t)`
({forward (full := TauCeti.SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions_continuationHomotopy)}`SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions_continuationHomotopy`).
The stationary cylinder has zero area and starts and ends at the same loop, so gluing it to a cap
does not change the action ({name}`TauCeti.cylinderAction_rectangleTrans_comp_snd`), and the action
changes only through the normalization $`f`: for any cap $`v` of $`x`,

$`A_{G(b, \cdot)}(x, v) = A_{G(a, \cdot)}(x, w \# v) - \int_0^1 (f(b, t) - f(a, t))\, dt`

({forward}`TauCeti.cylinderAction_add_eq_cylinderAction_add_sub_integral`), where $`w \# v` glues
the cylinder, rescaled from $`[a, b]` to $`[0, 1]`, to $`v`, as in the action estimates of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy`. So the action shift of a
continuation cylinder is not the integral of the homotopy: a bump $`f(s, t) = \varepsilon(s)` with
$`\varepsilon(a) = \varepsilon(b)` does not change the action, whatever the integral of
$`\varepsilon`.

These solutions show that the action estimates for continuation cylinders are sharp and
one-sided.

* *The curvature bound is attained.* For $`f(s, t) = \varepsilon(s)` the curvature
  $`\partial_s G = \varepsilon'(s)` does not depend on $`(t, x)`, so $`c(s) = -\varepsilon'(s)` is
  the least admissible bound in
  {name (scope := "TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy")}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_integral`,
  and the stationary cylinders attain it
  ({forward}`TauCeti.cylinderAction_add_eq_cylinderAction_add_setIntegral_neg_deriv`).
* *The bound by $`E^+(H_0 - H_1)` is attained.* For $`H_0 = H` and $`H_1 = H + c(t)` the action
  changes by exactly $`-\int_0^1 c = \int_0^1 \max_x (H_0 - H_1)(t, x)\, dt = E^+(H_0 - H_1)`
  ({forward}`TauCeti.cylinderAction_add_const_eq_cylinderAction_add_hoferPlus`), the bound of
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus`. For
  $`c = \delta > 0` the continuation homotopy is monotone and lowers every action by exactly
  $`\delta`; for $`c = -\delta < 0` it raises every action by exactly $`\delta`.
* *It is not a bound by the Hofer norm.* The difference $`H_0 - H_1 = -c(t)` is constant in space,
  so its Hofer norm vanishes ({name}`TauCeti.hoferNorm_const`). When $`\int_0^1 c < 0` the action
  rises nonetheless, so the hypothesis of
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferNorm` that
  $`H_0 \le H_1` somewhere at each time cannot be dropped
  ({forward}`TauCeti.not_cylinderAction_add_const_le_cylinderAction_add_hoferNorm`).

No existence, rigidity or count of continuation cylinders is asserted: these are statements about
the explicit stationary solutions.

## Main results

* {forward}`TauCeti.SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions`: the
  stationary cylinder over a periodic orbit of $`H` solves the Floer equation of $`H_t + f(s, t)`.
* {forward}`TauCeti.cylinderAction_add_eq_cylinderAction_add_sub_integral`: its exact action shift.
* {forward}`TauCeti.cylinderAction_add_eq_cylinderAction_add_setIntegral_neg_deriv`: equality in the
  curvature bound for $`f(s, t) = \varepsilon(s)`.
* {forward}`TauCeti.cylinderAction_add_const_eq_cylinderAction_add_hoferPlus`: equality in the
  $`E^+` bound for $`H_0 = H` and $`H_1 = H + c(t)`.
* {forward}`TauCeti.not_cylinderAction_add_const_le_cylinderAction_add_hoferNorm`: the Hofer norm
  does not bound the action shift without its sign hypothesis.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
-/

public section

open Function MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  {H : ℝ → M → ℝ} {x : ℝ → M} {v : ℝ × ℝ → M} {a b : ℝ}

namespace SmoothTwoForm

open Floer

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-! ### The Floer equation -/

/-- *Stationary cylinders solve the Floer equation of a normalized homotopy.* Let {lean}`x` be a
periodic orbit of the Hamiltonian vector field of {lean}`H` and
$`f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}` a function of the domain coordinates alone. Then
the stationary cylinder $`(s, t) \mapsto x t` solves the Floer equation
$`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` for the homotopy $`G_z = H_t + f(z)` at every
point {lean}`z`, for every almost complex structure {lean}`J`: adding $`f(z)` does not change the
Hamiltonian vector field. -/
theorem mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions {T : ℝ}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) T) (f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) (J : AlmostComplexStructure (TangentSpace I (x z.2))) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ x w.2) z stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ x w.2) z stdComplexLineImag -
        ω.hamiltonianVectorField (fun y ↦ H z.2 y + f z) (x z.2)) = 0 := by
  have h := (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ _ z J).1
    (isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions hx z J)
  simpa [hamiltonianVectorField_add_const, hamiltonianVectorField_const] using h

/-- *Stationary cylinders solve the continuation equation from {lean}`H` to $`H + c(t)`.* If
{lean}`x` is a periodic orbit of the Hamiltonian vector field of {lean}`H`, the stationary cylinder
$`(s, t) \mapsto x t` solves the Floer equation for the continuation homotopy from {lean}`H` to
$`H + c(t)` at every point, for every almost complex structure. -/
theorem mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions_continuationHomotopy {T : ℝ}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) T) (c : ℝ → ℝ)
    (z : ℝ × ℝ) (J : AlmostComplexStructure (TangentSpace I (x z.2))) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ x w.2) z stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ x w.2) z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H (fun t y ↦ H t y + c t) z) (x z.2)) =
      0 := by
  rw [continuationHomotopy_add_const]
  exact mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions hx
    (fun w ↦ Real.smoothTransition w.1 * c w.2) z J

end SmoothTwoForm

/-! ### The exact action shift -/

omit [TopologicalSpace M] in
/-- Rescaling the domain of the stationary cylinder in $`s` does not change it. -/
private theorem comp_snd_comp_prodMap (x : ℝ → M) (g : ℝ → ℝ) :
    (fun w : ℝ × ℝ ↦ x w.2) ∘ Prod.map g id = fun w ↦ x w.2 := by
  funext w
  simp

omit [TopologicalSpace M] in
/-- The difference of a Hamiltonian and its normalization by $`c(t)` is $`-c(t)`, a function of time
alone. -/
private theorem sub_add_const_eq (H : ℝ → M → ℝ) (c : ℝ → ℝ) :
    (H - fun t y ↦ H t y + c t) = fun t _ ↦ -c t := by
  funext t y
  simp

omit [TopologicalSpace M] in
/-- $`E^+(H - (H + c)) = -\int_0^1 c` on a nonempty space. -/
private theorem hoferPlus_sub_add_const [Nonempty M] (H : ℝ → M → ℝ) (c : ℝ → ℝ) :
    hoferPlus (H - fun t y ↦ H t y + c t) = -∫ t in 0..1, c t := by
  rw [sub_add_const_eq, hoferPlus_const, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, integral_neg]

variable [IsManifold I 1 M] {σ : RoughForm I M ℝ 2}

/-- *The action shift of a stationary cylinder.* Let {lean}`σ` be a continuous two-form, {lean}`v` a
$`C^1` map with initial loop $`x = v (0, \cdot)`, and $`G(s, t) = H_t + f(s, t)` for a function
{lean}`f` of the domain coordinates. Along the stationary cylinder $`u(s, t) = x(t)` the action
changes only through {lean}`f`: the action of {lean}`x` for $`G(b, \cdot)` measured against
{lean}`v` is its action for $`G(a, \cdot)` measured against $`w \# v`, minus
$`\int_0^1 (f(b, t) - f(a, t))\, dt`. Here $`w \# v` ({name}`TauCeti.rectangleTrans`) glues $`u`,
rescaled from $`[a, b]` to $`[0, 1]`, to {lean}`v`, as in the action estimates for continuation
cylinders. In particular the action does not change when $`f(a, \cdot) = f(b, \cdot)`, however large
{lean}`f` is in between: the shift is not the integral of the homotopy. -/
theorem cylinderAction_add_eq_cylinderAction_add_sub_integral (hσ : IsSmoothForm I 0 σ)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = x t)
    (f : ℝ × ℝ → ℝ) (hH : IntervalIntegrable (fun t ↦ H t (x t)) volume 0 1)
    (ha : IntervalIntegrable (fun t ↦ f (a, t)) volume 0 1)
    (hb : IntervalIntegrable (fun t ↦ f (b, t)) volume 0 1) :
    cylinderAction σ (fun t y ↦ H t y + f (b, t)) v =
      cylinderAction σ (fun t y ↦ H t y + f (a, t))
          (rectangleTrans ((fun w ↦ x w.2) ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        ∫ t in 0..1, (f (b, t) - f (a, t)) := by
  have hHv : IntervalIntegrable (fun t ↦ H t (v (0, t))) volume 0 1 := by
    simpa only [hv₀] using hH
  have hHw : IntervalIntegrable
      (fun t ↦ H t (rectangleTrans (fun w ↦ x w.2) v (0, t))) volume 0 1 := by
    simpa only [rectangleTrans_apply_zero] using hH
  rw [comp_snd_comp_prodMap, cylinderAction_add_const _ _ hHv hb,
    cylinderAction_add_const _ _ hHw ha, cylinderAction_rectangleTrans_comp_snd hσ H hv hv₀,
    intervalIntegral.integral_sub hb ha]
  ring

/-- *The curvature bound is attained.* Let {lean}`ε` be a $`C^1` function of $`s` and
$`G(s, t) = H_t + \varepsilon(s)`, whose curvature $`\partial_s G = \varepsilon'(s)` does not depend
on $`(t, x)`. Along the stationary cylinder $`u(s, t) = x(t)` over $`[a, b]`, the action of
{lean}`x` for $`G(b, \cdot)` measured against {lean}`v` is exactly its action for $`G(a, \cdot)`
measured against $`w \# v` plus $`\int_a^b (-\varepsilon')`. So the bound $`c(s) = -\varepsilon'(s)`
of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy")}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_integral`,
the least one admissible for this homotopy, is attained by the stationary cylinders over the
periodic orbits of {lean}`H`, which solve the Floer equation of $`G`
({name}`TauCeti.SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions`). For
nondecreasing {lean}`ε` the homotopy is monotone and lowers the action by
$`\varepsilon(b) - \varepsilon(a) \ge 0`; replacing {lean}`ε` by $`-\varepsilon` raises it by the
same amount. -/
theorem cylinderAction_add_eq_cylinderAction_add_setIntegral_neg_deriv (hσ : IsSmoothForm I 0 σ)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = x t)
    (hH : IntervalIntegrable (fun t ↦ H t (x t)) volume 0 1) {ε : ℝ → ℝ} (hε : ContDiff ℝ 1 ε)
    (hab : a ≤ b) :
    cylinderAction σ (fun t y ↦ H t y + ε b) v =
      cylinderAction σ (fun t y ↦ H t y + ε a)
          (rectangleTrans ((fun w ↦ x w.2) ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        ∫ s in Icc a b, -deriv ε s := by
  have h := cylinderAction_add_eq_cylinderAction_add_sub_integral (a := a) (b := b) hσ hv hv₀
    (fun z ↦ ε z.1) hH (by simp) (by simp)
  have hint : ∫ s in Icc a b, -deriv ε s = ε a - ε b := by
    rw [integral_neg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hε.differentiable one_ne_zero s)
        ((hε.continuous_deriv le_rfl).intervalIntegrable a b)]
    ring
  rw [hint]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h
  linarith

/-- *The bound by $`E^+(H_0 - H_1)` is attained.* Let {lean}`σ` be a continuous two-form and
{lean}`v` a $`C^1` map with initial loop $`x = v (0, \cdot)`, and glue the stationary cylinder
$`u(s, t) = x(t)` over $`[a, b]` to {lean}`v` as $`w \# v`. For $`H_0 = H` and $`H_1 = H + c(t)`,
the action of {lean}`x` for $`H_1` measured against {lean}`v` is exactly its action for $`H_0`
measured against $`w \# v` plus
$`E^+(H_0 - H_1) = \int_0^1 \max_y (H_0 - H_1)(t, y)\, dt = -\int_0^1 c`
({name}`TauCeti.hoferPlus`). When {lean}`x` is a $`1`-periodic orbit of {lean}`H` and
$`a \le 0 \le 1 \le b`, the stationary cylinder solves the equation of the continuation homotopy
from $`H_0` to $`H_1`
({name}`SmoothTwoForm.mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions_continuationHomotopy`),
so the bound of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus` is
attained. For $`c = \delta > 0` the homotopy is monotone and the action drops by exactly $`\delta`;
for $`c = -\delta < 0` it rises by exactly $`\delta`. -/
theorem cylinderAction_add_const_eq_cylinderAction_add_hoferPlus [Nonempty M]
    (a b : ℝ) (hσ : IsSmoothForm I 0 σ) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = x t) (hH : IntervalIntegrable (fun t ↦ H t (x t)) volume 0 1)
    {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 1) :
    cylinderAction σ (fun t y ↦ H t y + c t) v =
      cylinderAction σ H
          (rectangleTrans ((fun w ↦ x w.2) ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        hoferPlus (H - fun t y ↦ H t y + c t) := by
  have hHv : IntervalIntegrable (fun t ↦ H t (v (0, t))) volume 0 1 := by
    simpa only [hv₀] using hH
  rw [comp_snd_comp_prodMap, cylinderAction_rectangleTrans_comp_snd hσ H hv hv₀,
    cylinderAction_add_const _ _ hHv hc, hoferPlus_sub_add_const]
  ring

/-- *The Hofer norm does not bound the action shift.* For $`H_0 = H` and $`H_1 = H + c(t)` with
$`\int_0^1 c < 0`, the stationary cylinder over the initial loop $`x = v (0, \cdot)` of a $`C^1` map
{lean}`v`, a solution of the continuation equation from $`H_0` to $`H_1` when {lean}`x` is a
$`1`-periodic orbit of {lean}`H`, raises the action of {lean}`x` by $`-\int_0^1 c > 0`, although
$`H_0 - H_1` is constant in space and has Hofer norm $`0` ({name}`TauCeti.hoferNorm_const`). So the
estimate
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferNorm` fails
without its hypothesis that $`H_0 \le H_1` somewhere at each time; the action estimate is one-sided.
-/
theorem not_cylinderAction_add_const_le_cylinderAction_add_hoferNorm [Nonempty M]
    (a b : ℝ) (hσ : IsSmoothForm I 0 σ) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = x t) (hH : IntervalIntegrable (fun t ↦ H t (x t)) volume 0 1)
    {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 1) (hneg : ∫ t in 0..1, c t < 0) :
    ¬ cylinderAction σ (fun t y ↦ H t y + c t) v ≤
      cylinderAction σ H
          (rectangleTrans ((fun w ↦ x w.2) ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        hoferNorm (H - fun t y ↦ H t y + c t) := by
  rw [cylinderAction_add_const_eq_cylinderAction_add_hoferPlus a b hσ hv hv₀ hH hc,
    hoferPlus_sub_add_const, sub_add_const_eq, hoferNorm_const]
  linarith

end TauCeti
