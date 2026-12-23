/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Second derivatives of functions of one variable

Computations of the second derivative $`\operatorname{deriv}(\operatorname{deriv}(f))` of a function
of one variable.

The $`n`-th iterated derivative of $`x \mapsto f(c \cdot x)` is $`c^n` times the $`n`-th iterated
derivative of $`f` at $`c \cdot x`; in particular its second derivative is $`c^2` times the second
derivative of $`f` at $`c \cdot x`. As for {name}`deriv_comp_mul_left`, no differentiability of $`f`
is needed, since Mathlib's derivative is $`0` wherever it is undefined. Mathlib's
{name}`iteratedDeriv_comp_const_smul` states the same formula under a {name}`ContDiff` hypothesis.

The second derivative of a quadratic polynomial $`a + b s + c s^2` is the constant $`2 c`, and the
affine line $`t \mapsto a + t \cdot b` has constant derivative $`b` and vanishing second derivative.

The second derivative of the square root of a quadratic polynomial $`Q s = a + b s + c s^2` is
computed where $`Q` is positive. Since $`2 Q Q'' - Q'^2` is the constant $`4 a c - b^2`, it is
$`(4 a c - b^2) / (4 Q \sqrt{Q})`; at $`0` this is $`(4 a c - b^2) / (4 a \sqrt{a})`.

Under the change of variables $`x = e^y` the operators $`x \, d/dx` and $`x^2 d^2/dx^2` become
$`d/dy` and $`d^2/dy^2 - d/dy`: for $`v` twice differentiable at $`\log x`,
$`x (v \circ \log)'(x) = v'(\log x)` and $`x^2 (v \circ \log)''(x) = v''(\log x) - v'(\log x)`, and
conversely $`(f \circ \exp)''(y) = e^y f'(e^y) + e^{2y} f''(e^y)`. These turn equations of Euler
type, whose coefficients $`x` and $`x^2` degenerate at $`0`, into equations with constant
coefficients.

If $`f' = f \mathcal{l}` near a point $`z` and $`\mathcal{l}` has derivative $`\mathcal{l}'` at
$`z`, then $`f'` has derivative $`f(z) (\mathcal{l}(z)^2 + \mathcal{l}')` at $`z`.

For $`p` and $`\varphi` differentiable near $`z` and $`F` differentiable near $`\varphi z`, the
product and chain rules give
$`(p \cdot (F \circ \varphi))' = p' \cdot (F \circ \varphi) + p \cdot (F' \circ \varphi) \cdot \varphi'`
on a neighbourhood of $`z`; if also $`p'`, $`\varphi'` are differentiable at $`z` and $`F'` at
$`\varphi z`, then

$`(p \cdot (F \circ \varphi))'' = p'' \cdot (F \circ \varphi) + 2 p' \cdot (F' \circ \varphi) \cdot \varphi' + p \cdot ((F'' \circ \varphi) \cdot \varphi'^2 + (F' \circ \varphi) \cdot \varphi'')`

at $`z`. These formulas transform a linear second-order differential equation under a change of
dependent variable $`w = p \cdot u` combined with a change of independent variable
$`\zeta = \varphi(z)`. Over a complete field they hold in particular when $`p`, $`\varphi` are
analytic at $`z` and $`F` at $`\varphi z`.

## Main results

* {forward}`TauCeti.deriv_deriv_eq_of_hasDerivAt`: identify
  $`\operatorname{deriv}(\operatorname{deriv}(\varphi), t)` from $`\varphi` having derivative
  $`\varphi'(\tau)` at $`\tau` near $`t` and $`\varphi'` having derivative $`v` at $`t`.
* {forward}`TauCeti.iteratedDeriv_comp_mul_left`: the iterated derivatives of
  $`x \mapsto f(c \cdot x)`, and {forward}`TauCeti.deriv_deriv_comp_mul_left` its second derivative.
* {forward}`TauCeti.deriv_deriv_fun_add`, {forward}`TauCeti.deriv_deriv_fun_sub`: the second
  derivative of a sum and of a difference of functions that are $`C^2` at the point.
* {forward}`TauCeti.deriv_deriv_linearCombination_eq_zero`: linear combinations of $`C^2` solutions
  of a linear second-order equation at a point are solutions.
* {forward}`TauCeti.hasDerivAt_deriv_sum_of_eventuallyEq`: the second derivative of a function
  locally equal to a finite sum.
* {forward}`TauCeti.deriv_deriv_quadratic`: the second derivative of $`s \mapsto a + b s + c s^2`.
* {forward}`TauCeti.deriv_const_add_smul`, {forward}`TauCeti.iteratedDeriv_two_const_add_smul`: the
  first and second derivatives of the affine line $`t \mapsto a + t \cdot b`.
* {forward}`TauCeti.deriv_deriv_sqrt_quadratic`: the second derivative of
  $`s \mapsto \sqrt{a + b s + c s^2}`, and {forward}`TauCeti.deriv_deriv_sqrt_quadratic_zero` its
  value at $`0`.
* {forward}`TauCeti.sq_mul_deriv_deriv_comp_log`, {forward}`TauCeti.deriv_deriv_comp_exp`: the
  second derivatives under the change of variables $`x = e^y`.
* {forward}`TauCeti.hasDerivAt_deriv_of_eventually_hasDerivAt_mul`: the second derivative of $`f`
  from a logarithmic derivative $`\mathcal{l}` of $`f`.
* {forward}`TauCeti.deriv_mul_comp_eventuallyEq`, {forward}`TauCeti.hasDerivAt_deriv_mul_comp`: the
  first derivative of $`p \cdot (F \circ \varphi)` near a point and its second derivative at the
  point, with the analytic special cases {forward}`AnalyticAt.deriv_mul_comp_eventuallyEq`,
  {forward}`AnalyticAt.hasDerivAt_deriv_mul_comp`.
* {forward}`TauCeti.deriv_deriv_comp_of_comp_eventuallyEq_id`: the second-order chain rule through a
  local right inverse: if $`h` and $`w` are $`C^2` at $`g \zeta`, $`g` is $`C^2` at $`\zeta`, and
  $`h \circ g = id` near $`\zeta`, then $`u = w \circ g` satisfies
  $`h'(g \zeta)^2 u''(\zeta) + h''(g \zeta) u'(\zeta) = w''(g \zeta)`.
* {forward}`TauCeti.hasDerivAt_deriv_comp`: the pointwise second-order chain rule for
  $`F \circ \varphi` with $`\varphi : \mathbb{k} \to \mathbb{k}'` and $`F : \mathbb{k}' \to E`,
  which needs the second derivatives of $`F` and $`\varphi` only at the point and does not require
  continuous second derivatives.

The derivatives of $`p \cdot (F \circ \varphi)` are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/Hypergeometric/FurtherTransformations/Quadratic.lean.
-/

public section

open Filter Real Topology

namespace TauCeti

section CompMul

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Identify the second derivative of {lean}`φ` at {lean}`t` from its derivative near {lean}`t` and
the derivative of that function at {lean}`t`. -/
theorem deriv_deriv_eq_of_hasDerivAt {φ φ' : 𝕜 → F} {t : 𝕜} {v : F}
    (h : ∀ᶠ τ in 𝓝 t, HasDerivAt φ (φ' τ) τ) (h' : HasDerivAt φ' v t) : deriv (deriv φ) t = v := by
  have hφ : deriv φ =ᶠ[𝓝 t] φ' := h.mono fun τ hτ ↦ hτ.deriv
  rw [hφ.deriv_eq]
  exact h'.deriv

/-- The {lean}`n`-th iterated derivative of {lean}`fun x ↦ f (c * x)` is
{lean}`fun x ↦ c ^ n • iteratedDeriv n f (c * x)`, with no differentiability assumption on
{lean}`f`. -/
theorem iteratedDeriv_comp_mul_left (n : ℕ) (c : 𝕜) (f : 𝕜 → F) :
    iteratedDeriv n (f <| c * ·) = fun x ↦ c ^ n • iteratedDeriv n f (c * x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_smul]
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, deriv_fun_const_smul_field, deriv_comp_mul_left,
      iteratedDeriv_succ, smul_smul, pow_succ]

/-- The second derivative of {lean}`fun x ↦ f (c * x)` at {lean}`x` is
{lean}`c ^ 2 • deriv (deriv f) (c * x)`, with no differentiability assumption on {lean}`f`. -/
theorem deriv_deriv_comp_mul_left (c : 𝕜) (f : 𝕜 → F) (x : 𝕜) :
    deriv (deriv (f <| c * ·)) x = c ^ 2 • deriv (deriv f) (c * x) := by
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
    congrFun (iteratedDeriv_comp_mul_left 2 c f) x

end CompMul

section AddSub

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f g : 𝕜 → F} {x : 𝕜}

/-- The second derivative of a sum of functions that are $`C^2` at {lean}`x`: Mathlib's
{name}`iteratedDeriv_fun_add` at order two, written with {name}`deriv`. -/
theorem deriv_deriv_fun_add (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    deriv (deriv fun y ↦ f y + g y) x = deriv (deriv f) x + deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_add hf hg

/-- The second derivative of a difference of functions that are $`C^2` at {lean}`x`: Mathlib's
{name}`iteratedDeriv_fun_sub` at order two, written with {name}`deriv`. -/
theorem deriv_deriv_fun_sub (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    deriv (deriv fun y ↦ f y - g y) x = deriv (deriv f) x - deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_sub hf hg

/-- Linear combinations of solutions of a linear second-order equation: if {lean}`u` and {lean}`v`
are $`C^2` at {lean}`x` and both satisfy $`A w'' + B w' + C w = 0` at {lean}`x`, then so does
$`a u + b v`. -/
theorem deriv_deriv_linearCombination_eq_zero {u v : 𝕜 → 𝕜} (hu : ContDiffAt 𝕜 2 u x)
    (hv : ContDiffAt 𝕜 2 v x) {A B C : 𝕜}
    (hu' : A * deriv^[2] u x + B * deriv u x + C * u x = 0)
    (hv' : A * deriv^[2] v x + B * deriv v x + C * v x = 0) (a b : 𝕜) :
    A * deriv^[2] (fun y ↦ a * u y + b * v y) x + B * deriv (fun y ↦ a * u y + b * v y) x +
      C * (a * u x + b * v x) = 0 := by
  have key (k : ℕ) (hk : k ≤ 2) :
      iteratedDeriv k (fun y ↦ a * u y + b * v y) x =
        a * iteratedDeriv k u x + b * iteratedDeriv k v x := by
    rw [iteratedDeriv_fun_add ((contDiffAt_const.mul hu).of_le (by exact_mod_cast hk))
      ((contDiffAt_const.mul hv).of_le (by exact_mod_cast hk))]
    simp only [iteratedDeriv_const_mul_field]
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at h1 h2
  rw [h1, h2]
  linear_combination a * hu' + b * hv'

/-- If {lean}`f` agrees near {lean}`u` with a finite sum {lean}`∑ i ∈ t, g i`, each $`g(i)` is
differentiable near {lean}`u`, and each $`\operatorname{deriv}(g(i))` has derivative $`d(i)` at
{lean}`u`, then {lean}`deriv f` has derivative {lean}`∑ i ∈ t, d i` at {lean}`u`. -/
theorem hasDerivAt_deriv_sum_of_eventuallyEq {ι : Type*} {t : Finset ι} {g : ι → 𝕜 → F}
    {d : ι → F} {u : 𝕜} (heq : f =ᶠ[𝓝 u] fun s ↦ ∑ i ∈ t, g i s)
    (hd₁ : ∀ i ∈ t, ∀ᶠ s in 𝓝 u, DifferentiableAt 𝕜 (g i) s)
    (hd₂ : ∀ i ∈ t, HasDerivAt (deriv (g i)) (d i) u) :
    HasDerivAt (deriv f) (∑ i ∈ t, d i) u := by
  have hdeq : deriv f =ᶠ[𝓝 u] fun s ↦ ∑ i ∈ t, deriv (g i) s := by
    filter_upwards [heq.deriv, (Filter.eventually_all_finset t).mpr hd₁] with s hs hds
    rw [hs, deriv_fun_sum hds]
  exact (HasDerivAt.fun_sum hd₂).congr_of_eventuallyEq hdeq

end AddSub

section Quadratic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The derivative of a quadratic polynomial $`a + b \cdot s + c \cdot s^2` at {lean}`t` is
$`b + 2 \cdot c \cdot t`. -/
theorem hasDerivAt_quadratic (a b c t : 𝕜) :
    HasDerivAt (fun s ↦ a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := HasDerivAt.add (HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id t)))
    (HasDerivAt.const_mul c (hasDerivAt_pow 2 t))
  convert h using 1
  · ext u
    simp only [id, Pi.add_apply]
  · simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- The second derivative of a quadratic polynomial $`a + b \cdot s + c \cdot s^2` is $`2 \cdot c`.
-/
theorem deriv_deriv_quadratic (a b c t : 𝕜) :
    deriv (deriv fun s ↦ a + b * s + c * s ^ 2) t = 2 * c := by
  have h : deriv (fun s ↦ a + b * s + c * s ^ 2) = fun s ↦ b + 2 * c * s :=
    funext fun s ↦ (hasDerivAt_quadratic a b c s).deriv
  rw [h]
  simp

/-- Subtracting a quadratic subtracts its exact second derivative. -/
theorem _root_.ContDiffAt.deriv_deriv_sub_quadratic {B : 𝕜 → 𝕜} {t : 𝕜}
    (hB : ContDiffAt 𝕜 2 B t) (a b c : 𝕜) :
    deriv (deriv (fun s ↦ B s - (a + b * s + c * s ^ 2))) t =
      deriv (deriv B) t - 2 * c := by
  have hpoly : ContDiffAt 𝕜 2 (fun s ↦ a + b * s + c * s ^ 2) t := by fun_prop
  have h := iteratedDeriv_sub hB hpoly
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_deriv_quadratic, Pi.sub_def] using h

end Quadratic

section AffineLine

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the affine line $`t \mapsto a + t \cdot b` is constantly {lean}`b`. -/
theorem deriv_const_add_smul (a b : F) : deriv (fun t : 𝕜 ↦ a + t • b) = fun _ ↦ b :=
  funext fun t ↦ by simpa using (((hasDerivAt_id t).smul_const b).const_add a).deriv

/-- The second derivative of the affine line $`t \mapsto a + t \cdot b` vanishes. -/
@[simp]
theorem iteratedDeriv_two_const_add_smul (a b : F) :
    iteratedDeriv 2 (fun t : 𝕜 ↦ a + t • b) = 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const_add_smul, deriv_const',
    Pi.zero_def]

end AffineLine

section LogDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If $`f' = f \cdot \mathcal{l}` near {lean}`z`, so that {lean}`ℓ` is a logarithmic derivative of
{lean}`f` there, and {lean}`ℓ` has derivative $`\mathcal{l}'` at {lean}`z`, then $`f'` has
derivative $`f(z) (\mathcal{l}(z)^2 + \mathcal{l}')` at {lean}`z`. -/
theorem hasDerivAt_deriv_of_eventually_hasDerivAt_mul {f ℓ : 𝕜 → 𝕜} {ℓ' z : 𝕜}
    (hf : ∀ᶠ w in 𝓝 z, HasDerivAt f (f w * ℓ w) w) (hℓ : HasDerivAt ℓ ℓ' z) :
    HasDerivAt (deriv f) (f z * (ℓ z ^ 2 + ℓ')) z := by
  have hev : deriv f =ᶠ[𝓝 z] fun w ↦ f w * ℓ w := hf.mono fun w hw ↦ hw.deriv
  refine ((hf.self_of_nhds.mul hℓ).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

end LogDeriv

section MulComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p φ F : 𝕜 → 𝕜} {z : 𝕜}

/-- The derivative of $`p \cdot (F \circ \varphi)` near a point {lean}`z` near which {lean}`p` and
{lean}`φ` are differentiable and {lean}`F` is differentiable at the values of {lean}`φ`: it agrees
on a neighbourhood of {lean}`z` with
$`p' \cdot (F \circ \varphi) + p \cdot (F' \circ \varphi) \cdot \varphi'`. -/
theorem deriv_mul_comp_eventuallyEq (hp : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 p w)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 F (φ w)) :
    deriv (fun w ↦ p w * F (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w) := by
  filter_upwards [hp, hφ, hF] with w h1 h2 h3
  exact (h1.hasDerivAt.mul (h3.hasDerivAt.comp w h2.hasDerivAt)).deriv

/-- The derivative of $`p \cdot (F \circ \varphi)`, as a function, has derivative
$`p'' \cdot F(\varphi) + 2 p' \cdot F'(\varphi) \cdot \varphi' + p \cdot (F''(\varphi) \cdot \varphi'^2 + F'(\varphi) \cdot \varphi'')`
at a point {lean}`z`, when {lean}`p`, {lean}`φ` are differentiable near {lean}`z`, {lean}`F` is
differentiable at the values of {lean}`φ` near {lean}`z`, and $`p'`, $`\varphi'` are differentiable
at {lean}`z` and $`F'` at {lean}`φ z`. -/
theorem hasDerivAt_deriv_mul_comp (hp : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 p w)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 F (φ w))
    (hp' : DifferentiableAt 𝕜 (deriv p) z) (hφ' : DifferentiableAt 𝕜 (deriv φ) z)
    (hF' : DifferentiableAt 𝕜 (deriv F) (φ z)) :
    HasDerivAt (deriv fun w ↦ p w * F (φ w))
      (deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (deriv (deriv F) (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z)) z := by
  -- Differentiate the first-derivative formula once more, term by term.
  have hφz := hφ.self_of_nhds.hasDerivAt
  have hFφ := hF.self_of_nhds.hasDerivAt.comp z hφz
  have hF'φ := hF'.hasDerivAt.comp z hφz
  have h : HasDerivAt (fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w)) _ z :=
    (hp'.hasDerivAt.mul hFφ).add (hp.self_of_nhds.hasDerivAt.mul (hF'φ.mul hφ'.hasDerivAt))
  refine (h.congr_of_eventuallyEq (deriv_mul_comp_eventuallyEq hp hφ hF)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

end MulComp

section RightInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- *The second-order chain rule through a right-inverse branch.* If {lean}`h` and {lean}`w` are
$`C^2` at {lean}`g ζ`, {lean}`g` is $`C^2` at {lean}`ζ`, and $`h \circ g = id` near {lean}`ζ`, then
$`u = w \circ g` satisfies $`h'(g \zeta)^2 u''(\zeta) + h''(g \zeta) u'(\zeta) = w''(g \zeta)`. -/
theorem deriv_deriv_comp_of_comp_eventuallyEq_id {h g w : 𝕜 → 𝕜} {ζ : 𝕜}
    (hh : ContDiffAt 𝕜 2 h (g ζ)) (hg : ContDiffAt 𝕜 2 g ζ) (hw : ContDiffAt 𝕜 2 w (g ζ))
    (hhg : h ∘ g =ᶠ[𝓝 ζ] id) :
    deriv h (g ζ) ^ 2 * deriv (deriv (w ∘ g)) ζ + deriv (deriv h) (g ζ) * deriv (w ∘ g) ζ =
      deriv (deriv w) (g ζ) := by
  -- The chain rule to first and second order, for `f = h` and `f = w`.
  have key (f : 𝕜 → 𝕜) (hf : ContDiffAt 𝕜 2 f (g ζ)) :
      deriv (f ∘ g) ζ = deriv f (g ζ) * deriv g ζ ∧ deriv (deriv (f ∘ g)) ζ =
        deriv (deriv f) (g ζ) * deriv g ζ ^ 2 + deriv f (g ζ) * deriv (deriv g) ζ :=
    ⟨deriv_comp ζ (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero), by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_comp_two hf hg⟩
  -- Differentiating `h ∘ g = id` once and twice.
  obtain ⟨h₁, h₂⟩ := key h hh
  rw [hhg.deriv_eq] at h₁
  rw [hhg.deriv.deriv_eq] at h₂
  simp only [deriv_id', deriv_const'] at h₁ h₂
  obtain ⟨u₁, u₂⟩ := key w hw
  rw [u₁, u₂]
  linear_combination (deriv w (g ζ) * deriv (deriv h) (g ζ) * deriv g ζ -
      deriv (deriv w) (g ζ) * (deriv h (g ζ) * deriv g ζ + 1)) * h₁ -
    deriv w (g ζ) * deriv h (g ζ) * h₂

end RightInverse

section CompSecond

variable {𝕜 𝕜' E : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {φ : 𝕜 → 𝕜'} {F : 𝕜' → E} {z : 𝕜}

/-- *The pointwise second-order chain rule*: $`(F \circ \varphi)'` has derivative
$`\varphi'(z)^2 \cdot F''(\varphi z) + \varphi''(z) \cdot F'(\varphi z)` at {lean}`z`, when
{lean}`φ` is differentiable near {lean}`z`, {lean}`F` is differentiable at the values of {lean}`φ`
near {lean}`z`, $`\varphi'` is differentiable at {lean}`z` and $`F'` at {lean}`φ z`. The maps
$`\varphi : \mathbb{k} \to \mathbb{k}'` and $`F : \mathbb{k}' \to E` may be differentiated over
different fields. Unlike {name}`iteratedDeriv_comp_two`, this rule needs second derivatives only at
the point. -/
theorem hasDerivAt_deriv_comp (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜' F (φ w)) (hφ' : DifferentiableAt 𝕜 (deriv φ) z)
    (hF' : DifferentiableAt 𝕜' (deriv F) (φ z)) :
    HasDerivAt (deriv fun w ↦ F (φ w))
      (deriv φ z ^ 2 • deriv (deriv F) (φ z) + deriv (deriv φ) z • deriv F (φ z)) z := by
  -- Near `z`, `(F ∘ φ)′ = φ′ • (F′ ∘ φ)`; differentiate this product once more at `z`.
  have hev : deriv (fun w ↦ F (φ w)) =ᶠ[𝓝 z] fun w ↦ deriv φ w • deriv F (φ w) := by
    filter_upwards [hφ, hF] with w h1 h2
    exact (h2.hasDerivAt.scomp w h1.hasDerivAt).deriv
  refine ((hφ'.hasDerivAt.smul (hF'.hasDerivAt.scomp z hφ.self_of_nhds.hasDerivAt))
    |>.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [smul_smul, ← sq, Function.comp_apply]

end CompSecond

/-- The second derivative of the square root of a quadratic polynomial
$`Q(s) = a + b \cdot s + c \cdot s^2` at a point {lean}`t` where $`Q` is positive is
$`(4 a c - b^2) / (4 Q(t) \sqrt{Q(t)})`. -/
theorem deriv_deriv_sqrt_quadratic {a b c t : ℝ} (ht : 0 < a + b * t + c * t ^ 2) :
    deriv (deriv fun s ↦ √(a + b * s + c * s ^ 2)) t =
      (4 * a * c - b ^ 2) / (4 * (a + b * t + c * t ^ 2) * √(a + b * t + c * t ^ 2)) := by
  have hQ (s : ℝ) := hasDerivAt_quadratic a b c s
  have hpos : ∀ᶠ s in 𝓝 t, 0 < a + b * s + c * s ^ 2 :=
    continuousAt_const.eventually_lt (HasDerivAt.continuousAt (hQ t)) ht
  have hderiv : deriv (fun s ↦ √(a + b * s + c * s ^ 2)) =ᶠ[𝓝 t]
      fun s ↦ (b + 2 * c * s) / (2 * √(a + b * s + c * s ^ 2)) :=
    hpos.mono fun s hs ↦ (HasDerivAt.sqrt (hQ s) hs.ne').deriv
  have hnum : HasDerivAt (fun s ↦ b + 2 * c * s) (2 * c) t := by
    simpa using HasDerivAt.const_add b (HasDerivAt.const_mul (2 * c) (hasDerivAt_id t))
  have hden : HasDerivAt (fun s ↦ 2 * √(a + b * s + c * s ^ 2))
      (2 * ((b + 2 * c * t) / (2 * √(a + b * t + c * t ^ 2)))) t :=
    HasDerivAt.const_mul 2 (HasDerivAt.sqrt (hQ t) ht.ne')
  rw [hderiv.deriv_eq, (HasDerivAt.fun_div hnum hden (by positivity)).deriv]
  have hsq := Real.sq_sqrt ht.le
  field_simp
  rw [hsq]
  ring

/-- The second derivative at $`0` of the square root of a quadratic polynomial
$`a + b \cdot s + c \cdot s^2` with $`0 < a` is
$`(4 \cdot a \cdot c - b^2) / (4 \cdot a \cdot \sqrt{a})`. -/
theorem deriv_deriv_sqrt_quadratic_zero {a b c : ℝ} (ha : 0 < a) :
    deriv (deriv fun s ↦ √(a + b * s + c * s ^ 2)) 0 = (4 * a * c - b ^ 2) / (4 * a * √a) := by
  simpa using deriv_deriv_sqrt_quadratic (b := b) (c := c) (t := 0) (by simpa using ha)

section LogExp

variable {f v : ℝ → ℝ} {x y : ℝ}

/-- Under the change of variables $`x = e^y` the operator $`x^2 d^2/dx^2` is $`d^2/dy^2 - d/dy`:
$`x^2 (v \circ \log)''(x) = v''(\log x) - v'(\log x)` for $`x \ne 0`. -/
theorem sq_mul_deriv_deriv_comp_log (hv' : DifferentiableAt ℝ (deriv v) (log x)) (hx : x ≠ 0) :
    x ^ 2 * deriv (deriv fun x ↦ v (log x)) x = deriv (deriv v) (log x) - deriv v (log x) := by
  have hev : deriv (fun x ↦ v (log x)) =ᶠ[𝓝 x] fun x ↦ deriv v (log x) / x := by
    filter_upwards [eventually_ne_nhds hx] with z hz0
    rw [← mul_deriv_comp_log hz0]
    field_simp
  have h : HasDerivAt (fun x ↦ deriv v (log x) / x)
      ((deriv (deriv v) (log x) * x⁻¹ * x - deriv v (log x) * 1) / x ^ 2) x :=
    (hv'.hasDerivAt.comp x (hasDerivAt_log hx)).div (hasDerivAt_id x) hx
  rw [hev.deriv_eq, h.deriv]
  field_simp

/-- The second derivative of $`f \circ \exp`:
$`(f \circ \exp)''(y) = e^y f'(e^y) + e^{2y} f''(e^y)`. -/
theorem deriv_deriv_comp_exp (hf' : DifferentiableAt ℝ (deriv f) (exp y)) :
    deriv (deriv fun y ↦ f (exp y)) y =
      exp y * deriv f (exp y) + exp y ^ 2 * deriv (deriv f) (exp y) := by
  have hd : deriv (fun y ↦ f (exp y)) = fun y ↦ exp y * deriv f (exp y) :=
    funext fun _ ↦ deriv_comp_exp
  have h : HasDerivAt (fun y ↦ exp y * deriv f (exp y))
      (exp y * deriv f (exp y) + exp y * (deriv (deriv f) (exp y) * exp y)) y :=
    (hasDerivAt_exp y).mul (hf'.hasDerivAt.comp y (hasDerivAt_exp y))
  rw [hd, h.deriv]
  ring

end LogExp

end TauCeti

namespace AnalyticAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {p φ F : 𝕜 → 𝕜} {z : 𝕜}

/-- The derivative of $`p \cdot (F \circ \varphi)` near a point {lean}`z` where {lean}`p` and
{lean}`φ` are analytic and {lean}`F` is analytic at {lean}`φ z`: it agrees on a neighbourhood of
{lean}`z` with $`p' \cdot (F \circ \varphi) + p \cdot (F' \circ \varphi) \cdot \varphi'`. -/
theorem deriv_mul_comp_eventuallyEq (hp : AnalyticAt 𝕜 p z) (hφ : AnalyticAt 𝕜 φ z)
    (hF : AnalyticAt 𝕜 F (φ z)) :
    deriv (fun w ↦ p w * F (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w) :=
  TauCeti.deriv_mul_comp_eventuallyEq (hp.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.continuousAt.eventually (hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt))

/-- The derivative of $`p \cdot (F \circ \varphi)`, as a function, has derivative
$`p'' \cdot F(\varphi) + 2 p' \cdot F'(\varphi) \cdot \varphi' + p \cdot (F''(\varphi) \cdot \varphi'^2 + F'(\varphi) \cdot \varphi'')`
at a point {lean}`z` where {lean}`p` and {lean}`φ` are analytic and {lean}`F` is analytic at
{lean}`φ z`. -/
theorem hasDerivAt_deriv_mul_comp (hp : AnalyticAt 𝕜 p z) (hφ : AnalyticAt 𝕜 φ z)
    (hF : AnalyticAt 𝕜 F (φ z)) :
    HasDerivAt (deriv fun w ↦ p w * F (φ w))
      (deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (deriv (deriv F) (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z)) z :=
  TauCeti.hasDerivAt_deriv_mul_comp (hp.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.continuousAt.eventually (hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt))
    hp.deriv.differentiableAt hφ.deriv.differentiableAt hF.deriv.differentiableAt

end AnalyticAt
