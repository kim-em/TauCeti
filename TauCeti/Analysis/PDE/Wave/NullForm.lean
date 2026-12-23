/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Wave.Operator
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The null form $`Q_0`

For real functions $`\varphi, \psi` of $`(t, x) \in \mathbb{R} \times E`, the null form is
$`Q_0(\varphi, \psi) = \partial_t \varphi \, \partial_t \psi - \langle \nabla \varphi, \nabla \psi \rangle`,
with the gradient taken in $`x`. It is the quadratic form of the wave equation: by Leibniz's rule
for $`\partial_t^2` and for the Laplacian,
$`2 Q_0(\varphi, \psi) = P(\varphi \psi) - \varphi P\psi - \psi P\varphi` for the wave operator
$`P = \partial_t^2 - \Delta`, so $`Q_0(\varphi, \psi) = P(\varphi \psi) / 2` when $`\varphi` and
$`\psi` are free waves.

The identity is pointwise: at $`(t, x)` it needs only that the time sections
$`s \mapsto \varphi s x`, $`s \mapsto \psi s x` are $`C^2` at $`t` and that the space sections
$`\varphi t`, $`\psi t` are $`C^2` at $`x`.

The symbol of $`Q_0` on the light cone is treated in
{module -checked}`TauCeti.Analysis.InnerProductSpace.CauchySchwarzDefect`.

## Main definitions

* {forward_lean}`TauCeti.nullFormQ₀ φ ψ t x`: the null form
  $`\partial_t \varphi \, \partial_t \psi - \langle \nabla \varphi, \nabla \psi \rangle` at
  $`(t, x)`.

## Main statements

* {forward}`TauCeti.nullFormQ₀_comm`, {forward}`TauCeti.nullFormQ₀_self`: symmetry, and
  $`Q_0(\varphi, \varphi) = (\partial_t \varphi)^2 - \|\nabla \varphi\|^2`.
* {forward}`TauCeti.two_mul_nullFormQ₀`:
  $`2 Q_0(\varphi, \psi) = P(\varphi \psi) - \varphi P\psi - \psi P\varphi`, and its form
  {forward}`TauCeti.two_mul_nullFormQ₀_of_contDiffAt` for functions that are jointly $`C^2` at
  $`(t, x)`.

## References

* Foschi and Klainerman, Ann. Sci. École Norm. Sup. (4) 33 (2000) 211-274, Definition 13.1,
  p. 250, and the proof of Corollary 13.3, p. 251.
* Klainerman and Machedon, Comm. Pure Appl. Math. 46 (1993) 1221-1268, (1.4a)-(1.4b),
  p. 1222.

These sources write
$`Q_0 = -\partial_t \varphi \, \partial_t \psi + \langle \nabla \varphi, \nabla \psi \rangle` and
$`\Box = -P`, so the identity has the same form.
-/

public section

noncomputable section

open scoped Laplacian RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The null form
$`Q_0(\varphi, \psi) = \partial_t \varphi \, \partial_t \psi - \langle \nabla \varphi, \nabla \psi \rangle`
of real functions of $`(t, x) \in \mathbb{R} \times E`, with the gradient in {lean}`x`. -/
def nullFormQ₀ [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫

/-- The null form unfolds to
$`\partial_t \varphi \, \partial_t \psi - \langle \nabla \varphi, \nabla \psi \rangle`. -/
theorem nullFormQ₀_def [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ ψ t x =
      timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫ :=
  (rfl)

/-- The null form is symmetric: $`Q_0(\varphi, \psi) = Q_0(\psi, \varphi)`. -/
theorem nullFormQ₀_comm [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ ψ t x = nullFormQ₀ ψ φ t x := by
  rw [nullFormQ₀_def, nullFormQ₀_def, mul_comm, real_inner_comm]

/-- On the diagonal, $`Q_0(\varphi, \varphi) = (\partial_t \varphi)^2 - \|\nabla \varphi\|^2`. -/
theorem nullFormQ₀_self [CompleteSpace E] (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ φ t x = timeDeriv φ t x ^ 2 - ‖gradient (φ t) x‖ ^ 2 := by
  rw [nullFormQ₀_def, real_inner_self_eq_norm_sq]
  ring

/-- *Leibniz's rule for the wave operator.* If the time sections of {lean}`φ` and {lean}`ψ` through
{lean}`x` are $`C^2` at {lean}`t` and their space sections at time {lean}`t` are $`C^2` at
{lean}`x`, then $`2 Q_0(\varphi, \psi) = P(\varphi \psi) - \varphi P\psi - \psi P\varphi` at
$`(t, x)`. -/
theorem two_mul_nullFormQ₀ [FiniteDimensional ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφt : ContDiffAt ℝ 2 (fun s ↦ φ s x) t) (hψt : ContDiffAt ℝ 2 (fun s ↦ ψ s x) t)
    (hφx : ContDiffAt ℝ 2 (φ t) x) (hψx : ContDiffAt ℝ 2 (ψ t) x) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x := by
  have htime : deriv (deriv fun s ↦ φ s x * ψ s x) t =
      deriv (deriv fun s ↦ φ s x) t * ψ t x + 2 * (timeDeriv φ t x * timeDeriv ψ t x) +
        φ t x * deriv (deriv fun s ↦ ψ s x) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, timeDeriv_def] using
      iteratedDeriv_two_fun_mul hφt hψt
  simp only [nullFormQ₀_def, waveOp_def]
  rw [htime, hφx.laplacian_fun_mul hψx]
  ring

/-- *Leibniz's rule for the wave operator* for functions that are jointly $`C^2` at $`(t, x)` as
functions on $`\mathbb{R} \times E`:
$`2 Q_0(\varphi, \psi) = P(\varphi \psi) - \varphi P\psi - \psi P\varphi` at $`(t, x)`. -/
theorem two_mul_nullFormQ₀_of_contDiffAt [FiniteDimensional ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ}
    {x : E} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, x)) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x := by
  have htime : ∀ {u : ℝ → E → ℝ}, ContDiffAt ℝ 2 (Function.uncurry u) (t, x) →
      ContDiffAt ℝ 2 (fun s ↦ u s x) t := fun hu ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hu.comp t (contDiff_prodMk_left x).contDiffAt
  exact two_mul_nullFormQ₀ (htime hφ) (htime hψ) hφ.uncurry_left hψ.uncurry_left

end TauCeti
