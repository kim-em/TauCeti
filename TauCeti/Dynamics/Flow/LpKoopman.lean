/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` pullback representation of a measure-preserving flow

A continuous flow $`\phi`, a {name}`Flow` on $`X` with time $`\tau`, of an additive group $`\tau`
(for instance a real flow, $`\tau = \mathbb{R}`) is an action of $`\tau`, hence of the
multiplicative group {forward_lean}`Multiplicative τ`. When every time-$`t` map preserves a measure
$`\mu`, the $`L^p` pullback representation {name}`TauCeti.lpKoopman` of this action is
{forward}`Flow.lpKoopman` (applied to $`\Bbbk`, $`E`, $`p`, $`\mu`, $`\phi` and the proof
$`h\phi` that $`\phi` preserves $`\mu`), a {name}`ContRepresentation` over $`\Bbbk` of
{forward_lean}`Multiplicative τ` on the space {name}`MeasureTheory.Lp` of $`E`-valued
$`L^p(\mu)` classes, with
$`U_t f = f \circ \phi (-t)` almost everywhere ({forward}`Flow.coeFn_lpKoopman`), $`U_0 = 1`
({forward}`Flow.lpKoopman_zero`), $`U_{s + t} = U_s U_t` ({forward}`Flow.lpKoopman_add`) and
$`\|U_t f\| = \|f\|` ({forward}`Flow.norm_lpKoopman_apply`). For $`p = 2` and a Hilbert space $`E`
it is unitary ({forward}`Flow.isUnitary_lpKoopman`, {forward}`Flow.star_lpKoopman`). If negation on
$`\tau` is continuous, then for a Borel measure on an R₁ space that is inner regular for compact
sets on sets of finite measure and locally finite, and $`p \ne \infty`, the orbits
$`t \mapsto U_t f` are continuous ({forward}`Flow.continuous_lpKoopman_apply`).

## Main definitions

* {forward}`Flow.lpKoopman`: the representation
  $`\operatorname{ofAdd}(t) \mapsto (f \mapsto f \circ \phi(-t))` on
  $`\operatorname{Lp}(E, p, \mu)`.
-/

public section

namespace Flow

open MeasureTheory TauCeti
open scoped ENNReal

variable {τ X 𝕜 E : Type*} [TopologicalSpace τ] [AddGroup τ] [TopologicalSpace X]
  [MeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (ϕ : Flow τ X)
  (hϕ : ∀ t, MeasurePreserving (ϕ t) μ μ)

variable (𝕜 E) in
/-- The $`L^p` pullback representation of a measure-preserving flow, as a representation of
{lean}`Multiplicative τ`: $`U_t f = f \circ \phi (-t)`. -/
noncomputable def lpKoopman : ContRepresentation 𝕜 (Multiplicative τ) (Lp E p μ) :=
  letI := ϕ.toAddAction
  TauCeti.lpKoopman 𝕜 E p μ fun g ↦ hϕ (Multiplicative.toAdd g)

variable {p μ ϕ hϕ}

/-- $`U_t` is the pullback along {lean}`ϕ (-t)`. -/
theorem lpKoopman_apply (t : τ) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd t) f =
      Lp.compMeasurePreserving (ϕ (-t)) (hϕ (-t)) f :=
  letI := ϕ.toAddAction
  -- `(ofAdd t)⁻¹ • x` is `ϕ (-t) x` by definition of `Multiplicative` and `Flow.toAddAction`.
  TauCeti.lpKoopman_apply (Multiplicative.ofAdd t) f

/-- $`(U_t f)(x) = f (\phi (-t) x)` for almost every $`x`. -/
theorem coeFn_lpKoopman (t : τ) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd t) f =ᵐ[μ] fun x ↦ f (ϕ (-t) x) := by
  rw [lpKoopman_apply]
  exact Lp.coeFn_compMeasurePreserving f (hϕ (-t))

/-- $`U_0` is the identity. -/
theorem lpKoopman_zero : lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd 0) = 1 := by
  rw [ofAdd_zero, map_one]

/-- $`U_{s + t} = U_s U_t`. -/
theorem lpKoopman_add (s t : τ) :
    lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd (s + t)) =
      lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd s) *
        lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd t) := by
  rw [ofAdd_add, map_mul]

/-- Each $`U_t` is an isometry. -/
@[simp]
theorem norm_lpKoopman_apply (g : Multiplicative τ) (f : Lp E p μ) :
    ‖lpKoopman 𝕜 E p μ ϕ hϕ g f‖ = ‖f‖ :=
  letI := ϕ.toAddAction
  TauCeti.norm_lpKoopman_apply g f

/-- $`U_{-t}` moves {lean}`f` as far as $`U_t` does: $`\|U_{-t} f - f\| = \|U_t f - f\|`. -/
theorem norm_lpKoopman_neg_apply_sub (t : τ) (f : Lp E p μ) :
    ‖lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd (-t)) f - f‖ =
      ‖lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd t) f - f‖ :=
  letI := ϕ.toAddAction
  TauCeti.norm_lpKoopman_inv_apply_sub (Multiplicative.ofAdd t) f

/-- The $`L^2` pullback representation of a measure-preserving flow is unitary. -/
theorem isUnitary_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (lpKoopman 𝕜 E 2 μ ϕ hϕ).IsUnitary :=
  letI := ϕ.toAddAction
  TauCeti.isUnitary_lpKoopman

/-- On a Hilbert space {lean}`E`, the operator {name}`star` of the $`L^2` pullback by {lean}`g` is
the pullback by $`g^{-1}`. -/
@[simp]
theorem star_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (g : Multiplicative τ) :
    star (lpKoopman 𝕜 E 2 μ ϕ hϕ g) = lpKoopman 𝕜 E 2 μ ϕ hϕ g⁻¹ :=
  letI := ϕ.toAddAction
  TauCeti.star_lpKoopman g

/-- If negation on {lean}`τ` is continuous, then for a Borel measure on an R₁ space, inner regular
for compact sets on sets of finite measure and locally finite, and $`p \ne \infty`, the orbit
$`t \mapsto U_t f` of a continuous measure-preserving flow is continuous. -/
theorem continuous_lpKoopman_apply [ContinuousNeg τ] [BorelSpace X] [R1Space X]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (f : Lp E p μ) :
    Continuous fun t : τ ↦ lpKoopman 𝕜 E p μ ϕ hϕ (Multiplicative.ofAdd t) f := by
  let := ϕ.toAddAction
  -- `g • x` is `ϕ (toAdd g) x` by definition of `Multiplicative` and `Flow.toAddAction`.
  have : ContinuousSMul (Multiplicative τ) X :=
    ⟨ϕ.cont'.comp (continuous_toAdd.prodMap continuous_id)⟩
  exact (TauCeti.continuous_lpKoopman_apply hp f).comp continuous_ofAdd

end Flow
