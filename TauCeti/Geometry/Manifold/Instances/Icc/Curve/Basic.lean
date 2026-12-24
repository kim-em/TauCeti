/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Curves in a closed interval

A differentiable curve $`\beta : \mathbb{R} \to [a, b]` in the manifold with boundary $`[a, b]` has,
at every parameter, a derivative $`\operatorname{mfderiv}(\beta, s)` between one-dimensional tangent
spaces. It sends the unit vector of $`\mathbb{R}` to the ordinary derivative of $`\beta`, read in
$`\mathbb{R}`, times the unit tangent vector $`1` of the interval
({forward}`TauCeti.mfderiv_Icc_apply_one_eq_deriv_smul`), also at the endpoints, where the preferred
chart of the interval is a reflection. Likewise a differentiable map $`g : [a, b] \to [c, d]`
between closed intervals sends the unit tangent vector $`1` of $`[a, b]` to the derivative of $`g`
within $`[a, b]`, read in $`\mathbb{R}`, times the unit tangent vector $`1` of $`[c, d]`
({forward}`TauCeti.mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul`). The derivative of a curve
vanishes wherever the curve meets an endpoint, since such a parameter is an extremum of $`\beta`
({forward}`TauCeti.deriv_coe_eq_zero_of_coe_notMem_Ioo`). In particular a curve that sits at $`a`
before a parameter $`s_0` and at $`b` after a parameter $`s_1` has derivative $`0` outside
$`(s_0, s_1)` ({forward}`TauCeti.deriv_coe_eq_zero_of_notMem_Ioo`).

Such curves reparametrize the time of a diffeotopy, as for the continuation maps of Floer theory,
where a cutoff $`\beta` runs from $`0` to $`1`: the chain rule through $`\beta` then reads the time
derivative of the diffeotopy against $`\beta'`.
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

variable {a b : ℝ} [hab : Fact (a < b)]

/-- The derivative of a curve {lean}`β` in $`[a, b]` sends the unit vector of $`\mathbb{R}` to the
derivative of {lean}`β`, read in $`\mathbb{R}`, times the unit tangent vector $`1` of the interval,
including at the endpoints. -/
theorem mfderiv_Icc_apply_one_eq_deriv_smul {β : ℝ → Icc a b} {s : ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) β s) :
    mfderiv 𝓘(ℝ) (𝓡∂ 1) β s 1 =
      deriv (fun σ ↦ (β σ : ℝ)) s • (1 : TangentSpace (𝓡∂ 1) (β s)) := by
  -- Compare both sides after the injective derivative of the inclusion `[a, b] → ℝ`.
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_Icc (β s)
  refine e.injective ?_
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) (β s) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [← e.coe_coe, map_smul, he, ← mfderiv_comp_apply (hg := hval) (hf := hβ),
    mfderiv_subtypeVal_Icc_one]
  have hd : HasDerivAt (Subtype.val ∘ β) (deriv (fun σ ↦ (β σ : ℝ)) s) s :=
    (mdifferentiableAt_iff_differentiableAt.1 (hval.comp s hβ)).hasDerivAt
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
  -- The tangent space of `ℝ` is `ℝ` by definition, where `c • 1 = c * 1`.
  exact (one_smul ℝ _).trans (mul_one (deriv (fun σ ↦ (β σ : ℝ)) s)).symm

/-- The derivative of a map $`g : [a, b] \to [c, d]` between closed intervals sends the unit tangent
vector $`1` of $`[a, b]` to the derivative of {lean}`g` within $`[a, b]`, read in $`\mathbb{R}` and
extended to $`\mathbb{R}` through the projection onto $`[a, b]`, times the unit tangent vector $`1`
of $`[c, d]`. This holds also at the endpoints, where the derivative within $`[a, b]` is one-sided.
-/
theorem mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul {c d : ℝ} [Fact (c < d)]
    {g : Icc a b → Icc c d} {x : Icc a b} (hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g x) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) g x 1 =
      derivWithin (fun t ↦ (g (projIcc a b hab.out.le t) : ℝ)) (Icc a b) x •
        (1 : TangentSpace (𝓡∂ 1) (g x)) := by
  -- Compare both sides after the injective derivative of the inclusion `[c, d] → ℝ`.
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_Icc (g x)
  refine e.injective ?_
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc c d → ℝ) (g x) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [← e.coe_coe, map_smul, he, ← mfderiv_comp_apply (hg := hval) (hf := hg),
    mfderiv_subtypeVal_Icc_one, ← mfderivWithin_comp_projIcc_one, mfderivWithin_eq_fderivWithin]
  -- `derivWithin` is `fderivWithin` applied to `1`, and the tangent space of `ℝ` is `ℝ` by
  -- definition, where `r • 1 = r * 1`.
  exact (mul_one (derivWithin (fun t ↦ (g (projIcc a b hab.out.le t) : ℝ)) (Icc a b) x)).symm

omit hab in
/-- The derivative, read in $`\mathbb{R}`, of a curve {lean}`β` in $`[a, b]` vanishes where
{lean}`β` meets an endpoint: such a parameter is an extremum of {lean}`β`. -/
theorem deriv_coe_eq_zero_of_coe_notMem_Ioo (β : ℝ → Icc a b) {s : ℝ}
    (hs : (β s : ℝ) ∉ Ioo a b) : deriv (fun σ ↦ (β σ : ℝ)) s = 0 := by
  have hb := (β s).property
  rcases eq_or_lt_of_le hb.1 with h | h
  · exact IsLocalMin.deriv_eq_zero
      (.of_forall fun σ ↦ (le_of_eq h.symm).trans (β σ).property.1)
  · have h' : (β s : ℝ) = b := le_antisymm hb.2 (not_lt.1 fun h' ↦ hs ⟨h, h'⟩)
    exact IsLocalMax.deriv_eq_zero
      (.of_forall fun σ ↦ (β σ).property.2.trans (le_of_eq h'.symm))

omit hab in
/-- A curve {lean}`β` in $`[a, b]` that sits at {lean}`a` for $`s \le s_0` and at {lean}`b` for
$`s \ge s_1`, such as a cutoff running from one end of the interval to the other, has derivative
$`0`, read in $`\mathbb{R}`, outside $`(s_0, s_1)`. -/
theorem deriv_coe_eq_zero_of_notMem_Ioo {β : ℝ → Icc a b} {s₀ s₁ : ℝ}
    (hβ₀ : ∀ s ≤ s₀, (β s : ℝ) = a) (hβ₁ : ∀ s ≥ s₁, (β s : ℝ) = b) {s : ℝ}
    (hs : s ∉ Ioo s₀ s₁) : deriv (fun σ ↦ (β σ : ℝ)) s = 0 := by
  refine deriv_coe_eq_zero_of_coe_notMem_Ioo β ?_
  rcases le_or_gt s s₀ with hs₀ | hs₀
  · simp [hβ₀ s hs₀]
  · simp [hβ₁ s (not_lt.1 fun hs₁ ↦ hs ⟨hs₀, hs₁⟩)]

end TauCeti
