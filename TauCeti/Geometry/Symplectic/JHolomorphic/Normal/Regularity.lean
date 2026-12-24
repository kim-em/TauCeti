/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Regularity.Differentiable
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Model
import Mathlib.Analysis.Complex.CauchyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiable pseudoholomorphic curves of the linear normal model are $`C^1`

The almost complex structure $`J_N`, given by {name}`TauCeti.normalModelStructure` applied to $`\nu`
and $`\mu` on $`\mathbb{C} \times \mathbb{C}` is the linear model of the normal bundle of a
pseudoholomorphic curve, determined by the real Cauchy–Riemann operator
$`D s = \bar\partial s + \nu s + \mu \bar s`. A map $`u = (f, v)` from a planar domain is
$`J_N`-holomorphic at a point exactly when $`f` is complex differentiable and $`v` is real
differentiable there with $`\bar\partial v + \overline{f'} (\nu(f) v + \mu(f) \bar v) = 0`
({name}`TauCeti.isJHolomorphicAt_prodMk_normalModelStructure_iff`).

Pseudoholomorphicity at every point of an open set $`\Omega` only asks for the derivative of $`u` to
exist pointwise. This file shows that for Hölder continuous $`\nu` and $`\mu` this already makes
$`u` of class $`C^1` on $`\Omega`
({forward}`TauCeti.IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure`). The base component
$`f` is holomorphic, and the fibre component $`v` solves the linear equation
$`\bar\partial v + a v + b \bar v = 0` at every point, with $`a = \overline{f'} \nu(f)` and
$`b = \overline{f'} \mu(f)` Hölder on the compact subsets of $`\Omega`
({name}`TauCeti.exists_holderOnWith_conj_deriv_mul_comp`); such pointwise solutions are $`C^1`
({name}`TauCeti.contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith`). So statements about
$`C^1` pseudoholomorphic discs of $`J_N` apply to every disc that is pseudoholomorphic pointwise.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918 (the linear normal model of a pseudoholomorphic curve).
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped NNReal ComplexConjugate

namespace TauCeti

/-- *Differentiable $`J_N`-holomorphic curves are $`C^1`.* Let {lean}`ν` and {lean}`μ` be
{lean}`α`-Hölder on the compact subsets of a set $`U \subseteq \mathbb{C}`, for some $`\alpha > 0`,
and let $`u : \mathbb{C} \to \mathbb{C} \times \mathbb{C}` be pseudoholomorphic on an open set
{lean}`Ω`, for the standard structure on the source and the normal model structure
$`J_N = \operatorname{normalModelStructure}(\nu, \mu)` on the target, with base component in
{lean}`U`. Then {lean}`u` is of class $`C^1` on {lean}`Ω`. Only the pointwise existence of the
derivative of {lean}`u` is assumed. -/
theorem IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure {ν μ : ℂ → ℂ} {U : Set ℂ}
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K) {u : ℂ → ℂ × ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω)
    (hu : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure ν μ) u Ω)
    (hU : MapsTo (fun t ↦ (u t).1) Ω U) :
    ContDiffOn ℝ 1 u Ω := by
  set f : ℂ → ℂ := fun t ↦ (u t).1
  set v : ℂ → ℂ := fun t ↦ (u t).2
  have hat (t : ℂ) (ht : t ∈ Ω) := (isJHolomorphicAt_prodMk_normalModelStructure_iff
    (f := f) (v := v)).1 ((hΩ.isJHolomorphicOn_iff.1 hu) t ht)
  have hf : DifferentiableOn ℂ f Ω := fun t ht ↦ (hat t ht).1.differentiableWithinAt
  have hv := contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith (Ω := ⟨Ω, hΩ⟩)
    (a := fun t ↦ conj (deriv f t) * ν (f t)) (b := fun t ↦ conj (deriv f t) * μ (f t))
    (lt_min hα one_pos) (fun t ht ↦ (hat t ht).2.1)
    (fun t ht ↦ by linear_combination (hat t ht).2.2)
    (fun _ hKΩ hK ↦ exists_holderOnWith_conj_deriv_mul_comp hΩ hf hα hν hKΩ hK (hU.mono_left hKΩ))
    (fun _ hKΩ hK ↦ exists_holderOnWith_conj_deriv_mul_comp hΩ hf hα hμ hKΩ hK (hU.mono_left hKΩ))
  exact ((hf.contDiffOn hΩ).restrict_scalars ℝ).prodMk hv.1

end TauCeti
