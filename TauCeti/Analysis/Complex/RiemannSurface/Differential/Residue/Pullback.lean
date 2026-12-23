/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues of pulled-back $`1`-forms

Let $`f : X \to Y` be a holomorphic map of Riemann surfaces and $`\omega` a $`1`-form on $`Y`.
Pullback multiplies the residue by the local multiplicity:

$`\operatorname{Res}_x (f^* \omega) = m_x(f) \cdot \operatorname{Res}_{f(x)} \omega`
({forward}`TauCeti.RiemannSurface.OneForm.residue_pullback`).

In charts at $`x` and $`f(x)` write $`\omega = a(w) dw` and let $`g` be the coordinate
representative of $`f`. Then $`f^* \omega = a(g(z)) g'(z) \, dz`, and near $`x` the map $`g` is an
$`m_x(f)`-fold branched cover in the local normal form $`g(x) + z^m`, each of whose sheets
contributes $`\operatorname{Res}_{f x} \omega`. The computation is the branched change of variables
for residues ({name}`TauCeti.Contour.residue_comp_mul_deriv_eq_analyticOrderNatAt_mul`), with the
local multiplicity as the order of vanishing of $`g - g(x)`. No nonconstancy hypothesis is needed:
if $`f` is constant near $`x`, both sides vanish. Nor is any hypothesis on $`\omega`: if its
coefficient is not differentiable on a punctured neighbourhood of the coordinate of $`f(x)`, both
residues are the junk value $`0`.

Summing over a finite fibre gives the fibre formula
$`\sum_{x \in f^{-1}(y)} \operatorname{Res}_x (f^* \omega) = \left(\sum_{x \in f^{-1}(y)} m_x(f)\right) \cdot \operatorname{Res}_y \omega`
({forward}`TauCeti.RiemannSurface.OneForm.sum_residue_pullback_eq_fiberMultiplicitySum_mul`), which
for a finite holomorphic map from a compact Riemann surface to a connected one is
$`\sum_{x \in f^{-1}(y)} \operatorname{Res}_x (f^* \omega) = \deg f \cdot \operatorname{Res}_y \omega`
({forward}`TauCeti.RiemannSurface.OneForm.sum_residue_pullback_eq_degree_mul`).

## References

* Rick Miranda, _Algebraic Curves and Riemann Surfaces_, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter IV §1 (pullback of meromorphic $`1`-forms and its
  effect on orders and residues).
* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §9 (the residue of a meromorphic differential form).
-/

public noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface.OneForm

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {ω : OneForm Y}

/-- *Residue of a pulled-back $`1`-form.* If {lean}`f` is holomorphic near {lean}`x`, then for every
$`1`-form {lean}`ω` the residue of {lean}`ω.pullback f` at {lean}`x` is the local multiplicity of
{lean}`f` at {lean}`x` times the residue of {lean}`ω` at {lean}`f x`. If {lean}`f` is constant near
{lean}`x`, both sides vanish. -/
theorem residue_pullback {f : X → Y} {x : X} (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    (ω.pullback f).residue x = localMultiplicity f x * ω.residue (f x) := by
  have hcx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h := Contour.residue_comp_mul_deriv_eq_analyticOrderNatAt_mul
    (f := ω.coeff (chartAt ℂ (f x))) (φ := (chartAt ℂ (f x) ∘ f) ∘ (chartAt ℂ x).symm)
    (p := chartAt ℂ x x) (analyticAt_chartAt_comp_comp_chartAt_symm hf)
  simp only [comp_apply, hcx] at h
  rw [residue_def, Contour.residue_congr_nhdsNE
    ((coeff_pullback_eventuallyEq ω hf).filter_mono nhdsWithin_le_nhds), localMultiplicity_def,
    residue_def]
  exact h

/-- *Fibre sum of residues of a pulled-back $`1`-form.* If the fibre of {lean}`f` over {lean}`y` is
finite and {lean}`f` is holomorphic near each of its points, then for every $`1`-form {lean}`ω` the
residues of {lean}`ω.pullback f` over the fibre add up to the fibre multiplicity sum of {lean}`f` at
{lean}`y` times the residue of {lean}`ω` at {lean}`y`.
-/
theorem sum_residue_pullback_eq_fiberMultiplicitySum_mul {f : X → Y} {y : Y}
    (hy : (f ⁻¹' {y}).Finite)
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ∑ x ∈ hy.toFinset, (ω.pullback f).residue x = fiberMultiplicitySum f y * ω.residue y := by
  rw [fiberMultiplicitySum_eq_sum hy, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : f x ∈ ({y} : Set Y) := hy.mem_toFinset.1 hx
  rw [mem_singleton_iff] at hx'
  rw [residue_pullback (hf x (hy.mem_toFinset.1 hx)), hx']

/-- *Fibre sum of residues for a finite holomorphic map.* For a finite holomorphic map {lean}`f`
from a compact Riemann surface to a connected Riemann surface and every $`1`-form {lean}`ω` on the
target,
$`\sum_{x \in f^{-1}(y)} \operatorname{Res}_x (f^* \omega) = \deg f \cdot \operatorname{Res}_y \omega`.
-/
theorem sum_residue_pullback_eq_degree_mul [CompactSpace X] [T2Space X] [T2Space Y]
    [PreconnectedSpace Y] (f : FiniteHolomorphicMap X Y) (y : Y) :
    ∑ x ∈ (f.finite_fiber y).toFinset, (ω.pullback f).residue x = degree f * ω.residue y := by
  rw [sum_residue_pullback_eq_fiberMultiplicitySum_mul (f.finite_fiber y)
      fun _ _ ↦ .of_forall fun z ↦ f.holomorphic z,
    fiberMultiplicitySum_eq_degree f.holomorphic f.not_eventuallyConst]

end TauCeti.RiemannSurface.OneForm
