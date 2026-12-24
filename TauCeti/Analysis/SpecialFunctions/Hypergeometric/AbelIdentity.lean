/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Complex.ScalarLinear
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.ODE.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# Abel's identity for the hypergeometric equation

For solutions $`f`, $`g` of the hypergeometric equation (DLMF 15.10.1)

$`z (1 - z) w'' + (c - (a + b + 1) z) w' - a b w = 0`

the Wronskian $`\mathcal{W}\{f, g\} = f g' - f' g` satisfies Abel's identity
$`\mathcal{W}' = -((c - (a + b + 1) z)/(z (1 - z))) \mathcal{W}` at every point other than $`0` and
$`1` where $`f`, $`g` and their derivatives are differentiable. Consequently, on a connected open
subset of {lean}`Complex.slitPlane ∩ {z : ℂ | 1 - z ∈ Complex.slitPlane}` the Wronskian is a
constant multiple of $`z^{-c} (1 - z)^{c-a-b-1}`, and on any connected open set two solutions whose
Wronskian is nonzero at one point span all solutions.

The statements are about arbitrary solutions, so they do not need a definition of the Gauss
function. The Wronskian is written out as
$`f(z) \cdot \operatorname{deriv}(g, z) - \operatorname{deriv}(f, z) \cdot g(z)`.

Abel's identity is the case $`P = z (1 - z)` of
{name}`DifferentiableAt.hasDerivAt_wronskian_of_secondOrderLinearEquation`, and the span criterion
is the case of {name}`IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation` whose leading
coefficient $`z (1 - z)` is nonzero off $`\{0, 1\}`. The cut-plane formula compares the Wronskian
with the power product $`z^{-c} (1 - z)^{c-a-b-1}`, both solutions of $`y' = -p y` with
$`p = (c - (a + b + 1) z)/(z (1 - z))`, by {name}`IsOpen.exists_eq_const_mul_of_hasDerivAt_mul`.

## Main results

* {forward}`TauCeti.hasDerivAt_wronskian_of_hypergeometricEquation`: Abel's identity.
* {forward}`IsOpen.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation`: the
  Wronskian is a constant multiple of $`z^{-c} (1 - z)^{c-a-b-1}` on a connected open set in the
  cut plane.
* {forward}`IsOpen.exists_eq_mul_add_mul_of_hypergeometricEquation`: the span criterion.

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §15.10,
  {url}`https://dlmf.nist.gov/15.10`.
-/

public section

open Complex Filter Set
open scoped Topology

namespace TauCeti

variable {a b c : ℂ} {U : Set ℂ}

/-- *Abel's identity* for the hypergeometric equation (DLMF 15.10.1): if {lean}`f`, {lean}`g`, $`f'`
and $`g'` are differentiable at a point $`z \ne 0, 1` where {lean}`f` and {lean}`g` solve 15.10.1,
then the Wronskian $`\mathcal{W}\{f, g\} = f g' - f' g` has derivative
$`-((c - (a + b + 1) z)/(z (1 - z))) \mathcal{W}\{f, g\}` at {lean}`z`. -/
theorem hasDerivAt_wronskian_of_hypergeometricEquation {f g : ℂ → ℂ} {z : ℂ} (hz₀ : z ≠ 0)
    (hz₁ : z ≠ 1) (hf : DifferentiableAt ℂ f z) (hdf : DifferentiableAt ℂ (deriv f) z)
    (hg : DifferentiableAt ℂ g z) (hdg : DifferentiableAt ℂ (deriv g) z)
    (hf' : z * (1 - z) * deriv (deriv f) z + (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0)
    (hg' : z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z - a * b * g z = 0) :
    HasDerivAt (fun ζ => f ζ * deriv g ζ - deriv f ζ * g ζ)
      (-((c - (a + b + 1) * z) / (z * (1 - z))) * (f z * deriv g z - deriv f z * g z)) z := by
  refine hf.hasDerivAt_wronskian_of_secondOrderLinearEquation
    (mul_ne_zero hz₀ (sub_ne_zero.mpr hz₁.symm)) hdf hg hdg (R := -(a * b)) ?_ ?_
  · linear_combination hf'
  · linear_combination hg'

/-- The power product $`z^{-c} (1 - z)^{c-a-b-1}` satisfies $`y' = -p y` with the coefficient
$`p = (c - (a + b + 1) z)/(z (1 - z))` of 15.10.1, where {lean}`z` and $`1 - z` lie in the slit
plane. -/
private theorem hasDerivAt_cpow_mul_one_sub_cpow {z : ℂ} (hz : z ∈ slitPlane)
    (hz' : 1 - z ∈ slitPlane) :
    HasDerivAt (fun ζ => ζ ^ (-c) * (1 - ζ) ^ (c - a - b - 1))
      (-((c - (a + b + 1) * z) / (z * (1 - z))) * (z ^ (-c) * (1 - z) ^ (c - a - b - 1))) z := by
  have hz₀ : z ≠ 0 := slitPlane_ne_zero hz
  have hz₁ : 1 - z ≠ 0 := slitPlane_ne_zero hz'
  have hp := (hasDerivAt_id z).cpow_const (c := -c) hz
  have hr := ((hasDerivAt_id z).const_sub 1).cpow_const (c := c - a - b - 1) hz'
  refine (hp.mul hr).congr_deriv ?_
  simp only [id]
  rw [cpow_sub (-c) 1 hz₀, cpow_sub (c - a - b - 1) 1 hz₁, cpow_one, cpow_one]
  field_simp
  ring

/-- *The Wronskian in the cut plane* (DLMF 15.10.1, Abel's identity integrated): if {lean}`f` and
{lean}`g` solve 15.10.1 on a connected open set {lean}`U ⊆ slitPlane ∩ {z : ℂ | 1 - z ∈ slitPlane}`,
then $`\mathcal{W}\{f, g\} = C z^{-c} (1 - z)^{c-a-b-1}` on {lean}`U` for a constant $`C`. -/
theorem _root_.IsOpen.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation
    {f g : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : ∀ z ∈ U, z ∈ slitPlane ∧ 1 - z ∈ slitPlane)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf' : ∀ z ∈ U, z * (1 - z) * deriv (deriv f) z + (c - (a + b + 1) * z) * deriv f z -
      a * b * f z = 0)
    (hg' : ∀ z ∈ U, z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z -
      a * b * g z = 0) :
    ∃ C : ℂ, ∀ z ∈ U, f z * deriv g z - deriv f z * g z =
      C * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 0 ∧ z ≠ 1 :=
    ⟨slitPlane_ne_zero (hUs z hz).1, fun h => slitPlane_ne_zero (hUs z hz).2 (by rw [h, sub_self])⟩
  -- The power product is nonzero at `z₀`, and both sides satisfy `y′ = −p y` on `U`.
  have habel := hU.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation
    (S := univ) (P := fun z => z * (1 - z)) (Q := fun z => c - (a + b + 1) * z)
    (R := fun _ => -(a * b)) (fun z hz => mul_ne_zero (hne z hz.1).1
      (sub_ne_zero.mpr (hne z hz.1).2.symm)) hf hg
    (fun z hz => by linear_combination hf' z hz.1) (fun z hz => by linear_combination hg' z hz.1)
  obtain ⟨C, hC⟩ := hU.exists_eq_const_mul_of_hasDerivAt_mul hUc dense_univ
    (p := fun z => -((c - (a + b + 1) * z) / (z * (1 - z)))) habel.1
    (v := fun z => z ^ (-c) * (1 - z) ^ (c - a - b - 1))
    (fun z hz => ((hasDerivAt_cpow_mul_one_sub_cpow (a := a) (b := b) (c := c) (hUs z hz).1
      (hUs z hz).2).differentiableAt.differentiableWithinAt)) hz₀
    (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hUs z₀ hz₀).1)))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hUs z₀ hz₀).2))))
    habel.2 (fun z hz => hasDerivAt_cpow_mul_one_sub_cpow (hUs z hz.1).1 (hUs z hz.1).2)
  exact ⟨C, fun z hz => (hC z hz).trans (mul_assoc _ _ _).symm⟩

/-- *The span criterion* for the hypergeometric equation: if {lean}`f₁` and {lean}`f₂` solve 15.10.1
on a connected open set {lean}`U`, and $`\mathcal{W}\{f_1, f_2\}` is nonzero at a point
$`z_0 \in U`, then every solution {lean}`w` on {lean}`U` is $`A f_1 + B f_2` with constants $`A`,
$`B`. The set {lean}`U` may contain the singular points $`0` and $`1`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_of_hypergeometricEquation {f₁ f₂ w : ℂ → ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf₁ : DifferentiableOn ℂ f₁ U) (hf₂ : DifferentiableOn ℂ f₂ U)
    (hw : DifferentiableOn ℂ w U)
    (hf₁' : ∀ z ∈ U, z * (1 - z) * deriv (deriv f₁) z + (c - (a + b + 1) * z) * deriv f₁ z -
      a * b * f₁ z = 0)
    (hf₂' : ∀ z ∈ U, z * (1 - z) * deriv (deriv f₂) z + (c - (a + b + 1) * z) * deriv f₂ z -
      a * b * f₂ z = 0)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hW : f₁ z₀ * deriv f₂ z₀ - deriv f₁ z₀ * f₂ z₀ ≠ 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * f₁ z + B * f₂ z := by
  -- The leading coefficient `z (1 − z)` vanishes only at `0` and `1`.
  have hS : Dense ({0}ᶜ ∩ {1}ᶜ : Set ℂ) := by
    simpa only [Set.sdiff_eq] using (dense_compl_singleton (0 : ℂ)).sdiff_singleton 1
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc hS (P := fun z => z * (1 - z))
    (Q := fun z => c - (a + b + 1) * z) (R := fun _ => -(a * b))
    (fun z hz => mul_ne_zero hz.2.1 (sub_ne_zero.mpr (Ne.symm hz.2.2))) hf₁ hf₂ hw
    (fun z hz => by linear_combination hf₁' z hz.1)
    (fun z hz => by linear_combination hf₂' z hz.1) (fun z hz => by linear_combination hw' z hz.1)
    hz₀ hW

end TauCeti
