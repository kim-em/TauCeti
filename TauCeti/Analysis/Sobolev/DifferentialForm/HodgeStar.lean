/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Covector
public import TauCeti.Analysis.Sobolev.DifferentialForm.Lp
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge star of $`L^p` differential forms

For an orientation $`o` of $`\mathbb{R}^n` and $`k + l = n`, the Hodge star of covectors
{name}`Orientation.covectorHodgeStar` is a linear isometry for the Gram norm. Applied pointwise, it
is a linear isometric equivalence {forward}`Orientation.lpFormHodgeStar` over $`\mathbb{R}` from the
$`L^p` forms of degree $`k` to those of the complementary degree $`l` on an open set $`\Omega`. It
satisfies
$`\star\star = (-1)^{kl}`, changes sign with the orientation, and for $`p = 2` its adjoint is
$`(-1)^{kl} \star`: $`\langle \star u, v \rangle = (-1)^{kl} \langle u, \star v \rangle`.

This adjointness is intended for later use: together with integration by parts, it relates a
weak codifferential $`\delta = \pm \star d \star` to the adjoint of the weak exterior derivative.

## Main definitions

* {forward}`Orientation.lpFormHodgeStar`: the pointwise Hodge star of $`L^p` forms.

## Main results

* {forward}`Orientation.coeFn_lpFormHodgeStar`: it is the Hodge star of covectors almost everywhere.
* {forward}`Orientation.lpFormHodgeStar_lpFormHodgeStar`: $`\star\star u = (-1)^{kl} u`.
* {forward}`Orientation.inner_lpFormHodgeStar_left`:
  $`\langle \star u, v \rangle = (-1)^{kl} \langle u, \star v \rangle` in $`L^2`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Module TauCeti
open scoped ENNReal EuclideanSpace RealInnerProductSpace

namespace Orientation

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k l : ℕ}
  (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))

/-- The Hodge star of $`L^p` forms of degree {lean}`k` into $`L^p` forms of degree {lean}`l`, for
$`k + l = n`: the Hodge star of covectors {name}`Orientation.covectorHodgeStar` applied pointwise.
-/
def lpFormHodgeStar (hkl : k + l = n) : LpForm Ω p k ≃ₗᵢ[ℝ] LpForm Ω p l :=
  (o.covectorHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm)).compLpₗᵢ p _

/-- The Hodge star of an $`L^p` form is almost everywhere the Hodge star of its values. -/
theorem coeFn_lpFormHodgeStar (hkl : k + l = n) (u : LpForm Ω p k) :
    o.lpFormHodgeStar hkl u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ o.covectorHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm) (u x) :=
  LinearIsometryEquiv.coeFn_compLpₗᵢ _ u

/-- *The square of the Hodge star of $`L^p` forms*: $`\star\star u = (-1)^{kl} u` for an $`L^p` form
{lean}`u` of degree {lean}`k`, where $`k + l = n`. -/
theorem lpFormHodgeStar_lpFormHodgeStar (hkl : k + l = n) (hlk : l + k = n) (u : LpForm Ω p k) :
    o.lpFormHodgeStar hlk (o.lpFormHodgeStar hkl u) = (-1 : ℝ) ^ (k * l) • u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpFormHodgeStar o hlk (o.lpFormHodgeStar hkl u),
    coeFn_lpFormHodgeStar o hkl u, Lp.coeFn_smul ((-1 : ℝ) ^ (k * l)) u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, covectorHodgeStar_covectorHodgeStar, Pi.smul_apply]

/-- The inverse of the Hodge star of $`L^p` forms is $`(-1)^{k l}` times the Hodge star in the
complementary degree. -/
theorem lpFormHodgeStar_symm_apply (hkl : k + l = n) (hlk : l + k = n) (v : LpForm Ω p l) :
    (o.lpFormHodgeStar hkl).symm v = (-1 : ℝ) ^ (k * l) • o.lpFormHodgeStar hlk v := by
  refine Lp.ext ?_
  rw [lpFormHodgeStar, LinearIsometryEquiv.compLpₗᵢ_symm]
  filter_upwards
    [(o.covectorHodgeStar (hkl.trans finrank_euclideanSpace_fin.symm)).symm.coeFn_compLpₗᵢ v,
    coeFn_lpFormHodgeStar o hlk v,
    Lp.coeFn_smul ((-1 : ℝ) ^ (k * l)) (o.lpFormHodgeStar hlk v)] with x h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, covectorHodgeStar_symm_apply]

/-- Reversing the orientation negates the Hodge star of $`L^p` forms. -/
@[simp]
theorem lpFormHodgeStar_neg_orientation (hkl : k + l = n) (u : LpForm Ω p k) :
    (-o).lpFormHodgeStar hkl u = -o.lpFormHodgeStar hkl u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpFormHodgeStar (-o) hkl u, coeFn_lpFormHodgeStar o hkl u,
    Lp.coeFn_neg (o.lpFormHodgeStar hkl u)] with x h₁ h₂ h₃
  rw [h₁, h₃, Pi.neg_apply, h₂, covectorHodgeStar_neg_orientation]

/-- *The adjoint of the Hodge star of $`L^2` forms*:
$`\langle \star u, v \rangle = (-1)^{kl} \langle u, \star v \rangle` for an $`L^2` form {lean}`u` of
degree {lean}`k` and an $`L^2` form {lean}`v` of degree {lean}`l`, where $`k + l = n`. -/
theorem inner_lpFormHodgeStar_left (hkl : k + l = n) (hlk : l + k = n) (u : LpForm Ω 2 k)
    (v : LpForm Ω 2 l) :
    ⟪o.lpFormHodgeStar hkl u, v⟫ = (-1 : ℝ) ^ (k * l) * ⟪u, o.lpFormHodgeStar hlk v⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpFormHodgeStar o hkl u, coeFn_lpFormHodgeStar o hlk v] with x h₁ h₂
  rw [h₁, h₂, inner_covectorHodgeStar_left]

end Orientation
