/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisor cohomology on the Riemann sphere

For a divisor $`D` on the Riemann sphere $`\mathbb{P}^1` = {lean}`OnePoint ℂ`, specializing
Riemann–Roch for divisor sheaves
({name}`TauCeti.RiemannSurface.finrank_divisorSheaf_euler_characteristic`) to
$`h^1(\mathcal{O}) = 0` shows that $`h^0(\mathcal{O}(D)) - h^1(\mathcal{O}(D)) = \deg D + 1`. Since
$`h^0(\mathcal{O}(D)) = 0` for $`\deg D < 0` and $`h^1` does not increase with $`D`, we obtain

$`h^0(\mathcal{O}(D)) = \max(\deg D + 1, 0)` and $`h^1(\mathcal{O}(D)) = \max(-\deg D - 1, 0)`.

In particular a divisor of degree $`-1`, such as $`-[x]`, has $`(h^0, h^1) = (0, 0)`, and a divisor
of degree $`-2` has $`(h^0, h^1) = (0, 1)`. Serre duality is not asserted for curves of higher
genus.

## Main results

All declarations are in the namespace TauCeti.RiemannSurface.

* {forward (full := TauCeti.RiemannSurface.finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere)}`finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere`:
  $`h^0(\mathcal{O}(D)) - h^1(\mathcal{O}(D)) = \deg D + 1`.
* {forward (full := TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_sphere_of_neg_one_le_degree)}`finrank_divisorCechCohomology_one_sphere_of_neg_one_le_degree`
  and
  {forward (full := TauCeti.RiemannSurface.isZero_divisorCechCohomology_one_sphere_of_neg_one_le_degree)}`isZero_divisorCechCohomology_one_sphere_of_neg_one_le_degree`:
  $`h^1(\mathcal{O}(D)) = 0` for $`\deg D \ge -1`.
* {forward (full := TauCeti.RiemannSurface.finrank_divisorSheaf_globalSections_sphere)}`finrank_divisorSheaf_globalSections_sphere`
  and
  {forward (full := TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_sphere)}`finrank_divisorCechCohomology_one_sphere`:
  the closed dimension formulas.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §§16-17.
-/

public noncomputable section

open CategoryTheory Limits OnePoint Opposite
open TauCeti.AlgebraicGeometry

namespace TauCeti.RiemannSurface

/-- *Riemann–Roch on $`\mathbb{P}^1`.* $`h^0(\mathcal{O}(D)) - h^1(\mathcal{O}(D)) = \deg D + 1`. -/
theorem finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere
    (D : WeilDivisor (OnePoint ℂ)) :
    (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
      Module.finrank ℂ (divisorCechCohomology D 1) = WeilDivisor.degree D + 1 := by
  have := (finiteDimensional_divisorCechCohomology_zero_iff (X := OnePoint ℂ) 1).1 inferInstance
  rw [finrank_divisorSheaf_euler_characteristic, analyticGenus_eq_finrank_divisorCechCohomology,
    finrank_divisorCechCohomology_zero_one_sphere]
  simp

/-- $`h^1(\mathcal{O}(D)) = 0` on $`\mathbb{P}^1` when $`\deg D \ge -1`. -/
theorem finrank_divisorCechCohomology_one_sphere_of_neg_one_le_degree
    {D : WeilDivisor (OnePoint ℂ)} (hD : -1 ≤ WeilDivisor.degree D) :
    Module.finrank ℂ (divisorCechCohomology D 1) = 0 := by
  obtain ⟨E, hle, hE⟩ : ∃ E ≤ D, WeilDivisor.degree E = -1 :=
    ⟨D - (WeilDivisor.degree D + 1) • WeilDivisor.ofPoint ∞,
      sub_le_self _ (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by omega)), by simp⟩
  have h := finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere E
  rw [finrank_divisorSheaf_eq_zero_of_degree_neg (by omega), hE] at h
  have := finrank_divisorCechCohomology_one_le_of_le hle
  omega

/-- $`H^1(\mathcal{O}(D))` vanishes on $`\mathbb{P}^1` when $`\deg D \ge -1`. -/
theorem isZero_divisorCechCohomology_one_sphere_of_neg_one_le_degree
    {D : WeilDivisor (OnePoint ℂ)} (hD : -1 ≤ WeilDivisor.degree D) :
    IsZero (divisorCechCohomology D 1) :=
  ModuleCat.isZero_iff_subsingleton.2 <| Module.finrank_zero_iff.1 <|
    finrank_divisorCechCohomology_one_sphere_of_neg_one_le_degree hD

/-- *The dimension of $`H^0` of a divisor sheaf on $`\mathbb{P}^1`.*
$`h^0(\mathcal{O}(D)) = \max(\deg D + 1, 0)`. -/
@[simp]
theorem finrank_divisorSheaf_globalSections_sphere (D : WeilDivisor (OnePoint ℂ)) :
    Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) = (WeilDivisor.degree D + 1).toNat := by
  have h := finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere D
  rcases le_or_gt 0 (WeilDivisor.degree D) with hD | hD
  · rw [finrank_divisorCechCohomology_one_sphere_of_neg_one_le_degree (by omega)] at h
    omega
  · rw [finrank_divisorSheaf_eq_zero_of_degree_neg hD]
    omega

/-- *The dimension of $`H^1` of a divisor sheaf on $`\mathbb{P}^1`.*
$`h^1(\mathcal{O}(D)) = \max(-\deg D - 1, 0)`. -/
@[simp]
theorem finrank_divisorCechCohomology_one_sphere (D : WeilDivisor (OnePoint ℂ)) :
    Module.finrank ℂ (divisorCechCohomology D 1) = (-WeilDivisor.degree D - 1).toNat := by
  have h := finrank_divisorSheaf_globalSections_sub_finrank_divisorCechCohomology_one_sphere D
  rw [finrank_divisorSheaf_globalSections_sphere] at h
  omega

end TauCeti.RiemannSurface
