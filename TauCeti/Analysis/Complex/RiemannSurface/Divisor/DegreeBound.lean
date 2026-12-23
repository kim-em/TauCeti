/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree bound for global sections of divisor sheaves

Let $`X` be a compact connected Riemann surface and write $`h^0(D)` for the dimension of the global
sections of the divisor sheaf $`\mathcal{O}(D)`. Adding a point $`x` raises $`h^0 - h^1` by one
({name}`TauCeti.RiemannSurface.finrank_pointTwist_euler_characteristic`) and does not raise $`h^1`
({name}`TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_le_of_le`), so it raises $`h^0` by
at most one. Removing $`\deg D + 1` copies of a point from $`D` leaves a divisor of negative degree,
which has no global sections, so $`h^0(D) \le \deg D + 1` whenever $`\deg D \ge -1`.

## Main results

* {forward}`TauCeti.RiemannSurface.finrank_divisorSheaf_add_nsmul_ofPoint_le`:
  $`h^0(D + m x) \le h^0(D) + m`.
* {forward}`TauCeti.RiemannSurface.finrank_divisorSheaf_le_toNat_degree_add_one`:
  $`h^0(D) \le \deg D + 1`, read as $`0` when $`\deg D + 1 < 0`.

## References

* O. Forster, _Lectures on Riemann Surfaces_, GTM 81, §16.
-/

public section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- *Adding a point raises $`h^0` by at most one*: $`h^0(D + x) \le h^0(D) + 1`, since adding a
point raises $`h^0 - h^1` by one and does not raise $`h^1`. -/
theorem finrank_divisorSheaf_add_ofPoint_le (D : WeilDivisor X) (x : X) :
    Module.finrank ℂ ((divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) ≤
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) + 1 := by
  have h := finrank_pointTwist_euler_characteristic D x
  have h₁ := finrank_divisorCechCohomology_one_le_of_le
    (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg x) : D ≤ D + WeilDivisor.ofPoint x)
  omega

/-- *Adding {lean}`m` points raises $`h^0` by at most {lean}`m`*: $`h^0(D + m x) \le h^0(D) + m`. -/
theorem finrank_divisorSheaf_add_nsmul_ofPoint_le (D : WeilDivisor X) (x : X) (m : ℕ) :
    Module.finrank ℂ ((divisorSheaf (D + m • WeilDivisor.ofPoint x)).obj.obj (op ⊤)) ≤
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) + m := by
  induction m with
  | zero => rw [zero_smul, add_zero, add_zero]
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc]
    exact (finrank_divisorSheaf_add_ofPoint_le _ x).trans (by omega)

/-- *$`h^0(D) \le \deg D + 1`*, where the right side is read as $`0` when $`\deg D + 1 < 0`:
removing $`\deg D + 1` copies of a point leaves a divisor of negative degree, with no global
sections, and adding each copy back raises $`h^0` by at most one. -/
theorem finrank_divisorSheaf_le_toNat_degree_add_one (D : WeilDivisor X) :
    Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) ≤ (WeilDivisor.degree D + 1).toNat := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X)
  have hneg : WeilDivisor.degree
      (D - (WeilDivisor.degree D + 1).toNat • WeilDivisor.ofPoint x) < 0 := by
    rw [map_sub, map_nsmul, WeilDivisor.degree_ofPoint, nsmul_eq_mul, mul_one]
    omega
  have h := finrank_divisorSheaf_add_nsmul_ofPoint_le
    (D - (WeilDivisor.degree D + 1).toNat • WeilDivisor.ofPoint x) x
    (WeilDivisor.degree D + 1).toNat
  rwa [sub_add_cancel, finrank_divisorSheaf_eq_zero_of_degree_neg hneg, zero_add] at h

end TauCeti.RiemannSurface
