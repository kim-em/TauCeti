/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.LagrangeBurmann
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrange inversion for Laurent series over a commutative ring

For a unit power series $`u`, let $`f = X u(f)`. Both $`f` and its compositional inverse
$`g = X / u` are units in the Laurent series ring. Thus we can substitute $`f` into a series with
poles and take arbitrary integer powers of $`g`.

* {forward}`Units.zsmul_coeff_substOfIsUnit_lagrangeSolution` gives
  $`n [X^n] H(f) = [X^{n-1}] H' u^n`.
* {forward}`Units.zsmul_coeff_zpow_lagrangeSolution` specializes this to
  $`n [X^n] f^k = k [X^{n-k}] u^n`.

All exponents are integers. Keeping the factor $`n` allows torsion in the coefficient ring.
The proof applies {name}`PowerSeries.zsmul_coeff_substOfIsUnit_substInvOfIsUnit` to $`g = X / u`
and expands $`g^{-n} = X^{-n} u^n`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, vol. 2, 2nd ed., Theorem 5.4.2 and Corollary 5.4.3.
* I. M. Gessel, _Lagrange inversion_, J. Combin. Theory Ser. A 144 (2016), 212–249,
  Theorem 2.1.1 and the residue proof on pp. 238–239.
* B. Braams, [lean-COMB](https://github.com/bjbraams/lean-COMB),
  the file on Lagrange inversion in that repository, for the field argument adapted in Tau Ceti.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries TauCeti.LaurentSeries

namespace Units

variable {R : Type*} [CommRing R]

/-- The solution of $`f = X u(f)` for a unit power series {lean}`u` is a unit in the Laurent ring.
-/
@[simp]
theorem isUnit_coe_lagrangeSolution (u : R⟦X⟧ˣ) :
    IsUnit ((lagrangeSolution (u : R⟦X⟧) : R⟦X⟧) : R⸨X⸩) :=
  isUnit_coe_of_isUnit_coeff_one (constantCoeff_lagrangeSolution _)
    (by simpa using isUnit_iff_constantCoeff.mp u.isUnit)

/-- *Laurent Lagrange inversion.* For a unit power series {lean}`u` and $`f = X u(f)`, the identity
$`n [X^n] H(f) = [X^{n-1}] H' u^n` holds even for negative {lean}`n` and for {lean}`H` with poles.
-/
theorem zsmul_coeff_substOfIsUnit_lagrangeSolution (u : R⟦X⟧ˣ) (H : R⸨X⸩) (n : ℤ) :
    n • (substOfIsUnit (isUnit_coe_lagrangeSolution u) H).coeff n =
      (LaurentSeries.derivative R H * ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩)).coeff (n - 1) := by
  let φ := TauCeti.FormalCoordinate.unitsEquiv.symm u⁻¹
  have hφ : φ.toPowerSeries = X * (↑u⁻¹ : R⟦X⟧) :=
    TauCeti.FormalCoordinate.toPowerSeries_unitsEquiv_symm u⁻¹
  have hf : lagrangeSolution (u : R⟦X⟧) = substInvOfIsUnit φ.toPowerSeries φ.isUnit_coeff_one := by
    have h₁ := hφ ▸ φ.isUnit_coeff_one
    rw [substInvOfIsUnit_congr hφ _ h₁]
    exact lagrangeSolution_eq_substInvOfIsUnit (Units.mul_inv u) h₁
  have h := zsmul_coeff_substOfIsUnit_substInvOfIsUnit φ.constantCoeff_toPowerSeries
    φ.isUnit_coeff_one H n
  -- Expand g⁻ⁿ as X⁻ⁿ uⁿ using the action of the coordinate g = X / u on monomials.
  have hpow := substAlgEquiv_single_of_eq_X_mul φ hφ (-n) 1
  rw [substAlgEquiv_single, HahnSeries.C_one, one_mul, inv_zpow', neg_neg] at hpow
  simp only [← hf, hpow] at h
  rwa [mul_left_comm, coeff_single_mul, one_mul, neg_sub_neg] at h

/-- *Integer powers of the Lagrange solution.* For $`f = X u(f)` with {lean}`u` a unit,
$`n [X^n] f^k = k [X^{n-k}] u^n` for all integers {lean}`k` and {lean}`n`. -/
theorem zsmul_coeff_zpow_lagrangeSolution (u : R⟦X⟧ˣ) (k n : ℤ) :
    n • (↑((isUnit_coe_lagrangeSolution u).unit ^ k) : R⸨X⸩).coeff n =
      k • ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩).coeff (n - k) := by
  have h := zsmul_coeff_substOfIsUnit_lagrangeSolution u (single k 1) n
  rw [substOfIsUnit_single _ (.lagrangeSolution _), one_smul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single, coeff_single_mul] at h
  simpa [zsmul_eq_mul, sub_sub_sub_cancel_right] using h

end Units
