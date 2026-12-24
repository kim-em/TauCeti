/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.WeilPairingFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil pairing under complex uniformization

On the Weierstrass curve of a period pair $`L`, the algebraic Weil pairing of the points of $`m / N`
and $`l / N` for two periods $`m, l` is $`\exp((\eta(l) m - \eta(m) l) / N)`, where $`\eta` is the
quasi-period map. In particular the ordered frame $`(\tau / N, 1 / N)` on the lattice
$`\mathbb{Z} \tau + \mathbb{Z}` has pairing $`\exp(2\pi i / N)`. This fixes the root of unity for
passing from a full level structure to a multiplicative marking.

For $`N \ge 1` and $`\operatorname{Im}(\omega_2 / \omega_1) > 0`,
{forward}`PeriodPair.weilPairing_coordinates_of_im_pos` gives the pairing
$`\exp(-2\pi i (a d - b c) / N)` for integer coordinate rows $`(a, b)` and $`(c, d)`. For
$`\operatorname{Im}(\omega_2 / \omega_1) < 0`,
{forward}`PeriodPair.weilPairing_coordinates_of_im_neg` gives the inverse value. For $`\tau` in the
upper half-plane, the frame $`(\tau / N, 1 / N)` has rows $`(0, 1)` and $`(1, 0)` in the basis
$`(1, \tau)`. In the basis $`(\tau, 1)` the rows are reversed, so the determinant and the
orientation both change sign.

The function {name}`PeriodPair.weilPairingFunction` constructed from Weierstrass sigma represents
a rational function of divisor $`[N]^*(P(l / N)) - [N]^*(O)`. The comparison of places with
analytic orders identifies the divisor even when the two fibres coincide. The comparison
of translations then computes {name}`TauCeti.Isogeny.algebraMap_weilPairing` in the field of
meromorphic functions on the torus.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.8 and VI.3.
* B. Conrad, _Modular curves and their analytic families_, Proposition 7.16.
-/

public section

open Complex TauCeti TauCeti.Isogeny TauCeti.RiemannSurface WeierstrassCurve.Affine
open TauCeti.AlgebraicGeometry
open scoped Real UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair) (N : ℕ) [NeZero N]

/-- The analytic Weil pairing function represents a nonzero rational function with
divisor $`[N]^*(P(l / N)) - [N]^*(O)` on the lattice curve. -/
theorem exists_principal_eq_weilPairingDivisor_of_period (l : L.lattice) :
    ∃ g : L.weierstrassCurve.toAffine.FunctionFieldˣ,
      L.functionFieldEquiv g =
        (L.isEllipticFunction_weilPairingFunction N l).toMeromorphicFunction ∧
      Divisor.principal L.weierstrassCurve.toAffine.isFunctionField g =
        weilPairingDivisor L.weierstrassCurve
          (psiFunctionField_ne_zero _ (n := N) (by simp [NeZero.ne N]))
          (L.weierstrassPoint (l / N)) := by
  classical
  obtain ⟨g, hg⟩ := L.functionFieldEquiv.surjective
    (L.isEllipticFunction_weilPairingFunction N l).toMeromorphicFunction
  have horder (z : ℂ) :=
    (L.isEllipticFunction_weilPairingFunction N l).order_toMeromorphicFunction_mk z
    |>.trans (L.meromorphicOrderAt_weilPairingFunction N l z)
  have hg₀ : g ≠ 0 := by
    intro h
    have h0 := horder 0
    rw [← hg, h, map_zero, AddValuation.map_zero] at h0
    exact WithTop.coe_ne_top h0.symm
  refine ⟨Units.mk0 g hg₀, hg, ?_⟩
  apply WeilDivisor.ext
  intro v
  obtain ⟨P, hP⟩ := L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace.surjective
    ⟨v, v.degree_eq_one_of_isAlgClosed_of_isFunctionField
      L.weierstrassCurve.toAffine.isFunctionField⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hv := congrArg Subtype.val hP
  dsimp only at hv
  have hN : ((N : ℤ) : ℂ) ≠ 0 := by simp [NeZero.ne N]
  -- The order at P(z) counts the two fibres through Nz, with opposite signs.
  rw [← hv, Divisor.coeff_principal, Units.val_mk0,
    ord_pointEquivDegreeOnePlace_weierstrassPoint, hg, horder, WithTop.untopD_coe]
  rw [weilPairingDivisor_def, ← map_sub, coeff_divisorPullback_mulByIntIsogeny _ hN,
    ← WeilDivisor.pointDifference.eq_def, WeilDivisor.coeff_pointDifference,
    ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
  simp only [Subtype.val_inj, Equiv.apply_eq_iff_eq, natCast_zsmul, ← weierstrassPoint_nsmul,
    nsmul_eq_mul, weierstrassPoint_eq_zero_iff, weierstrassPoint_eq_weierstrassPoint_iff]

/-- The multiplier for translation by $`m / N` of the Weil pairing function for $`l / N`
is the algebraic Weil pairing of the corresponding division points. -/
private theorem weilPairing_eq_of_weilPairingFunction_add_div (m l : L.lattice) (u : ℂ)
    (hu : ∀ z : ℂ, L.weilPairingFunction N l (z + m / N) = u * L.weilPairingFunction N l z) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) = u := by
  obtain ⟨g, hg, hdiv⟩ := L.exists_principal_eq_weilPairingDivisor_of_period N l
  rw [← coe_torsionEquivLatticeQuotient_symm_mk] at hdiv
  apply (algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField).injective
  rw [algebraMap_weilPairing _ _ _ hdiv, coe_torsionEquivLatticeQuotient_symm_mk,
    div_eq_iff g.ne_zero]
  apply L.functionFieldEquiv.injective
  rw [functionFieldEquiv_translation, map_mul, AlgEquiv.commutes, hg,
    IsEllipticFunction.translateAlgEquiv_toMeromorphicFunction,
    ← IsEllipticFunction.toMeromorphicFunction_const,
    ← IsEllipticFunction.toMeromorphicFunction_mul]
  exact IsEllipticFunction.toMeromorphicFunction_congr _ _ (Filter.Eventually.of_forall hu)

/-- *The Weil pairing in periods.* For $`S = P(m / N)` and $`T = P(l / N)`, the value of
$`e_N(S, T)` is the exponential of the alternating quasi-period form divided by {lean}`N`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk (m l : L.lattice) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) :=
  L.weilPairing_eq_of_weilPairingFunction_add_div N m l _ (L.weilPairingFunction_add_div N l m)

/-- For $`N \ge 1` and $`\operatorname{Im}(\omega_2 / \omega_1) > 0`, the points represented by
$`(a \omega_1 + b \omega_2) / N` and $`(c \omega_1 + d \omega_2) / N` have Weil pairing
$`\exp(-2\pi i (a d - b c) / N)` for any integer lifts of their coordinates modulo {lean}`N`. -/
theorem weilPairing_coordinates_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) (a b c d : ℤ) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivCoordinates N).symm ![a, b])
      ((L.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (-(2 * π * I * (a * d - b * c) / N)) := by
  simp only [torsionEquivCoordinates_symm_intCast]
  apply L.weilPairing_eq_of_weilPairingFunction_add_div
  apply L.weilPairingFunction_add_div_of_im_pos h <;> simp [zsmul_eq_mul]

/-- For $`N \ge 1` and $`\operatorname{Im}(\omega_2 / \omega_1) < 0`, the points represented by
$`(a \omega_1 + b \omega_2) / N` and $`(c \omega_1 + d \omega_2) / N` have Weil pairing
$`\exp(2\pi i (a d - b c) / N)` for any integer lifts of their coordinates modulo {lean}`N`. -/
theorem weilPairing_coordinates_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) (a b c d : ℤ) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivCoordinates N).symm ![a, b])
      ((L.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I * (a * d - b * c) / N) := by
  simp only [torsionEquivCoordinates_symm_intCast]
  apply L.weilPairing_eq_of_weilPairingFunction_add_div
  apply L.weilPairingFunction_add_div_of_im_neg h <;> simp [zsmul_eq_mul]

end PeriodPair

namespace UpperHalfPlane

variable (τ : ℍ) (N : ℕ) [NeZero N]

/-- *The determinant formula for the Weil pairing.* In the ordered basis $`(\tau, 1)`, the pairing
of the division points of $`m = a\tau + b` and $`l = c\tau + d` is $`\zeta_N^{ad - bc}`. -/
theorem weilPairing_periodPair (a b c d : ℤ) :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![a, b])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I * (a * d - b * c) / N) :=
  τ.periodPair.weilPairing_coordinates_of_im_neg N τ.periodPair_im_div_neg a b c d

/-- *The standard torsion frame* $`(\tau / N, 1 / N)` has Weil pairing $`\exp(2\pi i / N)`. -/
@[simp]
theorem weilPairing_periodPair_standard :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) := by
  simpa using τ.weilPairing_periodPair N 1 0 0 1

/-- Reversing the lattice frame inverts the distinguished root of unity. -/
@[simp]
theorem weilPairing_periodPair_standard_swap :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])).toMul : ℂˣ) : ℂ) =
      (cexp (2 * π * I / N))⁻¹ := by
  rw [← neg_weilPairing]
  simp

end UpperHalfPlane
