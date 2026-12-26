/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrange–Bürmann formula in residue form

Let $`R` be a commutative ring and $`g \in R[\![X]\!]` a power series with $`g(0) = 0` and unit
linear coefficient, with compositional inverse $`\psi` (Mathlib's
{name}`PowerSeries.substInvOfIsUnit`). For every Laurent series $`H` and every integer $`n`,

$`n [X^n] H(\psi) = [X^{-1}] H' g^{-n}`,

where $`H(\psi)` is the Laurent substitution {name}`TauCeti.LaurentSeries.substOfIsUnit`. Over a
field, a nonzero linear coefficient suffices and the substitution agrees with
{name}`TauCeti.LaurentSeries.substAlgHom`.

## Main results

* {forward}`PowerSeries.zsmul_coeff_substOfIsUnit_substInvOfIsUnit` proves the formula above.

Over a field we also have

* {forward}`PowerSeries.substAlgHom_substAlgHom_substInvOfIsUnit`: substituting $`\psi` and then
  $`g` into $`H` gives back $`H`.
* {forward}`PowerSeries.coeff_substAlgHom_substInvOfIsUnit`:
  $`[X^n] H(\psi) = [X^{-1}] g^{-n-1} g' H`.
* {forward}`PowerSeries.zsmul_coeff_substAlgHom_substInvOfIsUnit`: the field specialization.

The proof writes $`n [X^n] F` as the residue of $`X^{-n} F'` for $`F = H(\psi)` and substitutes
$`g`: substitution of a formal coordinate preserves residues after multiplication by $`g'`, the
chain rule gives $`F'(g) g' = (F(g))' = H'` since $`F(g) = H`, and $`X^{-n}` becomes $`g^{-n}`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, vol. 2, Cambridge University Press, 1999,
  Theorem 5.4.2, (5.53), p. 39, and Corollary 5.4.3, (5.64), p. 43.
* I. M. Gessel, _Lagrange inversion_, J. Combin. Theory Ser. A 144 (2016), 212–249, (2.1.7) and
  (2.1.9), p. 215, and the residue proof on pp. 238–239.

The proofs are adapted from B. Braams, [bjbraams/lean-COMB](https://github.com/bjbraams/lean-COMB),
[COMB/LagrangeInversion/Basic.lean](https://github.com/bjbraams/lean-COMB/blob/main/COMB/LagrangeInversion/Basic.lean)
({url}`https://github.com/bjbraams/lean-COMB`).
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries TauCeti.LaurentSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- *Lagrange–Bürmann in residue form.* If {lean}`g` has zero constant coefficient and unit linear
coefficient, its compositional inverse $`f` satisfies
$`n [X^n] H(f) = \operatorname{Res}(H' g^{-n})` for every Laurent series {lean}`H` and integer
{lean}`n`. -/
theorem zsmul_coeff_substOfIsUnit_substInvOfIsUnit {g : R⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : IsUnit (coeff 1 g)) (H : R⸨X⸩) (n : ℤ) :
    n • (substOfIsUnit (isUnit_coe_substInvOfIsUnit g hg₁) H).coeff n =
      (LaurentSeries.derivative R H *
        (↑((isUnit_coe_of_isUnit_coeff_one hg hg₁).unit ^ (-n)) : R⸨X⸩)).coeff (-1) := by
  let φ : TauCeti.FormalCoordinate R := ⟨g, hg, hg₁⟩
  -- Pull back the residue of X⁻ⁿ D(H(f)) along g. The chain rule gives D(H(f)(g)) = DH.
  rw [← LaurentSeries.coeff_neg_one_single_neg_mul_derivative,
    ← coeff_neg_one_substAlgEquiv_mul_derivative φ]
  rw [map_mul, mul_assoc, ← derivative_substAlgEquiv,
    substAlgEquiv_substOfIsUnit_substInvOfIsUnit g hg hg₁]
  simp [substAlgEquiv_single, mul_comm]

variable {K : Type*} [Field K]

/-- Substituting the compositional inverse $`\psi` of {lean}`g` and then {lean}`g` into a Laurent
series {lean}`H` gives back {lean}`H`, since $`\psi(g) = X`. -/
theorem substAlgHom_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (hg₀ : g ≠ 0) (H : K⸨X⸩) :
    TauCeti.LaurentSeries.substAlgHom hg hg₀
        (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
          (substInvOfIsUnit_ne_zero g hg₁.isUnit) H) = H := by
  have h := substAlgEquiv_substOfIsUnit_substInvOfIsUnit g hg hg₁.isUnit H
  rwa [coe_substAlgEquiv, substOfIsUnit_eq_substAlgHom _
    (constantCoeff_substInvOfIsUnit g hg₁.isUnit) (substInvOfIsUnit_ne_zero g hg₁.isUnit)] at h

/-- The coefficient of $`X^n` in the Laurent substitution $`H(\psi)` of the compositional inverse
$`\psi` of {lean}`g` is the residue of $`g^{-n-1} g' H`, for every Laurent series {lean}`H` and
every integer {lean}`n` (Gessel, the residue proof on pp. 238–239). -/
theorem coeff_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      ((g : K⸨X⸩) ^ (-n - 1) * _root_.LaurentSeries.derivative K (g : K⸨X⸩) * H).coeff (-1) := by
  have hg₀ : g ≠ 0 := fun h => hg₁ (by rw [h, map_zero])
  set F := TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
    (substInvOfIsUnit_ne_zero g hg₁.isUnit) H
  -- `[Xⁿ] F` is the residue of `X⁻ⁿ⁻¹ F`, which the substitution `X ↦ g` preserves
  have hres : F.coeff n = (single (-n - 1) 1 * F).coeff (-1) := by
    rw [coeff_single_mul, one_mul]
    congr 1
    ring
  rw [hres, ← TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hg hg₀
    (order_eq_one_iff.2 ⟨hg₁, hg⟩), map_mul, substAlgHom_substAlgHom_substInvOfIsUnit hg hg₁ hg₀,
    TauCeti.LaurentSeries.substAlgHom_single, HahnSeries.C_one, one_mul, mul_right_comm]

/-- *The Lagrange–Bürmann formula over a field* (Stanley, EC2, Theorem 5.4.2 and
Corollary 5.4.3; Gessel, (2.1.7) and (2.1.9)): if $`g(0) = 0` and $`[X^1] g \ne 0`, with
compositional inverse $`\psi`, then for every Laurent series {lean}`H` and every integer {lean}`n`,
$`n [X^n] H(\psi) = [X^{-1}] H' g^{-n}`. -/
theorem zsmul_coeff_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      (_root_.LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) := by
  rw [← substOfIsUnit_eq_substAlgHom (isUnit_coe_substInvOfIsUnit g hg₁.isUnit)]
  simpa only [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec] using
    zsmul_coeff_substOfIsUnit_substInvOfIsUnit hg hg₁.isUnit H n

end PowerSeries
