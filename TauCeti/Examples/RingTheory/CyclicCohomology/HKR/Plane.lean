/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.Kaehler.Polyvector

set_option doc.verso true

/-!
# The antisymmetrization of $`dx \land dy` on the plane

For $`A = k[x, y]`, the antisymmetrization map sends $`dx \land dy` to the class of
$`1 \otimes x \otimes y - 1 \otimes y \otimes x` in $`HH_2(A/k)`. Its HKR projection is
$`2 dx \land dy`, and pairing with the polyvector $`\partial/\partial x \land \partial/\partial y`
gives $`2`. So the class is nonzero whenever $`2 \ne 0` in $`k`.
-/

public section

open MvPolynomial TauCeti.normalizedHochschildChains
open scoped KaehlerDifferential

namespace TauCeti.Examples.HKRPlane

variable (k : Type*) [CommRing k]

/-- The coordinates $`x = X_0` and $`y = X_1` of the plane $`k[x, y]`. -/
noncomputable abbrev xy : Fin 2 → MvPolynomial (Fin 2) k :=
  ![X 0, X 1]

/-- The antisymmetrized chain of $`1; x, y` is $`1 \otimes x \otimes y - 1 \otimes y \otimes x`. -/
theorem antisymmetrizedChain_xy :
    antisymmetrizedChain k (MvPolynomial (Fin 2) k) 2 1 (xy k) =
      tensor k (MvPolynomial (Fin 2) k) 2 ![1, X 0, X 1] -
        tensor k (MvPolynomial (Fin 2) k) 2 ![1, X 1, X 0] :=
  antisymmetrizedChain_two _ _ _ _

/-- $`\varepsilon_2 (dx \land dy)` is the class of $`1 \otimes x \otimes y - 1 \otimes y \otimes x`.
-/
theorem hkrAntisymmetrization_dx_dy :
    hkrAntisymmetrization k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) =
      antisymmetrizedClass k (MvPolynomial (Fin 2) k) 2 1 (xy k) :=
  hkrAntisymmetrization_ιMulti _ _ _ _

/-- Pairing $`\partial/\partial x \land \partial/\partial y` with $`dx \land dy` gives $`1`. -/
theorem polyvectorPairing_pderiv_dx_dy :
    KaehlerDifferential.polyvectorPairing k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 ![pderiv 0, pderiv 1])
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) = 1 := by
  rw [KaehlerDifferential.polyvectorPairing_ιMulti_ιMulti_D, Matrix.det_fin_two]
  simp [pderiv_X]

/-- *$`\varepsilon_2 (dx \land dy) \ne 0`* when $`2 \ne 0` in {lean}`k`: its HKR projection
$`2 dx \land dy` pairs to $`2` with $`\partial/\partial x \land \partial/\partial y`. -/
theorem hkrAntisymmetrization_dx_dy_ne_zero (h : (2 : k) ≠ 0) :
    hkrAntisymmetrization k (MvPolynomial (Fin 2) k) 2
        (exteriorPower.ιMulti _ 2 fun i ↦ KaehlerDifferential.D k _ (xy k i)) ≠ 0 := by
  intro h0
  have hπ := congrArg (KaehlerDifferential.polyvectorPairing k (MvPolynomial (Fin 2) k) 2
    (exteriorPower.ιMulti _ 2 ![pderiv 0, pderiv 1]))
    (congrArg (hkrHomologyProjection k (MvPolynomial (Fin 2) k) 2) h0)
  rw [hkrHomologyProjection_hkrAntisymmetrization, map_nsmul, polyvectorPairing_pderiv_dx_dy]
    at hπ
  exact h (by simpa [Nat.factorial, map_ofNat] using congrArg constantCoeff hπ)

end TauCeti.Examples.HKRPlane
