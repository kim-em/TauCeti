/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.ClassGroup
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The divisor class group and Picard group of the toric projective line

On the toric projective line $`\mathbb{P}^1_R = X_{\Phi,R}` of the projective-line fan over a
Noetherian domain $`R`, the coordinate character $`t` has principal divisor $`D_+ - D_-`
({forward}`TauCeti.Toric.principalDivisor_functionFieldCharacter_projectiveLineFan`). Over a
Noetherian unique factorization domain, the presentation of the class group of a toric scheme and
the class group $`\mathbb{Z}` of the fan identify the Weil divisor class group and the Picard group
of $`\mathbb{P}^1_R` with $`\mathbb{Z}` via the degree $`a_+ + a_-`
({forward}`TauCeti.Toric.projectiveLineSchemeClassGroupAddEquivInt` and
{forward}`TauCeti.Toric.projectiveLineLineBundleClassAddEquivInt`).

## References

* W. Fulton, _Introduction to Toric Varieties_, §3.4.
* D. Cox, J. Little and H. Schenck, _Toric Varieties_, Theorem 4.1.3 and Proposition 4.2.5.
-/

public section

open AlgebraicGeometry Multiplicative
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

/-- On the toric projective line over a Noetherian domain, the coordinate character $`t` has
principal divisor $`D_+ - D_-`. -/
theorem principalDivisor_functionFieldCharacter_projectiveLineFan (R : Type) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).principalDivisor
        (Additive.ofMul (projectiveLineFan.functionFieldCharacter R
          (ofAdd (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)))) =
      Finsupp.single (projectiveLineFan.rayGenericPoint R projectiveLinePositiveRay) 1 -
        Finsupp.single (projectiveLineFan.rayGenericPoint R projectiveLineNegativeRay) 1 := by
  classical
  rw [projectiveLineFan.principalDivisor_functionFieldCharacter R]
  have hchar : projectiveLineFan.characterDivisor
      (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0) =
      Pi.single projectiveLinePositiveRay 1 - Pi.single projectiveLineNegativeRay 1 := by
    ext ρ
    rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
    · simp [projectiveLinePositiveRay_ne_negativeRay]
    · simp [projectiveLinePositiveRay_ne_negativeRay.symm]
  rw [hchar, map_sub, projectiveLineFan.invariantWeilDivisor_pi_single R,
    projectiveLineFan.invariantWeilDivisor_pi_single R]

variable (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

/-- The Weil divisor class group of the toric projective line over a Noetherian unique factorization
domain is canonically isomorphic to $`\mathbb{Z}` via the degree $`a_+ + a_-`. -/
noncomputable def projectiveLineSchemeClassGroupAddEquivInt :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).ClassGroup ≃+ ℤ :=
  (projectiveLineFan.classGroupAddEquivSchemeClassGroup R).symm.trans
    projectiveLineFanClassGroupAddEquivInt

/-- {name}`projectiveLineSchemeClassGroupAddEquivInt` maps the class of an invariant divisor to its
degree $`a_+ + a_-`. -/
@[simp]
theorem projectiveLineSchemeClassGroupAddEquivInt_divisorClass (a : projectiveLineFan.Ray → ℤ) :
    projectiveLineSchemeClassGroupAddEquivInt R
        ((WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).divisorClass
          (projectiveLineFan.invariantWeilDivisor R a)) =
      a projectiveLinePositiveRay + a projectiveLineNegativeRay := by
  simp [projectiveLineSchemeClassGroupAddEquivInt]

/-- The inverse of {name}`projectiveLineSchemeClassGroupAddEquivInt` sends an integer degree
{lean}`d` to the Weil divisor class of $`d \cdot D_+`. -/
@[simp]
theorem projectiveLineSchemeClassGroupAddEquivInt_symm_apply (d : ℤ) :
    (projectiveLineSchemeClassGroupAddEquivInt R).symm d =
      (WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).divisorClass
        (projectiveLineFan.invariantWeilDivisor R (Pi.single projectiveLinePositiveRay d)) := by
  simp [projectiveLineSchemeClassGroupAddEquivInt]

/-- The Picard group of the toric projective line over a Noetherian unique factorization domain is
canonically isomorphic to $`\mathbb{Z}` via the degree $`a_+ + a_-`. -/
noncomputable def projectiveLineLineBundleClassAddEquivInt :
    Additive (LineBundleClass (projectiveLineFan.finiteFanScheme R)) ≃+ ℤ :=
  (isRegular_projectiveLineFan.classGroupAddEquivLineBundleClass R).symm.trans
    projectiveLineFanClassGroupAddEquivInt

/-- {name}`projectiveLineLineBundleClassAddEquivInt` maps the line-bundle class of the Cartier
divisor of an invariant divisor to its degree $`a_+ + a_-`. -/
@[simp]
theorem projectiveLineLineBundleClassAddEquivInt_toLineBundleClass_invariantWeilDivisor
    (a : projectiveLineFan.Ray → ℤ) :
    letI := isRegular_projectiveLineFan.uniqueFactorizationMonoid_stalk R
    projectiveLineLineBundleClassAddEquivInt R
        (Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
          (projectiveLineFan.invariantWeilDivisor R a)).toLineBundleClass) =
      a projectiveLinePositiveRay + a projectiveLineNegativeRay := by
  simp [projectiveLineLineBundleClassAddEquivInt]

/-- The inverse of {name}`projectiveLineLineBundleClassAddEquivInt` sends an integer degree
{lean}`d` to the line-bundle class of the Cartier divisor of $`d \cdot D_+`. -/
@[simp]
theorem projectiveLineLineBundleClassAddEquivInt_symm_apply (d : ℤ) :
    (projectiveLineLineBundleClassAddEquivInt R).symm d =
      letI := isRegular_projectiveLineFan.uniqueFactorizationMonoid_stalk R
      Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
        (projectiveLineFan.invariantWeilDivisor R
          (Pi.single projectiveLinePositiveRay d))).toLineBundleClass := by
  simp [projectiveLineLineBundleClassAddEquivInt]

end TauCeti.Toric
