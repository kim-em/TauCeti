/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.LineBundle

set_option doc.verso true

/-!
# Examples: toric divisor line bundles on the projective line

Checks on {name}`TauCeti.Toric.projectiveLineFan` verifying the algebraic behavior of
{name}`TauCeti.Toric.Fan.cartierTransitionUnit`,
{name}`TauCeti.Toric.Fan.isInvertible_divisorSheaf_of_isRegular`,
{name}`TauCeti.Toric.Fan.divisorInvertibleSheaf`, and {name}`TauCeti.Toric.Fan.divisorSheafZeroIso`
for $`O(d D_-)` and $`O(0)` on $`\mathbb{P}^1`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory AddMonoidAlgebra TauCeti.Toric

namespace TauCeti.Examples.DivisorLineBundle

open Classical in
/-- The invariant divisor $`d D_-` on $`\mathbb{P}^1` supported at the negative ray $`\infty`. -/
def negRayDivisor (d : ℤ) : projectiveLineFan.Ray → ℤ :=
  Pi.single projectiveLineNegativeRay d

private theorem disjoint_projectiveLine_rays :
    Disjoint projectiveLinePositiveRay.toCone.val projectiveLineNegativeRay.toCone.val := by
  rw [toCone_projectiveLinePositiveRay, toCone_projectiveLineNegativeRay, disjoint_iff]
  exact affineRayCone_inf_negativeRayCone

/-- On the positive chart of $`\mathbb{P}^1`, character weight $`0` gives a Cartier frame for
$`d D_-`. -/
theorem negRayDivisor_cartier_positiveRay (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ projectiveLinePositiveRay.toCone →
      (0 : (Fin 1 → ℤ) →+ ℤ) ρ.primitiveGenerator = -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · simp [negRayDivisor, Pi.single_eq_of_ne projectiveLinePositiveRay_ne_negativeRay]
  · exact (Fan.Ray.toCone_ne_bot _ _ (disjoint_projectiveLine_rays.symm.eq_bot_of_le hρ)).elim

/-- On the negative chart of $`\mathbb{P}^1`, character weight {lean}`d` gives a Cartier frame for
$`d D_-`. -/
theorem negRayDivisor_cartier_negativeRay (d : ℤ) :
    ∀ ρ : projectiveLineFan.Ray, ρ.toCone ≤ projectiveLineNegativeRay.toCone →
      (d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0) ρ.primitiveGenerator =
        -negRayDivisor d ρ := by
  intro ρ hρ
  rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
  · exact (Fan.Ray.toCone_ne_bot _ _ (disjoint_projectiveLine_rays.eq_bot_of_le hρ)).elim
  · simp [negRayDivisor]

/-- On the overlap of the ray charts of $`\mathbb{P}^1`, passing from the frame of weight $`0` on
the positive chart to the frame of weight {lean}`d` on the negative chart multiplies by $`t^{-d}`.
-/
theorem cartierTransitionUnit_projectiveLine_negRayDivisor (R : Type*) [CommSemiring R] (d : ℤ) :
    mapDomain Subtype.val
        (Fan.cartierTransitionUnit R (negRayDivisor_cartier_positiveRay d)
          (negRayDivisor_cartier_negativeRay d) :
          affineChartRing R projectiveLineFan.lattice
            (projectiveLinePositiveRay.toCone ⊓ projectiveLineNegativeRay.toCone).val) =
      single (-(d • Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)) (1 : R) := by
  simp [AddMonoidAlgebra.mapDomain_single]

/-- Every integer invariant divisor on $`\mathbb{P}^1` defines an invertible sheaf over any base
ring {lean}`R`. -/
theorem isInvertible_divisorSheaf_projectiveLine (R : Type) [CommRing R]
    (a : projectiveLineFan.Ray → ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (projectiveLineFan.finiteFanScheme R) (projectiveLineFan.divisorSheaf R a) :=
  projectiveLineFan.isInvertible_divisorSheaf_of_isRegular R isRegular_projectiveLineFan a

-- Package the line bundle `O(d D₋)` on `ℙ¹`.
example (R : Type) [CommRing R] (d : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (projectiveLineFan.finiteFanScheme R) := by
  haveI := isInvertible_divisorSheaf_projectiveLine R (negRayDivisor d)
  exact projectiveLineFan.divisorInvertibleSheaf R (negRayDivisor d)

example (R : Type) [CommRing R] :
    (𝟙_ (projectiveLineFan.finiteFanScheme R).Modules) ≅ projectiveLineFan.divisorSheaf R 0 :=
  projectiveLineFan.divisorSheafZeroIso R

end TauCeti.Examples.DivisorLineBundle
