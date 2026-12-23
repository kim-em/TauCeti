/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology of $`S^{n+1} \cup_f D^{k+1}` with a top cell not adjacent to the sphere

Let $`f : S^k \to S^{n+1}` with $`n + 1 < k`, and let $`X = S^{n+1} \cup_f D^{k+1}`
({name}`TauCeti.sphereMappingCone` of $`f`). Its cells lie in the dimensions $`0`, $`n + 1` and
$`k + 1`. The $`(k + 1)`-cell is not adjacent in dimension to the other two, so the cellular
differentials into and out of degree $`k + 1` vanish, and so does the differential into degree
$`n + 1`. The differential out of degree $`n + 1` vanishes too: for $`n \ge 1` there is no
$`n`-cell, and for $`n = 0` both ends of the $`1`-cell lie at the single $`0`-cell. So with
coefficients in a commutative ring $`R` its singular homology is $`R` in these three degrees and
$`0` in every other degree ({name}`TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`,
{name}`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`). In particular it is projective
in every degree ({forward}`TauCeti.projective_singularHomology_sphereMappingCone`), and the
universal coefficient theorem with projective homology identifies $`H^j(X; M)` with
$`\operatorname{Hom}(H_j(X; R), M)` for every $`R`-module $`M`. Evaluation on the class of a cell
({name}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv`) then gives

* $`H^{n+1}(X; M) \simeq M`
  ({forward}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv`), and
* $`H^{k+1}(X; M) \simeq M`
  ({forward}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv`),

each evaluating a class on the homology class of the corresponding cell. The classes taking the
value $`1` there are the cell generators {forward}`TauCeti.sphereMappingConeSphereClass`, in degree
$`n + 1`, and {forward}`TauCeti.sphereMappingConeTopCellClass`, in degree $`k + 1`, written with
coefficients in the monoidal unit $`\mathbb{1}_{\operatorname{ModuleCat}(R)}`, the form that cup
products take. Every class of degree $`n + 1`, respectively $`k + 1`, is a unique multiple of the
generator ({forward}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv_symm_eq_smul`,
{forward}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv_symm_eq_smul`).

For $`k = 2n + 1` these are the classes $`u \in H^{n+1}` and $`v \in H^{2n+2}` whose cup product
relation $`u \smile u = H(f) \cdot v` defines the Hopf invariant of $`f`
({name (scope := "TauCeti.AlgebraicTopology.HopfInvariant.Basic")}`TauCeti.hopfInvariant`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (Theorem 3.2, the universal coefficient theorem) and Section 4.B (the cohomology of
  the mapping cone of a map $`S^{2n-1} \to S^n`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric AlgebraicTopology

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

include h hk in
/-- *The homology of $`S^{n+1} \cup_f D^{k+1}` is projective.* For $`n + 1 < k`, the singular
homology of $`S^{n+1} \cup_f D^{k+1}` with coefficients in a commutative ring {lean}`R` is {lean}`R`
in the degrees $`0`, $`n + 1` and $`k + 1`, and zero in every other degree, so it is a projective
{lean}`R`-module in every degree. -/
theorem projective_singularHomology_sphereMappingCone (j : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj
      (TopCat.of (sphereMappingCone f))) := by
  by_cases h0 : j = 0
  · subst h0
    exact ModuleCat.projective_of_linearEquiv
      (sphereMappingConeSingularHomologyZeroLinearEquiv h R hk.le f)
  by_cases h1 : j = n + 1
  · subst h1
    exact ModuleCat.projective_of_linearEquiv
      (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f)
  by_cases h2 : j = k + 1
  · subst h2
    exact ModuleCat.projective_of_linearEquiv
      (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f)
  exact (isZero_sphereMappingCone_singularHomology_of_ne h R hk.le f h0 h1 h2).projective

/-- *The cohomology of $`S^{n+1} \cup_f D^{k+1}` in the dimension of its sphere.* For $`n + 1 < k`
and every module {lean}`M` over a commutative ring {lean}`R`,
$`H^{n+1}(S^{n+1} \cup_f D^{k+1}; M) \simeq M`, evaluating a class on the homology class of the
$`(n + 1)`-cell ({forward}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv_apply`). -/
def sphereMappingConeSingularCohomologySphereLinearEquiv :
    (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (n + 1) ≃ₗ[R] M :=
  (TopCat.of (sphereMappingCone f)).singularCohomologyLinearEquivOfHomologyLinearEquiv M
    (fun j _ ↦ projective_singularHomology_sphereMappingCone h hk f R j)
    (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f)

/-- {name}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv` evaluates a class on the
homology class of the $`(n + 1)`-cell, the class corresponding to $`1` under
{name}`TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`. -/
@[simp]
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_apply
    (α : (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (n + 1)) :
    sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R M α =
      (TopCat.of (sphereMappingCone f)).singularKronecker R (n + 1) α
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm 1) :=
  TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv_apply _ _ _ _ α

/-- *The top cohomology of $`S^{n+1} \cup_f D^{k+1}`.* For $`n + 1 < k` and every module {lean}`M`
over a commutative ring {lean}`R`, $`H^{k+1}(S^{n+1} \cup_f D^{k+1}; M) \simeq M`, evaluating a
class on the homology class of the $`(k + 1)`-cell, oriented by its characteristic map
({forward}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply`). -/
def sphereMappingConeSingularCohomologyTopCellLinearEquiv :
    (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (k + 1) ≃ₗ[R] M :=
  (TopCat.of (sphereMappingCone f)).singularCohomologyLinearEquivOfHomologyLinearEquiv M
    (fun j _ ↦ projective_singularHomology_sphereMappingCone h hk f R j)
    (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f)

/-- {name}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv` evaluates a class on the
homology class of the $`(k + 1)`-cell, the class corresponding to $`1` under
{name}`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`. -/
@[simp]
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply
    (α : (TopCat.of (sphereMappingCone f)).singularCohomology (ModuleCat.of R R) R M (k + 1)) :
    sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R M α =
      (TopCat.of (sphereMappingCone f)).singularKronecker R (k + 1) α
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm 1) :=
  TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv_apply _ _ _ _ α

/-- *The generator of $`H^{n+1}(S^{n+1} \cup_f D^{k+1}; R)`*, for $`n + 1 < k`: the class taking the
value $`1` on the homology class of the $`(n + 1)`-cell. Its coefficients are written as the
monoidal unit {lean}`𝟙_ (ModuleCat R)`, the form in which cup products take them. -/
def sphereMappingConeSphereClass :
    (TopCat.of (sphereMappingCone f)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) (n + 1) :=
  (sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm 1

/-- *The generator of $`H^{k+1}(S^{n+1} \cup_f D^{k+1}; R)`*, for $`n + 1 < k`: the class taking the
value $`1` on the homology class of the $`(k + 1)`-cell, oriented by its characteristic map. Its
coefficients are written as the monoidal unit {lean}`𝟙_ (ModuleCat R)`, the form in which cup
products take them.
-/
def sphereMappingConeTopCellClass :
    (TopCat.of (sphereMappingCone f)).singularCohomology (𝟙_ (ModuleCat.{u} R)) R
      (𝟙_ (ModuleCat.{u} R)) (k + 1) :=
  (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm 1

/-- The generator of $`H^{n+1}(S^{n+1} \cup_f D^{k+1}; R)` corresponds to $`1` under
{name}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv`. -/
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass :
    sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))
      (sphereMappingConeSphereClass h hk f R) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The generator of $`H^{k+1}(S^{n+1} \cup_f D^{k+1}; R)` corresponds to $`1` under
{name}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv`. -/
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass :
    sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))
      (sphereMappingConeTopCellClass h hk f R) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The generator of $`H^{n+1}(S^{n+1} \cup_f D^{k+1}; R)` takes the value $`1` on the homology
class of the $`(n + 1)`-cell. -/
@[simp]
theorem singularKronecker_sphereMappingConeSphereClass :
    (TopCat.of (sphereMappingCone f)).singularKronecker R (n + 1)
        (sphereMappingConeSphereClass h hk f R)
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm 1) = (1 : R) :=
  TopCat.singularKronecker_singularCohomologyLinearEquivOfHomologyLinearEquiv_symm _ _ _ _ _

/-- The generator of $`H^{k+1}(S^{n+1} \cup_f D^{k+1}; R)` takes the value $`1` on the homology
class of the $`(k + 1)`-cell. -/
@[simp]
theorem singularKronecker_sphereMappingConeTopCellClass :
    (TopCat.of (sphereMappingCone f)).singularKronecker R (k + 1)
        (sphereMappingConeTopCellClass h hk f R)
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm 1) = (1 : R) :=
  TopCat.singularKronecker_singularCohomologyLinearEquivOfHomologyLinearEquiv_symm _ _ _ _ _

/-- Every class of $`H^{n+1}(S^{n+1} \cup_f D^{k+1}; R)` is a multiple of the generator: the inverse
of {name}`TauCeti.sphereMappingConeSingularCohomologySphereLinearEquiv` sends {lean}`c` to
{lean}`c • TauCeti.sphereMappingConeSphereClass h hk f R`. -/
theorem sphereMappingConeSingularCohomologySphereLinearEquiv_symm_eq_smul (c : R) :
    (sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R (𝟙_ (ModuleCat.{u} R))).symm c =
      c • sphereMappingConeSphereClass h hk f R :=
  TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv_symm_eq_smul _ _ _ c

/-- Every class of $`H^{k+1}(S^{n+1} \cup_f D^{k+1}; R)` is a multiple of the generator: the inverse
of {name}`TauCeti.sphereMappingConeSingularCohomologyTopCellLinearEquiv` sends {lean}`c` to
{lean}`c • TauCeti.sphereMappingConeTopCellClass h hk f R`. -/
theorem sphereMappingConeSingularCohomologyTopCellLinearEquiv_symm_eq_smul (c : R) :
    (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R
        (𝟙_ (ModuleCat.{u} R))).symm c =
      c • sphereMappingConeTopCellClass h hk f R :=
  TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv_symm_eq_smul _ _ _ c

end TauCeti
