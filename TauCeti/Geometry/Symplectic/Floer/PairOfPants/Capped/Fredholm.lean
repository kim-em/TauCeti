/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ConstantData
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fredholm property along the capped comparison family

The comparison between the pair-of-pants product and the quantum product attaches a
Piunikhin–Salamon–Schwarz plane to each of the three ends of a pair of pants. The domains of the
resulting one-parameter family of Floer problems are spheres with three poles, $`0`, $`1` and
$`\infty` in the coordinate $`w` of $`\mathbb{C}`, with the Hamiltonian data $`K_R`
({name}`TauCeti.Floer.cappedComparisonPerturbation`) and the almost complex structures $`J_R`
({name}`TauCeti.Floer.cappedComparisonAlmostComplex`), unperturbed near the poles.

This file proves that for every member $`R` of the family and every $`C^3` map $`u` of the plane
chart into a symplectic inner product space, the realization of the linearized operator $`D_u` from
$`W^{1,2}` of the sphere to $`L^2` is Fredholm
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedComparison`), for
$`C^3` families of compatible structures and $`C^4` Hamiltonians on the ends. This is
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base` for
the data of the family, which are the base structure and the zero perturbation near $`\infty`.

Its index is the index of the Cauchy–Riemann operator $`\partial s + J_0 \partial t` of the
unperturbed data $`J_0` and $`0` along $`u`
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedComparison_eq_const`),
by the invariance of the index on the sphere under a change of the data
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_sphereWeight_eq_const`). In
particular it does not depend on the member $`R`
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedComparison_eq`). Its
value is $`\dim V`
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedComparison_eq_finrank`):
the operator of the unperturbed data is onto and its kernel is the space of constant sections
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_sphereWeight_const`). This is the
Riemann–Roch index of the trivial bundle $`S^2 \times V`, whose first Chern number vanishes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  comparison of the pair-of-pants product with the quantum product.
-/

public section

open Complex Function Set TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → V → AlmostComplexStructure V}

/-- *The linearized operator along the capped comparison family is Fredholm.* Let {lean}`J₀` be
{lean}`ω`-compatible, let $`J_q(t, x)` be period-one $`C^3` families of {lean}`ω`-compatible
structures on the three ends, and let $`H_q` be period-one $`C^4` Hamiltonians. For every member
{lean}`R` of the comparison family and every $`C^3` map {lean}`u` of the plane chart of the
three-pole sphere, the realization of the linearized operator $`D_u` of the data $`K_R` and $`J_R`
from $`W^{1,2}` of the sphere to $`L^2` is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_cappedComparison
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (R : ℝ)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) :
    (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I) u).IsFredholm := by
  obtain ⟨T, hJ₀, hK₀⟩ := exists_cappedComparison_eq_base (H := H) h₀ hJ R
  exact ω.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base
    (T := T) hJ₀ (fun z hz y ↦ hK₀ z hz y 1) (fun z hz y ↦ hK₀ z hz y I)
    (fun z ↦ (contDiff_cappedComparisonAlmostComplex_equivRealProdCLM h₀ hJ hJp hJs R).contDiffAt)
    (fun z ↦ (contDiff_cappedComparisonPerturbation_equivRealProdCLM hH hHs R 1).contDiffAt)
    (fun z ↦ (contDiff_cappedComparisonPerturbation_equivRealProdCLM hH hHs R I).contDiffAt) hu
    fun z ↦ compatible_cappedComparisonAlmostComplex h₀ hJc R _ _

/-- *The index along the capped comparison family is that of the unperturbed sphere.* Under the
hypotheses of {name}`isFredholm_floerConformalSobolevOperator_cappedComparison`, for every member
{lean}`R` of the comparison family and every $`C^3` map {lean}`u` of the plane chart of the
three-pole sphere, the realization of the linearized operator $`D_u` of the data $`K_R` and $`J_R`
from $`W^{1,2}` of the sphere to $`L^2` has the index of the realization of the Cauchy–Riemann
operator $`\partial s + J_0 \partial t` of the constant data {lean}`J₀` and $`0` along {lean}`u`. -/
theorem index_floerConformalSobolevOperator_cappedComparison_eq_const
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (R : ℝ)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) :
    (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I) u).index =
      (ω.floerConformalSobolevOperator univ sphereWeight
        (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u).index := by
  obtain ⟨T, hJ₀, hK₀⟩ := exists_cappedComparison_eq_base (H := H) h₀ hJ R
  -- The structures of the family are compatible with `ω` everywhere.
  have hc (z : ℝ × ℝ) (y : V) :
      ω.Compatible (cappedComparisonAlmostComplex h₀ J hJ R (equivRealProdCLM.symm z) y) :=
    compatible_cappedComparisonAlmostComplex h₀ hJc R _ y
  exact ω.index_floerConformalSobolevOperator_sphereWeight_eq_const
    (T := T) hJ₀ (fun z hz y ↦ hK₀ z hz y 1) (fun z hz y ↦ hK₀ z hz y I)
    (fun z ↦ (contDiff_cappedComparisonAlmostComplex_equivRealProdCLM h₀ hJ hJp hJs R).contDiffAt)
    (fun z ↦ (contDiff_cappedComparisonPerturbation_equivRealProdCLM hH hHs R 1).contDiffAt)
    (fun z ↦ (contDiff_cappedComparisonPerturbation_equivRealProdCLM hH hHs R I).contDiffAt)
    (fun z y ↦ (hc z y).tames) hu fun z ↦ hc z (u z)

/-- *The index along the capped comparison family does not depend on the member.* Under the
hypotheses of {name}`isFredholm_floerConformalSobolevOperator_cappedComparison`, for every $`C^3`
map {lean}`u` of the plane chart of the three-pole sphere and any two members {lean}`R` and
{lean}`R'` of the comparison family, the realizations of the linearized operators $`D_u` of the data
$`K_R`, $`J_R` and of the data $`K_{R'}`, $`J_{R'}` from $`W^{1,2}` of the sphere to $`L^2` have the
same index. -/
theorem index_floerConformalSobolevOperator_cappedComparison_eq
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (R R' : ℝ)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) :
    (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R'
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R' (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R' (equivRealProdCLM.symm z) y I) u).index =
      (ω.floerConformalSobolevOperator univ sphereWeight
        (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
          (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I) u).index := by
  rw [ω.index_floerConformalSobolevOperator_cappedComparison_eq_const h₀ hJ hJc hJp hJs hH hHs R'
    hu, ω.index_floerConformalSobolevOperator_cappedComparison_eq_const h₀ hJ hJc hJp hJs hH hHs R
    hu]

/-- *The index along the capped comparison family is $`\dim V`.* Under the hypotheses of
{name}`isFredholm_floerConformalSobolevOperator_cappedComparison`, for every member {lean}`R` of the
comparison family and every $`C^3` map {lean}`u` of the plane chart of the three-pole sphere, the
realization of the linearized operator $`D_u` of the data $`K_R` and $`J_R` from $`W^{1,2}` of the
sphere to $`L^2` has index $`\dim V`. It has the index of the Cauchy–Riemann operator
$`\partial s + J_0 \partial t` of the unperturbed data
({name}`index_floerConformalSobolevOperator_cappedComparison_eq_const`), which is onto with the
constant sections as kernel ({name}`index_floerConformalSobolevOperator_sphereWeight_const`). -/
theorem index_floerConformalSobolevOperator_cappedComparison_eq_finrank
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (R : ℝ)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) :
    (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I) u).index =
      Module.finrank ℝ V := by
  rw [ω.index_floerConformalSobolevOperator_cappedComparison_eq_const h₀ hJ hJc hJp hJs hH hHs R
    hu, ω.index_floerConformalSobolevOperator_sphereWeight_const h₀ u]

end TauCeti.SymplecticForm
