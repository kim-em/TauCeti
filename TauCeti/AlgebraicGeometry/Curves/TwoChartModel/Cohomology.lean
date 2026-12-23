/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Divisor
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Sheaf cohomology, Riemann–Roch, Serre duality, and differentials on the two-chart model

Let $`F / k` be an algebraic function field, $`x \in F` transcendental over $`k`, and
$`X_F = \operatorname{twoChartModel}(hF, hx)` its regular proper curve model over $`k`. Using the
divisor equivalence
{name (full := TauCeti.AlgebraicGeometry.twoChartModel.equivDivisor)}`twoChartModel.equivDivisor`
($`\operatorname{Div}(X_F) \simeq_{+} \operatorname{Div}(F)`), the function-field isomorphism
{name (full := TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv)}`twoChartModel.functionFieldEquiv`
($`k(X_F) \simeq_{k\text{-alg}} F`), and the transport of Riemann–Roch spaces, repartitions, and
Weil differentials, this file identifies the sheaf cohomology and canonical invariants of $`X_F`
with their function-field counterparts on $`F`:

* *Over an arbitrary base field $`k`*: $`\Gamma(X_F, \mathcal{O}(D)) \simeq_{k\text{-lin}} L(D)`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.globalSectionsEquivRiemannRochSpace)}`twoChartModel.globalSectionsEquivRiemannRochSpace`),
  $`H^0(X_F, \mathcal{O}(D)) \simeq_{k\text{-lin}} L(D)`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.cohomologyZeroEquivRiemannRochSpace)}`twoChartModel.cohomologyZeroEquivRiemannRochSpace`),
  $`\dim_k H^0(X_F, \mathcal{O}(D)) = \mathcal{l}(D)`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.finrank_cohomology_zero_sheaf_eq_dim)}`twoChartModel.finrank_cohomology_zero_sheaf_eq_dim`),
  $`A_F / (A_F(D) + F) \simeq_{k\text{-lin}} H^1(X_F, \mathcal{O}(D))`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.repartitionQuotientEquivCohomologyOne)}`twoChartModel.repartitionQuotientEquivCohomologyOne`),
  and $`H^1(X_F, \mathcal{O}(D))^\vee \simeq_{k\text{-lin}} \Omega_F(D)`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.cohomologyOneDualEquivWeilDifferentialFiltration)}`twoChartModel.cohomologyOneDualEquivWeilDifferentialFiltration`).
* *When $`k` is integrally closed in $`F`* ({name}`IsIntegrallyClosedIn` $`k` $`F`):
  $`\dim_k H^1(X_F, \mathcal{O}(D)) = i(D) = \mathcal{l}(W - D)`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.finrank_cohomology_one_sheaf_eq_indexOfSpecialty)}`twoChartModel.finrank_cohomology_one_sheaf_eq_indexOfSpecialty`
  and
  {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.finrank_cohomology_one_sheaf_eq_dim_sub)}`twoChartModel.finrank_cohomology_one_sheaf_eq_dim_sub`),
  the Euler-characteristic and dimension forms of Riemann–Roch on $`X_F`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.eulerCharBelow_sheaf_eq_degree_add_one_sub_genus)}`twoChartModel.eulerCharBelow_sheaf_eq_degree_add_one_sub_genus`
  and
  {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf)}`twoChartModel.finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf`),
  and Serre duality
  $`H^1(X_F, \mathcal{O}(D))^\vee \simeq_{k\text{-lin}} H^0(X_F, \mathcal{O}(K - D))`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.cohomologyOneDualEquivCohomologyZero)}`twoChartModel.cohomologyOneDualEquivCohomologyZero`)
  with explicit pairing $`(f, [a]) \mapsto \omega(f \cdot a)` on $`F`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne)}`twoChartModel.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne`).
* *Canonical bundle and relative differentials* (still for {name}`IsIntegrallyClosedIn` $`k` $`F`):
  {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.canonicalBundle)}`twoChartModel.canonicalBundle`
  maps under
  {name (full := TauCeti.AlgebraicGeometry.twoChartModel.picardEquivClassGroup)}`twoChartModel.picardEquivClassGroup`
  ($`\operatorname{Pic}(X_F) \simeq_{+} \operatorname{Cl}(F)`) to {name}`TauCeti.canonicalClass` and
  has Euler-characteristic degree $`2g - 2`, $`g` global sections, and one-dimensional $`H^1`. When
  $`\Omega_{X_F/k}` is invertible — in particular whenever $`X_F` is smooth over $`k`
  ({forward (full := TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one)}`twoChartModel.smoothOfRelativeDimension_one`,
  {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.isInvertible_relativeDifferentials)}`twoChartModel.isInvertible_relativeDifferentials`),
  as it always is over a perfect field
  ({name (scope := "TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve")}`TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField`)
  — $`[\Omega_{X_F/k}]` also maps to {name}`TauCeti.canonicalClass` and satisfies
  $`\deg \Omega_{X_F/k} = 2g - 2`, $`\dim_k H^0(X_F, \Omega_{X_F/k}) = g`, and
  $`\dim_k H^1(X_F, \Omega_{X_F/k}) = 1`.

## References

* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter II.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section I.5 and Appendix B.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Chapter IV, Section 1.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {hF : IsFunctionField k F} {x : F}
  {hx : x ≠ 0}

/-! ### Global sections, $`H^0`, repartition quotients, and $`(H^1)^\vee` over an arbitrary field -/

private noncomputable def riemannRochSpaceFunctionFieldEquiv (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) :
    ↥(riemannRochSpace D) ≃ₗ[k]
      ↥(riemannRochSpace (Finsupp.domCongr
        (Place.equivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
          (id (functionFieldEquiv hxt).commutes)) D)) :=
  riemannRochSpaceEquivOfRingEquiv (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) D

@[simp]
private theorem coe_riemannRochSpaceFunctionFieldEquiv_apply (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) (z : ↥(riemannRochSpace D)) :
    (riemannRochSpaceFunctionFieldEquiv hxt D z : F) = functionFieldEquiv hxt (z : _) :=
  riemannRochSpaceEquivOfRingEquiv_apply (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
    (id (functionFieldEquiv hxt).commutes) D z

/-- *Global sections of $`\mathcal{O}_{X_F}(D)` form the Riemann–Roch space $`L(D)` in {lean}`F`.*
-/
noncomputable def globalSectionsEquivRiemannRochSpace (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Γ(SchemeWeilDivisor.sheaf D, ⊤) ≃ₗ[k] ↥(riemannRochSpace (equivDivisor hxt D)) :=
  (SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace
      (valuativeCriterion_existence hF hx) coheight_le_one D).trans
    ((riemannRochSpaceFunctionFieldEquiv hxt _).trans (LinearEquiv.ofEq _ _
      (congrArg riemannRochSpace (domCongr_equivOfRingEquiv_equivFunctionFieldDivisor hxt D))))

/-- {name}`globalSectionsEquivRiemannRochSpace` sends a global section of $`\mathcal{O}_{X_F}(D)` to
its underlying element of {lean}`F` via {name}`functionFieldEquiv`. -/
@[simp]
theorem coe_globalSectionsEquivRiemannRochSpace_apply (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    ∀ s : Γ(SchemeWeilDivisor.sheaf D, ⊤),
      (globalSectionsEquivRiemannRochSpace hxt D s : F) =
        functionFieldEquiv hxt
          (Scheme.rationalFunctionsEquiv ⊤ ((SchemeWeilDivisor.sheafι D).app ⊤ s)) := by
  intro s
  simp [globalSectionsEquivRiemannRochSpace]

/-- {lean}`(globalSectionsEquivRiemannRochSpace hxt D).symm` sends $`f \in L(D)` to the global
section whose underlying rational function is {lean}`(functionFieldEquiv hxt).symm f`. -/
@[simp]
theorem rationalFunctionsEquiv_sheafι_globalSectionsEquivRiemannRochSpace_symm
    (hxt : Transcendental k x) (D : SchemeWeilDivisor (twoChartModel hF hx))
    (f : ↥(riemannRochSpace (equivDivisor hxt D))) :
    Scheme.rationalFunctionsEquiv ⊤ ((SchemeWeilDivisor.sheafι D).app ⊤
        ((globalSectionsEquivRiemannRochSpace hxt D).symm f)) =
      (functionFieldEquiv hxt).symm (f : F) := by
  apply (functionFieldEquiv hxt).injective
  rw [← coe_globalSectionsEquivRiemannRochSpace_apply hxt D, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

/-- *Zeroth cohomology of $`\mathcal{O}_{X_F}(D)` is the Riemann–Roch space $`L(D)` in {lean}`F`.*
-/
noncomputable def cohomologyZeroEquivRiemannRochSpace (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 0 ≃ₗ[k]
      ↥(riemannRochSpace (equivDivisor hxt D)) :=
  (Scheme.Modules.cohomologyZeroBaseLinearEquiv k (twoChartModel hF hx)
    (SchemeWeilDivisor.sheaf D)).trans (globalSectionsEquivRiemannRochSpace hxt D)

/-- {name}`cohomologyZeroEquivRiemannRochSpace` reads a degree-zero cohomology class as an element
of {lean}`F` via
{name (full := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv)}`cohomologyZeroEquiv`
and {name}`functionFieldEquiv`. -/
@[simp]
theorem coe_cohomologyZeroEquivRiemannRochSpace_apply (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    ∀ s : Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 0,
      (cohomologyZeroEquivRiemannRochSpace hxt D s : F) =
        functionFieldEquiv hxt (Scheme.rationalFunctionsEquiv ⊤
          ((SchemeWeilDivisor.sheafι D).app ⊤ (Scheme.Modules.cohomologyZeroEquiv _ s))) := by
  intro s
  simp [cohomologyZeroEquivRiemannRochSpace]

/-- {lean}`(cohomologyZeroEquivRiemannRochSpace hxt D).symm` sends $`f \in L(D)` to the degree-zero
cohomology class whose global section has rational function {lean}`(functionFieldEquiv hxt).symm f`.
-/
@[simp]
theorem rationalFunctionsEquiv_sheafι_cohomologyZeroEquivRiemannRochSpace_symm
    (hxt : Transcendental k x) (D : SchemeWeilDivisor (twoChartModel hF hx))
    (f : ↥(riemannRochSpace (equivDivisor hxt D))) :
    Scheme.rationalFunctionsEquiv ⊤ ((SchemeWeilDivisor.sheafι D).app ⊤
        (Scheme.Modules.cohomologyZeroEquiv _
          ((cohomologyZeroEquivRiemannRochSpace hxt D).symm f))) =
      (functionFieldEquiv hxt).symm (f : F) := by
  apply (functionFieldEquiv hxt).injective
  rw [← coe_cohomologyZeroEquivRiemannRochSpace_apply hxt D, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

/-- *$`\dim_k H^0(X_F, \mathcal{O}_{X_F}(D)) = \mathcal{l}(D)`* over any base field {lean}`k`. -/
theorem finrank_cohomology_zero_sheaf_eq_dim (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 0) =
      Divisor.dim (equivDivisor hxt D) := by
  rw [Divisor.dim_def]
  exact (cohomologyZeroEquivRiemannRochSpace hxt D).finrank_eq

/-- The first cohomology class in $`H^1(X_F, \mathcal{O}_{X_F}(D))` attached to a repartition of
{lean}`F`. -/
noncomputable def repartitionToCohomologyOne (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    ↥(repartitionSpace k F) →ₗ[k] Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1 :=
  let e : ↥(repartitionSpace k (twoChartModel hF hx).functionField) ≃ₗ[k]
      ↥(repartitionSpace k F) :=
    repartitionSpaceEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
      (id (functionFieldEquiv hxt).commutes)
  (SchemeWeilDivisor.repartitionToCohomologyOne (valuativeCriterion_existence hF hx)
    coheight_le_one D).comp e.symm.toLinearMap

-- Not `@[simp]`: `SchemeWeilDivisor.repartitionToCohomologyOne_apply` would further expand the
-- right-hand side into `principalPartsBoundary`.
/-- {name}`repartitionToCohomologyOne` transports $`a \in A_F` along
{lean}`(functionFieldEquiv hxt).symm` and applies
{name}`SchemeWeilDivisor.repartitionToCohomologyOne`. -/
theorem repartitionToCohomologyOne_apply (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) (a : ↥(repartitionSpace k F)) :
    repartitionToCohomologyOne hxt D a =
      SchemeWeilDivisor.repartitionToCohomologyOne (valuativeCriterion_existence hF hx)
        coheight_le_one D
        ((repartitionSpaceEquivOfRingEquiv (RingEquiv.refl k)
          (functionFieldEquiv hxt).toRingEquiv
          (id (functionFieldEquiv hxt).commutes)).symm a) :=
  (rfl)

/-- Every class in $`H^1(X_F, \mathcal{O}_{X_F}(D))` is represented by a repartition of {lean}`F`.
-/
theorem repartitionToCohomologyOne_surjective (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Function.Surjective (repartitionToCohomologyOne hxt D) := by
  let e : ↥(repartitionSpace k (twoChartModel hF hx).functionField) ≃ₗ[k]
      ↥(repartitionSpace k F) :=
    repartitionSpaceEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
      (id (functionFieldEquiv hxt).commutes)
  exact (SchemeWeilDivisor.repartitionToCohomologyOne_surjective
    (valuativeCriterion_existence hF hx) coheight_le_one D).comp e.symm.surjective

private noncomputable def repartitionQuotientFunctionFieldEquiv (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) :
    (↥(repartitionSpace k (twoChartModel hF hx).functionField) ⧸
        submoduleOfAdeleFiltrationSupDiagonalRepartitions D) ≃ₗ[k]
      (↥(repartitionSpace k F) ⧸
        submoduleOfAdeleFiltrationSupDiagonalRepartitions
          (Finsupp.domCongr (Place.equivOfRingEquiv (RingEquiv.refl k)
            (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes)) D)) :=
  repartitionQuotientEquivOfRingEquiv (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) D

@[simp]
private theorem repartitionQuotientFunctionFieldEquiv_symm_mk (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) (b : ↥(repartitionSpace k F)) :
    (repartitionQuotientFunctionFieldEquiv hxt D).symm (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ((repartitionSpaceEquivOfRingEquiv (RingEquiv.refl k)
        (functionFieldEquiv hxt).toRingEquiv
        (id (functionFieldEquiv hxt).commutes)).symm b) :=
  repartitionQuotientEquivOfRingEquiv_symm_mk (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) D b

/-- *First cohomology of $`\mathcal{O}_{X_F}(D)` as a repartition quotient of {lean}`F`*:
$`A_F / (A_F(D) + F) \simeq_{k\text{-lin}} H^1(X_F, \mathcal{O}_{X_F}(D))`. -/
noncomputable def repartitionQuotientEquivCohomologyOne (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    (↥(repartitionSpace k F) ⧸
        submoduleOfAdeleFiltrationSupDiagonalRepartitions (equivDivisor hxt D)) ≃ₗ[k]
      Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1 :=
  (Submodule.quotEquivOfEq _ _ (congrArg submoduleOfAdeleFiltrationSupDiagonalRepartitions
      (domCongr_equivOfRingEquiv_equivFunctionFieldDivisor hxt D).symm)).trans <|
    (repartitionQuotientFunctionFieldEquiv hxt _).symm.trans
      (SchemeWeilDivisor.repartitionQuotientEquivCohomologyOne
        (valuativeCriterion_existence hF hx) coheight_le_one
        (isFunctionField_functionField hxt) D)

/-- {name}`repartitionQuotientEquivCohomologyOne` sends the class of $`a \in A_F` to
{lean}`repartitionToCohomologyOne hxt D a`. -/
@[simp]
theorem repartitionQuotientEquivCohomologyOne_mk (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) (a : ↥(repartitionSpace k F)) :
    repartitionQuotientEquivCohomologyOne hxt D (Submodule.Quotient.mk a) =
      repartitionToCohomologyOne hxt D a := by
  simp only [repartitionQuotientEquivCohomologyOne, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, repartitionQuotientFunctionFieldEquiv_symm_mk,
    SchemeWeilDivisor.repartitionQuotientEquivCohomologyOne_mk, repartitionToCohomologyOne_apply]

/-- The kernel of {lean}`repartitionToCohomologyOne hxt D` is $`(A_F(D') + F) \cap A_F` with $`D'`
the divisor {lean}`equivDivisor hxt D`.
-/
theorem ker_repartitionToCohomologyOne (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    LinearMap.ker (repartitionToCohomologyOne hxt D) =
      submoduleOfAdeleFiltrationSupDiagonalRepartitions (equivDivisor hxt D) := by
  ext a
  rw [LinearMap.mem_ker, ← repartitionQuotientEquivCohomologyOne_mk,
    map_eq_zero_iff _ (repartitionQuotientEquivCohomologyOne hxt D).injective,
    Submodule.Quotient.mk_eq_zero]

private noncomputable def weilDifferentialFiltrationFunctionFieldEquiv (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) :
    ↥(weilDifferentialFiltration D) ≃ₗ[k]
      ↥(weilDifferentialFiltration (Finsupp.domCongr
        (Place.equivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
          (id (functionFieldEquiv hxt).commutes)) D)) :=
  weilDifferentialFiltrationEquivOfRingEquiv (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) D

@[simp]
private theorem coe_weilDifferentialFiltrationFunctionFieldEquiv_apply (hxt : Transcendental k x)
    (D : Divisor k (twoChartModel hF hx).functionField) (ω : ↥(weilDifferentialFiltration D)) :
    (weilDifferentialFiltrationFunctionFieldEquiv hxt D ω :
        Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualEquivOfRingEquiv (RingEquiv.refl k)
        (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) ω :=
  coe_weilDifferentialFiltrationEquivOfRingEquiv_apply (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) D ω

/-- *The dual of $`H^1(X_F, \mathcal{O}_{X_F}(D))` is the space $`\Omega_F(D)` of Weil differentials
of {lean}`F` bounded by {lean}`D`.* No exact-constant assumption is needed. -/
noncomputable def cohomologyOneDualEquivWeilDifferentialFiltration (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Module.Dual k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) ≃ₗ[k]
      ↥(weilDifferentialFiltration (equivDivisor hxt D)) :=
  (SchemeWeilDivisor.cohomologyOneDualEquivWeilDifferentialFiltration
      (valuativeCriterion_existence hF hx) coheight_le_one
      (isFunctionField_functionField hxt) D).trans <|
    (weilDifferentialFiltrationFunctionFieldEquiv hxt _).trans (LinearEquiv.ofEq _ _
      (congrArg weilDifferentialFiltration
        (domCongr_equivOfRingEquiv_equivFunctionFieldDivisor hxt D)))

/-- The Weil differential on {lean}`F` attached to a linear form {lean}`φ` on
$`H^1(X_F, \mathcal{O}_{X_F}(D))` evaluates a repartition $`a \in A_F` by applying {lean}`φ` to
{lean}`repartitionToCohomologyOne hxt D a`. -/
@[simp]
theorem cohomologyOneDualEquivWeilDifferentialFiltration_apply_apply (hxt : Transcendental k x)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    ∀ (φ : Module.Dual k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1))
      (a : ↥(repartitionSpace k F)),
      (cohomologyOneDualEquivWeilDifferentialFiltration hxt D φ :
          Module.Dual k ↥(repartitionSpace k F)) a =
        φ (repartitionToCohomologyOne hxt D a) := by
  intro φ a
  simp only [cohomologyOneDualEquivWeilDifferentialFiltration, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, coe_weilDifferentialFiltrationFunctionFieldEquiv_apply,
    repartitionDualEquivOfRingEquiv_apply_apply, RingEquiv.refl_apply,
    SchemeWeilDivisor.cohomologyOneDualEquivWeilDifferentialFiltration_apply_apply,
    repartitionToCohomologyOne_apply]

/-! ### Exact constant field: $`h^1 = i(D) = \mathcal{l}(W - D)`, Riemann–Roch, and Serre duality -/

/-- *$`\dim_k H^1(X_F, \mathcal{O}_{X_F}(D)) = i(D)`*: when {lean}`k` is integrally closed in
{lean}`F`, the first cohomology dimension of $`\mathcal{O}_{X_F}(D)` equals the index of specialty
of {lean}`equivDivisor hxt D`. -/
theorem finrank_cohomology_one_sheaf_eq_indexOfSpecialty (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    (finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) : ℤ) =
      Divisor.indexOfSpecialty (equivDivisor hxt D) := by
  rw [← (repartitionQuotientEquivCohomologyOne hxt D).finrank_eq,
    submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf,
    finrank_quotient_repartitionSpace hF hk]

/-- *$`\dim_k H^1(X_F, \mathcal{O}_{X_F}(D)) = \mathcal{l}(W - D)`* for every canonical divisor
{lean}`W` of {lean}`F`. -/
theorem finrank_cohomology_one_sheaf_eq_dim_sub (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) {W : Divisor k F}
    (hW : (Place.orderSystem hF).divisorClass W = canonicalClass hF hk)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) =
      Divisor.dim (W - equivDivisor hxt D) := by
  obtain ⟨ω, -, -, hgreat⟩ := exists_isGreatest_of_divisorClass_eq_canonicalClass hF hk hW
  have := SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField
    (valuativeCriterion_existence hF hx) coheight_le_one
    (isFunctionField_functionField hxt) D
  rw [← Subspace.dual_finrank_eq,
    (cohomologyOneDualEquivWeilDifferentialFiltration hxt D).finrank_eq,
    ← dim_sub_eq_finrank_weilDifferentialFiltration hF hk hgreat]

/-- *Serre duality on $`X_F`, in dimensions*: for every divisor {lean}`K` on $`X_F` whose image in
{lean}`F` represents {lean}`canonicalClass hF hk`,
$`\dim_k H^1(X_F, \mathcal{O}(D)) = \dim_k H^0(X_F, \mathcal{O}(K - D))`. -/
theorem finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F)
    {K : SchemeWeilDivisor (twoChartModel hF hx)}
    (hK : (Place.orderSystem hF).divisorClass (equivDivisor hxt K) = canonicalClass hF hk)
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) =
      finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf (K - D)) 0) := by
  refine SchemeWeilDivisor.finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub
    (valuativeCriterion_existence hF hx) coheight_le_one
    (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk) ?_ D
  apply (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes)
    (isFunctionField_functionField hxt) hF).injective
  rw [Divisor.classGroupEquivOfRingEquiv_divisorClass,
    domCongr_equivOfRingEquiv_equivFunctionFieldDivisor,
    Divisor.classGroupEquivOfRingEquiv_canonicalClass]
  exact hK

private noncomputable def repartitionDualFunctionFieldEquiv (hxt : Transcendental k x) :
    Module.Dual k ↥(repartitionSpace k (twoChartModel hF hx).functionField) ≃ₗ[k]
      Module.Dual k ↥(repartitionSpace k F) :=
  repartitionDualEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
    (id (functionFieldEquiv hxt).commutes)

private theorem repartitionDualFunctionFieldEquiv_apply (hxt : Transcendental k x)
    (ω : Module.Dual k ↥(repartitionSpace k (twoChartModel hF hx).functionField)) :
    repartitionDualFunctionFieldEquiv hxt ω =
      repartitionDualEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
        (id (functionFieldEquiv hxt).commutes) ω :=
  (rfl)

private theorem repartitionDualFunctionFieldEquiv_symm_apply_apply (hxt : Transcendental k x)
    (η : Module.Dual k ↥(repartitionSpace k F))
    (a : ↥(repartitionSpace k (twoChartModel hF hx).functionField)) :
    (repartitionDualFunctionFieldEquiv hxt).symm η a =
      η (repartitionSpaceEquivOfRingEquiv (RingEquiv.refl k)
        (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) a) :=
  repartitionDualEquivOfRingEquiv_symm_apply_apply (RingEquiv.refl k)
    (functionFieldEquiv hxt).toRingEquiv (id (functionFieldEquiv hxt).commutes) η a

/-- *Serre duality on the two-chart model.* Let {lean}`ω` be a nonzero Weil differential of
{lean}`F` and {lean}`K` the Weil divisor on $`X_F` corresponding to $`(\omega)`. For every Weil
divisor {lean}`D` on $`X_F`, the dual of $`H^1(X_F, \mathcal{O}(D))` is {lean}`k`-linearly
isomorphic to $`H^0(X_F, \mathcal{O}(K - D))`; a class in $`H^0(X_F, \mathcal{O}(K - D))` with
underlying function $`f \in F` pairs with the class of $`a \in A_F` to $`\omega(f \cdot a)`
({forward}`twoChartModel.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne`).
-/
noncomputable def cohomologyOneDualEquivCohomologyZero (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    {K : SchemeWeilDivisor (twoChartModel hF hx)}
    (hK : IsGreatest {E : Divisor k F | ω ∈ weilDifferentialFiltration E} (equivDivisor hxt K))
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Module.Dual k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) ≃ₗ[k]
      Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf (K - D)) 0 :=
  SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero (valuativeCriterion_existence hF hx)
    coheight_le_one (isFunctionField_functionField hxt)
    (isIntegrallyClosedIn_functionField hxt hk)
    ((isGreatest_weilDifferentialFiltration_repartitionDualEquivOfRingEquiv_iff
      (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
      (id (functionFieldEquiv hxt).commutes)
      ((repartitionDualFunctionFieldEquiv hxt).symm ω) _).mp (by
        simpa only [← repartitionDualFunctionFieldEquiv_apply, LinearEquiv.apply_symm_apply,
          domCongr_equivOfRingEquiv_equivFunctionFieldDivisor] using hK))
    D

/-- *The Serre duality pairing on $`X_F` in terms of {lean}`F`*: a class
$`s \in H^0(X_F, \mathcal{O}(K - D))` pairs with the cohomology class of a repartition $`a \in A_F`
to $`\omega(f \cdot a)`, where $`f \in F` is the function attached to {lean}`s` by
{name}`cohomologyZeroEquivRiemannRochSpace`. -/
theorem cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)}
    {K : SchemeWeilDivisor (twoChartModel hF hx)}
    (hK : IsGreatest {E : Divisor k F | ω ∈ weilDifferentialFiltration E} (equivDivisor hxt K))
    (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    ∀ (s : Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf (K - D)) 0)
      (a : ↥(repartitionSpace k F)),
      (cohomologyOneDualEquivCohomologyZero hxt hk hK D).symm s
          (repartitionToCohomologyOne hxt D a) =
        ω (repartitionMul hF (cohomologyZeroEquivRiemannRochSpace hxt (K - D) s : F) a) := by
  intro s a
  rw [cohomologyOneDualEquivCohomologyZero, repartitionToCohomologyOne_apply,
    SchemeWeilDivisor.cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne,
    repartitionDualFunctionFieldEquiv_symm_apply_apply,
    repartitionSpaceEquivOfRingEquiv_repartitionMul _ _ _ _ hF]
  exact congrArg ω (congrArg₂ (fun z b ↦ repartitionMul hF z b)
    (coe_cohomologyZeroEquivRiemannRochSpace_apply hxt (K - D) s).symm
    (LinearEquiv.apply_symm_apply _ a))

/-- *The Riemann–Roch theorem on $`X_F` in Euler-characteristic form*: when {lean}`k` is integrally
closed in {lean}`F`, $`\chi(\mathcal{O}_{X_F}(D)) = \deg D + 1 - g(F)`. -/
theorem eulerCharBelow_sheaf_eq_degree_add_one_sub_genus (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    Scheme.Modules.eulerCharBelow k (twoChartModel hF hx) (SchemeWeilDivisor.sheaf D) 2 =
      Divisor.degree (equivDivisor hxt D) + 1 - genus k F := by
  rw [Scheme.Modules.eulerCharBelow_two, finrank_cohomology_zero_sheaf_eq_dim hxt D,
    finrank_cohomology_one_sheaf_eq_indexOfSpecialty hxt hk D, Divisor.indexOfSpecialty_def]
  omega

/-- *The Riemann–Roch theorem on $`X_F` in dimension form*: when {lean}`k` is integrally closed in
{lean}`F`, $`\dim_k H^0(X_F, \mathcal{O}(D)) - \dim_k H^1(X_F, \mathcal{O}(D)) = \deg D + 1 - g(F)`.
-/
theorem finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) (D : SchemeWeilDivisor (twoChartModel hF hx)) :
    (finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 0) : ℤ) -
        finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf D) 1) =
      Divisor.degree (equivDivisor hxt D) + 1 - genus k F := by
  rw [← Scheme.Modules.eulerCharBelow_two,
    eulerCharBelow_sheaf_eq_degree_add_one_sub_genus hxt hk D]

/-! ### Canonical bundle and relative differentials $`[\Omega_{X_F/k}]` -/

/-- *A canonical line bundle on $`X_F`*, obtained from {name}`InvertibleSheaf.canonicalBundle` when
{lean}`k` is integrally closed in {lean}`F`. Its class in
$`\operatorname{Pic}(X_F) \simeq_{+} \operatorname{Cl}(F)` is {lean}`canonicalClass hF hk`. -/
noncomputable def canonicalBundle (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    InvertibleSheaf (twoChartModel hF hx) :=
  InvertibleSheaf.canonicalBundle (valuativeCriterion_existence hF hx) coheight_le_one
    (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk)

/-- A Weil divisor {lean}`K` on $`X_F` represents the class of {name}`canonicalBundle` if and only
if {lean}`equivDivisor hxt K` represents {lean}`canonicalClass hF hk` in $`\operatorname{Cl}(F)`. -/
@[simp]
theorem mk_canonicalBundle_eq_iff (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F)
    (K : SchemeWeilDivisor (twoChartModel hF hx)) :
    LineBundleClass.mk (canonicalBundle hxt hk) =
        SchemeWeilDivisor.toLineBundleClass coheight_le_one K ↔
      (Place.orderSystem hF).divisorClass (equivDivisor hxt K) = canonicalClass hF hk := by
  rw [canonicalBundle, InvertibleSheaf.mk_canonicalBundle_eq_iff
      (valuativeCriterion_existence hF hx) coheight_le_one
      (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk) K,
    ← (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
      (id (functionFieldEquiv hxt).commutes)
      (isFunctionField_functionField hxt) hF).injective.eq_iff,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    domCongr_equivOfRingEquiv_equivFunctionFieldDivisor hxt K,
    Divisor.classGroupEquivOfRingEquiv_canonicalClass]

/-- *Under $`\operatorname{Pic}(X_F) \simeq_{+} \operatorname{Cl}(F)`, the canonical bundle maps to
{lean}`canonicalClass hF hk`.* -/
@[simp]
theorem picardEquivClassGroup_canonicalBundle (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    picardEquivClassGroup hxt
        (Additive.ofMul (LineBundleClass.mk (canonicalBundle (hF := hF) (hx := hx) hxt hk))) =
      canonicalClass hF hk := by
  obtain ⟨W, hW⟩ := (Place.orderSystem hF).divisorClass_surjective (canonicalClass hF hk)
  have hmk : LineBundleClass.mk (canonicalBundle (hF := hF) (hx := hx) hxt hk) =
      SchemeWeilDivisor.toLineBundleClass coheight_le_one ((equivDivisor hxt).symm W) := by
    rw [mk_canonicalBundle_eq_iff hxt hk, AddEquiv.apply_symm_apply, hW]
  rw [hmk, picardEquivClassGroup_toLineBundleClass, AddEquiv.apply_symm_apply, hW]

/-- *The canonical bundle on $`X_F` has Euler-characteristic degree $`2g - 2`.* -/
@[simp]
theorem eulerDegree_canonicalBundle (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    (canonicalBundle (hF := hF) (hx := hx) hxt hk).eulerDegree k = 2 * genus k F - 2 := by
  rw [← LineBundleClass.eulerDegree_mk,
    ← toMul_ofMul (LineBundleClass.mk (canonicalBundle (hF := hF) (hx := hx) hxt hk)),
    ← degreeClass_picardEquivClassGroup hxt, picardEquivClassGroup_canonicalBundle,
    degreeClass_canonicalClass]

/-- *$`\dim_k H^0(X_F, \omega_{X_F}) = g(F)`.* -/
theorem finrank_cohomology_zero_canonicalBundle (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    finrank k (Scheme.Modules.Cohomology (canonicalBundle (hF := hF) (hx := hx) hxt hk).obj 0) =
      genus k F := by
  rw [← genus_eq_genus hxt hk]
  exact InvertibleSheaf.finrank_cohomology_zero_eq_genus_of_mk_eq_canonicalBundle
    (valuativeCriterion_existence hF hx) coheight_le_one
    (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk) _ rfl

/-- *$`\dim_k H^1(X_F, \omega_{X_F}) = 1`.* -/
@[simp]
theorem finrank_cohomology_one_canonicalBundle (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    finrank k (Scheme.Modules.Cohomology (canonicalBundle (hF := hF) (hx := hx) hxt hk).obj 1) =
      1 := by
  exact InvertibleSheaf.finrank_cohomology_one_eq_one_of_mk_eq_canonicalBundle
    (valuativeCriterion_existence hF hx) coheight_le_one
    (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk) _ rfl

section InvertibleDifferentials

variable [hinv : SheafOfModules.isInvertible (twoChartModel hF hx)
  ((twoChartModel hF hx).relativeDifferentials k)]

/-- When $`\Omega_{X_F/k}` is invertible and {lean}`k` is integrally closed in {lean}`F`,
$`\Omega_{X_F/k}` is isomorphic to {name}`twoChartModel.canonicalBundle`. -/
theorem nonempty_iso_relativeDifferentials_canonicalBundle (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    Nonempty ((twoChartModel hF hx).relativeDifferentials k ≅
      (canonicalBundle (hF := hF) (hx := hx) hxt hk).obj) := by
  exact TauCeti.AlgebraicGeometry.nonempty_iso_relativeDifferentials_canonicalBundle
    (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk)
    coheight_le_one (valuativeCriterion_existence hF hx)

/-- *When $`\Omega_{X_F/k}` is invertible, its class in
$`\operatorname{Pic}(X_F) \simeq_{+} \operatorname{Cl}(F)` is {lean}`canonicalClass hF hk`.*
-/
@[simp]
theorem picardEquivClassGroup_relativeDifferentials_of_isInvertible (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    picardEquivClassGroup hxt (Additive.ofMul (LineBundleClass.mk
        (⟨(twoChartModel hF hx).relativeDifferentials k, hinv⟩ :
          InvertibleSheaf (twoChartModel hF hx)))) =
      canonicalClass hF hk := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (hF := hF) (hx := hx) hxt hk
  have hmk : LineBundleClass.mk
      (⟨(twoChartModel hF hx).relativeDifferentials k, hinv⟩ :
        InvertibleSheaf (twoChartModel hF hx)) =
      LineBundleClass.mk (canonicalBundle (hF := hF) (hx := hx) hxt hk) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩
  rw [hmk, picardEquivClassGroup_canonicalBundle]

/-- *When $`\Omega_{X_F/k}` is invertible, its Euler-characteristic degree is $`2g - 2`.* -/
theorem eulerDegree_relativeDifferentials_of_isInvertible (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    InvertibleSheaf.eulerDegree k
        (⟨(twoChartModel hF hx).relativeDifferentials k, hinv⟩ :
          InvertibleSheaf (twoChartModel hF hx)) =
      2 * genus k F - 2 := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (hF := hF) (hx := hx) hxt hk
  rw [InvertibleSheaf.eulerDegree_congr k e, eulerDegree_canonicalBundle hxt hk]

/-- *When $`\Omega_{X_F/k}` is invertible, $`\dim_k H^0(X_F, \Omega_{X_F/k}) = g(F)`.* -/
theorem finrank_cohomology_zero_relativeDifferentials (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    finrank k (Scheme.Modules.Cohomology ((twoChartModel hF hx).relativeDifferentials k) 0) =
      genus k F := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (hF := hF) (hx := hx) hxt hk
  rw [Scheme.Modules.finrank_cohomology_congr k e 0, finrank_cohomology_zero_canonicalBundle hxt hk]

/-- *When $`\Omega_{X_F/k}` is invertible, $`\dim_k H^1(X_F, \Omega_{X_F/k}) = 1`.* -/
theorem finrank_cohomology_one_relativeDifferentials (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) :
    finrank k (Scheme.Modules.Cohomology ((twoChartModel hF hx).relativeDifferentials k) 1) =
      1 := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (hF := hF) (hx := hx) hxt hk
  rw [Scheme.Modules.finrank_cohomology_congr k e 1, finrank_cohomology_one_canonicalBundle hxt hk]

/-- *Line-bundle Riemann–Roch on $`X_F` with $`\Omega_{X_F/k}`*: when $`\Omega_{X_F/k}` is
invertible and {lean}`k` is integrally closed in {lean}`F`, every line bundle {lean}`L` on $`X_F`
satisfies
$`\dim_k H^0(X_F, L) - \dim_k H^0(X_F, \Omega_{X_F/k} \otimes L^{-1}) = \deg L + 1 - g(F)`. -/
theorem finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F)
    (L : InvertibleSheaf (twoChartModel hF hx)) :
    (finrank k (Scheme.Modules.Cohomology L.obj 0) : ℤ) -
        finrank k (Scheme.Modules.Cohomology
          (InvertibleSheaf.tensorProduct ⟨(twoChartModel hF hx).relativeDifferentials k, hinv⟩
            (InvertibleSheaf.dual L)).obj 0) =
      L.eulerDegree k + 1 - genus k F := by
  rw [← genus_eq_genus hxt hk]
  exact
    AlgebraicGeometry.finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual
      (isFunctionField_functionField hxt) (isIntegrallyClosedIn_functionField hxt hk)
      coheight_le_one (valuativeCriterion_existence hF hx) L

end InvertibleDifferentials

section Smooth

/-- If {lean}`twoChartModel hF hx` is smooth over $`\operatorname{Spec} k`, it is smooth of relative
dimension one. -/
theorem smoothOfRelativeDimension_one (hxt : Transcendental k x)
    [Smooth (twoChartModel hF hx ↘ Spec (.of k))] :
    SmoothOfRelativeDimension 1 (twoChartModel hF hx ↘ Spec (.of k)) :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq (twoChartModel hF hx ↘ Spec (.of k))
    (topologicalKrullDim_eq_one hxt)

/-- If {lean}`twoChartModel hF hx` is smooth over $`\operatorname{Spec} k`, its sheaf of relative
differentials $`\Omega_{X_F/k}` is invertible. -/
theorem isInvertible_relativeDifferentials (hxt : Transcendental k x)
    [Smooth (twoChartModel hF hx ↘ Spec (.of k))] :
    SheafOfModules.isInvertible (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k) :=
  letI := smoothOfRelativeDimension_one (hF := hF) (hx := hx) hxt
  TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials k

/-- *On a smooth two-chart model, $`[\Omega_{X_F/k}]` maps to {lean}`canonicalClass hF hk` under
$`\operatorname{Pic}(X_F) \simeq_{+} \operatorname{Cl}(F)`.* -/
@[simp]
theorem picardEquivClassGroup_relativeDifferentials (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F)
    [SmoothOfRelativeDimension 1 (twoChartModel hF hx ↘ Spec (.of k))] :
    picardEquivClassGroup hxt (Additive.ofMul (LineBundleClass.mk
        (InvertibleSheaf.relativeDifferentials k (twoChartModel hF hx)))) =
      canonicalClass hF hk := by
  let hinv := TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials k
    (X := twoChartModel hF hx)
  have hmk : LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (twoChartModel hF hx)) =
      LineBundleClass.mk (⟨(twoChartModel hF hx).relativeDifferentials k, hinv⟩ :
        InvertibleSheaf (twoChartModel hF hx)) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨eqToIso (InvertibleSheaf.relativeDifferentials_obj k (twoChartModel hF hx))⟩
  rw [hmk, picardEquivClassGroup_relativeDifferentials_of_isInvertible hxt hk]

/-- *On a smooth two-chart model, $`\Omega_{X_F/k}` has Euler-characteristic degree $`2g - 2`.* -/
@[simp]
theorem eulerDegree_relativeDifferentials (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F)
    [SmoothOfRelativeDimension 1 (twoChartModel hF hx ↘ Spec (.of k))] :
    (InvertibleSheaf.relativeDifferentials k (twoChartModel hF hx)).eulerDegree k =
      2 * genus k F - 2 := by
  rw [← LineBundleClass.eulerDegree_mk,
    ← toMul_ofMul
      (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k (twoChartModel hF hx))),
    ← degreeClass_picardEquivClassGroup hxt, picardEquivClassGroup_relativeDifferentials hxt hk,
    degreeClass_canonicalClass]

end Smooth

end TauCeti.AlgebraicGeometry.twoChartModel
