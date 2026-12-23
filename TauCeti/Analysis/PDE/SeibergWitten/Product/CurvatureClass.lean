/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.Geometry.Manifold.SmoothSingular.AddCircleProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y` whose real class has a representative without
circle component

Let $`Y` be a boundaryless smooth manifold and $`X = (\mathbb{R} / p\mathbb{Z}) \times Y`, with the
unit vector field $`\partial_s = (1, 0)` of the circle factor. For a $`\operatorname{Spin}^c`
structure on $`X` twisted by a Hermitian line $`E`, with $`e = c_1(E)`, canonical class $`\kappa`
and determinant class $`l = 2e - \kappa`, let $`F` be the real curvature form of a solution of the
unperturbed Seiberg–Witten equations, $`F_A = i F`. The abstract energy argument (namespace
TauCeti.SeibergWitten:
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.DiracEnergy")}`TauCeti.SeibergWitten.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`)
shows that a solution of the Dirac equation whose curvature satisfies $`\int F \wedge F \ge 0` has
$`\iota_{\partial_s} F = 0`; on the product with the product metric and $`\kappa` pulled back from
$`Y`, Chern–Weil turns $`d(e) \ge 0` into $`\int F \wedge F \ge 0`. The closed form $`-F / 2\pi`
represents the real first Chern class of the determinant line, the real image of $`l`. This file
shows that a label whose real determinant class has a closed representative without circle component
is pulled back from $`Y`, two-torsion included
({forward}`TauCeti.SeibergWitten.mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero`):

* the singular class of a closed form $`\alpha` with $`\iota_{\partial_s} \alpha = 0` is pulled back
  from $`Y` ({name}`TauCeti.deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`);
* the comparison of real cohomology computed from real chains with real cohomology computed from
  integral chains ({name}`TopCat.restrictScalarsCohomologyMap` along $`\mathbb{Z} \to \mathbb{R}`)
  is natural in the space ({name}`TopCat.restrictScalarsCohomologyMap_naturality`), so it keeps
  pulled-back classes pulled back;
* a label is pulled back from $`Y` as soon as the real image of $`l` is, when $`\kappa` is
  (namespace TauCeti.SeibergWitten:
  {name (full := TauCeti.SeibergWitten.homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff)}`homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`).

Two links are not formalized here: the instantiation of the abstract energy argument for the product
$`\operatorname{Spin}^c` bundle on $`X`, with its hypothesis $`\int F \wedge F \ge 0` derived from
$`d(e) \ge 0`, and the identification of the real class of $`-F / 2\pi` with the real image of $`l`
(Chern–Weil), which is a hypothesis here. Together with them, this would say that a label that is
not pulled back from $`Y` and has $`d(e) \ge 0` admits no solution of the unperturbed equations.

## Main results

* {forward}`TauCeti.SeibergWitten.mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero`:
  if $`\kappa` is pulled back from $`Y` and the real image of $`l = 2e - \kappa` is the class of a
  closed two-form $`\alpha` with $`\iota_{\partial_s} \alpha = 0`, then $`e` is pulled back from
  $`Y`.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [SigmaCompactSpace Y]
  [IsManifold I ∞ Y] {p : ℝ} [Fact (0 < p)]
  {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

/-- *A label is pulled back from {lean}`Y` when its real determinant class has a representative
without circle component.* On $`(\mathbb{R} / p\mathbb{Z}) \times Y`, let
$`\kappa \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` be pulled back from {lean}`Y`,
and let {lean}`α` be a closed real two-form whose contraction with the unit field
$`\partial_s = (1, 0)` of the circle factor vanishes. If the singular class of {lean}`α`, read in
real cohomology computed from integral chains, is the real image of $`l = 2e - \kappa`, then
{lean}`e` is pulled back from {lean}`Y`, two-torsion included. For a solution of the unperturbed
Seiberg–Witten equations with $`d(e) \ge 0`, $`\alpha = -F / 2\pi` for its real curvature form
$`F_A = i F`. -/
theorem mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero
    (α : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val.val = 0)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hα : (TopCat.of (AddCircle p × Y)).restrictScalarsCohomologyMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) 2
        (deRhamHom (𝓘(ℝ).prod I) (AddCircle p × Y) 2 (deRhamCohomology.mk _ 2 α)) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of (AddCircle p) ⊗
        TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
          (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))) 2 ((2 : ℤ) • e - κ)) :
    e ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom := by
  refine (homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))
    (ModuleCat.injective_unitToRestrictScalars_iff.2 Int.cast_injective) hκ).1 ?_
  -- The real class of `α` is pulled back from a class `c` of `Y`, and the comparison is natural.
  -- The coefficients `ModuleCat.of ℝ ℝ` of the de Rham homomorphism are the monoidal unit
  -- `𝟙_ (ModuleCat ℝ)` of the comparison by definition, so `c` is a class over `𝟙_ (ModuleCat ℝ)`.
  obtain ⟨c, hc⟩ := deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    (k := 1) α hι
  have h := ConcreteCategory.congr_hom (TopCat.restrictScalarsCohomologyMap_naturality
    (Int.castRingHom ℝ) (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))
    (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2) c
  refine ⟨_, h.symm.trans ?_⟩
  rw [← hα]
  -- The object `TopCat.of (AddCircle p) ⊗ TopCat.of Y` is `TopCat.of (AddCircle p × Y)` by
  -- definition, so both sides apply the same comparison.
  exact congrArg (ConcreteCategory.hom
    ((TopCat.of (AddCircle p × Y)).restrictScalarsCohomologyMap (Int.castRingHom ℝ)
      (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) 2)) hc

end TauCeti.SeibergWitten
