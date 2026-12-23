/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Complex
public import TauCeti.Analysis.PDE.Vortex.Gauge.ComplexStructure
public import TauCeti.Analysis.PDE.Vortex.Index
public import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized vortex operator as a complex-linear family, and its kernel charts

The gauge-fixed linearization $`L_a = d_0^* \oplus d_1` of the plane vortex equations, realized as
the operator $`H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` with $`L^\infty` coefficient
class $`a` ({name}`TauCeti.Vortex.sobolevGaugeFixedOperator`), intertwines the signed coordinate
permutation $`J` on $`H^1(\mathbb{C})^4`
({name}`TauCeti.Vortex.sobolevVariationAlmostComplexStructure`) with the pointwise action $`J'` of
{name}`TauCeti.Vortex.targetComplexStructure` on $`L^2(\mathbb{C}; \mathbb{R}^4)`, the almost
complex structure {name}`TauCeti.Vortex.lpTargetAlmostComplexStructure`
({name}`TauCeti.Vortex.isComplexLinearMap_sobolevGaugeFixedOperator`). This file packages $`L_a` as
a complex-linear operator for the complex vector space structures in which $`i` acts by $`J` and by
$`J'` ({forward}`TauCeti.Vortex.sobolevGaugeFixedComplexOperator`), depending continuously on $`a`.
The two complex structures are {forward}`TauCeti.Vortex.sobolevVariationComplexModule` and
{forward}`TauCeti.Vortex.sobolevTargetComplexModule`. They are not global instances, because neither
space has a canonical complex structure; a user activates them, together with the scalar tower and
continuity facts {forward}`TauCeti.Vortex.sobolevVariationComplexModule_isScalarTower`,
{forward}`TauCeti.Vortex.sobolevTargetComplexModule_isScalarTower` and
{forward}`TauCeti.Vortex.sobolevVariationComplexModule_continuousConstSMul` needed to state the
results below, with {lit}`attribute [local instance high]`, as this file does.

The determinant line $`\det(\ker L_a) \otimes (\det(\operatorname{coker} L_a))^*` of a vortex
deformation operator is therefore oriented by its complex orientation
({name}`LinearMap.IsComplexPositiveDetLine`). At a plane vortex $`x` lying in the affine field space
$`A_m^k` for every $`k`, with $`L^\infty` class $`a_0`, the operator $`L_{a_0}` is onto, with kernel
of real dimension $`2m`, the dimension of the divisor space $`\operatorname{Sym}^m \mathbb{C}`. One
complex-linear kernel coordinate $`q`, a continuous $`\mathbb{C}`-linear map from
$`H^1(\mathbb{C})^4 \times \mathbb{C}^0` to $`\mathbb{C}^m` then trivializes the determinant lines
of all $`L_a` with $`a` near $`a_0`
({forward}`TauCeti.Vortex.exists_isOpen_isInvertible_prod_coprod_sobolevGaugeFixedComplexOperator`,
from {name}`ContinuousLinearMap.exists_isOpen_isInvertible_prod_coprod_of_surjective`). Since the
chart is complex, it reads the complex orientations of all these determinant lines as the complex
orientation of the fixed line $`\det \mathbb{C}^m \otimes (\det \mathbb{C}^0)^*`
({name}`ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff`): near every vortex,
the complex orientations of the vortex deformation determinants are continuous in the $`L^\infty`
coefficient.

## Main declarations

All in the namespace TauCeti.Vortex:

* {forward (full := TauCeti.Vortex.sobolevVariationComplexModule)}`sobolevVariationComplexModule`,
  {forward (full := TauCeti.Vortex.sobolevTargetComplexModule)}`sobolevTargetComplexModule`: the
  complex structures of $`H^1(\mathbb{C})^4` and $`L^2(\mathbb{C}; \mathbb{R}^4)` in which $`i` acts
  by $`J` and by $`J'`, with
  {forward (full := TauCeti.Vortex.sobolevVariationComplexModule_isScalarTower)}`sobolevVariationComplexModule_isScalarTower`,
  {forward (full := TauCeti.Vortex.sobolevTargetComplexModule_isScalarTower)}`sobolevTargetComplexModule_isScalarTower`
  and
  {forward (full := TauCeti.Vortex.sobolevVariationComplexModule_continuousConstSMul)}`sobolevVariationComplexModule_continuousConstSMul`.
* {forward (full := TauCeti.Vortex.sobolevGaugeFixedComplexOperator)}`sobolevGaugeFixedComplexOperator`:
  $`L_a` as a complex-linear operator, with
  {forward (full := TauCeti.Vortex.restrictScalars_sobolevGaugeFixedComplexOperator)}`restrictScalars_sobolevGaugeFixedComplexOperator`
  and
  {forward (full := TauCeti.Vortex.continuous_restrictScalars_sobolevGaugeFixedComplexOperator)}`continuous_restrictScalars_sobolevGaugeFixedComplexOperator`.
* {forward (full := TauCeti.Vortex.exists_isOpen_isInvertible_prod_coprod_sobolevGaugeFixedComplexOperator)}`exists_isOpen_isInvertible_prod_coprod_sobolevGaugeFixedComplexOperator`:
  near the coefficient class of a plane vortex of degree $`m`, one complex kernel chart with model
  $`\mathbb{C}^m` serves every $`L_a`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (the canonical orientation of the
  determinant line bundle of a family of complex-linear Fredholm operators).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Topology Module
open scoped ENNReal

namespace TauCeti.Vortex

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### The complex-linear family -/

/-- The complex vector space structure of $`H^1(\mathbb{C})^4` in which $`i` acts by $`J`. -/
@[instance_reducible]
def sobolevVariationComplexModule : Module ℂ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  sobolevVariationAlmostComplexStructure.complexModule

/-- The complex vector space structure of $`L^2(\mathbb{C}; \mathbb{R}^4)` in which $`i` acts by
$`J'`. -/
@[instance_reducible]
def sobolevTargetComplexModule : Module ℂ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
  lpTargetAlmostComplexStructure.complexModule

attribute [local instance high] sobolevVariationComplexModule sobolevTargetComplexModule

/-- $`\mathbb{R}`, $`\mathbb{C}` and $`H^1(\mathbb{C})^4` form a scalar tower for
{name}`TauCeti.Vortex.sobolevVariationComplexModule`. -/
theorem sobolevVariationComplexModule_isScalarTower :
    IsScalarTower ℝ ℂ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  sobolevVariationAlmostComplexStructure.complexModule_isScalarTower

/-- $`\mathbb{R}`, $`\mathbb{C}` and $`L^2(\mathbb{C}; \mathbb{R}^4)` form a scalar tower for
{name}`TauCeti.Vortex.sobolevTargetComplexModule`. -/
theorem sobolevTargetComplexModule_isScalarTower :
    IsScalarTower ℝ ℂ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
  lpTargetAlmostComplexStructure.complexModule_isScalarTower

/-- Multiplication by each complex scalar is continuous on $`H^1(\mathbb{C})^4` for
{name}`TauCeti.Vortex.sobolevVariationComplexModule`. -/
theorem sobolevVariationComplexModule_continuousConstSMul :
    ContinuousConstSMul ℂ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  sobolevVariationAlmostComplexStructure.complexModule_continuousConstSMul
    continuous_sobolevVariationAlmostComplexStructure

attribute [local instance high] sobolevVariationComplexModule_isScalarTower
  sobolevTargetComplexModule_isScalarTower sobolevVariationComplexModule_continuousConstSMul

/-- The Sobolev realization of $`L_a`, as a complex-linear operator for the complex structures in
which $`i` acts by $`J` on $`H^1(\mathbb{C})^4` and by $`J'` on $`L^2(\mathbb{C}; \mathbb{R}^4)`.
Its underlying real operator is {lean}`TauCeti.Vortex.sobolevGaugeFixedOperator a`
({forward}`TauCeti.Vortex.restrictScalars_sobolevGaugeFixedComplexOperator`), through which it is
used; it is irreducible so that its large body is never unfolded when instances of its domain and
target are compared. -/
@[irreducible]
def sobolevGaugeFixedComplexOperator (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℂ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ :=
  (isComplexLinearMap_sobolevGaugeFixedOperator a).toComplexContinuousLinearMap

/-- The complex-linear operator {lean}`TauCeti.Vortex.sobolevGaugeFixedComplexOperator a` is the
Sobolev realization of $`L_a` with its real scalars. -/
@[simp]
theorem restrictScalars_sobolevGaugeFixedComplexOperator
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    (sobolevGaugeFixedComplexOperator a).restrictScalars ℝ = sobolevGaugeFixedOperator a := by
  unfold sobolevGaugeFixedComplexOperator
  exact
    (isComplexLinearMap_sobolevGaugeFixedOperator a).restrictScalars_toComplexContinuousLinearMap

/-- The complex-linear operator {lean}`TauCeti.Vortex.sobolevGaugeFixedComplexOperator a` acts as
the Sobolev realization of $`L_a`. This is not a {tactic}`simp` lemma: the carrier types mention
{lean}`((⊤ : Opens ℂ) : Set ℂ)`, which {tactic}`simp` rewrites to {name}`Set.univ` inside the type,
so the left-hand side is not in {tactic}`simp` normal form. -/
theorem sobolevGaugeFixedComplexOperator_apply (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevGaugeFixedComplexOperator a y = sobolevGaugeFixedOperator a y := by
  rw [← restrictScalars_sobolevGaugeFixedComplexOperator, ContinuousLinearMap.coe_restrictScalars']

/-- *The complex-linear family is continuous.* The real operators underlying
{forward_lean}`TauCeti.Vortex.sobolevGaugeFixedComplexOperator a` depend continuously, indeed
Lipschitz, on the coefficient class $`a` in $`L^\infty`
({name}`TauCeti.Vortex.exists_lipschitzWith_sobolevGaugeFixedOperator`). -/
theorem continuous_restrictScalars_sobolevGaugeFixedComplexOperator :
    Continuous fun a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ ↦
      (sobolevGaugeFixedComplexOperator a).restrictScalars ℝ := by
  simp_rw [restrictScalars_sobolevGaugeFixedComplexOperator]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sobolevGaugeFixedOperator
  exact hK.continuous

/-! ### Complex kernel charts near a vortex -/

variable {f : ContDiffBump (0 : ℝ)} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
  {a₀ : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- *Complex kernel charts of the vortex deformation operators.* Let {lean}`x` be a continuous plane
vortex lying in the affine field space $`A_m^k` for every $`k`, with $`L^\infty` class {lean}`a₀`.
Then one complex-linear kernel coordinate $`q`, a continuous $`\mathbb{C}`-linear map from
$`H^1(\mathbb{C})^4 \times \mathbb{C}^0` to $`\mathbb{C}^m`, with the zero stabilizer, is a kernel
chart of the complex-linear operators $`L_a` for every $`a` in an open neighbourhood of {lean}`a₀`:
the pair of the underlying real operators is invertible there. Its model is $`\mathbb{C}^m`, of the
real dimension $`2m` of the kernel of $`L_{a_0}`, the tangent space of
$`\operatorname{Sym}^m \mathbb{C}`. By
{name}`ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff`, the chart reads the
complex orientations of all these determinant lines as the complex orientation of
$`\det \mathbb{C}^m \otimes (\det \mathbb{C}^0)^*`. -/
theorem exists_isOpen_isInvertible_prod_coprod_sobolevGaugeFixedComplexOperator
    (hx : Continuous x) (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hsol : ∀ z, equation x z = 0) (hax : a₀ =ᵐ[μ⊤] x) :
    ∃ q : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 0 → ℂ) →L[ℂ] (Fin m → ℂ),
      ∃ U : Set (Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤), IsOpen U ∧ a₀ ∈ U ∧ ∀ a ∈ U,
        ((((sobolevGaugeFixedComplexOperator a).restrictScalars ℝ).coprod
          ((0 : (Fin 0 → ℂ) →L[ℂ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤).restrictScalars ℝ)).prod
            (q.restrictScalars ℝ)).IsInvertible := by
  have hxs := contDiff_of_forall_mem_framedFieldSpace hx hmem
  have hsurj : Function.Surjective ((sobolevGaugeFixedComplexOperator a₀).restrictScalars ℝ) := by
    rw [restrictScalars_sobolevGaugeFixedComplexOperator]
    exact sobolevGaugeFixedOperator_surjective (hxs.of_le (by simp)) hsol
      (tendsto_normSq_of_mem_framedFieldSpace one_lt_two (by exact_mod_cast hmem 2) hx) hax
  have hdim : finrank ℝ ((sobolevGaugeFixedComplexOperator a₀).restrictScalars ℝ).ker = 2 * m := by
    rw [restrictScalars_sobolevGaugeFixedComplexOperator]
    exact finrank_ker_sobolevGaugeFixedOperator_eq_two_mul hx hmem (fun w ↦ by simp [hsol w]) hax
  have : FiniteDimensional ℝ ((sobolevGaugeFixedComplexOperator a₀).restrictScalars ℝ).ker := by
    rw [restrictScalars_sobolevGaugeFixedComplexOperator]
    exact (isFredholm_sobolevGaugeFixedOperator_of_forall_mem_framedFieldSpace hx hmem hsol
      hax).finite_ker
  obtain ⟨n, hn, q, U, hU, ha₀, hUinv⟩ :=
    ContinuousLinearMap.exists_isOpen_isInvertible_prod_coprod_of_surjective
      continuous_restrictScalars_sobolevGaugeFixedComplexOperator.continuousAt hsurj
  obtain rfl : n = m := by omega
  exact ⟨q, U, hU, ha₀, hUinv⟩

end TauCeti.Vortex
