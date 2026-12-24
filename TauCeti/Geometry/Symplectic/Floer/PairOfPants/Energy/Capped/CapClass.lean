/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of the comparison family at the class of its members

The comparison between the pair-of-pants product and the quantum product caps the three ends of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with Piunikhin–Salamon–Schwarz planes, giving the
sphere $`\mathbb{C} \cup \{\infty\}` with three poles $`0`, $`1` and $`\infty`, and deforms the
Hamiltonian perturbation on it along the one-parameter family $`K_R` =
{name}`TauCeti.Floer.cappedComparisonPerturbation` $`H` $`R`. Its members are maps $`u` of the
sphere, and they are counted in their class $`A`, the class
{name}`TauCeti.Floer.threePoleSphereClass` of $`u` relative to the trivial caps of the constant
loops at the three poles. This file computes the area of $`A` and writes the energy identity of the
comparison family in terms of it.

A map of the sphere is here a smooth map $`u` of the plane chart
$`\mathbb{C} \cong \mathbb{R} \times \mathbb{R}` which is $`C^1` at the pole $`\infty`: read in the
chart $`y \mapsto y^{-1}` at $`\infty` and given its value $`y` there, it is $`C^1` at $`0`. Its
loops along the ends of $`S` converge in $`C^1` through charts to the constant loops at the poles
({name}`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le` at the input
poles, {name}`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf` at
$`\infty`), so the area of cap classes glued along $`u` is computed by
{name}`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`. That
computation assumes that the input loops of $`u` at height $`0`, and their collared concatenation,
have smooth based caps; the latter follows from the former
({name}`TauCeti.Floer.IsSmoothBasedCap.exists_collaredTrans`), and the class itself is glued from
the trivial caps only. The trivial caps have area $`0` ({name}`TauCeti.Floer.RawCap.area_id`), and
so:

* *The area of the class.* For a closed $`C^1` two-form $`\sigma` on a compact manifold $`M` and a
  homomorphism $`a` on $`H_2(M; \mathbb{Z})` which is the integral of $`\sigma` on spherical
  classes, if the symplectic area density of $`u` is integrable and the input loops of $`u` at
  height $`0` have smooth based caps, then the area $`a(A)` of the class of $`u` is the symplectic
  area $`\int u^* \sigma` of $`u` ({forward}`TauCeti.Floer.area_threePoleSphereClass`, and
  {forward}`TauCeti.SmoothTwoForm.area_threePoleSphereClass_eq_integral_eval₂` with the integrand
  written through {name}`TauCeti.SmoothBundleForm.eval₂`).

Combined with the energy identity on the capped three-pole sphere
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation`),
for a closed nondegenerate two-form $`\omega` on a compact manifold, under the same integrability
hypothesis on the area density and smooth-based-cap hypothesis on the input loops, and every $`R`:

* *The energy identity at the class.* $`E(u) = a(A) - \int R_{K_R}(u)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub)}`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`): no actions appear, since all
  three ends are capped.

For a Floer solution $`u` of the comparison family with almost complex structures tamed by
$`\omega`, $`|H_q| \le B_q` and $`R \ge 0`:

* *The lower bound on the class.* $`-2 (B_0 + B_1 + B_{\infty}) \le a(A)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_two_mul_sum_le_area_threePoleSphereClass_of_cappedComparisonPerturbation)}`neg_two_mul_sum_le_area_threePoleSphereClass_of_cappedComparisonPerturbation`):
  the classes of solutions are bounded below in area, uniformly along the family.
* *The energy cutoff.* The energy of $`u` over every region is at most
  $`a(A) + 2 (B_0 + B_1 + B_{\infty})`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le_area_add)}`setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le_area_add`):
  bounding the area of the class bounds the energy, uniformly along the family.

These are the uniform-in-$`R` area lower bound and energy bound at the class $`A`, which the
compactness arguments for the comparison family use, at the classes indexing its counts.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup CategoryTheory
open scoped Topology Manifold

namespace TauCeti.Floer

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.Complex

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y : M}

/-- *The area of the class of a map of the three-pole sphere is its symplectic area.* Let {lean}`σ`
be a closed $`C^1` two-form on a compact manifold {lean}`M`, and {lean}`ω` a homomorphism on
$`H_2(M; \mathbb{Z})` which is the integral of {lean}`σ` on spherical classes based at the three
poles' values $`u(0)`, $`u(1)` and {lean}`y`. Let {lean}`u` be a smooth map of the plane which, read
in the chart $`w \mapsto w^{-1}` at $`\infty` and given the value {lean}`y` there, is $`C^1` at
$`0`, and whose symplectic area density $`\sigma(\partial_s u, \partial_t u)` is integrable. Then
the area of the class of {lean}`u` relative to the trivial caps at its poles is $`\int u^* \sigma`,
provided that the input loops of {lean}`u` at height $`0` have smooth based caps ({lean}`h₀`,
{lean}`h₁`). The class itself is glued from the trivial caps only; these hypotheses, and the smooth
based cap of the collared concatenation of the input loops that they give
({name}`TauCeti.Floer.IsSmoothBasedCap.exists_collaredTrans`), are needed by the area computation of
{name}`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`. -/
theorem area_threePoleSphereClass (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ σ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
    (hω₀ : ∀ b, ω (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (hω₁ : ∀ b, ω (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (hωy : ∀ b, ω (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    PeriodGroup.area _ _ (threePoleSphereClass ω c hu.continuous
        (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) =
      ∫ z, σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hy' := tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt
  -- Along each end the loops of `u` converge in `C¹`, through a chart, to the constant loop at the
  -- pole.
  obtain ⟨Φ₀, hΦ₀, hsrc₀, hconv₀⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le
    (I := I) (q := .zero) (hu.contMDiffAt.of_le (by exact_mod_cast le_top))
  obtain ⟨Φ₁, hΦ₁, hsrc₁, hconv₁⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le
    (I := I) (q := .one) (hu.contMDiffAt.of_le (by exact_mod_cast le_top))
  obtain ⟨Φ, hΦ, hsrc, hconv⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf
    (I := I) hy
  have e := SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral hu.contMDiffOn
    hA.integrableOn (tendsto_comp_endChart_of_continuousAt hu.continuous.continuousAt)
    (tendsto_comp_endChart_of_continuousAt hu.continuous.continuousAt)
    (tendsto_comp_endChart_inf_of_tendsto_cocompact hy')
    (ξ₀ := fun _ ↦ Φ₀ (u (Complex.equivRealProdCLM zero.endCenter))) contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₀.map_source hΦ₀) hsrc₀ hconv₀
    (ξ₁ := fun _ ↦ Φ₁ (u (Complex.equivRealProdCLM one.endCenter))) contDiff_const
    (fun _ ↦ rfl) (fun _ ↦ Φ₁.map_source hΦ₁) hsrc₁ hconv₁
    (ξ := fun _ ↦ Φ y) contDiff_const (fun _ ↦ rfl) (fun _ ↦ Φ.map_source hΦ) hsrc hconv
    hω₀ hω₁ hωy ⟨_, isSmoothBasedCap_refl _⟩ ⟨_, isSmoothBasedCap_refl _⟩
    (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁
    ⟨_, isSmoothBasedCap_refl _⟩ (SphericalCapClass.mk ω c (𝟙 _)) (SphericalCapClass.mk ω c (𝟙 _))
  -- The trivial caps have area `0`, and the complement of the pair of pants is null.
  rw [SphericalCapClass.area_mk, SphericalCapClass.area_mk, RawCap.area_id hσ hdσ,
    RawCap.area_id hσ hdσ, zero_add, zero_add,
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal] at e
  rw [threePoleSphereClass_def,
    ← SphericalCapClass.area_sub_area hωy ⟨_, isSmoothBasedCap_refl y⟩, e,
    SphericalCapClass.area_mk, RawCap.area_id hσ hdσ, sub_zero]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.Complex

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {R : ℝ}
  {u : ℝ × ℝ → M} {y : M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- {name}`TauCeti.Floer.area_threePoleSphereClass` for a two-form {lean}`ω` with its integrand
written as $`\omega(\partial_s u, \partial_t u)` through {name}`TauCeti.SmoothBundleForm.eval₂` and
the standard basis {name}`TauCeti.stdComplexLineReal`, {name}`TauCeti.stdComplexLineImag`: the area
of the class of {lean}`u` relative to the trivial caps at its poles is
$`\int \omega(\partial_s u, \partial_t u)`, provided that the input loops of {lean}`u` at height
$`0` have smooth based caps. -/
theorem area_threePoleSphereClass_eq_integral_eval₂
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
        (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) =
      ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  rw [area_threePoleSphereClass hu hy
    (hA.congr (.of_forall fun z ↦ eval₂_mfderiv_stdComplexLine ω z)) ha₀ ha₁ ha h₀ h₁]
  exact integral_congr_ae (.of_forall fun z ↦ (eval₂_mfderiv_stdComplexLine ω z).symm)

namespace IsNondegenerate

/-- *The energy identity of the comparison family at the class of its members.* Let {lean}`ω` be a
closed nondegenerate two-form on a compact manifold {lean}`M`, {lean}`a` a homomorphism on
$`H_2(M; \mathbb{Z})` which is the integral of {lean}`ω` on spherical classes based at the values of
{lean}`u` at the three poles, and $`H_q` period-one $`C^1` Hamiltonians. Let {lean}`u` be a smooth
map of the plane, $`C^1` at the pole $`\infty` in the chart $`w \mapsto w^{-1}` with the value
{lean}`y` there, whose symplectic area density is integrable, and whose input loops at height $`0`
have smooth based caps ({lean}`h₀`, {lean}`h₁`). Then for every {lean}`R` the energy of {lean}`u`
for the datum $`K_R` of the comparison family is the area of the class $`A` of {lean}`u` relative to
the trivial caps at its poles minus the integrated curvature: $`E(u) = a(A) - \int R_{K_R}(u)`. -/
theorem integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
          (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) -
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by exact_mod_cast le_top)
  rw [hω.integral_floerEnergyDensity_cappedComparisonPerturbation hH hHs R hu₁
      ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu₁).2 hA)
      (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous),
    area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀ h₁]

/-- *The classes of solutions of the comparison family are bounded below.* Under the hypotheses of
{name}`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`, with $`|H_q| \le B_q`
and $`R \ge 0`, if {lean}`u` solves the Floer equation $`(du - X_{K_R})^{0,1} = 0` for almost
complex structures tamed by {lean}`ω`, then the area of its class relative to the trivial caps at
its poles is at least $`-2 (B_0 + B_1 + B_{\infty})`. The bound does not depend on {lean}`R`. -/
theorem neg_two_mul_sum_le_area_threePoleSphereClass_of_cappedComparisonPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v) :
    -(2 * ∑ q, B q) ≤ PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
      (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) := by
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by exact_mod_cast le_top)
  rw [area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀ h₁]
  exact hω.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation hH hHs hB hR₀ hu₁ hJ
      hfloer ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu₁).2 hA)
      (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous)

/-- *The energy cutoff of the comparison family at the class of its members.* Under the hypotheses
of {name}`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_area_sub`, with
$`|H_q| \le B_q` and $`R \ge 0`, if {lean}`u` solves the Floer equation $`(du - X_{K_R})^{0,1} = 0`
for almost complex structures tamed by {lean}`ω`, then its energy over every region {lean}`D` is at
most the area of its class relative to the trivial caps at its poles plus
$`2 (B_0 + B_1 + B_{\infty})`. The bound does not depend on {lean}`R`. -/
theorem setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le_area_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h₀ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I
      (pairOfPantsInputLoop hu.continuous.continuousOn (q := .one) (by decide)) v)
    (D : Set (ℝ × ℝ)) :
    ∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      PeriodGroup.area _ _ (threePoleSphereClass a c hu.continuous
          (tendsto_cocompact_of_continuousAt_update_realChart_inv hy.continuousAt)) +
        2 * ∑ q, B q :=
  hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB hR₀
    (hu.of_le (by exact_mod_cast le_top)) hJ hfloer hA
    (area_threePoleSphereClass_eq_integral_eval₂ hu hy hA ha₀ ha₁ ha h₀ h₁).ge D

end IsNondegenerate

end TauCeti.SmoothTwoForm
