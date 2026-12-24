/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Tameness
import scripts.DocRoles

set_option doc.verso true

/-!
# Solutions of the comparison family are spheres, with the energy of their class

The comparison between the pair-of-pants product and the quantum product caps the three ends of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with Piunikhin–Salamon–Schwarz planes. The result
is a sphere with three poles $`0`, $`1` and $`\infty`, carrying the one-parameter family of
Hamiltonian data $`K_R` given by the capped comparison perturbation of $`H` at $`R` and of almost
complex structures $`J_R` given by
{name}`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex` applied to $`h_0`, $`J`,
$`hJ` and $`R`. Its maps are written in the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the complement of $`\infty`, and the energy
identity of the family
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation)}`IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation`,
in the namespace {name}`TauCeti.SmoothTwoForm`) expresses the energy of a map $`u` of the plane
through its planar area:

$`E(u) = \int u^* \omega - \int R_{K_R}(u)`.

The moduli spaces of the comparison family are split by the class $`A \in \pi_2(M)` of a solution,
the class that carries the Novikov weight $`e^{-A}` of its contribution, of valuation $`\omega(A)`.
This file supplies that class and puts the energy identity in terms of it, on a closed manifold $`M`
with a closed nondegenerate two-form $`\omega`. All names below are in the namespace
{name}`TauCeti.SmoothTwoForm`.

* *The energy at the class of a sphere.* If $`u` is the restriction to the plane of a smooth map
  $`v` of the Riemann sphere {lean}`OnePoint ℂ`, the area of $`u` is the area $`\omega(A)` of the
  class $`A = v_*[S^2]`
  ({name (full := TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq)}`sphereIntegral_eq_integral_eval₂_of_forall_eq`),
  so $`E(u) = \omega(A) - \int R_{K_R}(u)`. No equation is needed for this. For $`R \ge 0` and
  Hamiltonians with $`|H_q| \le B_q` the integrated curvature is at most
  $`2 (B_0 + B_1 + B_{\infty})`, so the energy differs from $`\omega(A)` by at most that constant,
  uniformly over the family. For a solution of the Floer equation, whose energy is nonnegative, this
  bounds the area of its class from below: $`-2 (B_0 + B_1 + B_{\infty}) \le \omega(A)`. So the
  valuations of the Novikov weights of the solutions are bounded below, uniformly in $`R`. These
  are, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub)}`integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_sphereIntegral_le)}`abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_sphereIntegral_le`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_two_mul_sum_le_sphereIntegral_of_cappedComparisonPerturbation)}`neg_two_mul_sum_le_sphereIntegral_of_cappedComparisonPerturbation`.
* *Solutions are spheres.* Near $`\infty` the data of the family are standard: beyond the radius
  $`2 \exp (2\pi (L + 3))`, for the neck length $`L` at the parameter $`R`, the datum $`K_R`
  vanishes and $`J_R` is the base structure $`J_0`
  ({name (full := TauCeti.SmoothTwoForm.Compatible.cappedComparison_eq_of_lt_norm)}`Compatible.cappedComparison_eq_of_lt_norm`).
  So a solution is $`J_0`-holomorphic there
  ({name (full := TauCeti.SmoothTwoForm.Compatible.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq)}`Compatible.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq`),
  and when it is smooth with integrable area density, the removal of the singularity at infinity
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint)}`IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`)
  extends it to a smooth map $`v` of the Riemann sphere, whose value at $`\infty` is the limit of
  $`u` at infinity
  ({forward (full := TauCeti.SmoothTwoForm.Compatible.exists_contMDiff_onePoint_of_cappedComparison)}`Compatible.exists_contMDiff_onePoint_of_cappedComparison`).
  Combining the two, every smooth finite-area solution of the family for $`R \ge 0` is a smooth
  sphere whose class $`A` satisfies $`E(u) = \omega(A) - \int R_{K_R}(u)`,
  $`-2 (B_0 + B_1 + B_{\infty}) \le \omega(A)` and
  $`E(u) \le \omega(A) + 2 (B_0 + B_1 + B_{\infty})`
  ({forward (full := TauCeti.SmoothTwoForm.Compatible.exists_integral_floerEnergyDensity_eq_sphereIntegral_sub_of_cappedComparison)}`Compatible.exists_integral_floerEnergyDensity_eq_sphereIntegral_sub_of_cappedComparison`).

Solutions with smooth data are smooth by elliptic regularity
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity")}`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`),
which is why smoothness is assumed of the solutions here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.5
  (removal of singularities), Section 8.1 (the energy identity for Hamiltonian perturbations) and
  Section 12.1 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold
open TauCeti.ThricePuncturedSphere

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M} {v : OnePoint ℂ → M}

namespace IsNondegenerate

/-- *The energy identity along the comparison family at the class of a sphere.* Let {lean}`ω` be a
closed nondegenerate two-form on a closed Hausdorff manifold {lean}`M`, let $`H_q` be period-one
$`C^1` Hamiltonians, and let {lean}`u` be the restriction to the plane, read in the real coordinates
{name}`Complex.equivRealProdCLM`, of a smooth map {lean}`v` of the Riemann sphere. Then for every
{lean}`R` the energy of {lean}`u` for the datum $`K_R` of the comparison family is the area
$`\omega(A)` of the class $`A = v_*[S^2] \in \pi_2(M, v(\infty))` minus the integral of
$`R_{K_R}(u)`. -/
theorem integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v) (huv : ∀ z : ℂ, v z = u (equivRealProdCLM z)) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z =
      sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) -
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u :=
    (contMDiff_of_onePoint_of_forall_eq hv huv).of_le (by simp)
  rw [hω.integral_floerEnergyDensity_cappedComparisonPerturbation hH hHs R hu
      ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2
        (integrable_eval₂_mfderiv_of_forall_eq hv huv))
      (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous),
    sphereIntegral_eq_integral_eval₂_of_forall_eq hωc hv huv]

/-- *The energy along the comparison family differs from the area of the class by a uniform
constant.* Let {lean}`ω` be a closed nondegenerate two-form on a closed Hausdorff manifold
{lean}`M`, let $`H_q` be period-one $`C^1` Hamiltonians with $`|H_q| \le B_q`, and let {lean}`u` be
the restriction to the plane of a smooth map {lean}`v` of the Riemann sphere. Then for every
$`R \ge 0` the energy of {lean}`u` for the datum $`K_R` differs from the area $`\omega(A)` of the
class $`A = v_*[S^2]` by at most $`2 (B_0 + B_1 + B_{\infty})`. -/
theorem abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_sphereIntegral_le
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR : 0 ≤ R)
    (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v) (huv : ∀ z : ℂ, v z = u (equivRealProdCLM z)) :
    |(∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z) -
      sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)| ≤ 2 * ∑ q, B q := by
  rw [hω.integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub hωc hH hHs R
    hv huv, sub_sub_cancel_left, abs_neg]
  simpa only [Measure.restrict_univ] using
    ω.abs_setIntegral_hamiltonianCurvature_cappedComparisonPerturbation_le hH hHs hB hR u univ

/-- *The class of a solution of the comparison family has area bounded below.* Let {lean}`ω` be a
closed nondegenerate two-form on a closed Hausdorff manifold {lean}`M`, let $`H_q` be period-one
$`C^1` Hamiltonians with $`|H_q| \le B_q`, and let $`R \ge 0`. Let {lean}`u` be the restriction to
the plane of a smooth map {lean}`v` of the Riemann sphere which solves the Floer equation
$`(du - X_{K_R})^{0,1} = 0` for almost complex structures $`J(z)` tamed by {lean}`ω`. Then the class
$`A = v_*[S^2]` has area $`\omega(A) \ge -2 (B_0 + B_1 + B_{\infty})`: the valuation $`\omega(A)` of
the Novikov weight $`e^{-A}` of a solution is bounded below uniformly over the family. -/
theorem neg_two_mul_sum_le_sphereIntegral_of_cappedComparisonPerturbation
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR : 0 ≤ R)
    (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v) (huv : ∀ z : ℂ, v z = u (equivRealProdCLM z))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) :
    -(2 * ∑ q, B q) ≤ sphereIntegral ω.val (v ∞)
      (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u :=
    (contMDiff_of_onePoint_of_forall_eq hv huv).of_le (by simp)
  rw [sphereIntegral_eq_integral_eval₂_of_forall_eq hωc hv huv]
  exact hω.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation hH hHs hB hR hu hJ
    hfloer ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2
      (integrable_eval₂_mfderiv_of_forall_eq hv huv))
    (hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous)

end IsNondegenerate

namespace Compatible

variable {J₀ : SmoothAlmostComplexStructure I M}

/-- *Solutions of the comparison family are spheres.* Let {lean}`ω` be a two-form on a closed
Hausdorff manifold {lean}`M` compatible with a smooth almost complex structure {lean}`J₀`, and let
the end structures $`J(q, t)` be tamed by {lean}`ω`. Let {lean}`u` be a smooth map of the plane
chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M`
solving the Floer equation $`(du - X_{K_R})^{0,1} = 0` for the structures $`J_R(z, u)` of the
comparison family, with integrable symplectic area density. Then there is a smooth map $`v` of the
Riemann sphere {lean}`OnePoint ℂ` into {lean}`M` which is {lean}`u` on the plane, read in the real
coordinates {name}`Complex.equivRealProdCLM`, and whose value at $`\infty` is the limit of {lean}`u`
at infinity. -/
theorem exists_contMDiff_onePoint_of_cappedComparison (h₀ : ω.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, ω.Tames (J q t)) (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = u (equivRealProdCLM z)) ∧
      Tendsto u (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v := by
  have hω := h₀.isNondegenerate
  have hJ₀ (x : M) := (h₀.compatibleAt x).tames
  -- A Whitney embedding `e` of `M`, with respect to which `J₀` is uniformly tame.
  obtain ⟨n, e, he, he_emb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he1
  -- Beyond the radius `2 exp (2π (L + 3))` the data are standard, so `u` is `J₀`-holomorphic.
  obtain ⟨v, hvu, hlim, hv, -⟩ := hω.exists_tendsto_cocompact_and_contMDiff_onePoint J₀ hJ₀
    (fun x ↦ (he1 x).mdifferentiableAt one_ne_zero) he_emb.injective hc
    (fun x v ↦ hJc x trivial v) (T := 2 * Real.exp (2 * Real.pi * (comparisonNeckLength R + 3)))
    hu (fun z hz ↦ h₀.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq J hJ
      (h₀.cappedComparison_eq_of_lt_norm J hJ le_rfl (by simpa using hz)) (hfl z))
    hA.integrableOn
  exact ⟨v, hvu, hlim, hv⟩

/-- *Solutions of the comparison family are spheres, with the energy of their class.* Let {lean}`ω`
be a closed two-form on a closed Hausdorff manifold {lean}`M` compatible with a smooth almost
complex structure {lean}`J₀`, let the end structures $`J(q, t)` be tamed by {lean}`ω`, and let
$`H_q` be period-one $`C^1` Hamiltonians with $`|H_q| \le B_q`. Let $`R \ge 0`, and let {lean}`u` be
a smooth map of the plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole
sphere into {lean}`M` solving the Floer equation $`(du - X_{K_R})^{0,1} = 0` for the structures
$`J_R(z, u)` of the comparison family, with integrable symplectic area density. Then {lean}`u` is
the restriction to the plane of a smooth map $`v` of the Riemann sphere, whose value at $`\infty` is
the limit of {lean}`u` at infinity, and the class $`A = v_*[S^2] \in \pi_2(M, v(\infty))` satisfies

* $`E(u) = \omega(A) - \int R_{K_R}(u)`;
* $`-2 (B_0 + B_1 + B_{\infty}) \le \omega(A)`;
* $`E(u) \le \omega(A) + 2 (B_0 + B_1 + B_{\infty})`. -/
theorem exists_integral_floerEnergyDensity_eq_sphereIntegral_sub_of_cappedComparison
    (h₀ : ω.Compatible J₀) (hωc : ω.IsClosed)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = u (equivRealProdCLM z)) ∧
      Tendsto u (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ∃ hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v,
      (∫ z, ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z) =
        sphereIntegral ω.val (v ∞)
            (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) -
          ∫ z, ω.hamiltonianCurvature
            (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
            z (u z) ∧
      -(2 * ∑ q, B q) ≤ sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∧
      ∫ z, ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z ≤
        sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) + 2 * ∑ q, B q := by
  have hω := h₀.isNondegenerate
  obtain ⟨v, hvu, hlim, hv⟩ := h₀.exists_contMDiff_onePoint_of_cappedComparison J hJ R hu hfl hA
  exact ⟨v, hvu, hlim, hv,
    hω.integral_floerEnergyDensity_cappedComparisonPerturbation_eq_sphereIntegral_sub hωc hH hHs R
      hv hvu,
    hω.neg_two_mul_sum_le_sphereIntegral_of_cappedComparisonPerturbation hωc hH hHs hB hR hv hvu
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ _) hfl,
    sub_le_iff_le_add'.1 (abs_sub_le_iff.1
      (hω.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_sphereIntegral_le hωc hH
        hHs hB hR hv hvu)).1⟩

end Compatible

end TauCeti.SmoothTwoForm
