/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Quantization
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy threshold for pseudoholomorphic spheres in a closed manifold

Let $`M` be a compact boundaryless Hausdorff manifold with a closed two-form $`\omega` taming a
smooth almost complex structure $`J`, as on a closed symplectic manifold. This file proves that the
areas of the nonconstant $`J`-holomorphic spheres are bounded away from zero: there is $`\kappa > 0`
such that every smooth pseudoholomorphic map $`u \colon \operatorname{OnePoint}(\mathbb{C}) \to M`
of the Riemann sphere which is not constant has $`\kappa \le \omega(u_*[S^2])`, the integral of
$`\omega` over its class in $`\pi_2(M, u \infty)`
({forward}`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_le_sphereIntegral`). One threshold works
for a compact family of structures $`J(p)`
({forward}`TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`), in particular for
the structures {name}`TauCeti.ContMDiffAlmostComplexStructureFamily.freezeSmooth` of $`J` at $`p`
frozen from a smooth family at the points $`p` of a compact set
({forward}`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_pos_forall_le_sphereIntegral`), such
as the structures at which the sphere bubbles of an inhomogeneous Floer equation with a
domain-dependent structure are attached.

The threshold is analytic, not a period of $`\omega`: the areas of the spherical classes may be
dense in $`\mathbb{R}`, so there need not be a class of least positive area. The sphere is read on
the plane through the affine chart of the Riemann sphere, $`w(s, t) = u(s + it)`. This plane solves
the Cauchy–Riemann equation $`\partial_t w = J(w)\, \partial_s w`, it is not constant because the
plane is dense in the sphere, and its area $`\int \omega(\partial_s w, \partial_t w)` is the area of
the class of $`u` ({name}`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`).
Energy quantization for pseudoholomorphic planes with values in the compact set $`M`
({name}`TauCeti.SmoothTwoForm.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne_parametric`) bounds
it from below.

The threshold is the lower bound $`a` for the areas of the nonconstant spheres that
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.PrestableMap.MinimalArea` takes as a
hypothesis. With {name}`TauCeti.mul_ncard_le_sum_sphereIntegral` it bounds the number of nonconstant
spheres in a finite family, such as the components of a genus-zero stable map or a tree of bubbles,
by the total area divided by $`\kappa`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`: for a compact
  family of tame structures, a nonconstant pseudoholomorphic sphere for any member of the family has
  area at least $`\kappa`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_pos_forall_le_sphereIntegral`: the
  same for the structures frozen from a smooth family at the points of a compact set.
* {forward}`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_le_sphereIntegral`: a nonconstant
  pseudoholomorphic sphere has area at least $`\kappa`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.1 (the lower bound for the energy of nonconstant
  pseudoholomorphic spheres).
-/

public section

open Function MeasureTheory Set
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- *The energy threshold for pseudoholomorphic spheres, uniformly over a compact family of almost
complex structures.* Let {lean}`ω` be a closed two-form on a compact boundaryless Hausdorff manifold
{lean}`M`, and let $`J(p)` be smooth almost complex structures on {lean}`M`, depending on a
parameter $`p` in a normed space, with coordinate expressions $`(p, y) \mapsto`
{name}`SmoothAlmostComplexStructure.inChart` of $`J(p)` at $`\alpha`, evaluated at $`y` jointly
$`C^2` on the product of $`U` with the target of {name}`extChartAt` applied to $`I` and $`\alpha` in
every chart, for an open set {lean}`U` of parameters. Let $`C \subseteq U` be compact, with $`J(p)`
tamed by {lean}`ω` for every $`p \in C`. There is $`\kappa > 0` such that for every $`p \in C`,
every smooth $`J(p)`-holomorphic map $`u` of the Riemann sphere which is not constant has
$`\kappa \le \omega(u_*[S^2])`, the integral of {lean}`ω` over the class of $`u` in
$`\pi_2(M, u \infty)`. -/
theorem exists_pos_forall_le_sphereIntegral_parametric [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → SmoothAlmostComplexStructure I M} {U C : Set P} (hU : IsOpen U) (hCU : C ⊆ U)
    (hC : IsCompact C)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ω.Tames (J p)) :
    ∃ κ > 0, ∀ ⦃p : P⦄, p ∈ C → ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J p) u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨κ, hκ, h⟩ :=
    exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne_parametric hU hCU hC hJ hJt isCompact_univ
  refine ⟨κ, hκ, fun p hp u hu hhol hnc ↦ ?_⟩
  -- Read `u` on the plane, `w(s, t) = u(s + it)`: a smooth solution of `∂ₜw = J p (w) ∂ₛw`.
  have huw (z : ℂ) : u z = u (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 fun y ↦ u (Complex.equivRealProdCLM.symm y) :=
    contMDiff_of_onePoint_of_forall_eq (hu.of_le (by norm_cast)) huw
  have hCR := hhol.mfderiv_coe_equivRealProdCLM_symm_stdComplexLineImag
  -- The plane is dense in the Riemann sphere, so `w` is not constant.
  have hne :
      ∃ y y', u (Complex.equivRealProdCLM.symm y) ≠ u (Complex.equivRealProdCLM.symm y') := by
    by_contra! h
    refine hnc fun z z' ↦ ?_
    have hconst (x : OnePoint ℂ) : u x = u (0 : ℂ) := OnePoint.denseRange_coe.induction_on x
      (isClosed_eq hu.continuous continuous_const) fun c ↦ by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          h (Complex.equivRealProdCLM c) (Complex.equivRealProdCLM 0)
    rw [hconst z, hconst z']
  have hnonneg (y : ℝ × ℝ) := (hJt p hp).eval₂_mfderiv_nonneg (hCR y)
  -- The area of the class of `u` is the area of its plane, which quantization bounds below.
  rw [sphereIntegral_eq_integral_eval₂_of_forall_eq hω hu
    (w := fun y ↦ u (Complex.equivRealProdCLM.symm y)) huw]
  have hκu := h hp hws (fun _ ↦ mem_univ _) hCR hne
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eval₂_mfderiv_of_forall_eq hu
    (w := fun y ↦ u (Complex.equivRealProdCLM.symm y)) huw)
    (ae_of_all _ hnonneg)] at hκu
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnonneg)).1 hκu

/-- *The energy threshold for pseudoholomorphic spheres.* Let {lean}`ω` be a closed two-form on a
compact boundaryless Hausdorff manifold {lean}`M` taming a smooth almost complex structure
{lean}`J`, as on a closed symplectic manifold. There is $`\kappa > 0` such that every smooth
{lean}`J`-holomorphic map $`u` of the Riemann sphere which is not constant has
$`\kappa \le \omega(u_*[S^2])`, the integral of {lean}`ω` over the class of $`u` in
$`\pi_2(M, u \infty)`. -/
theorem Tames.exists_pos_forall_le_sphereIntegral [CompactSpace M] [T2Space M]
    {J : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J) (hω : ω.IsClosed) :
    ∃ κ > 0, ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨κ, hκ, h⟩ := exists_pos_forall_le_sphereIntegral_parametric hω
    (J := fun (_ : ℝ) ↦ J) isOpen_univ (subset_univ {0}) isCompact_singleton
    (fun α ↦ ((J.contDiffOn_inChart α).of_le (by simp)).comp contDiffOn_snd fun _ hq ↦ hq.2)
    (fun _ _ ↦ hJ)
  exact ⟨κ, hκ, h rfl⟩

end TauCeti.SmoothTwoForm

namespace TauCeti.ContMDiffAlmostComplexStructureFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M] {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- *The energy threshold for spheres of the structures frozen from a smooth family.* Let {lean}`J`
be a smooth family of almost complex structures on a compact boundaryless Hausdorff manifold
{lean}`M`, over a parameter space {lean}`P` that is a normed space, such as the domain of a Floer
equation with a domain-dependent structure. Let the frozen structures $`J(p)` be tamed by a closed
two-form {lean}`ω` for $`p` in a compact set {lean}`C`. There is $`\kappa > 0` such that for every
$`p \in C`, every smooth $`J(p)`-holomorphic map $`u` of the Riemann sphere which is not constant
has $`\kappa \le \omega(u_*[S^2])`. -/
theorem exists_pos_forall_le_sphereIntegral
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤) {ω : SmoothTwoForm I M}
    (hω : ω.IsClosed) {C : Set P} (hC : IsCompact C)
    (hJt : ∀ p ∈ C, ω.Tames (J.freezeSmooth p)) :
    ∃ κ > 0, ∀ ⦃p : P⦄, p ∈ C → ∀ (u : OnePoint ℂ → M) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (J.freezeSmooth p) u →
        (¬ ∀ z z', u z = u z') →
          κ ≤ sphereIntegral ω.val (u OnePoint.infty)
            (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) :=
  SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric hω isOpen_univ (subset_univ C) hC
    (fun α ↦ (J.contDiffOn_inChart_freezeSmooth α).of_le (by simp)) hJt

end TauCeti.ContMDiffAlmostComplexStructureFamily
