/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Periodization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic Laplacian on periodized test functions in $`L^2(\Gamma \backslash \mathbb{H})`

For a subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, this file realizes the hyperbolic
Laplacian $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)` as a partial linear operator
{forward_lean}`Subgroup.periodizedLaplacian Γ` on the Hilbert space
$`L^2(\Gamma \backslash \mathbb{H}, \mu_{\Gamma})`, where $`\mu_{\Gamma}` is the hyperbolic measure
{name}`Subgroup.quotientVolume`. Its domain consists of the periodizations of the test functions
$`\mathcal{D}(\mathbb{H}, \mathbb{C})`, the smooth functions with compact support in the upper
half-plane; these periodizations serve as the compactly supported smooth functions of the orbifold
$`\Gamma \backslash \mathbb{H}`. A test function and its hyperbolic Laplacian are read on
$`\mathbb{H}` through {name}`TauCeti.UpperHalfPlane.restrictTestFunction` and
{name}`TauCeti.UpperHalfPlane.hyperbolicLaplacianTestFunction`. On the periodization of $`\varphi`
the operator acts as the periodization of $`\Delta \varphi`, which is the Laplacian of the
periodization of $`\varphi` ({name}`Subgroup.hyperbolicLaplacian_periodize`).

The operator is well defined on $`L^2` classes. A periodization is continuous, and $`\mu_{\Gamma}`
charges every nonempty open set, so a periodization vanishing almost everywhere vanishes everywhere,
and then so does its Laplacian. The operator is symmetric and nonnegative
({forward}`Subgroup.isSymmetricBoundedBelow_periodizedLaplacian`). This is the hypothesis of the
Friedrichs construction {name}`LinearPMap.friedrichsExtension`, which, once the domain is known to
be dense in $`L^2(\Gamma \backslash \mathbb{H}, \mu_{\Gamma})`, produces the nonnegative
self-adjoint Laplacian of $`\Gamma \backslash \mathbb{H}`; density is not proved here. The quadratic
form $`\langle \Delta u, u \rangle` is the Dirichlet energy of $`u` over a fundamental domain
({forward}`Subgroup.inner_periodizedLaplacian_self`).

## Main declarations

* {forward}`Subgroup.periodizeLp`: periodization
  $`C_c(\mathbb{H}, \mathbb{C}) \to L^2(\Gamma \backslash \mathbb{H}, \mu_{\Gamma})`.
* {forward}`Subgroup.periodizedLaplacian`: the hyperbolic Laplacian on periodized test functions,
  with {forward}`Subgroup.mem_domain_periodizedLaplacian_iff` and
  {forward}`Subgroup.periodizedLaplacian_apply`.
* {forward}`Subgroup.isSymmetricBoundedBelow_periodizedLaplacian`: it is symmetric and nonnegative.
* {forward}`Subgroup.inner_periodizedLaplacian_self`: the energy identity in
  $`L^2(\Gamma \backslash \mathbb{H}, \mu_{\Gamma})`.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §§1.2 and 4.1.
* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open MeasureTheory MulAction Set TopologicalSpace TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ComplexConjugate InnerProductSpace Distributions CompactlySupported

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- *Periodization into $`L^2(\Gamma \backslash \mathbb{H})`*: the $`L^2` class of the periodization
of a compactly supported continuous function on $`\mathbb{H}` ({name}`Subgroup.memLp_periodize`). -/
def periodizeLp : C_c(ℍ, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume where
  toFun h := MemLp.toLp _ (Γ.memLp_periodize h.hasCompactSupport h.continuous 2)
  map_add' h₁ h₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (periodize_add h₁.hasCompactSupport h₂.hasCompactSupport))
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (periodize_const_smul c h.hasCompactSupport))

/-- The $`L^2` class {lean}`Subgroup.periodizeLp Γ h` is represented by the periodization of
{lean}`h`. -/
theorem coeFn_periodizeLp (h : C_c(ℍ, ℂ)) :
    Γ.periodizeLp h =ᵐ[Γ.quotientVolume] Γ.periodize h :=
  MemLp.coeFn_toLp (Γ.memLp_periodize h.hasCompactSupport h.continuous 2)

/-- The $`L^2` class of the periodization of a compactly supported continuous function vanishes only
if the periodization vanishes everywhere: the periodization is continuous, and the measure of
$`\Gamma \backslash \mathbb{H}` charges every nonempty open set. -/
theorem periodizeLp_eq_zero_iff {h : C_c(ℍ, ℂ)} :
    Γ.periodizeLp h = 0 ↔ Γ.periodize h = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ((Γ.coeFn_periodizeLp h).congr_left).trans
    ((continuous_periodize h.hasCompactSupport h.continuous).ae_eq_iff_eq _ continuous_const)

/-- The periodization of a test function on $`\mathbb{H}` has vanishing hyperbolic Laplacian
whenever it vanishes: if $`\operatorname{periodize}(\varphi) = 0`, then
$`\operatorname{periodize}(\Delta(\varphi)) = \Delta(\operatorname{periodize}(\varphi)) = 0`. -/
private theorem periodize_hyperbolicLaplacianTestFunction_eq_zero
    {φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)} (hφ : Γ.periodize (restrictTestFunction φ) = 0) :
    Γ.periodize (hyperbolicLaplacianTestFunction φ) = 0 := by
  have hΔ := hyperbolicLaplacian_periodize (Γ := Γ) (restrictTestFunction φ).hasCompactSupport
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)
  simp only [hφ, Pi.zero_apply, hyperbolicLaplacian_const] at hΔ
  funext x
  induction x using Quotient.inductionOn with | _ z =>
  rw [coe_hyperbolicLaplacianTestFunction]
  exact (congrFun hΔ z).symm

/-- The periodizations of the test functions on $`\mathbb{H}`, as $`L^2` classes. -/
private abbrev testLp : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  Γ.periodizeLp ∘ₗ restrictTestFunction

/-- The periodizations of the hyperbolic Laplacians of the test functions on $`\mathbb{H}`, as
$`L^2` classes. -/
private abbrev laplacianLp : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  Γ.periodizeLp ∘ₗ hyperbolicLaplacianTestFunction

private theorem ker_testLp_le_ker_laplacianLp :
    LinearMap.ker (testLp Γ) ≤ LinearMap.ker (laplacianLp Γ) := fun φ hφ ↦ by
  rw [LinearMap.mem_ker, LinearMap.comp_apply, periodizeLp_eq_zero_iff] at hφ ⊢
  exact Γ.periodize_hyperbolicLaplacianTestFunction_eq_zero hφ

/-- *The hyperbolic Laplacian of $`\Gamma \backslash \mathbb{H}` on periodized test functions.* The
partial linear operator on $`L^2(\Gamma \backslash \mathbb{H}, \mu_{\Gamma})` whose domain consists
of the periodizations of the test functions $`\varphi \in \mathcal{D}(\mathbb{H}, \mathbb{C})`,
sending the periodization of $`\varphi` to the periodization of its hyperbolic Laplacian
$`\Delta \varphi = -y^2 (\partial_x^2 + \partial_y^2) \varphi`
({forward}`Subgroup.periodizedLaplacian_apply`). It is well defined because a periodization
vanishing almost everywhere vanishes identically, and then so does its Laplacian; the map on the
range is Mathlib's {name}`LinearMap.liftOfSurjective` along {name}`LinearMap.rangeRestrict`. -/
def periodizedLaplacian : Lp ℂ 2 Γ.quotientVolume →ₗ.[ℂ] Lp ℂ 2 Γ.quotientVolume where
  domain := LinearMap.range (testLp Γ)
  toFun := (testLp Γ).rangeRestrict.liftOfSurjective (testLp Γ).surjective_rangeRestrict
    ⟨laplacianLp Γ, (LinearMap.ker_rangeRestrict _).trans_le (ker_testLp_le_ker_laplacianLp Γ)⟩

/-- The domain of {lean}`Subgroup.periodizedLaplacian Γ` consists of the periodizations of the test
functions on $`\mathbb{H}`. -/
theorem mem_domain_periodizedLaplacian_iff {u : Lp ℂ 2 Γ.quotientVolume} :
    u ∈ Γ.periodizedLaplacian.domain ↔
      ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodizeLp (restrictTestFunction φ) = u :=
  Iff.rfl

/-- The periodization of a test function on $`\mathbb{H}` lies in the domain of
{lean}`Subgroup.periodizedLaplacian Γ`. -/
theorem periodizeLp_restrictTestFunction_mem_domain (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizeLp (restrictTestFunction φ) ∈ Γ.periodizedLaplacian.domain :=
  ⟨φ, rfl⟩

/-- *The action of {lean}`Subgroup.periodizedLaplacian Γ`*: on the periodization of a test function
{lean}`φ` on $`\mathbb{H}` it is the periodization of $`\Delta \varphi`. -/
@[simp]
theorem periodizedLaplacian_apply (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizedLaplacian ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩ =
      Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  have hu : (⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩ :
      LinearMap.range (testLp Γ)) = (testLp Γ).rangeRestrict φ :=
    Subtype.ext (by rw [LinearMap.codRestrict_apply, LinearMap.comp_apply])
  unfold periodizedLaplacian
  rw [LinearPMap.mk_apply, hu, LinearMap.equivOfSurjective_apply, LinearMap.comp_apply]

/-- Every vector of the domain of {lean}`Subgroup.periodizedLaplacian Γ` is the periodization of a
test function, on which the operator acts by {name}`Subgroup.periodizedLaplacian_apply`. -/
theorem exists_periodizedLaplacian_eq (u : Γ.periodizedLaplacian.domain) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodizeLp (restrictTestFunction φ) = u ∧
      Γ.periodizedLaplacian u = Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  obtain ⟨u, φ, rfl⟩ := u
  exact ⟨φ, rfl, Γ.periodizedLaplacian_apply φ⟩

/-- The $`L^2` inner product of two periodizations is the integral over
$`\Gamma \backslash \mathbb{H}` of the product of the second with the conjugate of the first. -/
theorem inner_periodizeLp (h₁ h₂ : C_c(ℍ, ℂ)) :
    ⟪Γ.periodizeLp h₁, Γ.periodizeLp h₂⟫_ℂ =
      ∫ x, Γ.periodize h₂ x * conj (Γ.periodize h₁ x) ∂Γ.quotientVolume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Γ.coeFn_periodizeLp h₁, Γ.coeFn_periodizeLp h₂] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply]

/-- *The hyperbolic Laplacian of $`\Gamma \backslash \mathbb{H}` is symmetric on periodized test
functions*: $`\langle \Delta u, v \rangle = \langle u, \Delta v \rangle` on the domain of
{lean}`Subgroup.periodizedLaplacian Γ`. -/
theorem isFormalAdjoint_periodizedLaplacian :
    Γ.periodizedLaplacian.IsFormalAdjoint Γ.periodizedLaplacian := by
  intro u v
  obtain ⟨φ, hφ, hu⟩ := Γ.exists_periodizedLaplacian_eq u
  obtain ⟨ψ, hψ, hv⟩ := Γ.exists_periodizedLaplacian_eq v
  have hCφ := contDiffOn_two_restrictTestFunction_comp_ofComplex φ
  have hCψ := contDiffOn_two_restrictTestFunction_comp_ofComplex ψ
  rw [hu, hv, ← hφ, ← hψ, inner_periodizeLp, inner_periodizeLp,
    coe_hyperbolicLaplacianTestFunction, coe_hyperbolicLaplacianTestFunction]
  exact (integral_periodize_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_periodize Γ
    (restrictTestFunction ψ).hasCompactSupport hCψ (restrictTestFunction φ).hasCompactSupport
      hCφ).symm

/-- *The energy identity in $`L^2(\Gamma \backslash \mathbb{H})`.* For a test function {lean}`φ` on
$`\mathbb{H}` with periodization $`u`, and any fundamental domain {lean}`s` of the effective image
of {lean}`Γ`, the quadratic form $`\langle \Delta u, u \rangle` is the Dirichlet energy
$`\int_s (|\partial_x u|^2 + |\partial_y u|^2) \, dx \, dy = \int_s y^2 (|\partial_x u|^2 + |\partial_y u|^2) \, d\mu`
of the lift of $`u` to $`\mathbb{H}` over {lean}`s`. -/
theorem inner_periodizedLaplacian_self (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ⟪Γ.periodizedLaplacian ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩,
        Γ.periodizeLp (restrictTestFunction φ)⟫_ℂ =
      ((∫ z in s, z.im ^ 2 *
        (‖fderiv ℝ ((fun z ↦ Γ.periodize (restrictTestFunction φ)
          (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z 1‖ ^ 2 +
          ‖fderiv ℝ ((fun z ↦ Γ.periodize (restrictTestFunction φ)
            (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z I‖ ^ 2) : ℝ) : ℂ) := by
  rw [periodizedLaplacian_apply, inner_periodizeLp, ← Complex.conj_ofReal,
    ← integral_periodize_hyperbolicLaplacian_mul_conj_self
      (restrictTestFunction φ).hasCompactSupport
      (contDiffOn_two_restrictTestFunction_comp_ofComplex φ) hs,
    ← integral_conj, coe_hyperbolicLaplacianTestFunction]
  simp_rw [map_mul, Complex.conj_conj, mul_comm]

/-- *The hyperbolic Laplacian of $`\Gamma \backslash \mathbb{H}` is nonnegative on periodized test
functions*: $`0 \le \operatorname{re} \langle \Delta u, u \rangle` on the domain of
{lean}`Subgroup.periodizedLaplacian Γ`. -/
theorem re_inner_periodizedLaplacian_self_nonneg (u : Γ.periodizedLaplacian.domain) :
    0 ≤ RCLike.re ⟪Γ.periodizedLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  obtain ⟨φ, hφ, hu⟩ := Γ.exists_periodizedLaplacian_eq u
  rw [hu, ← hφ, ← Γ.periodizedLaplacian_apply φ, Γ.inner_periodizedLaplacian_self φ hs,
    RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun z ↦ by positivity

/-- *The hyperbolic Laplacian of $`\Gamma \backslash \mathbb{H}` on periodized test functions is
symmetric and bounded below by $`0`*, the hypothesis of the Friedrichs construction
{name}`LinearPMap.friedrichsExtension`. -/
theorem isSymmetricBoundedBelow_periodizedLaplacian :
    Γ.periodizedLaplacian.IsSymmetricBoundedBelow 0 where
  isFormalAdjoint := Γ.isFormalAdjoint_periodizedLaplacian
  mul_norm_sq_le_re_inner u := by
    rw [zero_mul]
    exact Γ.re_inner_periodizedLaplacian_self_nonneg u

end Subgroup
