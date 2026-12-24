/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart
public import TauCeti.Geometry.Symplectic.Floer.InteriorEstimate
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` estimate of the linearized Floer operator on compact parts of a manifold domain

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, and let $`u` solve the Floer equation

$`\partial_s u - X_{K_s}(u) + J(z, u)(\partial_t u - X_{K_t}(u)) = 0`

for domain-dependent Floer data $`(J, K_s, K_t)`, as a Floer cylinder, pair of pants or member of
one of their families does. Let $`D_u` be the covariant linearization of the Floer operator at $`u`
for a torsion-free connection ({name}`TauCeti.SmoothTwoForm.floerLinearization`). This file proves
the $`L^2` estimate of $`D_u` on compact parts of the domain whose image lies in a Darboux chart:
the manifold counterpart of the estimate of
{module}`TauCeti.Geometry.Symplectic.Floer.InteriorEstimate` on a symplectic vector space.

The chart is a smooth partial diffeomorphism $`\varphi` from $`M` onto an open subset of a
finite-dimensional normed space $`V` with a constant symplectic form $`\omega_0`, pulling
$`\omega_0` back to $`\omega` on its source, as a Darboux chart
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Darboux")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`)
does. Near the points $`u(z)`, the Hamiltonians are read in the chart as
$`K_s(z, \cdot) = K'_s(z, \cdot) \circ \varphi` and $`K_t(z, \cdot) = K'_t(z, \cdot) \circ \varphi`,
and the endomorphisms as $`d\varphi \circ J(z, \cdot) = J'(z, \varphi(\cdot)) \circ d\varphi`, for
functions $`K'_s`, $`K'_t` of $`(z, y) \in (\mathbb{R} \times \mathbb{R}) \times V` that are $`C^2`
at the points $`(z, \varphi(u(z)))` and a family $`J'` of almost complex structures on $`V` that is
$`C^1` there and compatible with $`\omega_0` along $`\varphi \circ u`. A vector field $`\xi` along
$`u` is read in the chart as $`\Xi = d\varphi(\xi)`.

* *Compactly supported fields*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_mvfderiv_floerLinearization)}`exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_mvfderiv_floerLinearization`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`): for a compact set $`K` of the
  domain there is $`C \ge 0` such that every vector field $`\xi` along $`u` whose reading $`\Xi` is
  $`C^2` with support in $`K` satisfies

  $`\int_K (\|\partial_s \Xi\|^2 + \|\partial_t \Xi\|^2) \le C \int_K (\|d\varphi(D_u \xi)\|^2 + \|\Xi\|^2)`.

* *Discs* (in the same namespace,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_lt_of_tsupport_subset)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_lt_of_tsupport_subset`):
  for discs $`\|w\| \le a < b` inside a set $`U` on which $`u` solves the equation in the chart,
  every $`\xi` whose reading $`\Xi` is $`C^2` with compact support in $`U` satisfies

  $`\int_{\|w\| \le a} (\|\partial_s \Xi\|^2 + \|\partial_t \Xi\|^2 + \|\Xi\|^2) \le C \left(\int_U \|d\varphi(D_u \xi)\|^2 + \int_{\|w\| \le b} \|\Xi\|^2\right)`.

The left-hand side of the first estimate is the squared $`L^2` norm of the first derivatives of
$`\xi` in the metric of the chart, and that of the disc estimate the squared $`W^{1,2}` norm of
$`\xi` on the smaller disc; $`\|d\varphi(D_u \xi)\|` is the norm of $`D_u \xi` in that metric. Both
estimates are read through the chart: on its source the covariant linearization at a solution is
carried by $`d\varphi` to the linearization of the coordinate Floer operator
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq)}`IsNondegenerate.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq`,
in the namespace {name}`TauCeti.SmoothTwoForm`), to which the vector-space estimates apply. In
particular the constants $`C` do not depend on the torsion-free connection, as the linearization at
a solution does not. These are the local estimates on the compact part of the domain in the
semi-Fredholm estimate of $`D_u` along Floer solutions in a manifold, which bounds the $`W^{1,2}`
norm of a section by the $`L^2` norms of $`D_u \xi` and of $`\xi` on a compact set; on the
cylindrical ends the stationary cylinder estimates control $`\xi` as well.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.1 (the linearized operator) and Appendix B (elliptic estimates).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ × ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → M}

open SymplecticForm in
/-- *The $`L^2` estimate of the linearized Floer operator on a compact part of a manifold domain.*
Let {lean}`φ` be a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`
pulling {lean}`ω₀` back to {lean}`ω` on its source, and $`K \subseteq \mathbb{R} \times \mathbb{R}`
a compact set. Suppose that at every $`z \in K` the map {lean}`u` is $`C^2`, $`u(z)` lies in the
source of {lean}`φ`, and {lean}`u` solves the Floer equation for the data $`(J, K_s, K_t)`, which
near $`u(z)` are read in the chart as $`C^2` Hamiltonians $`K'_s`, $`K'_t` and a $`C^1` family
{lean}`J'` of almost complex structures with $`J'(z, \varphi(u(z)))` compatible with {lean}`ω₀`.
Then there is a constant $`C \ge 0`, independent of the connection, such that for every torsion-free
connection, every vector field $`\xi` along {lean}`u` whose reading $`\Xi = d\varphi(\xi)` near
{lean}`K` is $`C^2` with support in {lean}`K` satisfies

$`\int_K (\|\partial_s \Xi\|^2 + \|\partial_t \Xi\|^2) \le C \int_K (\|d\varphi(D_u \xi)\|^2 + \|\Xi\|^2)`

for the covariant linearization $`D_u`, with respect to an additive Haar measure. -/
theorem exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_mvfderiv_floerLinearization
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {K : Set (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)} [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (huφ : ∀ z ∈ K, u z ∈ φ.source)
    (hJJ' : ∀ z ∈ K, ∀ᶠ y in 𝓝 (u z), ∀ v,
      mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : ∀ z ∈ K, Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : ∀ z ∈ K, Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : ∀ z ∈ K, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hJ' : ∀ z ∈ K, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) (z, φ (u z)))
    (hKs' : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Ks') (z, φ (u z)))
    (hKt' : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Kt') (z, φ (u z)))
    (hc : ∀ z ∈ K, ω₀.Compatible (J' z (φ (u z))))
    (hF : ∀ z ∈ K, ω.floerOperator J Ks Kt u z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
      cov.IsTorsionFree → ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 Ξ →
      tsupport Ξ ⊆ K → (∀ z ∈ K, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∫ z in K, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2) ∂μ ≤
        C * ∫ z in K, (‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2 +
          ‖Ξ z‖ ^ 2) ∂μ := by
  obtain ⟨C, hC, h⟩ :=
   exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_floerLinearization_of_tsupport_subset
      ω₀ (u := φ ∘ u) (μ := μ) hK hJ' hKs' hKt'
      (fun z hz ↦ (φ.contDiffAt_comp (by simp) (huφ z hz) (hu z hz)).of_le one_le_two) hc
  refine ⟨C, hC, fun cov htor ξ Ξ hΞ hΞK hξ ↦ (h hΞ hΞK).trans_eq ?_⟩
  -- On `K` the coordinate linearization of `Ξ` is the reading of `D_u ξ` in the chart.
  congr 1
  refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
  have hsl : ContDiffAt ℝ 2 (fun y : V ↦ (z, y)) (φ (u z)) := contDiffAt_const.prodMk contDiffAt_id
  rw [hω.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq cov htor φ hform
    (J' := fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) (hu z hz) (huφ z hz)
    hΞ.contDiffAt (hξ z hz) (hJJ' z hz) (hKs z hz) (hKt z hz) (hJ z hz)
    (((hJ' z hz).differentiableAt one_ne_zero).comp _ (hsl.differentiableAt two_ne_zero))
    ((hKs' z hz).comp _ hsl) ((hKt' z hz).comp _ hsl) (hF z hz)]

/-- *The estimate of the linearized Floer operator on a disc of a manifold domain.* Let {lean}`φ` be
a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V` pulling {lean}`ω₀`
back to {lean}`ω` on its source, and $`U \subseteq \mathbb{R} \times \mathbb{R}` a measurable set
containing the disc $`\|w\| \le b`. Suppose that at every $`z \in U` the map {lean}`u` is $`C^2`,
$`u(z)` lies in the source of {lean}`φ`, and {lean}`u` solves the Floer equation for the data
$`(J, K_s, K_t)`, which near $`u(z)` are read in the chart as $`C^2` Hamiltonians $`K'_s`, $`K'_t`
and a $`C^1` family {lean}`J'` of almost complex structures, with $`J'(z, \varphi(u(z)))` compatible
with {lean}`ω₀` on the disc $`\|w\| \le b`. Let $`a < b`. Then there is a constant $`C \ge 0`,
independent of the connection, such that for every torsion-free connection, every vector field
$`\xi` along {lean}`u` whose reading $`\Xi = d\varphi(\xi)` near {lean}`U` is $`C^2` with compact
support in {lean}`U` satisfies

$`\int_{\|w\| \le a} (\|\partial_s \Xi\|^2 + \|\partial_t \Xi\|^2 + \|\Xi\|^2) \le C \left(\int_U \|d\varphi(D_u \xi)\|^2 + \int_{\|w\| \le b} \|\Xi\|^2\right)`

for the covariant linearization $`D_u`, the discs read in real coordinates. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_lt_of_tsupport_subset
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hu : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (huφ : ∀ z ∈ U, u z ∈ φ.source)
    (hJJ' : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z), ∀ v,
      mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : ∀ z ∈ U, Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : ∀ z ∈ U, Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : ∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hJ' : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) (z, φ (u z)))
    (hKs' : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks') (z, φ (u z)))
    (hKt' : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt') (z, φ (u z)))
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    {a b : ℝ} (hbU : {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ b} ⊆ U)
    (hc : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ b → ω₀.Compatible (J' z (φ (u z))))
    (hab : a < b) :
    ∃ C, 0 ≤ C ∧ ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
      cov.IsTorsionFree → ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 Ξ →
      HasCompactSupport Ξ → tsupport Ξ ⊆ U →
      (∀ z ∈ U, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ a},
          (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 +
            ‖Ξ z‖ ^ 2) ≤
        C * ((∫ z in U, ‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ b}, ‖Ξ z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ :=
    ω₀.exists_forall_setIntegral_le_mul_integral_floerLinearization_add_of_lt_of_tsupport_subset
      (u := φ ∘ u) hJ' hKs' hKt'
      (fun z hz ↦ (φ.contDiffAt_comp (by simp) (huφ z hz) (hu z hz)).of_le one_le_two) hbU hc
      hab
  refine ⟨C, hC, fun cov htor ξ Ξ hΞ hΞc hΞU hξ ↦ (h hΞ hΞc hΞU).trans_eq ?_⟩
  set J'' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap
  -- The coordinate linearization of `Ξ` vanishes off `U`, and on `U` it is the reading of `D_u ξ`.
  have hD : ∫ z, ‖ω₀.floerLinearization J'' Ks' Kt' (φ ∘ u) Ξ z‖ ^ 2 =
      ∫ z in U, ‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [ω₀.floerLinearization_of_notMem_tsupport J'' Ks' Kt' _ fun h ↦ hz (hΞU h),
        norm_zero, zero_pow two_ne_zero]]
    refine setIntegral_congr_fun hU fun z hz ↦ ?_
    have hsl : ContDiffAt ℝ 2 (fun y : V ↦ (z, y)) (φ (u z)) :=
      contDiffAt_const.prodMk contDiffAt_id
    rw [hω.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq cov htor φ hform
      (J' := J'') (hu z hz) (huφ z hz) hΞ.contDiffAt (hξ z hz) (hJJ' z hz) (hKs z hz) (hKt z hz)
      (hJ z hz)
      (((hJ' z hz).differentiableAt one_ne_zero).comp _ (hsl.differentiableAt two_ne_zero))
      ((hKs' z hz).comp _ hsl) ((hKt' z hz).comp _ hsl) (hF z hz)]
  rw [hD]

end TauCeti.SmoothTwoForm.IsNondegenerate
