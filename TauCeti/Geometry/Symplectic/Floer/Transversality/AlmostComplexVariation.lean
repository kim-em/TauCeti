/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Variation
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Variation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# $`J`-variations of the Floer operator detect cokernel elements at injective points

On a sphere component of a Floer configuration the almost complex structure is frozen: it is a
target structure $`J(x)` that does not depend on the domain point. Free Hamiltonian directions
$`\delta K` are not available there, so transversality for such components uses variations $`Y` of
$`J` alone. Along the line $`J + q Y` the coordinate Floer operator
$`\partial_s u - X_{K_s} + J(u)(\partial_t u - X_{K_t})` has derivative
$`Y(u)(\partial_t u - X_{K_t})`
({name (full := TauCeti.SymplecticForm.hasDerivAt_floerOperator_add_smul)}`SymplecticForm.hasDerivAt_floerOperator_add_smul`).

The pairing of such terms with a covector field is
{name (full := TauCeti.SymplecticForm.eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero)}`SymplecticForm.eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero`,
applied to the vector field $`w = \partial_t u - X_{K_t}`. This file states the result for the Floer
operator itself
({forward (full := TauCeti.SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_eq_zero)}`SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_eq_zero`):
a continuous covector field annihilating the $`J`-direction derivatives of the Floer operator for
every compactly supported variation of compatible structures vanishes at every injective point of
$`u` where $`\partial_t u - X_{K_t}` is nonzero.

The same holds for the intrinsic Floer operator of a map into a manifold with a fiberwise
nondegenerate two-form $`\sigma` preserved by a smooth almost complex structure $`J`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.eq_zero_of_integral_apply_deriv_floerOperator_eq_zero)}`SmoothTwoForm.IsNondegenerate.eq_zero_of_integral_apply_deriv_floerOperator_eq_zero`).
The variations $`Y` are then smooth sections of $`\operatorname{End}(TM)` in the compatible tangent
space of $`J`, the derivative along $`J + q Y` is
{name (full := TauCeti.SmoothTwoForm.hasDerivAt_floerOperator_add_smul)}`SmoothTwoForm.hasDerivAt_floerOperator_add_smul`,
and the pairing statement is
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero)}`SmoothTwoForm.IsNondegenerate.eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero`.

On a Floer cylinder the almost complex structure $`J_t` depends on the time $`t`, and transversality
of the cylinders for a generic periodic $`J_t` uses variations $`Y_t` depending on the time as well.
Such a variation is a function of $`(t, u(s, t))`, so it is localized near $`(t_0, u(z_0))` and the
relevant points $`z_0 = (s_0, t_0)` are the injective points of $`(s, t) \mapsto (t, u(s, t))`,
which need not be injective points of $`u`. In general, let the structure at the domain point $`z`
be $`J(\pi z, \cdot)` for a parameter map $`\pi` from the domain to a finite-dimensional space $`P`,
and vary it by fields $`Y` on $`P \times V`. A covector field annihilating the derivatives of the
Floer operator along all such compatible variations supported near $`(\pi z_0, u z_0)` vanishes at
every injective point $`z_0` of $`z \mapsto (\pi z, u z)` where $`\partial_t u - X_{K_t}` is nonzero
({forward (full := TauCeti.SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_parametric_eq_zero)}`SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_parametric_eq_zero`).
This is the pairing statement of {module}`TauCeti.Geometry.Symplectic.AlmostComplex.Variation` for
the map $`z \mapsto (\pi z, u z)` into $`P \times V`. Its two cases are:

* time-dependent structures, $`\pi(z) = z_2`, the second coordinate of $`z`
  ({forward (full := TauCeti.SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_timeDependent_eq_zero)}`SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_timeDependent_eq_zero`),
  with variations compactly supported in time and target, and the periodic form
  ({forward (full := TauCeti.SymplecticForm.eq_zero_of_setIntegral_apply_deriv_floerOperator_periodic_eq_zero)}`SymplecticForm.eq_zero_of_setIntegral_apply_deriv_floerOperator_periodic_eq_zero`),
  for structures and variations of period one in time and compactly supported in the target, paired
  with $`\eta` over the strip $`\mathbb{R} \times (0, 1)`. The periodic form follows from the
  compactly supported one: a variation supported in $`(0, 1) \times V` extends to a variation of
  period one in time ({name}`TauCeti.exists_contDiff_periodic_eventuallyEq`) which agrees with it on
  the strip;
* domain-dependent structures, $`\pi z = z`
  ({forward (full := TauCeti.SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_domainDependent_eq_zero)}`SymplecticForm.eq_zero_of_integral_apply_deriv_floerOperator_domainDependent_eq_zero`).
  Then every point is an injective point of $`z \mapsto (z, u z)`, so the conclusion holds wherever
  $`\partial_t u - X_{K_t}` is nonzero.

These are statements about one cokernel pairing. They do not assert that simple curves have a
dense set of injective points, nor any Sobolev or Fredholm surjectivity of the universal operator.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Lemma 3.2.2.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
  {μ : Measure (ℝ × ℝ)} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- *{lean}`J`-variations of the Floer operator detect cokernel elements at injective points.* Let
{lean}`J` be a frozen $`C^n` family of complex structures preserving {lean}`ω`, tamed by {lean}`ω`
at {lean}`u z₀`. Suppose a covector field {lean}`η` annihilates the derivative of the coordinate
Floer operator along $`J + q Y` for every compactly supported $`C^n` field $`Y` supported in a
neighbourhood {lean}`W` of {lean}`u z₀`, with $`Y(x)` in the compatible tangent space of $`J(x)`.
Then {lean}`η` vanishes at every injective point {lean}`z₀` of {lean}`u` where
$`\partial_t u - X_{K_t}` is nonzero, provided {lean}`u`, $`\partial_t u - X_{K_t}` and {lean}`η`
are continuous near {lean}`z₀`. -/
theorem eq_zero_of_integral_apply_deriv_floerOperator_eq_zero {n : ℕ∞}
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    (hJω : ∀ x, ω.Invariant (J x)) {η : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ}
    (hJ₀ : ω.Tames (J (u z₀))) (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z)
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt
      (fun z ↦ fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z) (hinj : (𝓝 (u z₀)).comap u ≤ 𝓝 z₀)
    (hξ₀ : fderiv ℝ u z₀ stdComplexLineImag - ω.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    {W : Set V} (hW : W ∈ 𝓝 (u z₀))
    (h : ∀ Y : V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ x, (Y x : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J x)) →
        ∫ z, η z (deriv (fun q : ℝ ↦ ω.floerOperator
          (fun _ x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap + q • Y x) Ks Kt u z)
            0) ∂μ = 0) :
    η z₀ = 0 :=
  eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero (μ := μ) hJ hJω hJ₀ hu hξ hη
    hinj hξ₀ hW fun Y hY hYc hYW hYm ↦ by
      simpa only [(hasDerivAt_floerOperator_add_smul ω _ (fun _ ↦ Y) Ks Kt u _ 0).deriv] using
        h Y hY hYc hYW hYm

/-- *Parametrized {lean}`J`-variations of the Floer operator detect cokernel elements.* Let
$`J(p, x)` be a $`C^n` family of complex structures preserving {lean}`ω`, depending on a parameter
$`p` in a finite-dimensional space {lean}`P` as well as on the target point $`x`, and tamed by
{lean}`ω` at {lean}`(π z₀, u z₀)`, and let the Floer operator use the structure $`J(\pi z, \cdot)`
at the domain point $`z`, for a map {lean}`π` from the domain to {lean}`P`. Suppose a covector field
{lean}`η` annihilates the derivative of the Floer operator along $`J + q Y` for every compactly
supported $`C^n` field $`Y` on $`P \times V` supported in a neighbourhood {lean}`W` of
{lean}`(π z₀, u z₀)`, with $`Y(p, x)` in the compatible tangent space of $`J(p, x)`. Then {lean}`η`
vanishes at every point {lean}`z₀` where $`\partial_t u - X_{K_t}` is nonzero and which is an
injective point of $`z \mapsto (\pi z, u z)`, provided {lean}`π`, {lean}`u`,
$`\partial_t u - X_{K_t}` and {lean}`η` are continuous near {lean}`z₀`. -/
theorem eq_zero_of_integral_apply_deriv_floerOperator_parametric_eq_zero {n : ℕ∞}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : P × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hJω : ∀ p, ω.Invariant (J p)) {π : ℝ × ℝ → P} {η : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ}
    (hJ₀ : ω.Tames (J (π z₀, u z₀))) (hπ : ∀ᶠ z in 𝓝 z₀, ContinuousAt π z)
    (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z)
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt
      (fun z ↦ fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z)
    (hinj : (𝓝 (π z₀, u z₀)).comap (fun z ↦ (π z, u z)) ≤ 𝓝 z₀)
    (hξ₀ : fderiv ℝ u z₀ stdComplexLineImag - ω.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    {W : Set (P × V)} (hW : W ∈ 𝓝 (π z₀, u z₀))
    (h : ∀ Y : P × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z, η z (deriv (fun q : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (π z, x)).toLinearMap + q • Y (π z, x))
            Ks Kt u z) 0) ∂μ = 0) :
    η z₀ = 0 :=
  eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero (μ := μ) hJ hJω hJ₀
    (hπ.and hu |>.mono fun _ h ↦ h.1.prodMk h.2) hξ hη hinj hξ₀ hW fun Y hY hYc hYW hYm ↦ by
      simpa only [(hasDerivAt_floerOperator_add_smul ω _ (fun z x ↦ Y (π z, x)) Ks Kt u _ 0).deriv]
        using h Y hY hYc hYW hYm

/-- *Time-dependent {lean}`J`-variations of the Floer operator detect cokernel elements at
slice-injective points.* Let $`J(t, x)` be a $`C^n` family of complex structures preserving
{lean}`ω`, depending on the time $`t` as well as on the target point $`x`, tamed by {lean}`ω` at
{lean}`(z₀.2, u z₀)`, and let the Floer operator use the structure $`J (t, \cdot)` at the domain
point $`(s, t)`. Suppose a covector field {lean}`η` annihilates the derivative of the Floer operator
along $`J + q Y` for every compactly supported $`C^n` time-dependent field $`Y` supported in a
neighbourhood {lean}`W` of {lean}`(z₀.2, u z₀)`, with $`Y(t, x)` in the compatible tangent space of
$`J(t, x)`. Then {lean}`η` vanishes at every point {lean}`z₀` where $`\partial_t u - X_{K_t}` is
nonzero and which is an injective point of $`(s, t) \mapsto (t, u(s, t))`, provided {lean}`u`,
$`\partial_t u - X_{K_t}` and {lean}`η` are continuous near {lean}`z₀`. -/
theorem eq_zero_of_integral_apply_deriv_floerOperator_timeDependent_eq_zero {n : ℕ∞}
    {J : ℝ × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hJω : ∀ p, ω.Invariant (J p)) {η : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ}
    (hJ₀ : ω.Tames (J (z₀.2, u z₀))) (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z)
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt
      (fun z ↦ fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z)
    (hinj : (𝓝 (z₀.2, u z₀)).comap (fun z ↦ (z.2, u z)) ≤ 𝓝 z₀)
    (hξ₀ : fderiv ℝ u z₀ stdComplexLineImag - ω.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    {W : Set (ℝ × V)} (hW : W ∈ 𝓝 (z₀.2, u z₀))
    (h : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z, η z (deriv (fun q : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap + q • Y (z.2, x))
            Ks Kt u z) 0) ∂μ = 0) :
    η z₀ = 0 :=
  eq_zero_of_integral_apply_deriv_floerOperator_parametric_eq_zero (μ := μ) hJ hJω hJ₀
    (Eventually.of_forall fun _ ↦ continuousAt_snd) hu hξ hη hinj hξ₀ hW h

/-- *Domain-dependent {lean}`J`-variations of the Floer operator detect cokernel elements.* Let
$`J(z, x)` be a $`C^n` family of complex structures preserving {lean}`ω`, depending on the domain
point $`z` as well as on the target point $`x`, tamed by {lean}`ω` at {lean}`(z₀, u z₀)`. Suppose a
covector field {lean}`η` annihilates the derivative of the Floer operator along $`J + q Y` for every
compactly supported $`C^n` domain-dependent field $`Y` supported in a neighbourhood {lean}`W` of
{lean}`(z₀, u z₀)`, with $`Y(z, x)` in the compatible tangent space of $`J(z, x)`. Then {lean}`η`
vanishes at every point {lean}`z₀` where $`\partial_t u - X_{K_t}` is nonzero, provided {lean}`u`,
$`\partial_t u - X_{K_t}` and {lean}`η` are continuous near {lean}`z₀`. Since such variations can be
localized in the domain, no injectivity of {lean}`u` is needed. -/
theorem eq_zero_of_integral_apply_deriv_floerOperator_domainDependent_eq_zero {n : ℕ∞}
    {J : (ℝ × ℝ) × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hJω : ∀ p, ω.Invariant (J p)) {η : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ}
    (hJ₀ : ω.Tames (J (z₀, u z₀))) (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z)
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt
      (fun z ↦ fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z)
    (hξ₀ : fderiv ℝ u z₀ stdComplexLineImag - ω.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    {W : Set ((ℝ × ℝ) × V)} (hW : W ∈ 𝓝 (z₀, u z₀))
    (h : ∀ Y : (ℝ × ℝ) × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y → tsupport Y ⊆ W →
      (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z, η z (deriv (fun q : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (z, x)).toLinearMap + q • Y (z, x))
            Ks Kt u z) 0) ∂μ = 0) :
    η z₀ = 0 :=
  eq_zero_of_integral_apply_deriv_floerOperator_parametric_eq_zero (μ := μ) (π := id) hJ hJω hJ₀
    (Eventually.of_forall fun _ ↦ continuousAt_id) hu hξ hη
    (by
      rw [nhds_prod_eq, comap_prod]
      exact inf_le_left.trans_eq comap_id) hξ₀ hW h

/-- *Periodic time-dependent {lean}`J`-variations of the Floer operator detect cokernel elements at
slice-injective points.* Let $`J(t, x)` be a $`C^n` family of complex structures preserving
{lean}`ω`, of period one in the time $`t`, tamed by {lean}`ω` at {lean}`(z₀.2, u z₀)`, and let the
Floer operator use the structure $`J (t, \cdot)` at the domain point $`(s, t)`. Suppose a covector
field {lean}`η` annihilates, over the strip $`\mathbb{R} \times (0, 1)`, the derivative of the Floer
operator along $`J + q Y` for every $`C^n` field $`Y` of period one in time which vanishes for $`x`
outside a compact set, with $`Y(t, x)` in the compatible tangent space of $`J(t, x)`. Then {lean}`η`
vanishes at every point {lean}`z₀` of the strip where $`\partial_t u - X_{K_t}` is nonzero and which
is an injective point of $`(s, t) \mapsto (t, u(s, t))`, provided {lean}`u`,
$`\partial_t u - X_{K_t}` and {lean}`η` are continuous near {lean}`z₀`. -/
theorem eq_zero_of_setIntegral_apply_deriv_floerOperator_periodic_eq_zero {n : ℕ∞}
    {J : ℝ × V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hJω : ∀ p, ω.Invariant (J p)) (hJper : ∀ t x, J (t + 1, x) = J (t, x))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀.2 ∈ Ioo 0 1)
    (hJ₀ : ω.Tames (J (z₀.2, u z₀))) (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z)
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt
      (fun z ↦ fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z)
    (hinj : (𝓝 (z₀.2, u z₀)).comap (fun z ↦ (z.2, u z)) ≤ 𝓝 z₀)
    (hξ₀ : fderiv ℝ u z₀ stdComplexLineImag - ω.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    (h : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → (∀ t x, Y (t + 1, x) = Y (t, x)) →
      (∀ᶠ p in comap Prod.snd (cocompact V), Y p = 0) →
      (∀ p, (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p)) →
        ∫ z in univ ×ˢ Ioo 0 1, η z (deriv (fun q : ℝ ↦ ω.floerOperator
          (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap + q • Y (z.2, x))
            Ks Kt u z) 0) ∂μ = 0) :
    η z₀ = 0 := by
  refine eq_zero_of_integral_apply_deriv_floerOperator_timeDependent_eq_zero (μ := μ) (Ks := Ks)
    hJ hJω hJ₀ hu hξ hη hinj hξ₀ (prod_mem_nhds (Ioo_mem_nhds hz₀.1 hz₀.2) univ_mem)
    fun Y₀ hY₀ hY₀c hY₀W hY₀J ↦ ?_
  -- Extend `Y₀`, which is supported in the strip `(0, 1) × V`, to a field `Y` of period one in
  -- time. The periodization is stated with time as the last coordinate, hence the swaps.
  -- `Prod.swap p` is `(p.2, p.1)` by definition, which gives its smoothness below.
  have hswap : ContDiff ℝ n (Prod.swap : V × ℝ → ℝ × V) := contDiff_snd.prodMk contDiff_fst
  have hcomm : ⇑(Homeomorph.prodComm V ℝ) = Prod.swap := Homeomorph.coe_prodComm V ℝ
  obtain ⟨g, hg, hgper, hgK, hgeq⟩ := exists_contDiff_periodic_eventuallyEq
    (f := Y₀ ∘ Prod.swap) (hY₀.comp hswap) (hcomm ▸ hY₀c.comp_homeomorph _) (by
      rw [← hcomm, tsupport_comp_eq_preimage, hcomm]
      exact fun q hq ↦ ⟨mem_univ _, (hY₀W hq).1⟩)
  set Y : ℝ × V → V →L[ℝ] V := fun p ↦ g p.swap
  have hYc : Continuous Y := hg.continuous.comp continuous_swap
  have hYK : ∀ᶠ p in comap Prod.snd (cocompact V), Y p = 0 := by
    simpa only [comap_comap, Function.comp_def, Prod.fst_swap] using hgK.comap Prod.swap
  -- `Y = Y₀` on the open strip, hence on its closure `[0, 1] × V`.
  have hYeq : EqOn Y Y₀ (Icc 0 1 ×ˢ univ) := by
    refine EqOn.of_subset_closure (s := Ioo 0 1 ×ˢ univ)
      (fun p hp ↦ (hgeq p.swap ⟨mem_univ _, hp.1⟩).eq_of_nhds.trans (congrArg Y₀ p.swap_swap))
      hYc.continuousOn hY₀.continuous.continuousOn (prod_mono Ioo_subset_Icc_self subset_rfl) ?_
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  -- Both `Y` and `J` are periodic, so tangency reduces to the fundamental domain `[0, 1)`.
  have hYJ (p : ℝ × V) : (Y p : Module.End ℝ V) ∈ ω.compatibleTangentSpace (J p) := by
    obtain ⟨t, x⟩ := p
    have hJt := (show Function.Periodic (fun t ↦ J (t, x)) 1 from
      fun t ↦ hJper t x).sub_int_mul_eq (x := t) ⌊t⌋
    have hYt := (show Function.Periodic (fun t ↦ Y (t, x)) 1 from
      fun t ↦ hgper x t).sub_int_mul_eq (x := t) ⌊t⌋
    simp only [mul_one, Int.self_sub_floor] at hJt hYt
    rw [← hJt, ← hYt, hYeq ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, mem_univ x⟩]
    exact hY₀J _
  have hint := h Y (hg.comp (contDiff_snd.prodMk contDiff_fst)) (fun t x ↦ hgper x t) hYK hYJ
  simp only [(hasDerivAt_floerOperator_add_smul ω _ (fun z x ↦ Y (z.2, x)) Ks Kt u _ 0).deriv]
    at hint
  simp only [(hasDerivAt_floerOperator_add_smul ω _ (fun z x ↦ Y₀ (z.2, x)) Ks Kt u _ 0).deriv]
  -- The integrand of `Y₀` vanishes off the strip and agrees there with that of `Y`.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ Ioo 0 1) fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨mem_univ _, (hY₀W h).1⟩,
      zero_apply, map_zero]]
  refine (setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun z hz ↦ ?_).trans
    hint
  simp only [hYeq (show (z.2, u z) ∈ Icc 0 1 ×ˢ univ from
    ⟨Ioo_subset_Icc_self hz.2, mem_univ _⟩)]

end TauCeti.SymplecticForm

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {η : ∀ z, TangentSpace I (u z) →L[ℝ] ℝ}
  {μ : Measure (ℝ × ℝ)} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- *{lean}`J`-variations of the intrinsic Floer operator detect cokernel elements at injective
points.* Let {lean}`σ` be fiberwise nondegenerate and preserved by the frozen smooth structure
{lean}`J`, tame at {lean}`u z₀`. Suppose a covector field {lean}`η` along {lean}`u` annihilates the
derivative of the Floer operator along $`J + q Y` for every smooth section $`Y` of
$`\operatorname{End}(TM)` with compact support in a neighbourhood {lean}`W` of {lean}`u z₀`, with
$`Y(x)` in the compatible tangent space of $`J(x)`. Then {lean}`η` vanishes at every injective point
{lean}`z₀` of {lean}`u` where $`\partial_t u - X_{K_t}` is nonzero, provided
$`\partial_t u - X_{K_t}` and {lean}`η` are continuous near {lean}`z₀` as maps into the tangent and
cotangent bundles. -/
theorem IsNondegenerate.eq_zero_of_integral_apply_deriv_floerOperator_eq_zero
    (hσ : σ.IsNondegenerate) (hJ : σ.Invariant J) {z₀ : ℝ × ℝ}
    (hJ₀ : (hσ.symplecticFormAt (u z₀)).Tames (J.almostComplexStructureAt (u z₀)))
    (hξ : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ (⟨u z, Manifold.curveVelocity I (fun t ↦ u (z.1, t))
      z.2 - σ.hamiltonianVectorField (Kt z) (u z)⟩ : TangentBundle I M)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ (⟨u z, η z⟩ : CotangentBundle I M)) z)
    (hinj : (𝓝 (u z₀)).comap u ≤ 𝓝 z₀)
    (hξ₀ : Manifold.curveVelocity I (fun t ↦ u (z₀.1, t)) z₀.2 -
      σ.hamiltonianVectorField (Kt z₀) (u z₀) ≠ 0)
    {W : Set M} (hW : W ∈ 𝓝 (u z₀))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ W →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) →
      ∫ z, η z (deriv (fun q : ℝ ↦ (σ.floerOperator
        (fun _ x ↦ J.toEndomorphism x + q • Y x) Ks Kt u z : E)) 0) ∂μ = 0) :
    η z₀ = 0 :=
  hσ.eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero (μ := μ) hJ hJ₀ hξ hη hinj
    hξ₀ hW fun Y hYc hYW hYJ ↦ by
      have hd (z : ℝ × ℝ) : deriv (fun q : ℝ ↦ (σ.floerOperator
          (fun _ x ↦ J.toEndomorphism x + q • Y x) Ks Kt u z : E)) 0 =
            (Y (u z) (Manifold.curveVelocity I (fun t ↦ u (z.1, t)) z.2 -
              σ.hamiltonianVectorField (Kt z) (u z)) : E) :=
        (hasDerivAt_floerOperator_add_smul σ
          (fun _ x ↦ J.toEndomorphism x) (fun _ x ↦ Y x) Ks Kt u z 0).deriv
      simpa only [hd] using h Y hYc hYW hYJ

end TauCeti.SmoothTwoForm
