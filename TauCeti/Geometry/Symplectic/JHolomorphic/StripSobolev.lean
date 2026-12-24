/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Fredholm
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Strip
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.Sobolev.Strip.ProductSection
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ChordEigenbasis
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy--Riemann operator on $`W^{1,2}` of the strip

The Cauchy--Riemann operator $`\partial s + J \partial t`
({forward}`TauCeti.StripSobolev.cauchyRiemann`) acts on the Sobolev space $`W^{1,2}` of the strip
with boundary values in $`L_0` and $`L_1` ({name}`TauCeti.StripSobolev.H1`), with values in $`L^2`,
as the first-order operator {name}`TauCeti.jetOperator` of a constant coefficient. For disjoint
isotropic $`L_0` and $`L_1`, for instance a transverse pair of Lagrangian subspaces, the energy
estimate {name}`TauCeti.exists_integral_norm_sq_add_partialDeriv_sq_strip_le_mul` bounds the
$`W^{1,2}` norm of the jet of a test section by its Cauchy--Riemann image
({forward}`TauCeti.StripSobolev.exists_norm_jetLp_le_mul_norm_cauchyRiemann_jetLp`). On $`H_1`, the
operator is bounded below: this is the case $`A = 0` of the semi-Fredholm estimate below together
with the global $`L^2` bound from the energy estimate, via
{name}`TauCeti.StripSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL`. Hence it is
injective with closed range. This is the linearized operator of the constant Floer strip at a
transverse intersection point of two Lagrangian submanifolds, in a unitary trivialization.

For transverse Lagrangian $`L_0` and $`L_1` it is moreover onto, hence an isomorphism
({forward}`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). Its range has no orthogonal complement
({forward}`TauCeti.StripSobolev.eq_zero_of_forall_inner_cauchyRiemann_eq_zero`), by separation of
variables: $`J \frac{d}{dt}` on paths $`[0, 1] \to V` with boundary values in $`L_0` and $`L_1` has
an orthonormal eigenbasis of smooth eigenfunctions with nonzero eigenvalues $`\lambda`
({name}`TauCeti.Floer.exists_hilbertBasis_hasDerivAt_eq_neg_smul`); on the product section
$`\varphi(s) e(t)` the operator acts as $`(\varphi' + \lambda \varphi) e`, so the pairing of an
orthogonal section $`\eta` with $`e` on the segments $`\{s\} \times [0, 1]` solves $`A' = \lambda A`
weakly with bounded local integrals, and vanishes; and these pairings with a Hilbert basis determine
$`\eta` ({module}`TauCeti.Analysis.Sobolev.Strip.ProductSection`).

Adding a continuous zeroth-order term $`A` that vanishes for $`|s|` large, the operator
$`\partial s + J \partial t + A` (with coefficient field
{name}`TauCeti.StripSobolev.cauchyRiemannAddJetCoeff` applied to $`J` and $`A`) is no longer bounded
below in general, but the same energy estimate gives the semi-Fredholm estimate
{name}`TauCeti.StripSobolev.HasSemiFredholmEstimate` with an error term on the compact piece where
$`A` lives
({forward}`TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`). With
Rellich's theorem on the strip, Peetre's argument gives finite-dimensional kernel
({forward}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff`) and
closed range ({forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_cauchyRiemannAddJetCoeff`).
Joined to the isomorphism $`\partial s + J \partial t` by the path
$`\partial s + J \partial t + \tau A`, it is Fredholm of index $`0` at transverse Lagrangian
boundary conditions
({forward}`TauCeti.StripSobolev.isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff`).

## Main results

* {forward}`TauCeti.StripSobolev.exists_norm_le_mul_norm_cauchyRiemann`: on $`W^{1,2}`, the
  Cauchy--Riemann operator with disjoint isotropic boundary subspaces is bounded below.
* {forward}`TauCeti.StripSobolev.ker_cauchyRiemann_eq_bot` and
  {forward}`TauCeti.StripSobolev.isClosed_range_cauchyRiemann`: it is injective with closed range.
* {forward}`TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`: the
  semi-Fredholm estimate for $`\partial s + J \partial t + A` with $`A` compactly supported in $`s`.
* {forward}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff` and
  {forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_cauchyRiemannAddJetCoeff`: its
  realization on $`W^{1,2}` has finite-dimensional kernel and closed range.
* {forward}`TauCeti.StripSobolev.cauchyRiemann_surjective` and
  {forward}`TauCeti.StripSobolev.isInvertible_cauchyRiemann`: with transverse Lagrangian boundary
  subspaces the Cauchy--Riemann operator is onto, hence an isomorphism $`W^{1,2} \simeq L^2`.
* {forward}`TauCeti.StripSobolev.isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff`:
  $`\partial s + J \partial t + A` with $`A` compactly supported in $`s` and transverse Lagrangian
  boundary subspaces is Fredholm of index $`0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Appendix B,
  on the energy identity, linear Lagrangian boundary integration by parts and the semi-Fredholm
  estimate (energy estimate plus a compact error term).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the semi-Fredholm estimate for the perturbed strip operator,
  and the invertibility of $`\partial s + A` at a nondegenerate end via the spectral decomposition
  of $`A`.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33 (the operators $`J \frac{d}{dt}` with Lagrangian boundary conditions).
-/

public section

universe u

namespace TauCeti.StripSobolev

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- The coefficient $`(v, v_s, v_t) \mapsto v_s + J v_t` of the Cauchy--Riemann operator
$`\partial s + J \partial t` on jets: the coefficient field {name}`TauCeti.firstOrderJetCoeff` of
$`\partial s + J \partial t + 0`. -/
noncomputable def cauchyRiemannJetCoeff (J : AlmostComplexStructure V) : V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap) 0

@[simp]
theorem cauchyRiemannJetCoeff_apply (J : AlmostComplexStructure V) (v : V × V × V) :
    cauchyRiemannJetCoeff J v = v.2.1 + J v.2.2 := by
  simp [cauchyRiemannJetCoeff]

/-- On the jet $`(\xi, \partial s \xi, \partial t \xi)` of a map, the coefficient gives
$`\partial s \xi + J \partial t \xi`. -/
theorem cauchyRiemannJetCoeff_jet (J : AlmostComplexStructure V) (ξ : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    cauchyRiemannJetCoeff J (jet ξ z) =
      fderiv ℝ ξ z stdComplexLineReal + J (fderiv ℝ ξ z stdComplexLineImag) := by
  rw [cauchyRiemannJetCoeff_apply, jet_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

variable (J L₀ L₁) in
/-- The Cauchy--Riemann operator $`\partial s + J \partial t` from the Sobolev space $`W^{1,2}` of
the strip with boundary values in {lean}`L₀` and {lean}`L₁` ({name}`TauCeti.StripSobolev.H1`) to
$`L^2(\mathbb{R} \times [0, 1], V)`: the first-order operator {name}`TauCeti.jetOperator` of the
constant coefficient field {lean}`TauCeti.StripSobolev.cauchyRiemannJetCoeff J`, restricted to
{name}`H1`. -/
noncomputable def cauchyRiemann : H1 L₀ L₁ →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp (H1 L₀ L₁).subtypeL

/-- The Cauchy--Riemann operator is the first-order operator of its constant coefficient field on
$`L^2` jets, restricted to {name}`H1`. -/
theorem cauchyRiemann_apply (x : H1 L₀ L₁) :
    cauchyRiemann J L₀ L₁ x =
      jetOperator 2 stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J)
        (x : Lp (V × V × V) 2 stripMeasure) :=
  (rfl)

/-- The Cauchy--Riemann operator acts pointwise on $`L^2` jets:
$`(v, v_s, v_t) \mapsto v_s + J v_t`. -/
theorem coeFn_cauchyRiemann (x : H1 L₀ L₁) :
    cauchyRiemann J L₀ L₁ x =ᵐ[stripMeasure]
      fun z ↦ ((x : Lp (V × V × V) 2 stripMeasure) z).2.1 +
        J ((x : Lp (V × V × V) 2 stripMeasure) z).2.2 := by
  filter_upwards [coeFn_jetOperator (memLp_top_const (cauchyRiemannJetCoeff J))
    (x : Lp (V × V × V) 2 stripMeasure)] with z hz
  rw [cauchyRiemann_apply, hz, cauchyRiemannJetCoeff_apply]

/-- On the jet of a test section {lean}`ξ`, the Cauchy--Riemann operator is
$`\partial s \xi + J \partial t \xi`. -/
theorem cauchyRiemann_jetLp_ae_eq (ξ : testSection L₀ L₁) :
    cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineReal +
        J (fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineImag) := by
  filter_upwards [coeFn_cauchyRiemann (J := J)
    ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp 2 ξ] with z h₁ h₂
  rw [h₁, h₂, ← cauchyRiemannJetCoeff_apply, cauchyRiemannJetCoeff_jet]

/-- The squared $`L^2` norm of the Cauchy--Riemann operator on the jet of a test section {lean}`ξ`
is the integral of $`\|\partial s \xi + J \partial t \xi\|^2` over the strip. -/
theorem sq_norm_cauchyRiemann_jetLp (ξ : testSection L₀ L₁) :
    ‖cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖ ^ 2 =
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineReal +
        J (fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineImag)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [cauchyRiemann_jetLp_ae_eq (J := J) ξ] with z hz
  rw [hz]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- The energy estimate for $`\partial s + J \partial t` on the strip, for the test sections with
transverse isotropic boundary values, in the integral form of the semi-Fredholm estimate. -/
private theorem exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) :
    ∃ C > 0, ∀ ξ ∈ testSection L₀ L₁,
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
        C * ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 := by
  obtain ⟨C, hC, hest⟩ := exists_integral_norm_sq_add_partialDeriv_sq_strip_le_mul hg hL₀ hL₁ hL
  refine ⟨C, hC, fun ξ hξS ↦ ?_⟩
  obtain ⟨hξ, h₀, h₁, R, hR⟩ := mem_testSection_iff.1 hξS
  -- On the strip, `ξ` agrees with a compactly supported `C²` map `η`.
  obtain ⟨η, hη, hc, hηξ⟩ := exists_contDiff_hasCompactSupport_eventuallyEq (n := 2) hξ hR
  have hP : MeasurableSet (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hcongr (z : ℝ × ℝ) (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      η z = ξ z ∧ fderiv ℝ η z = fderiv ℝ ξ z :=
    ⟨(hηξ z hz).eq_of_nhds, (hηξ z hz).fderiv_eq⟩
  have hest' := hest η hη hc (fun s ↦ (hcongr (s, 0) ⟨mem_univ _, by norm_num⟩).1 ▸ h₀ s)
    (fun s ↦ (hcongr (s, 1) ⟨mem_univ _, by norm_num⟩).1 ▸ h₁ s)
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq] at hest'
  refine Eq.trans_le ?_ (hest'.trans_eq ?_)
  · exact setIntegral_congr_fun hP fun z hz ↦ by
      simp only [(hcongr z hz).1, (hcongr z hz).2]
      ring
  · exact congrArg (C * ·) (setIntegral_congr_fun hP fun z hz ↦ by
      simp only [(hcongr z hz).2])

/-- The Cauchy--Riemann estimate on the jets of test sections: with transverse isotropic boundary
conditions, $`\|\xi\|_{W^{1,2}} \le C \|\partial s \xi + J \partial t \xi\|_{L^2}` for every test
section $`\xi`, with $`C` independent of $`\xi`. -/
theorem exists_norm_jetLp_le_mul_norm_cauchyRiemann_jetLp (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    ∃ C, ∀ ξ : testSection L₀ L₁,
      ‖jetLp 2 (testSection L₀ L₁) ξ‖ ≤
        C * ‖cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖ := by
  obtain ⟨C, hC, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  refine ⟨√C, fun ξ ↦ ?_⟩
  have hsq : ‖jetLp 2 (testSection L₀ L₁) ξ‖ ^ 2 ≤
      (√C * ‖cauchyRiemann J L₀ L₁
        ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le, sq_norm_cauchyRiemann_jetLp, stdComplexLineReal_eq,
      stdComplexLineImag_eq]
    exact (sq_norm_jetLp_le_integral ξ
      ((mem_testSection_iff.1 ξ.property).1.of_le (by norm_num))).trans (hest ξ ξ.property)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end InnerProductSpace

/-! ### Compactly supported zeroth-order perturbations -/

variable (J) in
/-- The coefficient field $`z \mapsto ((v, v_s, v_t) \mapsto v_s + J v_t + A z v)` on jets of the
operator $`\partial s + J \partial t + A` with zeroth-order term {lean}`A`. -/
noncomputable def cauchyRiemannAddJetCoeff (A : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap) (A z)

@[simp]
theorem cauchyRiemannAddJetCoeff_apply (A : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) (v : V × V × V) :
    cauchyRiemannAddJetCoeff J A z v = v.2.1 + J v.2.2 + A z v.1 :=
  firstOrderJetCoeff_apply _ _ v

/-- On the jet $`(\xi, \partial s \xi, \partial t \xi)` of a map, the coefficient field gives
$`\partial s \xi + J \partial t \xi + A \xi`. -/
theorem cauchyRiemannAddJetCoeff_jet (J : AlmostComplexStructure V) (A : ℝ × ℝ → V →L[ℝ] V)
    (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    cauchyRiemannAddJetCoeff J A z (jet ξ z) =
      fderiv ℝ ξ z stdComplexLineReal + J (fderiv ℝ ξ z stdComplexLineImag) + A z (ξ z) := by
  simp [jet_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- Without zeroth-order term, the coefficient field is the constant coefficient of
$`\partial s + J \partial t`. -/
@[simp]
theorem cauchyRiemannAddJetCoeff_zero (J : AlmostComplexStructure V) :
    cauchyRiemannAddJetCoeff J 0 = fun _ ↦ cauchyRiemannJetCoeff J :=
  funext fun _ ↦ by rw [cauchyRiemannAddJetCoeff, cauchyRiemannJetCoeff, Pi.zero_apply]

/-- A continuous zeroth-order term gives a continuous coefficient field. -/
theorem continuous_cauchyRiemannAddJetCoeff {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) :
    Continuous (cauchyRiemannAddJetCoeff J A) :=
  continuous_iff_continuousAt.2 fun _ ↦ continuousAt_firstOrderJetCoeff continuousAt_const
    hA.continuousAt

/-- A continuous zeroth-order term vanishing for $`|s| > T` gives an essentially bounded coefficient
field on the strip. -/
theorem memLp_cauchyRiemannAddJetCoeff {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    MemLp (cauchyRiemannAddJetCoeff J A) ∞ stripMeasure := by
  have h : cauchyRiemannAddJetCoeff J A =
      fun z ↦ cauchyRiemannJetCoeff J + (A z).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
    funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [add_assoc]
  rw [h]
  exact (memLp_top_const (cauchyRiemannJetCoeff J)).add (memLp_stripMeasure_of_continuous
    (u := fun z ↦ (A z).comp (ContinuousLinearMap.fst ℝ V (V × V)))
    (hA.clm_comp continuous_const) (R := T) (fun z hz ↦ by simp [hAT z hz]) ∞)

/-- The Cauchy--Riemann defect $`\partial s \xi + J \partial t \xi` of a $`C^1` section {lean}`ξ`
vanishing for $`|s| > R` is bounded in $`L^2` of the strip by
$`D \xi = \partial s \xi + J \partial t \xi + A \xi` and by {lean}`ξ` on the piece
$`[-T, T] \times [0, 1]` outside which {lean}`A` vanishes, where $`\|A\| \le B` on the strip. -/
private theorem setIntegral_cauchyRiemann_le {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A)
    {B T : ℝ} (hB : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖A z‖ ≤ B)
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) :
    ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 ≤
      2 * (∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) +
        2 * B ^ 2 * ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2 := by
  set P : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set K : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (0 : ℝ) 1
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  -- The integrands are continuous and vanish for `|s| > R`.
  have hd := hξ.continuous_fderiv one_ne_zero
  have hiF : IntegrableOn (fun z ↦ ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) P :=
    integrable_of_jet_eq_zero hR
      (((continuous_cauchyRiemannAddJetCoeff hA).clm_apply (continuous_jet hξ)).norm.pow 2)
      fun z hz ↦ by simp [hz]
  have hiG : IntegrableOn (fun z ↦ ‖ξ z‖ ^ 2) P := integrable_norm_sq_of_continuous hξ.continuous hR
  have hiD : IntegrableOn (fun z ↦ ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2) P :=
    integrable_of_jet_eq_zero hR
      (((hd.clm_apply continuous_const).add ((LinearMap.toContinuousLinearMap
        J.toLinearMap).continuous.comp (hd.clm_apply continuous_const))).norm.pow 2)
      fun z hz ↦ by simp_all [jet_apply]
  -- Pointwise, `∂s ξ + J ∂t ξ = D ξ - A ξ`, and `A ξ` lives on `[-T, T] × [0, 1]`.
  have hpt : ∀ z ∈ P, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 ≤
      2 * ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2 +
        2 * B ^ 2 * K.indicator (fun z ↦ ‖ξ z‖ ^ 2) z := by
    intro z hz
    have hsplit : fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1)) =
        cauchyRiemannAddJetCoeff J A z (jet ξ z) - A z (ξ z) := by
      rw [cauchyRiemannAddJetCoeff_jet, stdComplexLineReal_eq, stdComplexLineImag_eq]
      abel
    have hAξ : ‖A z (ξ z)‖ ^ 2 ≤ B ^ 2 * K.indicator (fun z ↦ ‖ξ z‖ ^ 2) z := by
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((A z).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _))) 2
      · have hzT : T < |z.1| := by
          by_contra h
          exact hzK ⟨abs_le.1 (not_lt.1 h), hz.2⟩
        rw [hAT z hzT, indicator_of_notMem hzK]
        simp
    have hsub := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (cauchyRiemannAddJetCoeff J A z (jet ξ z)) (A z (ξ z))) 2
    rw [hsplit]
    nlinarith [sq_nonneg (‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ - ‖A z (ξ z)‖)]
  have hiK := (hiG.indicator hK).const_mul (2 * B ^ 2)
  refine (setIntegral_mono_on hiD ((hiF.const_mul 2).add hiK)
    (MeasurableSet.univ.prod measurableSet_Icc) hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hiF.const_mul 2) hiK, integral_const_mul, integral_const_mul,
    setIntegral_indicator hK, inter_eq_right.2 (prod_mono (subset_univ _) subset_rfl)]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- *The semi-Fredholm estimate for $`\partial s + J \partial t + A` on the strip.* Let {lean}`J` be
compatible with {lean}`ω` in the inner product of {lean}`V`, let {lean}`L₀`, {lean}`L₁` be isotropic
subspaces with $`L_0 \cap L_1 = 0`, for instance a transverse pair of Lagrangian subspaces, and let
{lean}`A` be a continuous zeroth-order term vanishing for $`|s| > T`. Then the operator
$`\partial s + J \partial t + A` satisfies the semi-Fredholm estimate on the test sections with
boundary values in {lean}`L₀` and {lean}`L₁`, with error term on $`[-T, T] \times [0, 1]`. This
follows McDuff--Salamon, Appendix B, and Salamon, Lecture 2. -/
theorem exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    ∃ C, HasSemiFredholmEstimate L₀ L₁ (cauchyRiemannAddJetCoeff J A) C T := by
  -- The energy estimate for `∂s + J ∂t` controls everything up to `A ξ`, which lives on
  -- `[-T, T] × [0, 1]`.
  obtain ⟨C, hC, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  obtain ⟨B, -, hB⟩ := exists_forall_mem_strip_norm_le hA hAT
  refine ⟨2 * C * (1 + B ^ 2), hasSemiFredholmEstimate_iff.2 fun ξ hξ2 h₀ h₁ a b _ hvan ↦ ?_⟩
  -- A section vanishing for `s ∉ (a, b)` vanishes for `|s| ≥ |a| + |b|`.
  have hR : ∀ s t, |a| + |b| ≤ |s| → ξ (s, t) = 0 := fun s t hs ↦ hvan s t fun h ↦
    not_lt.2 hs (abs_lt.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, h.1],
      by linarith [le_abs_self b, abs_nonneg a, h.2]⟩)
  have hξS : ξ ∈ testSection L₀ L₁ := mem_testSection_iff.2 ⟨hξ2, h₀, h₁, _, hR⟩
  have hξ : ContDiff ℝ 1 ξ := hξ2.of_le (by norm_num)
  have hD := setIntegral_cauchyRiemann_le (J := J) hA hB hAT hξ hR
  rw [integral_strip_eq_setIntegral_Icc_of_jet_eq_zero
    (F := fun z ↦ ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) hvan
    fun z hz ↦ by simp [hz]] at hD
  -- The energy over `[a, b] × [0, 1]` is at most the energy over the strip.
  have hQ := setIntegral_mono_set (μ := volume) (s := Icc a b ×ˢ Icc (0 : ℝ) 1)
    (t := univ ×ˢ Icc (0 : ℝ) 1)
    (f := fun z ↦ ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2)
    (integrable_of_jet_eq_zero hR (continuous_norm_partialDeriv_sq_add_norm_sq hξ)
      fun _ ↦ norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero)
    (Eventually.of_forall fun z ↦ by positivity)
    (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
  have hFnn : 0 ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2 :=
    integral_nonneg fun z ↦ by positivity
  have hGnn : 0 ≤ ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2 :=
    integral_nonneg fun z ↦ by positivity
  refine (hQ.trans (hest ξ hξS)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hD hC.le,
    mul_nonneg (mul_nonneg hC.le (sq_nonneg B)) hFnn, mul_nonneg hC.le hGnn]

/-- *$`\partial s + J \partial t + A` has finite-dimensional kernel on $`W^{1,2}` of the strip.*
With {lean}`J` compatible with {lean}`ω`, transverse isotropic boundary subspaces {lean}`L₀`,
{lean}`L₁` and a continuous zeroth-order term {lean}`A` vanishing for $`|s|` large, the operator
$`\partial s + J \partial t + A` from the Sobolev space $`W^{1,2}` of the strip with boundary values
in {lean}`L₀` and {lean}`L₁` to $`L^2` has finite-dimensional kernel, by Peetre's argument. -/
theorem finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    FiniteDimensional ℝ
      ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).ker := by
  obtain ⟨C, hC⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL hA hAT
  exact finiteDimensional_ker_jetOperator_comp_subtypeL (memLp_cauchyRiemannAddJetCoeff hA hAT) hC

/-- *$`\partial s + J \partial t + A` has closed range on $`W^{1,2}` of the strip*, under the
hypotheses of
{name}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff`. -/
theorem isClosed_range_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    IsClosed
      (((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).range :
        Set (Lp V 2 stripMeasure)) := by
  obtain ⟨C, hC⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL hA hAT
  exact isClosed_range_jetOperator_comp_subtypeL (memLp_cauchyRiemannAddJetCoeff hA hAT) hC

/-- *The Cauchy--Riemann operator of the strip with transverse isotropic boundary conditions is
bounded below.* Let {lean}`J` be compatible with {lean}`ω` in the inner product of {lean}`V`, and
let {lean}`L₀`, {lean}`L₁` be isotropic subspaces with $`L_0 \cap L_1 = 0`, for instance a
transverse pair of Lagrangian subspaces. Then $`\|x\| \le C \|(\partial s + J \partial t) x\|` for
every $`x` in the Sobolev space $`W^{1,2}` of the strip with boundary values in {lean}`L₀` and
{lean}`L₁`. -/
theorem exists_norm_le_mul_norm_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    ∃ C, ∀ x : H1 L₀ L₁, ‖x‖ ≤ C * ‖cauchyRiemann J L₀ L₁ x‖ := by
  obtain ⟨C, -, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  -- The semi-Fredholm estimate for `A = 0`, together with the global `L²` bound from the energy
  -- estimate, gives the bound below by Peetre's argument.
  obtain ⟨C', hC'⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL
    (A := 0) continuous_const (T := 0) fun _ _ ↦ rfl
  rw [cauchyRiemannAddJetCoeff_zero] at hC'
  obtain ⟨K, hK⟩ := exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL
    (memLp_top_const (cauchyRiemannJetCoeff J)) hC' (C' := C) fun ξ ↦ by
      obtain ⟨hξ2, -, -, R, hR⟩ := mem_testSection_iff.1 ξ.property
      have hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V) := hξ2.of_le (by norm_num)
      refine (integral_mono (integrable_norm_sq_of_continuous hξ.continuous hR)
        (integrable_of_jet_eq_zero hR (continuous_norm_partialDeriv_sq_add_norm_sq hξ)
        fun _ ↦ norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero) fun z ↦
          le_add_of_nonneg_left (by positivity)).trans ?_
      simpa only [cauchyRiemannJetCoeff_jet, stdComplexLineReal_eq, stdComplexLineImag_eq] using
        hest ξ ξ.property
  exact ⟨K, fun x ↦ by
    simpa only [cauchyRiemann_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      using hK x⟩

/-- With transverse isotropic boundary conditions the Cauchy--Riemann operator on $`W^{1,2}` of the
strip is injective. -/
theorem ker_cauchyRiemann_eq_bot (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    (cauchyRiemann J L₀ L₁).ker = ⊥ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_cauchyRiemann hg hL₀ hL₁ hL
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ norm_le_zero_iff.1 ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have h := hC x
  rwa [hx, norm_zero, mul_zero] at h

/-- With transverse isotropic boundary conditions the Cauchy--Riemann operator on $`W^{1,2}` of the
strip has closed range. -/
theorem isClosed_range_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    IsClosed (Set.range (cauchyRiemann J L₀ L₁)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_cauchyRiemann hg hL₀ hL₁ hL
  refine ((cauchyRiemann J L₀ L₁).antilipschitz_of_bound (K := C.toNNReal) fun x ↦
    (hC x).trans ?_).isClosed_range (cauchyRiemann J L₀ L₁).uniformContinuous
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)

end InnerProductSpace

/-! ### Surjectivity at transverse Lagrangian boundary conditions -/

section Surjective

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- *The slice pairing with an eigenmode vanishes.* If {lean}`e` solves $`e' = -\lambda J e` with
$`\lambda \ne 0`, {lean}`e 0 ∈ L₀` and {lean}`e 1 ∈ L₁`, and {lean}`η` is orthogonal to the range of
$`\partial s + J \partial t`, then the slice pairing
$`A(s) = \int_0^1 \langle e, \eta(s, \cdot) \rangle` vanishes almost everywhere: on the test
sections $`\varphi(s) e(t)` the orthogonality says that $`A` solves $`A' = \lambda A` weakly, and
$`A` has uniformly bounded integrals over unit intervals. -/
private theorem slice_inner_ae_eq_zero_of_hasDerivAt {e : ℝ → V} {lam : ℝ} (hlam : lam ≠ 0)
    (he : ∀ t, HasDerivAt e ((-lam) • J (e t)) t) (he₀ : e 0 ∈ L₀) (he₁ : e 1 ∈ L₁)
    {η : Lp V 2 stripMeasure} (h : ∀ x, ⟪cauchyRiemann J L₀ L₁ x, η⟫ = 0) :
    (fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪e t, (η : ℝ × ℝ → V) (s, t)⟫) =ᵐ[volume] 0 := by
  have hη : LocallyIntegrable (η : ℝ × ℝ → V) stripMeasure :=
    (Lp.memLp η).locallyIntegrable one_le_two
  have he2 : ContDiff ℝ 2 e := contDiff_succ_of_hasDerivAt_clm_apply (n := 1)
    (A := fun _ ↦ (-lam) • LinearMap.toContinuousLinearMap J.toLinearMap) contDiff_const he
  have hec : Continuous e := he2.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hec.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  refine (locallyIntegrable_slice_re_inner (𝕜 := ℝ) hη
    hec).ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero
    hlam (M := B * (eLpNorm (η : ℝ × ℝ → V) 2 stripMeasure).toReal)
    (fun a ↦ by
      simpa [Real.norm_eq_abs] using (integral_abs_slice_re_inner_le (𝕜 := ℝ) hη hec hB a
        (a + 1)).trans (mul_le_mul_of_nonneg_left
          (setIntegral_norm_Icc_prod_Icc_le_toReal_eLpNorm one_le_two (Lp.memLp η) a) hB₀))
    fun φ hφ hφc ↦ ?_
  -- Test the orthogonality against the product section `φ(s) e(t)`.
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  have hξ : (fun z : ℝ × ℝ ↦ φ z.1 • e z.2) ∈ testSection L₀ L₁ :=
    mem_testSection_iff.2 ⟨((hφ.of_le (by simp)).comp contDiff_fst).smul (he2.comp contDiff_snd),
      fun s ↦ L₀.smul_mem _ he₀, fun s ↦ L₁.smul_mem _ he₁, R,
      fun s t hs ↦ by simp [hR s (by rwa [Real.norm_eq_abs])]⟩
  have h0 := h ⟨jetLp 2 (testSection L₀ L₁) ⟨_, hξ⟩, jetLp_mem_jetClosure _⟩
  rw [L2.inner_def, integral_congr_ae
    (g := fun z ↦ ⟪(deriv φ z.1 + lam * φ z.1) • e z.2, (η : ℝ × ℝ → V) z⟫)
    ((cauchyRiemann_jetLp_ae_eq (J := J) ⟨_, hξ⟩).mono fun z hz ↦ by
      rw [hz]
      exact congrArg (fun v ↦ ⟪v, (η : ℝ × ℝ → V) z⟫)
        (by
          simpa [Floer.stationaryCylinderOperator_def] using
            Floer.stationaryCylinderOperator_smul_of_hasDerivAt (J := fun _ ↦ J) (S := 0)
              (fun t ↦ by simpa using he t) (hφ.differentiable (by simp)) z))]
    at h0
  simp_rw [smul_eq_mul]
  exact (integral_re_inner_smul_eq_integral_mul_slice (𝕜 := ℝ) hη
    (φ := fun s ↦ deriv φ s + lam * φ s)
    ((hφ.continuous_deriv (by simp)).add (continuous_const.mul hφ.continuous))
    (hφc.deriv.add (hφc.smul_left (f := fun _ ↦ lam))) hec).symm.trans h0

/-- *The Cauchy--Riemann operator of the strip has no cokernel.* Let {lean}`J` be compatible with
{lean}`ω` in the inner product of {lean}`V`, and let {lean}`L₀`, {lean}`L₁` be transverse Lagrangian
subspaces. If a square integrable section {lean}`η` of the strip is $`L^2`-orthogonal to
$`(\partial s + J \partial t) x` for every $`x` in the Sobolev space $`W^{1,2}` of the strip with
boundary values in {lean}`L₀` and {lean}`L₁`, then $`\eta = 0`.

The proof separates variables. The operator $`J \frac{d}{dt}` on paths $`[0, 1] \to V` with boundary
values in {lean}`L₀` and {lean}`L₁` has an orthonormal eigenbasis of $`L^2((0, 1], V)` with nonzero
eigenvalues $`\lambda` whose members are smooth solutions $`e` of $`J e' = \lambda e` with
$`e 0 \in L_0`, $`e 1 \in L_1` ({name}`TauCeti.Floer.exists_hilbertBasis_hasDerivAt_eq_neg_smul`).
On the test section $`\varphi(s) e(t)` the operator acts as $`(\varphi' + \lambda \varphi) e`, so
the slice pairing $`s \mapsto \int_0^1 \langle e, \eta(s, \cdot) \rangle` is a distributional
solution of $`A' = \lambda A` with uniformly bounded integrals over unit intervals, hence zero
({name}`MeasureTheory.LocallyIntegrable.ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero`). The
slice pairings with a Hilbert basis vanishing, {lean}`η` vanishes
({name}`TauCeti.StripSobolev.ae_eq_zero_of_forall_slice_inner_ae_eq_zero`). -/
theorem eq_zero_of_forall_inner_cauchyRiemann_eq_zero (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    {η : Lp V 2 stripMeasure} (h : ∀ x, ⟪cauchyRiemann J L₀ L₁ x, η⟫ = 0) : η = 0 := by
  obtain ⟨ι, b, e, lam, he⟩ := Floer.exists_hilbertBasis_hasDerivAt_eq_neg_smul hg hL₀ hL₁ hL
  refine Lp.ext ((ae_eq_zero_of_forall_slice_inner_ae_eq_zero (Lp.memLp η) b fun i ↦ ?_).trans
    (Lp.coeFn_zero ..).symm)
  obtain ⟨hlam, hde, he₀, he₁, hbe⟩ := he i
  -- The slice pairings with `b i` and with `e i` agree.
  have hbe' : (b i : ℝ → V) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] e i :=
    (ae_restrict_congr_set Ioc_ae_eq_Icc).1 hbe
  have hslice : (fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪(b i : ℝ → V) t, (η : ℝ × ℝ → V) (s, t)⟫) =
      fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪e i t, (η : ℝ × ℝ → V) (s, t)⟫ :=
    funext fun s ↦ integral_congr_ae (hbe'.mono fun t ht ↦
      congrArg (fun v ↦ ⟪v, (η : ℝ × ℝ → V) (s, t)⟫) ht)
  rw [hslice]
  exact slice_inner_ae_eq_zero_of_hasDerivAt hlam hde he₀ he₁ h

/-- *The Cauchy--Riemann operator of the strip is onto* at transverse Lagrangian boundary
conditions: with {lean}`J` compatible with {lean}`ω` in the inner product, every
$`f \in L^2(\mathbb{R} \times [0, 1], V)` is $`\partial s \xi + J \partial t \xi` for some $`\xi` in
the Sobolev space $`W^{1,2}` of the strip with boundary values in {lean}`L₀` and {lean}`L₁`. The
range is closed ({name}`TauCeti.StripSobolev.isClosed_range_cauchyRiemann`) and has no orthogonal
complement ({name}`TauCeti.StripSobolev.eq_zero_of_forall_inner_cauchyRiemann_eq_zero`). -/
theorem cauchyRiemann_surjective (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    Function.Surjective (cauchyRiemann J L₀ L₁) := by
  set K := LinearMap.range (cauchyRiemann J L₀ L₁ : H1 L₀ L₁ →ₗ[ℝ] Lp V 2 stripMeasure)
  have hK : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun η hη ↦
    eq_zero_of_forall_inner_cauchyRiemann_eq_zero hg hL₀ hL₁ hL fun x ↦
      (Submodule.mem_orthogonal _ η).1 hη _ (LinearMap.mem_range_self _ x)
  have hcl : IsClosed (K : Set (Lp V 2 stripMeasure)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact isClosed_range_cauchyRiemann hg hL₀.isIsotropic hL₁.isIsotropic hL
  have hKtop : K = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.2 hK
  exact LinearMap.range_eq_top.1 hKtop

/-- *The Cauchy--Riemann operator of the strip is an isomorphism* from the Sobolev space $`W^{1,2}`
of the strip with boundary values in transverse Lagrangian subspaces {lean}`L₀` and {lean}`L₁` onto
$`L^2(\mathbb{R} \times [0, 1], V)`, for {lean}`J` compatible with {lean}`ω` in the inner product.
This is the linearized operator of the constant Floer strip at a transverse intersection point of
two Lagrangian submanifolds, in a unitary trivialization. -/
theorem isInvertible_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    (cauchyRiemann J L₀ L₁).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨LinearMap.ker_eq_bot.1 (ker_cauchyRiemann_eq_bot hg hL₀.isIsotropic hL₁.isIsotropic hL),
      cauchyRiemann_surjective hg hL₀ hL₁ hL⟩

/-- The coefficient fields of $`\partial s + J \partial t + \tau A` are Lipschitz in $`\tau` on the
strip, with constant a bound {lean}`B` of {lean}`A` there. -/
private theorem dist_cauchyRiemannAddJetCoeff_smul_le {A : ℝ × ℝ → V →L[ℝ] V} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖A z‖ ≤ B) (x y : ℝ) {z : ℝ × ℝ}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    dist (cauchyRiemannAddJetCoeff J (y • A) z) (cauchyRiemannAddJetCoeff J (x • A) z) ≤
      |y - x| * B := by
  have h : cauchyRiemannAddJetCoeff J (y • A) z - cauchyRiemannAddJetCoeff J (x • A) z =
      ((y - x) • A z).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
    ContinuousLinearMap.ext fun v ↦ by simp [cauchyRiemannAddJetCoeff_apply, sub_smul]
  refine (dist_eq_norm (cauchyRiemannAddJetCoeff J (y • A) z)
    (cauchyRiemannAddJetCoeff J (x • A) z)).le.trans ?_
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |y - x| * ‖A z‖ * ‖ContinuousLinearMap.fst ℝ V (V × V)‖ ≤ |y - x| * B * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB z ⟨mem_univ _, hz⟩) (abs_nonneg _))
          (ContinuousLinearMap.norm_fst_le ℝ V (V × V)) (ContinuousLinearMap.opNorm_nonneg _)
          (mul_nonneg (abs_nonneg _) hB0)
    _ = |y - x| * B := mul_one _

/-- *Compactly supported perturbations are Fredholm of index zero.* Let {lean}`J` be compatible with
{lean}`ω` in the inner product of {lean}`V`, let {lean}`L₀`, {lean}`L₁` be transverse Lagrangian
subspaces, and let {lean}`A` be a continuous zeroth-order term vanishing for $`|s| > T`. Then
$`\partial s + J \partial t + A`, from the Sobolev space $`W^{1,2}` of the strip with boundary
values in {lean}`L₀` and {lean}`L₁` to $`L^2`, is Fredholm of index $`0`. The operators
$`\partial s + J \partial t + \tau A`, $`\tau \in [0, 1]`, all satisfy the semi-Fredholm estimate
({name}`TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`) and depend
continuously on $`\tau` in $`L^{\infty}`, so they share the Fredholm property and the index
({name}`TauCeti.StripSobolev.isFredholm_and_index_eq_of_hasSemiFredholmEstimate`) with the
invertible operator at $`\tau = 0` ({name}`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). -/
theorem isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).index = 0 := by
  set M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V := fun τ ↦ cauchyRiemannAddJetCoeff J (τ • A) with hM
  have hτA (τ : ℝ) : Continuous (τ • A) := continuous_const.smul hA
  have hτAT (τ : ℝ) (z : ℝ × ℝ) (hz : T < |z.1|) : (τ • A) z = 0 := by
    simp [hAT z hz]
  obtain ⟨B, hB0, hB⟩ := exists_forall_mem_strip_norm_le hA hAT
  have hMm (τ : ℝ) : MemLp (M τ) ∞ stripMeasure :=
    memLp_cauchyRiemannAddJetCoeff (hτA τ) (hτAT τ)
  -- The coefficient fields depend on `τ` in `L^∞` with Lipschitz constant `B`.
  have hcont (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[Icc 0 1] x) (𝓝 0) :=
    tendsto_eLpNorm_sub_of_dist_le (M := M) (x := x) (B := B) (s := Icc 0 1)
      (fun y ↦ ((hMm y).sub (hMm x)).aestronglyMeasurable) fun y z hz ↦
        dist_cauchyRiemannAddJetCoeff_smul_le hB0 hB x y hz
  -- At `τ = 0` the operator is the invertible Cauchy--Riemann operator.
  have h0 : (jetOperator 2 stripMeasure (M 0)).comp (H1 L₀ L₁).subtypeL =
      cauchyRiemann J L₀ L₁ := by
    simp only [hM, zero_smul, cauchyRiemannAddJetCoeff_zero, cauchyRiemann]
  obtain ⟨hF, hindex⟩ := isFredholm_and_index_eq_of_hasSemiFredholmEstimate (M := M)
    isPreconnected_Icc (fun τ _ ↦ hMm τ) hcont
    (fun τ _ ↦ (exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀.isIsotropic
        hL₁.isIsotropic hL (hτA τ) (hτAT τ)).elim fun C hC ↦ ⟨C, T, hC⟩)
    (x₀ := 0) (x := 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (h0 ▸ (isInvertible_cauchyRiemann hg hL₀ hL₁ hL).isFredholm)
  rw [h0] at hindex
  simp only [hM, one_smul] at hF hindex
  exact ⟨hF, hindex.trans (ContinuousLinearMap.index_eq_zero_of_bijective _
    (isInvertible_cauchyRiemann hg hL₀ hL₁ hL).bijective)⟩

end Surjective

end TauCeti.StripSobolev
