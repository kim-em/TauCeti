/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Weak
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Wirtinger.Laplacian
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.WeakInteriorLp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy transform and the divergence-form Laplace equation

Let $`\xi` be locally integrable on an open set $`\Omega \subseteq \mathbb{C}` and solve the
divergence-form Laplace equation $`\Delta \xi = \partial_s f + \partial_t g` weakly, that is,

$`\int \Delta\varphi \cdot \xi = -\int (\partial_s\varphi \cdot f + \partial_t\varphi \cdot g)` for
every test function $`\varphi` on $`\Omega`.

This file splits $`\xi` into a particular solution built from the Cauchy transform
$`T(h) = \pi^{-1} \int (w - z)^{-1} h(z)` and a harmonic remainder, using only
$`\bar\partial(T(h)) = h` and Weyl's lemma, with no general second-order theory.

For real $`f` and $`g` and integrable $`h` equal to $`f + i g` almost everywhere near the test
functions' supports, the particular solution is $`\xi_0 = \tfrac12 \operatorname{Re}(T(h))`. Indeed,
for a real test function $`\varphi` put
$`\psi = \partial_s\varphi - i \partial_t\varphi = 2 \partial\varphi`, so that
$`\bar\partial \psi = \Delta\varphi / 2` because $`\Delta = 4 \partial \bar\partial`
({name}`TauCeti.conjWirtingerDeriv_fderiv_sub_I_mul_fderiv_apply_one`). The weak form of
$`\bar\partial(T(h)) = h` ({name}`TauCeti.integral_conjWirtingerDeriv_smul_cauchyTransform`) gives
$`\int (\Delta\varphi / 2)\, T(h) = -\int \psi h`, and taking real parts,
$`\int \Delta\varphi \cdot \operatorname{Re}(T(h)) = -2 \int (\partial_s\varphi \cdot \operatorname{Re}(h) + \partial_t\varphi \cdot \operatorname{Im}(h))`
({forward}`TauCeti.integral_laplacian_smul_re_cauchyTransform`). Hence $`\xi - \xi_0` is weakly
harmonic, and by Weyl's lemma it agrees almost everywhere with a harmonic function.

In practice $`h = \chi (f + i g)` for a cutoff $`\chi` equal to $`1` on the region of interest. For
vector-valued data the construction is applied in coordinates, with $`\chi` the indicator of the
closure of an open set $`U \Subset \Omega`: since $`f, g \in L^r_{\mathrm{loc}}(\Omega)`, the data
is compactly supported and in $`L^r`, so $`\xi_0` is locally $`L^r` on the whole plane.

## Main results

* {forward}`TauCeti.integral_laplacian_smul_re_cauchyTransform`: $`\operatorname{Re}(T(h))` solves
  $`\Delta u = 2 (\partial_s \operatorname{Re}(h) + \partial_t \operatorname{Im}(h))` weakly.
* {forward}`TauCeti.integral_laplacian_smul_half_re_cauchyTransform`:
  $`\tfrac12 \operatorname{Re}(T(h))` solves $`\Delta u = \partial_s f + \partial_t g` weakly where
  $`h = f + i g`.
* {forward}`TauCeti.weaklyHarmonicOn_sub_half_re_cauchyTransform`: the remainder
  $`\xi - \tfrac12 \operatorname{Re}(T(h))` is weakly harmonic.
* {forward}`TauCeti.exists_memLpLoc_weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq`: the
  decomposition $`\xi = \xi_0 + v` on every $`U \Subset \Omega` for finite-dimensional real
  coefficients, with $`\xi_0 \in L^r_{\mathrm{loc}}` and $`v` harmonic.
* {forward}`TauCeti.exists_ae_eq_add_harmonicOnNhd_norm_fderiv_le_of_integral_laplacian_smul_eq`: on
  a ball, together with the mean-value bounds on $`v` and its derivative on a smaller closed ball,
  with a constant independent of the data.
* {forward}`TauCeti.exists_integral_laplacian_smul_re_cauchyTransform_ne`: the factor $`\tfrac12`
  cannot be dropped.

The derivative of $`\xi_0` lies in $`L^r` for $`1 < r < \infty` by the boundedness of the Beurling
transform on $`L^r`; that $`W^{1,r}` statement is not part of this file.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix B.2 and B.4.
-/

public noncomputable section

open MeasureTheory Complex Set Metric Function TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal NNReal Real Distributions ContDiff

namespace TauCeti

/-- *The real part of the Cauchy transform against the Laplacian.* For integrable complex data
{lean}`h` and a compactly supported real $`C^2` function {lean}`φ`,
$`\int \Delta\varphi \cdot \operatorname{Re}(T(h)) = -2 \int (\partial_s\varphi \cdot \operatorname{Re}(h) + \partial_t\varphi \cdot \operatorname{Im}(h))`.
Writing $`h = f + i g`, this says that $`\operatorname{Re}(T(h))` solves
$`\Delta u = 2 (\partial_s f + \partial_t g)` weakly; the factor $`2` comes from
$`\Delta = 4 \partial \bar\partial` and $`\bar\partial(T(h)) = h`. -/
theorem integral_laplacian_smul_re_cauchyTransform {h : ℂ → ℂ} (hh : Integrable h) {φ : ℂ → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) :
    ∫ w, Δ φ w • (cauchyTransform h w).re =
      -(2 : ℝ) * ∫ z, (fderiv ℝ φ z 1 • (h z).re + fderiv ℝ φ z I • (h z).im) := by
  set ψ : ℂ → ℂ := fun z ↦ (fderiv ℝ φ z 1 : ℂ) - I * (fderiv ℝ φ z I : ℂ)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hline (v : ℂ) : ContDiff ℝ 1 fun z ↦ ((fderiv ℝ φ z v : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (hφ1.clm_apply contDiff_const)
  have hψ : ContDiff ℝ 1 ψ := (hline 1).sub (contDiff_const.mul (hline I))
  have hcline (v : ℂ) : HasCompactSupport fun z ↦ ((fderiv ℝ φ z v : ℝ) : ℂ) :=
    (hc.fderiv_apply ℝ v).comp_left ofReal_zero
  have hψc : HasCompactSupport ψ := (hcline 1).sub ((hcline I).mul_left)
  have hcw (w : ℂ) : conjWirtingerDeriv ψ w 1 = (2 : ℂ)⁻¹ * (Δ φ w : ℂ) :=
    conjWirtingerDeriv_fderiv_sub_I_mul_fderiv_apply_one hφ.contDiffAt
  have key := integral_conjWirtingerDeriv_smul_cauchyTransform hh hψc hψ
  simp only [hcw, smul_eq_mul] at key
  have hΔ : Continuous fun w ↦ (2 : ℂ)⁻¹ * (Δ φ w : ℂ) :=
    continuous_const.mul (continuous_ofReal.comp hφ.continuous_laplacian)
  have hΔc : HasCompactSupport fun w ↦ (2 : ℂ)⁻¹ * (Δ φ w : ℂ) :=
    (hc.laplacian.comp_left ofReal_zero).mul_left
  have hint1 : Integrable fun w ↦ (2 : ℂ)⁻¹ * (Δ φ w : ℂ) * cauchyTransform h w :=
    (locallyIntegrable_cauchyTransform hh).integrable_smul_left_of_hasCompactSupport hΔ hΔc
  have hint2 : Integrable fun z ↦ ψ z * h z := by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    exact hh.bdd_mul hψ.continuous.aestronglyMeasurable (.of_forall hC)
  have e1 : (∫ w, (2 : ℂ)⁻¹ * (Δ φ w : ℂ) * cauchyTransform h w).re =
      ∫ w, (2 : ℝ)⁻¹ * (Δ φ w • (cauchyTransform h w).re) := by
    rw [← RCLike.re_to_complex, ← integral_re hint1]
    congr 1 with w
    simp [mul_assoc]
  have e2 : (∫ z, ψ z * h z).re =
      ∫ z, (fderiv ℝ φ z 1 • (h z).re + fderiv ℝ φ z I • (h z).im) := by
    rw [← RCLike.re_to_complex, ← integral_re hint2]
    congr 1 with z
    simp [ψ]
  have hre := congrArg Complex.re key
  rw [e1, neg_re, e2, integral_const_mul] at hre
  linarith

/-- *The particular solution of the divergence-form Laplace equation.* Let {lean}`h` be integrable
complex data with $`h = f + i g` almost everywhere on {lean}`Ω` for real {lean}`f` and {lean}`g`.
Then $`\xi_0 = \tfrac12 \operatorname{Re}(T(h))` solves
$`\Delta \xi_0 = \partial_s f + \partial_t g` weakly on {lean}`Ω`:
$`\int \Delta\varphi \cdot \xi_0 = -\int (\partial_s\varphi \cdot f + \partial_t\varphi \cdot g)`
for every test function {lean}`φ` on {lean}`Ω`. -/
theorem integral_laplacian_smul_half_re_cauchyTransform {Ω : Opens ℂ} {h : ℂ → ℂ}
    (hh : Integrable h) {f g : ℂ → ℝ} (hfg : h =ᵐ[volume.restrict Ω] fun z ↦ f z + I * g z)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ w, Δ (φ : ℂ → ℝ) w • ((2 : ℝ)⁻¹ * (cauchyTransform h w).re) =
      -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z) := by
  have hcore := integral_laplacian_smul_re_cauchyTransform hh φ.hasCompactSupport
    (φ.contDiff.of_le (by simp))
  have hfg' : ∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • (h z).re + fderiv ℝ (φ : ℂ → ℝ) z I • (h z).im) =
      ∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hfg] with z hz
    by_cases hzΩ : z ∈ Ω
    · simp [hz hzΩ]
    · have hz' : z ∉ tsupport (φ : ℂ → ℝ) := fun h' ↦ hzΩ (φ.tsupport_subset h')
      simp [fderiv_of_notMem_tsupport ℝ hz']
  rw [hfg'] at hcore
  simp_rw [smul_eq_mul, mul_left_comm _ ((2 : ℝ)⁻¹)]
  rw [integral_const_mul]
  simp_rw [smul_eq_mul] at hcore
  rw [hcore]
  ring

/-- *Divergence-form Laplace equation: the harmonic remainder.* Let {lean}`ξ` be locally integrable
on {lean}`Ω` and solve $`\Delta \xi = \partial_s f + \partial_t g` weakly on {lean}`Ω`. If
integrable complex data {lean}`h` agrees almost everywhere with $`f + i g` on an open
$`\Omega'' \le \Omega`, then $`\xi - \tfrac12 \operatorname{Re}(T(h))` is weakly harmonic on
{lean}`Ω''`. Weyl's lemma ({name}`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`) then makes
it harmonic after modification on a null set. -/
theorem weaklyHarmonicOn_sub_half_re_cauchyTransform {Ω Ω'' : Opens ℂ} (hΩ : Ω'' ≤ Ω)
    {ξ f g : ℂ → ℝ} (hξ : LocallyIntegrableOn ξ Ω)
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • ξ z =
      -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z))
    {h : ℂ → ℂ} (hh : Integrable h) (hfg : h =ᵐ[volume.restrict Ω''] fun z ↦ f z + I * g z) :
    WeaklyHarmonicOn volume Ω'' (ξ - fun w ↦ (2 : ℝ)⁻¹ * (cauchyTransform h w).re) := by
  have hre : LocallyIntegrable fun w ↦ (2 : ℝ)⁻¹ * (cauchyTransform h w).re := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    have hi := (integrableOn_cauchyTransform hh hK.measure_lt_top.ne).re.const_mul (2 : ℝ)⁻¹
    simpa only [RCLike.re_to_complex, IntegrableOn] using hi
  refine weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq (hξ.mono_set hΩ)
    (hre.locallyIntegrableOn _) fun φ ↦ ?_
  rw [integral_laplacian_smul_half_re_cauchyTransform hh hfg φ]
  simpa only [TestFunction.monoCLM_apply, le_refl, hΩ, and_self, ite_true] using
    hdiv (TestFunction.monoCLM ℝ φ)

/-- *Divergence-form Laplace equation: decomposition.* Let {lean}`V` be a finite-dimensional real
normed space, $`1 \le r \le \infty`, and let {lean}`ξ`, locally integrable on {lean}`Ω`, solve
$`\Delta \xi = \partial_s f + \partial_t g` weakly on {lean}`Ω` with
$`f, g \in L^r_{\mathrm{loc}}(\Omega; V)`. On every open {lean}`U` with compact closure in
{lean}`Ω`, $`\xi = \xi_0 + v` almost everywhere, where $`\xi_0` is locally $`L^r` on the whole plane
and solves $`\Delta \xi_0 = \partial_s f + \partial_t g` weakly on {lean}`U`, $`\xi - \xi_0` is
weakly harmonic on {lean}`U`, and $`v` is harmonic on {lean}`U`.

In coordinates, $`\xi_0 = \tfrac12 \operatorname{Re} T(1_{\operatorname{closure} U} (f + i g))`,
componentwise. -/
theorem exists_memLpLoc_weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ω U : Opens ℂ}
    (hUc : IsCompact (closure (U : Set ℂ))) (hUΩ : closure (U : Set ℂ) ⊆ Ω) {r : ℝ≥0∞}
    (hr : 1 ≤ r) {ξ f g : ℂ → V}
    (hξ : LocallyIntegrableOn ξ Ω) (hf : MemLpLoc r Ω f) (hg : MemLpLoc r Ω g)
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • ξ z =
      -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z)) :
    ∃ ξ₀ : ℂ → V, MemLpLoc r univ ξ₀ ∧
      (∀ φ : 𝓓(U, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • ξ₀ z =
        -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z)) ∧
      WeaklyHarmonicOn volume U (ξ - ξ₀) ∧
      ∃ v : ℂ → V, HarmonicOnNhd v U ∧ ξ =ᵐ[volume.restrict U] ξ₀ + v := by
  classical
  -- Step 1: in each basis coordinate `c i` of `V`, the scalar data
  -- `dat i = 1_{closure U} (c i f + I * c i g)` is compactly supported, `Lʳ` and integrable,
  -- and equals `c i f + I * c i g` on `U`.
  have hLm : MeasurableSet (closure (U : Set ℂ)) := isClosed_closure.measurableSet
  have : IsFiniteMeasure (volume.restrict (closure (U : Set ℂ))) :=
    isFiniteMeasure_restrict.2 hUc.measure_lt_top.ne
  let b := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap (b.coord i)
  let dat : Fin (Module.finrank ℝ V) → ℂ → ℂ := fun i ↦
    (closure (U : Set ℂ)).indicator fun z ↦ ((c i (f z) : ℝ) : ℂ) + I * ((c i (g z) : ℝ) : ℂ)
  have hdatU (i) : MemLp (fun z ↦ ((c i (f z) : ℝ) : ℂ) + I * ((c i (g z) : ℝ) : ℂ)) r
      (volume.restrict (closure (U : Set ℂ))) :=
    ((c i).comp_memLp' (memLpLoc_iff.1 hf _ hUΩ hUc)).ofReal.add
      (((c i).comp_memLp' (memLpLoc_iff.1 hg _ hUΩ hUc)).ofReal.const_mul I)
  have hdat (i) : MemLp (dat i) r volume :=
    (memLp_indicator_iff_restrict hLm.nullMeasurableSet).2 (hdatU i)
  have hdatc (i) : HasCompactSupport (dat i) :=
    HasCompactSupport.intro hUc fun z hz ↦ indicator_of_notMem hz _
  have hdati (i) : Integrable (dat i) :=
    (integrable_indicator_iff hLm).2 ((hdatU i).integrable hr)
  have hdatfg (i) : dat i =ᵐ[volume.restrict U]
      fun z ↦ ((c i (f z) : ℝ) : ℂ) + I * ((c i (g z) : ℝ) : ℂ) :=
    ae_restrict_of_forall_mem U.isOpen.measurableSet fun z hz ↦
      indicator_of_mem (subset_closure hz) _
  -- Step 2: `ξ₀ = ∑ i, (½ Re T (dat i)) • b i` is locally `Lʳ` on the plane, hence locally
  -- integrable on `U`, as are `f` and `g` on `Ω`.
  let ξc : Fin (Module.finrank ℝ V) → ℂ → ℝ := fun i w ↦
    (2 : ℝ)⁻¹ * (cauchyTransform (dat i) w).re
  let ξ₀ : ℂ → V := fun w ↦ ∑ i, ξc i w • b i
  have hξc (i) : MemLpLoc r univ (ξc i) :=
    ((memLpLoc_cauchyTransform hr (hdat i) (hdatc i)).clm_comp reCLM).const_smul (2 : ℝ)⁻¹
  have hξ₀ : MemLpLoc r univ ξ₀ := MemLpLoc.sum _ fun i _ ↦
    (hξc i).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b i))
  have hξ₀i : LocallyIntegrableOn ξ₀ U :=
    (hξ₀.locallyIntegrableOn hr isClosed_univ.isLocallyClosed).mono_set (subset_univ _)
  have hUΩ' : U ≤ Ω := subset_closure.trans hUΩ
  have hfi : LocallyIntegrableOn f Ω := hf.locallyIntegrableOn hr Ω.isOpen.isLocallyClosed
  have hgi : LocallyIntegrableOn g Ω := hg.locallyIntegrableOn hr Ω.isOpen.isLocallyClosed
  -- Step 3: `ξ₀` solves the equation weakly on `U`. Both sides are integrable, so it suffices to
  -- check the identity after applying each coordinate `c i`, where it is the scalar identity
  -- `integral_laplacian_smul_half_re_cauchyTransform` for `dat i`.
  have hid (φ : 𝓓(U, ℝ)) : ∫ z, Δ (φ : ℂ → ℝ) z • ξ₀ z =
      -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z) := by
    have hR : Integrable fun z ↦
        fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z :=
      (integrable_fderiv_smul_of_locallyIntegrableOn (hfi.mono_set hUΩ') φ 1).fun_add
        (integrable_fderiv_smul_of_locallyIntegrableOn (hgi.mono_set hUΩ') φ I)
    have hL := φ.integrable_laplacian_smul le_top hξ₀i
    refine b.ext_elem fun i ↦ ?_
    have hci (x : V) : b.repr x i = c i x := by simp [c]
    rw [hci, hci, ← (c i).integral_comp_comm hL, map_neg, ← (c i).integral_comp_comm hR]
    have hξ₀c (w : ℂ) : c i (ξ₀ w) = ξc i w := by
      rw [← hci]
      simp [ξ₀, Finsupp.single_apply]
    simp only [map_smul, map_add, hξ₀c, smul_eq_mul]
    simpa only [smul_eq_mul] using
      integral_laplacian_smul_half_re_cauchyTransform (hdati i) (hdatfg i) φ
  -- Step 4: `ξ` solves the same equation on `U ≤ Ω`, so `ξ - ξ₀` is weakly harmonic on `U`, and
  -- Weyl's lemma gives a harmonic `v` equal to it almost everywhere.
  have hwh : WeaklyHarmonicOn volume U (ξ - ξ₀) :=
    weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq
      (hξ.mono_set hUΩ') hξ₀i fun φ ↦ by
        rw [hid φ]
        simpa only [TestFunction.monoCLM_apply, le_refl, hUΩ', and_self, ite_true] using
          hdiv (TestFunction.monoCLM ℝ φ)
  obtain ⟨v, hv, hξv⟩ := hwh.exists_harmonicOnNhd_ae_eq
  exact ⟨ξ₀, hξ₀, hid, hwh, v, hv, hξv.mono fun _ ↦ eq_add_of_sub_eq'⟩

/-- *Divergence-form Laplace equation on a ball, with interior bounds.* Under the hypotheses of
{name}`TauCeti.exists_memLpLoc_weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq`, if the closed
ball of radius {lean}`R` about {lean}`c` lies in {lean}`Ω` and $`\rho < R`, then on the open ball
$`\xi = \xi_0 + v` almost everywhere, with $`\xi_0` locally $`L^r` solving
$`\Delta \xi_0 = \partial_s f + \partial_t g` weakly on the ball and $`v` harmonic there, and by the
mean value property $`v` and its derivative are bounded on the closed ball of radius {lean}`ρ` by a
constant times the $`L^1` norm of $`\xi - \xi_0` on the ball of radius {lean}`R`. The constant is
chosen before $`\xi`, $`f` and $`g`, so it does not depend on them. -/
theorem exists_ae_eq_add_harmonicOnNhd_norm_fderiv_le_of_integral_laplacian_smul_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ω : Opens ℂ} {c : ℂ}
    {ρ R : ℝ} (hρR : ρ < R) (hRΩ : closedBall c R ⊆ Ω) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    ∃ C : ℝ≥0, ∀ {ξ f g : ℂ → V}, LocallyIntegrableOn ξ Ω → MemLpLoc r Ω f → MemLpLoc r Ω g →
      (∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • ξ z =
        -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z)) →
      ∃ ξ₀ v : ℂ → V, MemLpLoc r univ ξ₀ ∧
        (∀ φ : 𝓓(⟨ball c R, isOpen_ball⟩, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • ξ₀ z =
          -∫ z, (fderiv ℝ (φ : ℂ → ℝ) z 1 • f z + fderiv ℝ (φ : ℂ → ℝ) z I • g z)) ∧
        HarmonicOnNhd v (ball c R) ∧ ξ =ᵐ[volume.restrict (ball c R)] ξ₀ + v ∧
        ∀ x ∈ closedBall c ρ,
          ‖v x‖ ≤ C * ∫ z in ball c R, ‖ξ z - ξ₀ z‖ ∧
            ‖fderiv ℝ v x‖ ≤ C * ∫ z in ball c R, ‖ξ z - ξ₀ z‖ := by
  let B : Opens ℂ := ⟨ball c R, isOpen_ball⟩
  have hBc : IsCompact (closure (B : Set ℂ)) :=
    (isCompact_closedBall c R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hBΩ : closure (B : Set ℂ) ⊆ Ω := closure_ball_subset_closedBall.trans hRΩ
  obtain ⟨C, hC⟩ :=
    WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq_norm_and_norm_fderiv_le_integral_norm (F := V)
      (μ := volume) (Ω := B) c hρR subset_rfl
  refine ⟨C, fun {ξ f g} hξ hf hg hdiv ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, hid, hwh, -⟩ :=
    exists_memLpLoc_weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq hBc hBΩ hr hξ hf hg hdiv
  have hint : IntegrableOn (ξ - ξ₀) (ball c R) :=
    ((hξ.integrableOn_compact_subset hRΩ (isCompact_closedBall c R)).mono_set
      ball_subset_closedBall).sub
      (((hξ₀.locallyIntegrableOn hr isClosed_univ.isLocallyClosed).integrableOn_compact_subset
        (subset_univ _) (isCompact_closedBall c R)).mono_set ball_subset_closedBall)
  obtain ⟨v, hv, hξv, hN⟩ := hC hwh hint
  exact ⟨ξ₀, v, hξ₀, hid, hv, hξv.mono fun _ ↦ eq_add_of_sub_eq', hN⟩

/-- *Check: the factor $`\tfrac12` is needed.* Without it, $`\operatorname{Re}(T(h))` does not solve
the divergence-form equation
$`\Delta u = \partial_s (\operatorname{Re}(h)) + \partial_t (\operatorname{Im}(h))`: by
{name}`TauCeti.integral_laplacian_smul_re_cauchyTransform` it solves the same equation with
right-hand side doubled, and the two differ for $`h = \partial_s\varphi` with $`\varphi` a bump
function. -/
theorem exists_integral_laplacian_smul_re_cauchyTransform_ne :
    ∃ (h : ℂ → ℂ) (φ : ℂ → ℝ), Integrable h ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
      ∫ w, Δ φ w • (cauchyTransform h w).re ≠
        -∫ z, (fderiv ℝ φ z 1 • (h z).re + fderiv ℝ φ z I • (h z).im) := by
  let β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set φ : ℂ → ℝ := ⇑β
  have hφ : ContDiff ℝ ∞ φ := β.contDiff
  have hc : HasCompactSupport φ := β.hasCompactSupport
  have hd : Continuous (fderiv ℝ φ · 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fderiv ℝ φ · 1) := hc.fderiv_apply ℝ 1
  let h : ℂ → ℂ := fun z ↦ (fderiv ℝ φ z 1 : ℂ)
  have hh : Integrable h :=
    (continuous_ofReal.comp hd).integrable_of_hasCompactSupport (hdc.comp_left ofReal_zero)
  refine ⟨h, φ, hh, hc, hφ, ?_⟩
  rw [integral_laplacian_smul_re_cauchyTransform hh hc (hφ.of_le (by simp))]
  simp only [h, ofReal_re, ofReal_im, mul_zero, add_zero, smul_eq_mul]
  obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ φ x 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ φ t) (fderiv ℝ φ t 1) t := by
      simpa only [id_eq, ofReal_one, Function.comp_def] using
        ((hφ.differentiable (by simp)) (t : ℂ)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_id t).ofReal_comp
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ by rw [(hderiv t).deriv, hcon])
    have h0 : φ ((0 : ℝ) : ℂ) = 1 := β.one_of_mem_closedBall (by simp [β])
    have h3 : φ ((3 : ℝ) : ℂ) = 0 := β.zero_of_le_dist (by norm_num [β])
    have := hconst 0 3
    rw [h0, h3] at this
    exact one_ne_zero this
  have hpos : 0 < ∫ z, fderiv ℝ φ z 1 * fderiv ℝ φ z 1 :=
    (hd.mul hd).integral_pos_of_hasCompactSupport_nonneg_ne_zero hdc.mul_left
      (fun z ↦ mul_self_nonneg (fderiv ℝ φ z 1)) (mul_self_ne_zero.2 hx)
  linarith

end TauCeti
