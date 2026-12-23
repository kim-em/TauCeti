/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Power singularities in the Hölder–Zygmund spaces of negative order

Let $`\varphi` be a smooth bump function on a real inner product space $`E` of finite dimension
$`n`, with inhomogeneous Littlewood–Paley blocks $`\Delta_j`, and let $`0 \le a < n`. A function
$`u` with a power singularity of order $`a`,

$`\|u x\| \le C \|x\|^{-a}` almost everywhere,

lies in the Hölder–Zygmund space $`\mathcal{C}^{-a} = B^{-a}_{\infty,\infty}` as soon as it lies in
some $`L^p`, with $`\|u\|_{\mathcal{C}^{-a}} \le K C` for a constant $`K` depending only on
$`\varphi` and $`a` ({forward}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_norm_le_rpow`).
The function $`\|x\|^{-a}` cut off at infinity is the model case. The exponent $`-a` is the one
dictated by scaling: the power is homogeneous of degree $`-a`, and the block $`\Delta_j` sees it at
the scale $`2^{-j}`.

The argument needs no cancellation. The block $`\Delta_j u` is the convolution of $`u` with the
kernel $`\mathcal{F}^- \psi_j`
({name}`TemperedDistribution.ae_eq_convolution_of_littlewoodPaleyBlock_eq`), so
$`\|\Delta_j u(x)\| \le C \int \|x - t\|^{-a} \|\mathcal{F}^- \psi_j(t)\| \, dt`. Since
$`\mathcal{F}^- \psi_{j+1}` is the dilate $`2^{jn} \mathcal{F}^- \psi_1 (2^j \cdot)`
({name}`ContDiffBump.fourierInv_inhomogeneousLittlewoodPaley_succ_apply`), the change of variables
$`t \mapsto 2^j t` turns this potential into $`2^{ja}` times a potential of $`\mathcal{F}^- \psi_1`,
and the potential of a bounded integrable kernel against $`\|x - t\|^{-a}` is bounded uniformly in
the pole $`x` ({name}`TauCeti.integrable_norm_sub_rpow_mul_norm_and_integral_le`). So
$`2^{-ja} \|\Delta_j u\|_{\infty} \le K C` for every $`j`.

## Products of negative regularity

The product theorem $`\mathcal{C}^{\alpha} \times \mathcal{C}^{\beta} \to \mathcal{C}^{\alpha}`,
$`\alpha < 0 < \beta`, needs $`\alpha + \beta > 0`. At $`\alpha + \beta = -n` the pointwise product
of two functions of these classes need not be locally integrable. With $`n = 1`, the function
$`|x|^{-1/2}` cut off at infinity lies in $`\mathcal{C}^{-1/2}`, while its square $`|x|^{-1}` is not
integrable on any neighbourhood of the origin, so the pointwise product does not define a
distribution by integration. In every dimension the function $`\|x\|^{-n/2}` cut off outside the
unit ball lies in $`\mathcal{C}^{-n/2}` and its square $`\|x\|^{-n}` is not locally integrable
({forward}`TauCeti.BesovSpace.exists_memBesov_and_not_locallyIntegrable_mul_self`).

## Main declarations

* {forward}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_norm_le_rpow`: an $`L^p` function
  bounded by $`C \|x\|^{-a}` is an element of $`\mathcal{C}^{-a}` of norm at most $`K C`.
* {forward}`MeasureTheory.Lp.memBesov_of_norm_le_rpow`: the same as a membership statement, which
  holds for every $`a \ge 0`.
* {forward}`TauCeti.BesovSpace.exists_memBesov_and_not_locallyIntegrable_mul_self`: $`\|x\|^{-n/2}`
  cut off outside the unit ball lies in $`\mathcal{C}^{-n/2}`, and its square is not locally
  integrable.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.7
  and 2.8.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Module
open scoped ENNReal SchwartzMap Convolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

/-- Each dyadic kernel $`\mathcal{F}^- \psi_j` is a Schwartz function, hence integrable and bounded,
so for $`0 \le a < n` its potentials $`\int \|x - t\|^{-a} \|\mathcal{F}^- \psi_j(t)\| \, dt` are
bounded uniformly in the pole $`x`. -/
private theorem exists_forall_integrable_and_integral_norm_sub_rpow_mul_norm_fourierInv_le
    (φ : ContDiffBump (0 : E)) {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < finrank ℝ E) (j : ℕ) :
    ∃ M : ℝ, ∀ x : E,
      Integrable (fun t ↦ ‖x - t‖ ^ (-a) *
        ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) t‖) ∧
      ∫ t, ‖x - t‖ ^ (-a) * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) t‖ ≤ M := by
  set κ : 𝓢(E, ℂ) := 𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)
  have hκ : (κ : E → ℂ) = 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
    φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz j
  obtain ⟨A, hA⟩ := κ.decay 0 0
  have hA' : ∀ᵐ t ∂(volume : Measure E), ‖κ t‖ ≤ A := ae_of_all _ fun t ↦ by simpa using hA.2 t
  exact ⟨_, fun x ↦ hκ ▸ TauCeti.integrable_norm_sub_rpow_mul_norm_and_integral_le
    κ.integrable hA' (neg_nonpos.2 ha₀) (neg_lt_neg ha) x⟩

/-- *The potentials of the dyadic kernels against a power singularity.* For $`0 \le a < n`, the
dimension, there is $`M` such that for every $`j` and every pole $`x` the function
$`t \mapsto \|x - t\|^{-a} \|\mathcal{F}^- \psi_j t\|` is integrable with integral at most
$`2^{ja} M`. -/
private theorem exists_integrable_and_integral_norm_sub_rpow_mul_norm_fourierInv_le
    (φ : ContDiffBump (0 : E)) {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < finrank ℝ E) :
    ∃ M : ℝ, ∀ (j : ℕ) (x : E),
      Integrable (fun t ↦ ‖x - t‖ ^ (-a) *
        ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) t‖) ∧
      ∫ t, ‖x - t‖ ^ (-a) * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) t‖ ≤
        2 ^ (a * j) * M := by
  set K : ℕ → E → ℂ := fun j ↦ 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
  have hK := exists_forall_integrable_and_integral_norm_sub_rpow_mul_norm_fourierInv_le φ ha₀ ha
  obtain ⟨M₀, hM₀⟩ := hK 0
  obtain ⟨M₁, hM₁⟩ := hK 1
  refine ⟨max M₀ M₁, fun j x ↦ ?_⟩
  rcases j with _ | j
  · obtain ⟨hi, hb⟩ := hM₀ x
    refine ⟨hi, hb.trans ?_⟩
    rw [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
    exact le_max_left _ _
  -- The kernel of index `j + 1` is the dilate by `c = 2^j` of the kernel of index `1`. The change
  -- of variables `t ↦ c t` turns its potential at `x` into `c^a` times the potential of the
  -- kernel of index `1` at `c x`.
  set c : ℝ := 2 ^ j with hcdef
  have hc : 0 < c := by positivity
  set g : E → ℝ := fun y ↦ ‖c • x - y‖ ^ (-a) * ‖K 1 y‖
  have heq : (fun t ↦ ‖x - t‖ ^ (-a) * ‖K (j + 1) t‖) =
      fun t ↦ c ^ a * c ^ finrank ℝ E * g (c • t) := by
    funext t
    have hca : c ^ a ≠ 0 := (Real.rpow_pos_of_pos hc a).ne'
    simp only [K, g]
    rw [φ.fourierInv_inhomogeneousLittlewoodPaley_succ_apply, ← hcdef]
    simp only [norm_smul, ← smul_sub, Real.norm_of_nonneg hc.le, norm_pow,
      Real.mul_rpow hc.le (norm_nonneg _), Real.rpow_neg hc.le]
    field_simp
  obtain ⟨hg, hgM⟩ := hM₁ (c • x)
  have hgc : 0 ≤ ∫ y, g y := integral_nonneg fun y ↦ by positivity
  have hpow : c ^ a = 2 ^ (a * j) := by
    rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  -- The Jacobian `|c ^ n|⁻¹` of `t ↦ c t` cancels the factor `c ^ n` of the dilated kernel.
  have hint : ∫ t, c ^ a * c ^ finrank ℝ E * g (c • t) = c ^ a * ∫ y, g y := by
    rw [integral_const_mul, Measure.integral_comp_smul]
    simp only [smul_eq_mul, abs_inv, abs_pow, abs_of_pos hc]
    field_simp
  refine ⟨heq ▸ (hg.comp_smul hc.ne').const_mul _, ?_⟩
  rw [heq, hint, hpow]
  calc (2 : ℝ) ^ (a * j) * ∫ y, g y ≤ 2 ^ (a * j) * max M₀ M₁ := by
        gcongr; exact hgM.trans (le_max_right _ _)
    _ ≤ 2 ^ (a * (j + 1 : ℕ)) * max M₀ M₁ := by
        gcongr
        · exact hgc.trans (hgM.trans (le_max_right _ _))
        · exact one_le_two
        · nlinarith

/-- *Functions with a power singularity lie in $`\mathcal{C}^{-a}`.* Let $`0 \le a < n`, the
dimension. There is $`K`, depending only on {lean}`φ` and {lean}`a`, such that every $`u \in L^p`,
$`1 \le p \le \infty`, with $`\|u x\| \le C \|x\|^{-a}` almost everywhere is an element of the
Hölder–Zygmund space $`\mathcal{C}^{-a} = B^{-a}_{\infty,\infty}` of norm at most $`K C`. -/
theorem exists_toDistr_eq_and_norm_le_of_norm_le_rpow (φ : ContDiffBump (0 : E)) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < finrank ℝ E) :
    ∃ K : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Lp F p (volume : Measure E)) {C : ℝ},
      (∀ᵐ x ∂volume, ‖u x‖ ≤ C * ‖x‖ ^ (-a)) →
        ∃ v : BesovSpace F φ (-a) ∞ ∞, v.toDistr = u ∧ ‖v‖ ≤ K * C := by
  obtain ⟨M, hM⟩ :=
    exists_integrable_and_integral_norm_sub_rpow_mul_norm_fourierInv_le φ ha₀ ha
  have hM₀ : 0 ≤ M := by
    have h := (integral_nonneg fun t ↦ by positivity).trans (hM 0 0).2
    simpa using h
  refine ⟨M, fun {p} _ u C hu ↦ ?_⟩
  -- The bound forces `0 ≤ C`: the space is nontrivial since `0 ≤ a < n`, so the bound holds at
  -- some `x ≠ 0`, where `‖x‖ ^ (-a) > 0`.
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by exact_mod_cast ha₀.trans_lt ha)
  obtain ⟨x, hx, hx0⟩ := (hu.and (compl_mem_ae_iff.2 (measure_singleton (0 : E)))).exists
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos
    (norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hx0)) _)).1 ((norm_nonneg _).trans hx)
  obtain ⟨_, hblock⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  choose g hg using fun j ↦ (hblock j u).imp fun _ h ↦ h.1
  -- Each block is the convolution of `u` with the kernel of the block, which is bounded by `C`
  -- times the potential of the kernel against `‖·‖ ^ (-a)`.
  have hbound (j : ℕ) : ∀ᵐ x ∂volume, ‖g j x‖ ≤ 2 ^ (a * j) * (M * C) := by
    filter_upwards [TemperedDistribution.ae_eq_convolution_of_littlewoodPaleyBlock_eq φ j (hg j)]
      with x hx
    obtain ⟨hint, hle⟩ := hM j x
    rw [hx, convolution_def]
    refine (norm_integral_le_of_norm_le (hint.const_mul C) ?_).trans ?_
    · filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae hu]
        with t ht
      rw [ContinuousLinearMap.lsmul_apply, norm_smul]
      calc _ ≤ _ * (C * ‖x - t‖ ^ (-a)) := by gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
      calc C * _ ≤ C * (2 ^ (a * j) * M) := by gcongr
        _ = _ := by ring
  -- So each block is a bounded function, an element of `L^∞`.
  have hmem (j : ℕ) : MemLp (g j) ∞ volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) _ (hbound j)
  set w : ℕ → Lp F ∞ (volume : Measure E) := fun j ↦ (hmem j).toLp _
  have hw (j : ℕ) : TemperedDistribution.littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) = w j := by
    rw [hg j]
    exact Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 (hmem j).coeFn_toLp.symm
  have hwn (j : ℕ) : (2 : ℝ) ^ (-a * j) * ‖w j‖ ≤ M * C := by
    have hn : ‖w j‖ ≤ 2 ^ (a * j) * (M * C) :=
      Lp.norm_le_of_ae_bound_top (by positivity) <| by
        filter_upwards [(hmem j).coeFn_toLp, hbound j] with x hx hb
        rwa [hx]
    calc (2 : ℝ) ^ (-a * j) * ‖w j‖ ≤ 2 ^ (-a * j) * (2 ^ (a * j) * (M * C)) := by gcongr
      _ = M * C := by
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        simp
  exact exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le w hw hwn

end TauCeti.BesovSpace

/-- *Functions with a power singularity lie in $`\mathcal{C}^{-a}`.* Let $`0 \le a`. An $`L^p`
function {lean}`u`, $`1 \le p \le \infty`, with $`\|u x\| \le C \|x\|^{-a}` almost everywhere lies
in the Hölder–Zygmund space $`\mathcal{C}^{-a} = B^{-a}_{\infty,\infty}`. For {lean}`a` at least the
dimension $`n` the bound is not needed, since
$`L^p \subseteq B^{-n/p}_{\infty,\infty} \subseteq \mathcal{C}^{-a}`. -/
theorem MeasureTheory.Lp.memBesov_of_norm_le_rpow (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : Lp F p (volume : Measure E)) {a C : ℝ} (ha₀ : 0 ≤ a)
    (hu : ∀ᵐ x ∂volume, ‖u x‖ ≤ C * ‖x‖ ^ (-a)) :
    (u : 𝓢'(E, F)).MemBesov φ (-a) ∞ ∞ := by
  rcases lt_or_ge a (finrank ℝ E) with ha | ha
  · obtain ⟨K, hK⟩ :=
      TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_norm_le_rpow (F := F) φ ha₀ ha
    obtain ⟨v, hv, -⟩ := hK u hu
    exact hv ▸ v.memBesov_toDistr
  -- For `a ≥ n`, `Lᵖ ⊆ B^0_{p,∞} ⊆ B^{-n/p}_{∞,∞}` by Bernstein's inequality.
  refine ((Lp.memBesov u φ).mono_exponent le_top).mono ?_ le_rfl
  have hp : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  simp only [ENNReal.toReal_top, inv_zero, sub_zero, zero_sub, neg_le_neg_iff]
  calc (finrank ℝ E : ℝ) * p.toReal⁻¹ ≤ finrank ℝ E * 1 := by gcongr
    _ ≤ a := by rwa [mul_one]

namespace TauCeti.BesovSpace

/-- *A square that is not locally integrable at total regularity $`-n`.* In dimension $`n \ge 1`,
the function $`\|x\|^{-n/2}` cut off outside the unit ball is an integrable function $`u` lying in
$`\mathcal{C}^{-n/2}`, whose pointwise square $`\|x\|^{-n}` is not locally integrable. So for
$`\alpha + \beta = -n` the pointwise product of elements of $`\mathcal{C}^{\alpha}` and
$`\mathcal{C}^{\beta}` need not be locally integrable. On the line this is
$`|x|^{-1/2} \in \mathcal{C}^{-1/2}`, with square $`|x|^{-1}`. -/
theorem exists_memBesov_and_not_locallyIntegrable_mul_self
    [Nontrivial E] (φ : ContDiffBump (0 : E)) :
    ∃ u : Lp ℂ 1 (volume : Measure E),
      u =ᵐ[volume]
          (ball (0 : E) 1).indicator (fun x ↦ ((‖x‖ ^ (-(finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ)) ∧
        (u : 𝓢'(E, ℂ)).MemBesov φ (-(finrank ℝ E / 2 : ℝ)) ∞ ∞ ∧
        ¬LocallyIntegrable (fun x ↦ u x * u x) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 1 ≤ n := Nat.one_le_cast.2 finrank_pos
  set f : E → ℂ := (ball (0 : E) 1).indicator fun x ↦ ((‖x‖ ^ (-(n / 2)) : ℝ) : ℂ)
  have hf : Integrable f := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    exact (TauCeti.integrableOn_norm_rpow_ball (by linarith)).ofReal
  set u : Lp ℂ 1 (volume : Measure E) := hf.toL1 f
  have hu : u =ᵐ[volume] f := hf.coeFn_toL1
  refine ⟨u, hu, ?_, fun hloc ↦ ?_⟩
  · refine Lp.memBesov_of_norm_le_rpow φ u (C := 1) (by positivity) ?_
    filter_upwards [hu] with x hx
    rw [hx, one_mul]
    by_cases h : x ∈ ball (0 : E) 1
    · simp only [f, Set.indicator_of_mem h]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp only [f, Set.indicator_of_notMem h, norm_zero]
      positivity
  -- On the unit ball the square of `u` is `‖x‖ ^ (-n)`, which is not integrable there.
  have hsq : ∀ᵐ x ∂volume.restrict (ball (0 : E) 1), ‖u x * u x‖ = ‖x‖ ^ (-n) := by
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_ball] with x hx hxb
    simp only [hx, f, Set.indicator_of_mem hxb]
    rw [← Complex.ofReal_mul, Complex.norm_real,
      ← Real.rpow_add' (norm_nonneg x) (by linarith), Real.norm_of_nonneg (by positivity)]
    ring_nf
  have hint : IntegrableOn (fun x ↦ ‖x‖ ^ (-n)) (ball (0 : E) 1) volume :=
    ((hloc.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall).norm.congr hsq
  have := (TauCeti.integrableOn_norm_rpow_ball_iff zero_lt_one).1 hint
  linarith

end TauCeti.BesovSpace
