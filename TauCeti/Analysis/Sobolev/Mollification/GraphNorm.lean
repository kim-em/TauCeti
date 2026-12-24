/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth approximation in the graph norms of constant-coefficient operators

Let $`E` be a finite-dimensional real normed space with an additive Haar measure $`\mu`, and let
$`X, Y` be real Banach spaces. A constant-coefficient differential operator from $`X`-valued to
$`Y`-valued functions is a finite sum $`A u = \sum_j c_j (D^{n_j} u (v_j))` of iterated directional
derivatives $`D^{nj} u (v_j)`, each followed by a continuous linear map $`c_j` from $`X` to $`Y`
(over $`\mathbb{R}`). Scalar coefficients are the case $`c_j = a_j \cdot id`, and operator
coefficients allow systems. For a locally integrable $`f`, a function $`g` is $`A f` in the sense of
distributions when, for every smooth compactly supported real test function $`\varphi`,

  $`\int \varphi \cdot g = \sum_j (-1)^{n_j} c_j\left(\int D^{n_j} \varphi (v_j) \cdot f\right)`.

The main theorem
({forward}`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph`) says that for
$`1 \le p < \infty` every $`f \in L^p(E; X)` is the $`L^p` limit of smooth compactly supported
functions $`u_k` such that $`A u_k \to A f` in $`L^p` for *every* such operator $`A` for which the
distribution $`A f` lies in $`L^p`. No intermediate derivative of $`f` needs to exist, and the
sequence does not depend on $`A`: approximating in the graph norm of a family of operators, such as
all partial derivatives through order $`k`, is a special case.

The scalar form
({forward}`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul`) treats a
family of operators $`A_i u = \sum_j c_{ij} \cdot D^{n_j} u (v_j)` with coefficients in
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, tested against $`\mathbb{k}`-valued functions.

The proof mollifies, then cuts off. Mollification commutes with constant-coefficient operators in
the distributional sense
({forward}`MeasureTheory.LocallyIntegrable.sum_iteratedFDeriv_convolution_eq_convolution`): pairing
the distributional identity with the test function $`y \mapsto \rho (x - y)` gives
$`A (\rho \star f) = \rho \star A f`. The mollification $`\rho \star f` is smooth with every
derivative in $`L^p` ({name}`HasCompactSupport.memLp_iteratedFDeriv_convolution_left`), so a
diagonal choice of expanding cutoffs approximates the mollifications in every derivative
({name}`TauCeti.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub`), and this
serves all operators at once.

## Main declarations

* {forward}`MeasureTheory.LocallyIntegrable.sum_iteratedFDeriv_convolution_eq_convolution`:
  mollification commutes with a constant-coefficient operator applied in the sense of distributions.
* {forward}`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph`: simultaneous
  smooth compactly supported approximation in the graph norms of all constant-coefficient operators.
* {forward}`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul`: the same
  for a family of operators with scalar coefficients.

## References

* L. C. Evans, _Partial Differential Equations_, §5.3 (approximation by mollification and cutoff,
  for scalar Sobolev functions).
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff ENNReal Topology

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace MeasureTheory.LocallyIntegrable

/-- *Mollification commutes with constant-coefficient operators.* Let {lean}`f` be locally
integrable and let $`g = \sum_j c_j (D^{n_j} f (v_j))` in the sense of distributions:
$`\int \varphi \cdot g = \sum_j (-1)^{n_j} c_j\left(\int D^{n_j} \varphi (v_j) \cdot f\right)` for
every smooth compactly supported real $`\varphi`. Then for every smooth compactly supported real
{lean}`ρ` the classical derivatives of $`\rho \star f` satisfy
$`\sum_j c_j (D^{n_j} (\rho \star f)(x)(v_j)) = (\rho \star g)(x)` at every point {lean}`x`. -/
theorem sum_iteratedFDeriv_convolution_eq_convolution {N : ℕ} {n : Fin N → ℕ}
    {v : (j : Fin N) → Fin (n j) → E} {c : Fin N → X →L[ℝ] Y} {f : E → X} {g : E → Y}
    (hf : LocallyIntegrable f μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ =
        ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ))
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : E) :
    ∑ j, c j (iteratedFDeriv ℝ (n j) (ρ ⋆[lsmul ℝ ℝ, μ] f) x (v j)) =
      (ρ ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hψ : ContDiff ℝ ∞ fun y => ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun y => ρ (x - y) :=
    hρc.comp_homeomorph (Homeomorph.subLeft x)
  rw [convolution_lsmul_swap, hw _ hψ hψc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hρc.iteratedFDeriv_convolution_left_apply _ hρ hf (by exact_mod_cast le_top),
    convolution_lsmul_swap]
  simp only [TauCeti.iteratedFDeriv_comp_const_sub, smul_apply, smul_eq_mul, mul_smul,
    integral_smul, map_smul]
  rw [smul_smul, ← mul_pow]
  norm_num

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.MemLp

/-- If the derivatives of $`u(k)` approach those of the mollifications $`\rho_k \star f` in $`L^p`,
for mollifiers $`\rho_k` of shrinking support, then $`A(u(k)) \to g` in $`L^p` for every
constant-coefficient operator $`A` with $`A f = g \in L^p` in the sense of distributions. -/
private theorem tendsto_eLpNorm_sum_iteratedFDeriv_sub [CompleteSpace Y] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E → X} (hf : LocallyIntegrable f μ)
    {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0)) {u : ℕ → E → X}
    (herr : ∀ i, Tendsto (fun k ↦ eLpNorm (iteratedFDeriv ℝ i (u k) -
      iteratedFDeriv ℝ i ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f)) p μ) atTop (𝓝 0))
    {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E) (c : Fin N → X →L[ℝ] Y)
    {g : E → Y} (hg : MemLp g p μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ =
        ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ)) :
    Tendsto (fun k => eLpNorm
      ((fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g) p μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  set F : ℕ → E → X := fun k ↦ (φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f
  -- `L j` evaluates a multilinear map at `v j` and then applies `c j`.
  let L : (j : Fin N) → ContinuousMultilinearMap ℝ (fun _ : Fin (n j) => E) X →L[ℝ] Y :=
    fun j ↦ (c j).comp (ContinuousMultilinearMap.apply ℝ _ X (v j))
  -- Split `A (u k) - g` into the cutoff errors and the mollification error `ρₖ ⋆ g - g`.
  have hsplit (k : ℕ) : (fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g =
      ∑ j, (fun x => L j ((iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) x)) +
        ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [← hf.sum_iteratedFDeriv_convolution_eq_convolution hw
      (φ k).contDiff_normed (φ k).hasCompactSupport_normed x]
    simp only [L, coe_comp, Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      map_sub, Finset.sum_sub_distrib]
    abel
  have hL (j : Fin N) (k : ℕ) :
      eLpNorm (fun x => L j ((iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) x))
        p μ ≤ ‖L j‖ₑ *
          eLpNorm (iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) p μ :=
    (L j).eLpNorm_comp_le
  have hlim : Tendsto (fun k ↦ ∑ j, ‖L j‖ₑ *
      eLpNorm (iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) p μ +
        eLpNorm ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) p μ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum _ fun j _ ↦
      ENNReal.Tendsto.const_mul (herr (n j)) (.inr eNorm_ne_top)).add
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun k ↦ ?_
  rw [hsplit]
  exact (eLpNorm_add_le hp1).trans (add_le_add_left ((eLpNorm_sum_le hp1).trans
    (Finset.sum_le_sum fun j _ ↦ hL j k)) _)

/-- *Smooth approximation in the graph norms of constant-coefficient operators.* Let
$`1 \le p < \infty` and $`f \in L^p(E; X)`. There are smooth compactly supported $`u_k` with
$`u_k \to f` in $`L^p` such that, for every constant-coefficient operator
$`A u = \sum_j c_j (D^{n_j} u (v_j))` and every $`g \in L^p(E; Y)` that equals $`A f` in the sense
of distributions,
$`\int \varphi \cdot g = \sum_j (-1)^{n_j} c_j\left(\int D^{n_j} \varphi (v_j) \cdot f\right)` for
all smooth compactly supported real $`\varphi`, also $`A u_k \to g` in $`L^p`. The sequence does not
depend on the operator. -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_graph [CompleteSpace X] [CompleteSpace Y]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E → X} (hf : MemLp f p μ) :
    ∃ u : ℕ → E → X, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) p μ) atTop (𝓝 0) ∧
      ∀ {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E) (c : Fin N → X →L[ℝ] Y)
        {g : E → Y}, MemLp g p μ →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, φ x • g x ∂μ =
            ∑ j, (-1 : ℝ) ^ n j • c j (∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ)) →
        Tendsto (fun k => eLpNorm
          ((fun x => ∑ j, c j (iteratedFDeriv ℝ (n j) (u k) x (v j))) - g) p μ) atTop (𝓝 0) := by
  -- Mollify with bumps of radius `1 / (k + 1)`, then cut off diagonally.
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfl : LocallyIntegrable f μ := hf.locallyIntegrable hp1
  obtain ⟨u, hu, herr⟩ :=
    TauCeti.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_iteratedFDeriv_sub hp
    (f := fun k ↦ (φ k).normed μ ⋆[lsmul ℝ ℝ, μ] f)
    (fun k ↦ (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ k).contDiff_normed hfl)
    (fun k i ↦ (φ k).hasCompactSupport_normed.memLp_iteratedFDeriv_convolution_left _
      (φ k).contDiff_normed (by exact_mod_cast le_top) hp1 hf)
  refine ⟨u, hu, ?_, fun n v c g hg hw ↦
    tendsto_eLpNorm_sum_iteratedFDeriv_sub hp1 hp hfl hφ herr n v c hg hw⟩
  -- Convergence in `Lᵖ` is the case of the identity operator.
  simpa using tendsto_eLpNorm_sum_iteratedFDeriv_sub hp1 hp hfl hφ herr
    (N := 1) (fun _ ↦ 0) (fun _ ↦ isEmptyElim) (fun _ ↦ ContinuousLinearMap.id ℝ X) hf
    (fun ψ _ _ ↦ by simp)

/-- *Smooth approximation in the graph norms of scalar constant-coefficient operators.* Let
$`1 \le p < \infty`, let {lean}`X` be a Banach space over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}` and $`f \in L^p(E; X)`. Consider a family of operators
$`A_i u = \sum_j c_{ij} \cdot D^{n_j} u (v_j)` with scalar coefficients $`c_{ij} \in \mathbb{k}`,
and suppose each $`A_i f` is a function $`g_i \in L^p` in the sense of distributions against
{lean}`𝕜`-valued tests:
$`\int \varphi \cdot g_i = \int \left(\sum_j (-1)^{n_j} c_{ij} D^{n_j} \varphi (v_j)\right) \cdot f`
for every smooth compactly supported $`\varphi : E \to \mathbb{k}`. Then there are smooth compactly
supported $`u_k` with $`u_k \to f` and $`A_i u_k \to g_i` in $`L^p` for every $`i`. -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_graph_smul {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {ι : Type*} {N : ℕ} (n : Fin N → ℕ) (v : (j : Fin N) → Fin (n j) → E)
    (c : ι → Fin N → 𝕜) {f : E → X} {g : ι → E → X} (hf : MemLp f p μ)
    (hg : ∀ i, MemLp (g i) p μ)
    (hw : ∀ i (φ : E → 𝕜), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g i x ∂μ =
        ∫ x, (∑ j, (-1) ^ n j * c i j * iteratedFDeriv ℝ (n j) φ x (v j)) • f x ∂μ) :
    ∃ u : ℕ → E → X, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) p μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm
        ((fun x => ∑ j, c i j • iteratedFDeriv ℝ (n j) (u k) x (v j)) - g i) p μ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hlim, hA⟩ := hf.exists_seq_contDiff_hasCompactSupport_tendsto_graph (Y := X) hp1 hp
  refine ⟨u, hu, hlim, fun i ↦ ?_⟩
  -- Apply the operator form with the coefficients `cᵢⱼ • id`, testing only real `ψ`.
  refine (hA n v (fun j ↦ lsmul ℝ 𝕜 (c i j)) (hg i) fun ψ hψ hψc ↦ ?_).congr fun k ↦ by
    simp only [lsmul_apply]
  have hD (m : ℕ) (w : Fin m → E) (x : E) :
      iteratedFDeriv ℝ m (fun y ↦ (ψ y : 𝕜)) x w = (iteratedFDeriv ℝ m ψ x w : 𝕜) := by
    have h := congr($((RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left
      (hψ.contDiffAt (x := x)) (i := m) (by exact_mod_cast le_top)) w)
    simpa [Function.comp_def, RCLike.ofRealCLM_apply] using h
  have hint (j : Fin N) : Integrable (fun x ↦ iteratedFDeriv ℝ (n j) ψ x (v j) • f x) μ :=
    (hf.locallyIntegrable hp1).integrable_smul_left_of_hasCompactSupport
      (hψ.continuous_iteratedFDeriv_apply (by exact_mod_cast le_top) (v j))
      (hψc.iteratedFDeriv_apply (v j))
  have h := hw i (fun y ↦ (ψ y : 𝕜)) ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hψ)
    (hψc.comp_left RCLike.ofReal_zero)
  simp only [hD] at h
  calc ∫ x, ψ x • g i x ∂μ = ∫ x, (ψ x : 𝕜) • g i x ∂μ := by
        simp_rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    _ = ∫ x, ∑ j, ((-1) ^ n j * c i j) • (iteratedFDeriv ℝ (n j) ψ x (v j) • f x) ∂μ := by
        simp_rw [h, Finset.sum_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    _ = ∑ j, ((-1) ^ n j * c i j) • ∫ x, iteratedFDeriv ℝ (n j) ψ x (v j) • f x ∂μ := by
        rw [integral_finsetSum _ fun j _ ↦ ?_]
        · simp_rw [integral_smul]
        · exact (hint j).smul _
    _ = _ := by
        simp [lsmul_apply, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) ((-1 : ℝ) ^ _)]

end MeasureTheory.MemLp
