/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.LittlewoodPaley
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.Torus.Projection
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Function.Lp.SquareFunction
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# The Littlewood–Paley square function theorem on the torus

Let $`\varphi` be a smooth bump function on $`\mathbb{R}^d` =
{forward_lean (ns := TauCeti.UnitAddTorus)}`EuclideanSpace ℝ d` and let $`\Delta_j` be the periodic
Littlewood–Paley blocks on $`L^2(\mathbb{T}^d)`, $`\mathbb{T}^d` =
{forward_lean (ns := TauCeti.UnitAddTorus)}`UnitAddTorus d`
({name}`TauCeti.UnitAddTorus.littlewoodPaleyBlock`): the Fourier multipliers
$`(\Delta_j f)^n = \psi_j(n) \hat{f}(n)` with the pieces $`\psi_j` of the inhomogeneous
Littlewood–Paley partition built from $`\varphi`. For $`1 < p < \infty` there is a constant $`C`,
depending on $`\varphi` and $`p`, such that for every $`f \in L^2(\mathbb{T}^d)`

$`\|(\sum_j |\Delta_j f|^2)^{1/2}\|_p \le C \|f\|_p` and
$`\|f\|_p \le C \|(\sum_j |\Delta_j f|^2)^{1/2}\|_p`

({forward}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le` and
{forward}`TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow`).
Neither side is assumed finite, so $`f \in L^p(\mathbb{T}^d)` exactly when its square function is.
This is the periodic counterpart of the Littlewood–Paley theorem on $`\mathbb{R}^d`
({name}`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`), and the $`L^2` case is
{name}`TauCeti.UnitAddTorus.exists_tsum_norm_sq_littlewoodPaleyBlock_le`.

For $`p < 2` a function in $`L^p(\mathbb{T}^d)` need not lie in $`L^2(\mathbb{T}^d)`, and its blocks
are those of its Fourier coefficients, the trigonometric polynomials $`\Delta_j f` =
{forward_lean (ns := TauCeti.UnitAddTorus)}`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp φ p j (mFourierCoeff f)`.
Both inequalities hold for every $`f \in L^p(\mathbb{T}^d)`, $`1 < p < \infty`
({forward}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
{forward}`TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`),
so the $`L^p` norm of the square function of $`f` is comparable to that of $`f`.

## The argument

The direct inequality is transferred from $`\mathbb{R}^d` rather than proved again by
Calderón–Zygmund theory on the torus.

* *Trigonometric polynomials.* Let $`f = \sum_{n \in s} \hat{f}(n) e_n` be a trigonometric
  polynomial. Its lift $`F(x) = \sum_{n \in s} \hat{f}(n) \mathbf{e}(\langle x, n \rangle)` to
  $`\mathbb{R}^d` is bounded but not in $`L^p(\mathbb{R}^d)`, so it is cut off to the cube
  $`(-2r, 2r]^d`. The Euclidean blocks are convolutions with the Schwartz kernels
  $`\mathcal{F}^- \psi_j`, which reproduce characters exactly:
  $`\mathcal{F}^- \psi_j \star \mathbf{e}(\langle \cdot, n \rangle) = \psi_j(n) \mathbf{e}(\langle \cdot, n \rangle)`.
  A point of the cube $`(-r, r]^d` is at distance at least $`r` from the outside of $`(-2r, 2r]^d`,
  so there the Euclidean blocks of the cut-off lift are the lifts of the periodic blocks
  $`\Delta_j f`, up to the tails $`\int_{\|z\| \ge r} |\mathcal{F}^- \psi_j|` of the kernels. The
  cube $`(-r, r]^d` covers the torus $`(2r)^d` times when $`r` is an integer, so the Euclidean
  inequality gives
  $`\|(\sum_{j < J} |\Delta_j f|^2)^{1/2}\|_p \le 2^{d/p} C \|f\|_p + \text{error}`, and for
  finitely many blocks the error vanishes as $`r \to \infty`.
* *All of $`L^2(\mathbb{T}^d)`.* The low-pass truncation $`\sum_{k \le N} \Delta_k f` is a
  trigonometric polynomial with the same blocks $`\Delta_j`, $`j < J`, once $`N` is large, and it is
  bounded on $`L^p` uniformly in $`N`
  ({name}`TauCeti.UnitAddTorus.eLpNorm_sum_littlewoodPaleyBlock_range_le`). Monotone convergence in
  $`J` gives the full square function.
* *The reverse inequality* follows from the direct one at the conjugate exponent by duality, as on
  $`\mathbb{R}^d` ({name}`TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`): the blocks are
  self-adjoint ({name}`TauCeti.UnitAddTorus.isSelfAdjoint_littlewoodPaleyBlock`) and the pieces
  whose indices differ by at least $`L` have disjoint supports, so
  $`\langle f, g \rangle = \sum_j \sum_{|k - j| < L} \langle \Delta_j f, \Delta_k g \rangle`, which
  Cauchy–Schwarz for the banded double sum and Hölder's inequality bound by a multiple of
  $`\|(\sum_j |\Delta_j f|^2)^{1/2}\|_p \|g\|_q`.
* *All of $`L^p(\mathbb{T}^d)`.* The functions of $`L^p(\mathbb{T}^d)` that also lie in
  $`L^2(\mathbb{T}^d)` are dense in $`L^p(\mathbb{T}^d)`
  ({name}`MeasureTheory.Lp.dense_setOf_memLp`). For $`f \in L^p(\mathbb{T}^d)` and such a $`g`, the
  truncated square function of $`f = g + (f - g)` is at most the square function of $`g` plus
  $`\sum_{j < J} |\Delta_j (f - g)|`, by Minkowski's inequality in $`\mathcal{l}^2`; each block is
  bounded on $`L^p(\mathbb{T}^d)`
  ({name}`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le`), so letting
  $`g \to f` gives the direct inequality for the truncations, and then for $`f`. The reverse
  inequality follows in the same way from $`g = f + (g - f)` and the direct inequality for $`g - f`.

As in {module}`TauCeti.Analysis.Fourier.Torus.LittlewoodPaley`, $`L^p(\mathbb{T}^d)` is taken for
the product of the Haar probability measures on the circle factors.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le`: the
  square function is bounded on $`L^p(\mathbb{T}^d)`, $`1 < p < \infty`.
* {forward}`TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow`:
  the reverse inequality.
* {forward}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
  {forward}`TauCeti.UnitAddTorus.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`:
  both inequalities for every $`f \in L^p(\mathbb{T}^d)`.

## References

* E. M. Stein and G. Weiss, _Introduction to Fourier Analysis on Euclidean Spaces_, Princeton
  University Press, 1971, Chapter VII, Section 3 (the transference of multipliers from
  $`\mathbb{R}^d` to the torus).
* L. Grafakos, _Classical Fourier Analysis_, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 4.3 (multipliers on the torus and transference) and Section 6.1
  (Littlewood–Paley theory).
-/

public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped lp ENNReal NNReal FourierTransform SchwartzMap Real InnerProductSpace

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

open scoped TauCeti.UnitAddTorus.Haar

local notation "L²(" α ")" => Lp ℂ 2 (volume : Measure α)

/-! ### Integer cubes cover the torus evenly -/

/-- The cube $`(-r, r]^d` of {lean}`EuclideanSpace ℝ d`, in coordinates. -/
private def cube (r : ℝ) : Set (EuclideanSpace ℝ d) :=
  WithLp.ofLp ⁻¹' univ.pi fun _ ↦ Ioc (-r) r

omit [Fintype d] in
private theorem measurableSet_cube [Finite d] (r : ℝ) : MeasurableSet (cube (d := d) r) := by
  have := Fintype.ofFinite d
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- *The cube $`(-N, N]^d` covers the torus $`(2N)^d` times*: Lebesgue measure on it, pushed to the
torus, is $`(2N)^d` times the Haar probability measure. -/
private theorem map_proj_restrict_cube (N : ℕ) :
    (volume.restrict (cube (d := d) N)).map proj =
      ((2 * N : ℝ≥0) ^ Fintype.card d) • (volume : Measure (UnitAddTorus d)) := by
  have h1 : (volume.restrict (cube (d := d) N)).map WithLp.ofLp =
      (volume : Measure (d → ℝ)).restrict (univ.pi fun _ ↦ Ioc (-(N : ℝ)) N) :=
    ((PiLp.volume_preserving_ofLp d).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)).map_eq
  have h2 : ⇑(proj (d := d)) = (fun (y : d → ℝ) i ↦ (y i : UnitAddCircle)) ∘ WithLp.ofLp :=
    funext proj_eq_coe
  have h3 : Ioc (-(N : ℝ)) N = Ioc (-(N : ℝ)) (-(N : ℝ) + ((2 * N : ℕ) : ℝ)) := by
    push_cast
    ring_nf
  -- The volume on the torus is the product of the volumes on the circle factors, which the local
  -- instance makes the Haar probability measures.
  have hvol : (volume : Measure (UnitAddTorus d)) = Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
    volume_pi
  rw [h2, ← Measure.map_map (by fun_prop) (PiLp.continuous_ofLp 2 _).measurable, h1, h3, hvol]
  exact_mod_cast map_coe_restrict_pi_Ioc (fun _ ↦ -(N : ℝ)) (2 * N)

/-! ### Trigonometric polynomials and their lifts to $`\mathbb{R}^d` -/

/-- The lift to $`\mathbb{R}^d` of the trigonometric polynomial with coefficients {lean}`c` on
{lean}`s`: $`x \mapsto \sum_{n \in s} c(n) \mathbf{e}(\langle x, n \rangle)`. -/
private def lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) : ℂ :=
  ∑ n ∈ s, c n * 𝐞 ⟪x, latticePoint n⟫_ℝ

private theorem sum_mul_mFourier_proj (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ d) :
    ∑ n ∈ s, c n * mFourier n (proj x) = lift s c x := by
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (mFourier_proj n x)

private theorem continuous_lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Continuous (lift s c) := by
  unfold lift
  fun_prop

/-- The lift of a trigonometric polynomial is bounded by the sum of the norms of its
coefficients. -/
private theorem norm_lift_le (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) :
    ‖lift s c x‖ ≤ ∑ n ∈ s, ‖c n‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by simp)

/-- Convolution with the kernel $`\mathcal{F}^- \sigma` multiplies the coefficients of the lift of a
trigonometric polynomial by the values of {lean}`σ` at the lattice points. -/
private theorem integral_fourierInv_sub_mul_lift (σ : 𝓢(EuclideanSpace ℝ d, ℂ))
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : EuclideanSpace ℝ d) :
    ∫ y, 𝓕⁻ σ (x - y) * lift s c y = lift s (fun n ↦ σ (latticePoint n) * c n) x := by
  have hK : Integrable fun y ↦ 𝓕⁻ σ (x - y) := (𝓕⁻ σ).integrable.comp_sub_left x
  simp only [lift, Finset.mul_sum]
  rw [integral_finsetSum _ fun n _ ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [mul_left_comm _ (c n), integral_const_mul,
      SchwartzMap.integral_fourierInv_sub_mul_fourierChar]
    ring
  · exact hK.mul_bdd (g := fun y ↦ c n * (𝐞 ⟪y, latticePoint n⟫_ℝ : ℂ)) (c := ‖c n‖)
      (by fun_prop) (.of_forall fun y ↦ by simp)

/-! ### Cutting off the lift to a cube -/

/-- The cube $`(-r, r]^d` has volume $`(2r)^d`. -/
private theorem volume_cube (N : ℕ) :
    volume (cube (d := d) N) = ((2 * N : ℝ≥0) ^ Fintype.card d : ℝ≥0) := by
  have h := congrArg (fun μ : Measure (UnitAddTorus d) ↦ μ univ) (map_proj_restrict_cube (d := d) N)
  simp only [Measure.map_apply (map_continuous proj).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
    mul_one] at h
  exact h

/-- The $`L^p` norm on the cube $`(-N, N]^d` of a lifted function {lean}`g ∘ proj` is
$`((2N)^d)^{1/p}` times the $`L^p` norm of {lean}`g` on the torus. -/
private theorem eLpNorm_comp_proj_restrict_cube {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {g : UnitAddTorus d → ε} (hg : AEStronglyMeasurable g volume) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (N : ℕ) :
    eLpNorm (g ∘ proj) p (volume.restrict (cube N)) =
      (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm g p volume := by
  have hg' : AEStronglyMeasurable g ((volume.restrict (cube (d := d) N)).map proj) := by
    rw [map_proj_restrict_cube]
    exact hg.smul_measure _
  have hsmul : ((2 * N : ℝ≥0) ^ Fintype.card d • volume : Measure (UnitAddTorus d)) =
      (((2 * N : ℝ≥0) ^ Fintype.card d : ℝ≥0) : ℝ≥0∞) • volume := by
    ext s
    simp [ENNReal.smul_def]
  rw [← eLpNorm_map_measure hg' (map_continuous proj).measurable.aemeasurable,
    map_proj_restrict_cube, hsmul, eLpNorm_smul_measure_of_ne_top hp _ _ hg, smul_eq_mul,
    ENNReal.coe_pow]

/-- A point of $`(-r, r]^d` is at distance at least {lean}`r` from every point outside
$`(-2r, 2r]^d`. -/
private theorem le_norm_sub_of_mem_cube {r : ℝ} {x y : EuclideanSpace ℝ d} (hx : x ∈ cube r)
    (hy : y ∉ cube (2 * r)) : r ≤ ‖x - y‖ := by
  simp only [cube, mem_preimage, mem_univ_pi, mem_Ioc, not_forall] at hx hy
  obtain ⟨i, hi⟩ := hy
  have hxi := hx i
  have h : r ≤ |x i - y i| := by
    rcases not_and_or.1 hi with h | h
    · rw [not_lt] at h
      exact le_abs.2 (Or.inl (by linarith))
    · rw [not_le] at h
      exact le_abs.2 (Or.inr (by linarith))
  exact h.trans (by simpa using PiLp.norm_apply_le (x - y) i)

/-- *The cut-off error.* For $`x \in (-r, r]^d`, convolving a kernel {lean}`K` with a function
bounded by {lean}`M` and supported outside $`(-2r, 2r]^d` gives at most {lean}`M` times the tail
$`\int_{\|z\| \ge r} \|K\|` of the kernel. -/
private theorem enorm_integral_mul_indicator_compl_le {K g : EuclideanSpace ℝ d → ℂ}
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hg : ∀ y, ‖g y‖ₑ ≤ M) {r : ℝ}
    {x : EuclideanSpace ℝ d} (hx : x ∈ cube r) :
    ‖∫ y, K (x - y) * (cube (2 * r))ᶜ.indicator g y‖ₑ ≤
      M * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) z := by
  calc _ ≤ ∫⁻ y, ‖K (x - y) * (cube (2 * r))ᶜ.indicator g y‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, M * {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) (x - y) := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ cube (2 * r)
        · simp [hy]
        · have hxy : x - y ∈ {z : EuclideanSpace ℝ d | r ≤ ‖z‖} := le_norm_sub_of_mem_cube hx hy
          rw [indicator_of_mem (mem_compl hy), indicator_of_mem hxy, eNorm_mul, mul_comm]
          gcongr
          exact hg y
    _ = M * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖K z‖ₑ) z := by
        rw [lintegral_const_mul' _ _ hM, lintegral_sub_left_eq_self]

/-- The tail $`\int_{\|z\| \ge r} \|\mathcal{F}^- \sigma\|` of the kernel of a Schwartz symbol
{lean}`σ` tends to zero. -/
private theorem tendsto_lintegral_indicator_enorm_fourierInv (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z) atTop
      (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume) (f := fun _ ↦ 0)
    (F := fun (N : ℕ) z ↦ {z : EuclideanSpace ℝ d | (N : ℝ) ≤ ‖z‖}.indicator
      (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z) (fun z ↦ ‖𝓕⁻ σ z‖ₑ)
    (fun N ↦ (𝓕⁻ σ).continuous.measurable.eNorm.indicator
      (measurableSet_le measurable_const measurable_norm))
    (fun N ↦ .of_forall fun z ↦ indicator_le_self _ _ z)
    (𝓕⁻ σ).integrable.hasFiniteIntegral.ne
    (.of_forall fun z ↦ tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖z‖).mono fun N hN ↦
        (indicator_of_notMem (by simpa using hN) _).symm)
  simpa using h

/-- *Convolving the cut-off lift.* For $`x \in (-r, r]^d`, convolving the lift of a trigonometric
polynomial, cut off to $`(-2r, 2r]^d`, with the kernel $`\mathcal{F}^- \sigma` gives the lift with
coefficients multiplied by {lean}`σ`, up to $`M` times the tail of the kernel, where $`M` bounds the
coefficients' $`\mathcal{l}^1` norm. -/
private theorem enorm_lift_sub_integral_le (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) (s : Finset (d → ℤ))
    (c : (d → ℤ) → ℂ) {r : ℝ} {x : EuclideanSpace ℝ d} (hx : x ∈ cube r) :
    ‖lift s (fun n ↦ σ (latticePoint n) * c n) x -
        ∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r)).indicator (lift s c) y‖ₑ ≤
      (∑ n ∈ s, ‖c n‖ₑ) * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ σ z‖ₑ) z := by
  have hK : Integrable fun y ↦ 𝓕⁻ σ (x - y) := (𝓕⁻ σ).integrable.comp_sub_left x
  have hb : ∀ y, ‖lift s c y‖ ≤ ∑ n ∈ s, ‖c n‖ := norm_lift_le s c
  have hint : ∀ t : Set (EuclideanSpace ℝ d), MeasurableSet t →
      Integrable fun y ↦ 𝓕⁻ σ (x - y) * t.indicator (lift s c) y := fun t ht ↦
    hK.mul_bdd ((continuous_lift s c).aestronglyMeasurable.indicator ht)
      (.of_forall fun y ↦ (norm_indicator_le_norm_self _ _).trans (hb y))
  have hsplit : ∫ y, 𝓕⁻ σ (x - y) * lift s c y =
      (∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r)).indicator (lift s c) y) +
        ∫ y, 𝓕⁻ σ (x - y) * (cube (2 * r))ᶜ.indicator (lift s c) y := by
    rw [← integral_add (hint _ (measurableSet_cube _)) (hint _ (measurableSet_cube _).compl)]
    congr 1 with y
    rw [← mul_add, indicator_self_add_compl_apply]
  rw [← integral_fourierInv_sub_mul_lift, hsplit, add_sub_cancel_left]
  refine enorm_integral_mul_indicator_compl_le (ENNReal.sum_ne_top.2 fun n _ ↦ eNorm_ne_top)
    (fun y ↦ ?_) hx
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [eNorm_mul]
  simp

/-- *The square function on the cube.* Let $`\sigma_j` be Schwartz symbols. On $`(-r, r]^d`, the
square function of the lifts of the blocks $`\sum_{n \in s} \sigma_j(n) c n e_n`, $`j < J`, is at
most the square function of the $`L^2` multipliers $`T_{\sigma_j}` applied to the lift cut off to
$`(-2r, 2r]^d`, plus the square sum of the cut-off errors. -/
private theorem ae_sum_enorm_lift_sq_rpow_le (σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ))
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) {r : ℝ}
    (hu : MemLp ((cube (2 * r)).indicator (lift s c)) 2 volume) (J : ℕ) :
    ∀ᵐ x ∂volume.restrict (cube r),
      (∑ j ∈ Finset.range J, ‖lift s (fun n ↦ σ j (latticePoint n) * c n) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        (∑' j, ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _) x‖ₑ ^ 2) ^
            (2⁻¹ : ℝ) +
          (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
            ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
  set B := fun j ↦ Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _)
  have hB : ∀ j, ∀ᵐ x ∂volume,
      B j x = ∫ y, 𝓕⁻ (σ j) (x - y) * (cube (2 * r)).indicator (lift s c) y := fun j ↦ by
    filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp (σ j) (hu.toLp _)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with y hy
    rw [hy, smul_eq_mul]
  filter_upwards [ae_restrict_mem (measurableSet_cube r), ae_restrict_of_ae (ae_all_iff.2 hB)]
    with x hx hBx
  calc (∑ j ∈ Finset.range J, ‖lift s (fun n ↦ σ j (latticePoint n) * c n) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
      ≤ (∑ j ∈ Finset.range J, (‖B j x‖ₑ + (∑ n ∈ s, ‖c n‖ₑ) *
          ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
        gcongr with j
        rw [hBx j, ← add_sub_cancel (∫ y, 𝓕⁻ (σ j) (x - y) * (cube (2 * r)).indicator (lift s c) y)
          (lift s (fun n ↦ σ j (latticePoint n) * c n) x)]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (enorm_lift_sub_integral_le _ _ _ hx))
    _ ≤ (∑ j ∈ Finset.range J, ‖B j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) + (∑ j ∈ Finset.range J,
          ((∑ n ∈ s, ‖c n‖ₑ) * ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^
            (2⁻¹ : ℝ) := by
        simpa only [ENNReal.rpow_two, one_div] using ENNReal.Lp_add_le (Finset.range J)
          (fun j ↦ ‖B j x‖ₑ) (fun j ↦ (∑ n ∈ s, ‖c n‖ₑ) *
            ∫⁻ z, {z | r ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) one_le_two
    _ ≤ _ := by
        gcongr
        exact _root_.sum_le_tsum _

/-! ### Transference for trigonometric polynomials -/

/-- The lift of a trigonometric polynomial, cut off to a cube, is square integrable. -/
private theorem memLp_indicator_cube_lift (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (N : ℕ) :
    MemLp ((cube (N : ℝ)).indicator (lift s c)) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (cube (d := d) N)) :=
    isFiniteMeasure_restrict.2 (by rw [volume_cube]; exact ENNReal.coe_ne_top)
  refine (memLp_indicator_iff_restrict (measurableSet_cube _).nullMeasurableSet).2 ?_
  exact MemLp.of_bound (continuous_lift s c).aestronglyMeasurable _ (.of_forall (norm_lift_le s c))

/-- The factor $`((4N)^d)^{1/p}` by which the cube $`(-2N, 2N]^d` covers the torus is $`(2^d)^{1/p}`
times the factor $`((2N)^d)^{1/p}` of the cube $`(-N, N]^d`. -/
private theorem rpow_two_mul_cube_factor (N : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (((2 * (2 * N : ℕ) : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ q =
      ((2 : ℝ≥0∞) ^ Fintype.card d) ^ q * (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ q := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq, ← mul_pow]
  push_cast
  ring_nf

/-- *Transference on one cube.* Let $`\sigma_j` be Schwartz symbols whose $`L^2` multipliers
$`T_{\sigma_j}` have a square function bounded on $`L^p(\mathbb{R}^d)` with constant {lean}`C`, and
let $`N > 0`. For the trigonometric polynomials $`g = \sum_{n \in s} c n e_n` and
$`g_j = \sum_{n \in s} \sigma_j(n) c n e_n`,

$`\|(\sum_{j < J} |g_j|^2)^{1/2}\|_p \le 2^{d/p} C \|g\|_p + E_N`,

where $`E_N` is the square sum over $`j < J` of the tails
$`\int_{\|z\| \ge N} |\mathcal{F}^- \sigma_j|`, times the $`\mathcal{l}^1` norm of {lean}`c`. The
lift of $`g` is cut off to the cube $`(-2N, 2N]^d`; on the cube $`(-N, N]^d` its Euclidean blocks
are the lifts of the $`g_j` up to those tails, and the two cubes cover the torus $`(4N)^d` and
$`(2N)^d` times. -/
private theorem eLpNorm_sum_sq_rpow_le_add (σ : ℕ → 𝓢(EuclideanSpace ℝ d, ℂ)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ d)),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) u x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm u p volume)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (J : ℕ) {N : ℕ} (hN : 0 < N) :
    eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C *
          eLpNorm (fun z ↦ ∑ n ∈ s, c n * mFourier n z) p volume +
        (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
          ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ) := by
  set T : UnitAddTorus d → ℝ≥0∞ := fun z ↦ (∑ j ∈ Finset.range J,
    ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set g : UnitAddTorus d → ℂ := fun z ↦ ∑ n ∈ s, c n * mFourier n z
  set E := (∑ j ∈ Finset.range J, ((∑ n ∈ s, ‖c n‖ₑ) *
    ∫⁻ z, {z | (N : ℝ) ≤ ‖z‖}.indicator (fun z ↦ ‖𝓕⁻ (σ j) z‖ₑ) z) ^ 2) ^ (2⁻¹ : ℝ)
  have hTm : Measurable T := by fun_prop
  have hgproj : g ∘ proj = lift s c := funext (sum_mul_mFourier_proj s c)
  have hc2 : cube (d := d) (2 * N) = cube ((2 * N : ℕ) : ℝ) := by push_cast; rfl
  have hu : MemLp ((cube (2 * N : ℝ)).indicator (lift s c)) 2 volume :=
    hc2 ▸ memLp_indicator_cube_lift s c (2 * N)
  set SU : EuclideanSpace ℝ d → ℝ≥0∞ := fun x ↦ (∑' j,
    ‖Lp.fourierMultiplierCLM ℂ ((σ j).toLp ∞ volume) (hu.toLp _) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  -- The cube `(-N, N]ᵈ` covers the torus `(2N)ᵈ` times.
  set a : ℝ≥0∞ := (((2 * N : ℝ≥0) : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal
  have ha0 : a ≠ 0 := by positivity
  have hatop : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hvol : volume (cube (d := d) N) ^ (1 / p.toReal) = a := by
    rw [volume_cube, one_div, ← ENNReal.toReal_inv, ← one_div, ENNReal.coe_pow]
  refine (ENNReal.mul_le_mul_iff_right ha0 hatop).1 ?_
  calc a * eLpNorm T p volume = eLpNorm (T ∘ proj) p (volume.restrict (cube N)) :=
        (eLpNorm_comp_proj_restrict_cube hTm.aestronglyMeasurable hp_top N).symm
    _ ≤ eLpNorm (fun x ↦ SU x + E) p (volume.restrict (cube N)) := by
        refine eLpNorm_mono_eNorm_ae
          (hTm.comp (map_continuous proj).measurable).aestronglyMeasurable ?_
        filter_upwards [ae_sum_enorm_lift_sq_rpow_le σ s c hu J] with x hx
        simpa only [T, Function.comp_apply, eNorm_eq_self, sum_mul_mFourier_proj] using hx
    _ ≤ eLpNorm SU p (volume.restrict (cube N)) +
          eLpNorm (fun _ ↦ E) p (volume.restrict (cube N)) :=
        eLpNorm_add_le (f := SU) (g := fun _ ↦ E) hp
    _ ≤ C * eLpNorm (hu.toLp _) p volume + E * a := by
        refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC _)) ?_
        rw [eLpNorm_const' _ (zero_lt_one.trans_le hp).ne' hp_top, Measure.restrict_apply_univ,
          hvol, eNorm_eq_self]
    _ = a * (((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * eLpNorm g p volume + E) := by
        rw [eLpNorm_congr_ae hu.coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cube _).nullMeasurableSet,
          ← hgproj, hc2, eLpNorm_comp_proj_restrict_cube
            (by fun_prop : Continuous g).aestronglyMeasurable hp_top,
          rpow_two_mul_cube_factor N _ ENNReal.toReal_nonneg]
        ring

variable (φ : ContDiffBump (0 : EuclideanSpace ℝ d))

/-- *The square function inequality for trigonometric polynomials*, transferred from
$`\mathbb{R}^d`. If the Littlewood–Paley square function on $`\mathbb{R}^d` is bounded on $`L^p`
with constant {lean}`C`, then for every $`f \in L^2(\mathbb{T}^d)` with finitely many nonzero
Fourier coefficients and every {lean}`J`,
$`\|(\sum_{j < J} |\Delta_j f|^2)^{1/2}\|_p \le 2^{d/p} C \|f\|_p`: the error of
{name}`eLpNorm_sum_sq_rpow_le_add` vanishes as $`N \to \infty`. -/
private theorem eLpNorm_sum_littlewoodPaleyBlock_le_of_mFourierCoeff_eq_zero {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ d)),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM ℂ
        ((φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ volume) u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤ C * eLpNorm u p volume)
    {f : L²(UnitAddTorus d)} {s : Finset (d → ℤ)} (hs : ∀ n ∉ s, mFourierCoeff f n = 0)
    (J : ℕ) :
    eLpNorm (fun z ↦ (∑ j ∈ Finset.range J, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤ ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * eLpNorm f p volume := by
  set σ := φ.inhomogeneousLittlewoodPaleySchwartz
  set c : (d → ℤ) → ℂ := fun n ↦ mFourierCoeff f n
  -- The blocks of `f`, and `f` itself, are trigonometric polynomials.
  have hpoly : ∀ g : L²(UnitAddTorus d), (∀ n ∉ s, mFourierCoeff g n = 0) →
      g =ᵐ[volume] fun z ↦ ∑ n ∈ s, mFourierCoeff g n * mFourier n z := fun g hg ↦ by
    -- `Integrable.ae_eq_sum_mFourier_smul_mFourierCoeff` is stated for Mathlib's volume on the
    -- torus, which is the product of the Haar probability measures used here.
    have h := Integrable.ae_eq_sum_mFourier_smul_mFourierCoeff
      (by rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp g).integrable one_le_two) hg
    rw [volume_eq_pi_haarAddCircle] at h
    filter_upwards [h] with z hz
    simp [hz, mul_comm]
  have h : ∀ j, (littlewoodPaleyBlock φ j f : UnitAddTorus d → ℂ) =ᵐ[volume]
      fun z ↦ ∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z := fun j ↦ by
    simpa [σ, c, ContDiffBump.inhomogeneousLittlewoodPaleySchwartz_apply] using
      hpoly (littlewoodPaleyBlock φ j f) fun n hn ↦ by simp [hs n hn]
  have hT : (fun z ↦ (∑ j ∈ Finset.range J, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
      =ᵐ[volume] fun z ↦ (∑ j ∈ Finset.range J,
        ‖∑ n ∈ s, σ j (latticePoint n) * c n * mFourier n z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    filter_upwards [ae_all_iff.2 h] with z hz
    simp only [hz]
  rw [eLpNorm_congr_ae hT, eLpNorm_congr_ae (hpoly f hs)]
  -- The cut-off errors vanish as the cubes grow.
  have hE := tendsto_finsetSum (Finset.range J) fun j _ ↦ ENNReal.Tendsto.pow (n := 2)
    (ENNReal.Tendsto.const_mul (a := ∑ n ∈ s, ‖c n‖ₑ)
      (tendsto_lintegral_indicator_enorm_fourierInv (σ j))
      (Or.inr (ENNReal.sum_ne_top.2 fun n _ ↦ eNorm_ne_top)))
  replace hE := ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp
    (hE.comp (tendsto_add_atTop_nat 1))
  refine ge_of_tendsto' (x := atTop) ?_ fun N : ℕ ↦
    eLpNorm_sum_sq_rpow_le_add σ hp hp_top hC s c J (Nat.succ_pos N)
  simpa [Function.comp_def] using tendsto_const_nhds.add hE

/-! ### The square function inequality on the torus -/

/-- The low-pass truncation $`\sum_{k \le N} \Delta_k` leaves the block $`\Delta_j` unchanged once
$`j + L \le N + 1`, where pieces of the partition whose indices differ by at least {lean}`L` have
disjoint supports. -/
private theorem littlewoodPaleyBlock_sum_range {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : EuclideanSpace ℝ d,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    {j N : ℕ} (hjN : j + L ≤ N + 1) (f : L²(UnitAddTorus d)) :
    littlewoodPaleyBlock φ j ((∑ k ∈ Finset.range (N + 1), littlewoodPaleyBlock φ k) f) =
      littlewoodPaleyBlock φ j f := by
  conv_rhs => rw [← sum_littlewoodPaleyBlock_littlewoodPaleyBlock φ hL j f]
  refine mFourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  simp only [_root_.sum_apply, map_sum, mFourierBasis_repr, mFourierCoeff_littlewoodPaleyBlock]
  rw [← Finset.sum_subset (s₁ := Finset.Ico (j + 1 - L) (j + L))
    (fun k hk ↦ Finset.mem_range.2 (by rw [Finset.mem_Ico] at hk; omega)) fun k _ hk ↦ ?_]
  · exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
  -- The pieces `ψⱼ` and `ψₖ` have disjoint supports outside the window.
  have h : φ.inhomogeneousLittlewoodPaley j (latticePoint n) *
      φ.inhomogeneousLittlewoodPaley k (latticePoint n) = 0 := by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · rw [mul_comm]
      exact hL k j (by omega) _
    · exact hL j k hk _
  rw [← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_zero, zero_mul]

/-- *The Littlewood–Paley square function inequality on the torus.* Let {lean}`φ` be a smooth bump
function on $`\mathbb{R}^d`, let $`\Delta_j` be the periodic Littlewood–Paley blocks on
$`L^2(\mathbb{T}^d)`, the Fourier multipliers with the pieces $`\psi_j` of the inhomogeneous
partition built from {lean}`φ` sampled on $`\mathbb{Z}^d`, and let $`1 < p < \infty`. There is a
constant $`C` such that for every $`f \in L^2(\mathbb{T}^d)`,

$`\|(\sum_j |\Delta_j f|^2)^{1/2}\|_p \le C \|f\|_p`.

Neither side is assumed finite. -/
theorem exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : L²(UnitAddTorus d),
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := ℂ) φ
    hp hp_top
  have hC' := hC (fun j ↦ (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ volume) fun j ↦
    ((φ.inhomogeneousLittlewoodPaleySchwartz j).coeFn_toLp ENNReal.top_ne_zero volume).trans
      (.of_forall fun ξ ↦ φ.inhomogeneousLittlewoodPaleySchwartz_apply j ξ)
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖)
  set K : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * C₀
  have hK : K ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by simp)
  refine ⟨K.toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK,
    eLpNorm_tsum_enorm_sq_rpow_eq_iSup fun j ↦ Lp.aestronglyMeasurable _]
  refine iSup_le fun J ↦ ?_
  -- Replace `f` by its low-pass truncation `g`, a trigonometric polynomial with the same blocks
  -- `Δⱼ`, `j < J`.
  set g := (∑ k ∈ Finset.range (J + L + 1), littlewoodPaleyBlock φ k) f
  have hgs := mFourierCoeff_sum_littlewoodPaleyBlock_range_eq_zero φ (J + L) f
  have hgf : ∀ j ∈ Finset.range J, littlewoodPaleyBlock φ j g = littlewoodPaleyBlock φ j f :=
    fun j hj ↦ littlewoodPaleyBlock_sum_range φ hL (by rw [Finset.mem_range] at hj; omega) f
  calc eLpNorm (fun z ↦ (∑ j ∈ Finset.range J, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume
      = eLpNorm (fun z ↦ (∑ j ∈ Finset.range J, ‖littlewoodPaleyBlock φ j g z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume := by
        refine congrArg (eLpNorm · p volume) (funext fun z ↦ ?_)
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [← hgf j hj]]
    _ ≤ ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * eLpNorm g p volume :=
        eLpNorm_sum_littlewoodPaleyBlock_le_of_mFourierCoeff_eq_zero φ hp.le hp_top hC' hgs J
    _ ≤ ((2 : ℝ≥0∞) ^ Fintype.card d) ^ (1 / p).toReal * C * (C₀ * eLpNorm f p volume) := by
        gcongr
        exact eLpNorm_sum_littlewoodPaleyBlock_range_le φ (J + L) hp.le f
    _ = K * eLpNorm f p volume := by ring

/-! ### The reverse inequality -/

/-- The block $`\Delta_j f` only sees the blocks $`\Delta_k g` with $`k` within {lean}`L` of
{lean}`j`:
$`\langle \Delta_j f, g \rangle = \sum_{|k - j| < L} \langle \Delta_j f, \Delta_k g \rangle`, where
{lean}`L` separates the supports of the pieces. -/
private theorem inner_littlewoodPaleyBlock_eq_sum {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : EuclideanSpace ℝ d,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) (f g : L²(UnitAddTorus d)) :
    ⟪littlewoodPaleyBlock φ j f, g⟫_ℂ = ∑ k ∈ Finset.Ico (j + 1 - L) (j + L),
      ⟪littlewoodPaleyBlock φ j f, littlewoodPaleyBlock φ k g⟫_ℂ := by
  conv_lhs => rw [← sum_littlewoodPaleyBlock_littlewoodPaleyBlock φ hL j f]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ (isSelfAdjoint_littlewoodPaleyBlock φ k).isSymmetric _ _

/-- *The reverse Littlewood–Paley inequality on the torus.* With the notation of
{name}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le`, for
$`1 < p < \infty` there is a constant $`C` such that for every $`f \in L^2(\mathbb{T}^d)`,

$`\|f\|_p \le C \|(\sum_j |\Delta_j f|^2)^{1/2}\|_p`.

Neither side is assumed finite, so together with the direct inequality, $`f \in L^p(\mathbb{T}^d)`
exactly when its square function is. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : L²(UnitAddTorus d),
      eLpNorm f p volume ≤
        C * eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  -- The conjugate exponent `q = (1 - p⁻¹)⁻¹` also lies in `(1, ∞)`.
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.le
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le φ hq hq_top
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  have hWL : ∀ j k, k ∈ Finset.Ico (j + 1 - L) (j + L) → |(k : ℤ) - j| < L := fun j k hk ↦
    abs_sub_lt_iff.2 (by rw [Finset.mem_Ico] at hk; omega)
  refine ⟨(2 * L : ℕ) * C, fun f ↦ ?_⟩
  push_cast
  exact_mod_cast eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (littlewoodPaleyBlock φ)
    (fun j ↦ Finset.Ico (j + 1 - L) (j + L))
    (fun j ↦ card_le_two_mul_of_abs_sub_lt Nat.cast_injective (hWL j))
    (card_filter_mem_le_two_mul_of_abs_sub_lt Nat.cast_injective hWL)
    (inner_littlewoodPaleyBlock_eq_sum φ hL) hC (fun N ↦ Finset.range N)
    (tendsto_sum_littlewoodPaleyBlock φ f)

/-! ### Functions in $`L^p(\mathbb{T}^d)`

For $`f \in L^p(\mathbb{T}^d)` the blocks are those of its Fourier coefficients,
$`\operatorname{littlewoodPaleyBlockLp}(\varphi, p, j, \operatorname{mFourierCoeff}(f))`. For
$`p < 2` such an $`f` need not lie in $`L^2(\mathbb{T}^d)`, and the inequalities are extended to it
from $`L^p(\mathbb{T}^d) \cap L^2(\mathbb{T}^d)`, which is dense in $`L^p(\mathbb{T}^d)`. -/

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Approximation by $`L^2` functions.* For $`p < \infty`, every $`f \in L^p(\mathbb{T}^d)` lies
within any positive distance {lean}`δ` of some $`g \in L^p(\mathbb{T}^d)` that is also a function
$`g_2 \in L^2(\mathbb{T}^d)`. -/
private theorem exists_ae_eq_L2_eNorm_sub_le (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (g : Lp ℂ p (volume : Measure (UnitAddTorus d))) (g₂ : L²(UnitAddTorus d)),
      g =ᵐ[volume] g₂ ∧ ‖f - g‖ₑ ≤ δ := by
  obtain ⟨g, hg₂, hfg⟩ := EMetric.mem_closure_iff.1 (Lp.dense_setOf_memLp hp_top 2 f) δ hδ
  exact ⟨g, hg₂.toLp g, hg₂.coeFn_toLp.symm, ((eDist_eq_eNorm_sub f g).symm.trans_lt hfg).le⟩

/-- *The triangle inequality for the blocks.* At almost every point, every block of the Fourier
coefficients of $`f + g \in L^p(\mathbb{T}^d)` is at most the sum of those of {lean}`f` and of
{lean}`g`. -/
private theorem ae_forall_enorm_littlewoodPaleyBlockLp_add_le
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    ∀ᵐ z ∂volume, ∀ j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(f + g)) z‖ₑ ≤
      ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ +
        ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff g) z‖ₑ := by
  filter_upwards [ae_all_iff.2 fun j ↦ Lp.coeFn_add (littlewoodPaleyBlockLp φ p j (mFourierCoeff f))
    (littlewoodPaleyBlockLp φ p j (mFourierCoeff g))] with z hz j
  rw [littlewoodPaleyBlockLp_mFourierCoeff_add, hz j]
  exact eNorm_add_le _ _

/-- *Splitting off an $`L^2` part, truncated.* Write $`f \in L^p(\mathbb{T}^d)` as $`g + (f - g)`
with {lean}`g` also a function $`g_2 \in L^2(\mathbb{T}^d)`. Then the truncated square function of
{lean}`f` is at most the square function of {lean}`g₂` plus the norms of the blocks of $`f - g`: by
Minkowski's inequality in $`\mathcal{l}^2` and since an $`\mathcal{l}^2` norm is at most the
$`\mathcal{l}^1` norm. -/
private theorem eLpNorm_sum_littlewoodPaleyBlockLp_le (J : ℕ)
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus d))) {g₂ : L²(UnitAddTorus d)}
    (hg : g =ᵐ[volume] g₂) :
    eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume +
        ∑ j ∈ Finset.range J,
          eLpNorm (littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(f - g))) p volume := by
  have hadd := ae_forall_enorm_littlewoodPaleyBlockLp_add_le φ g (f - g)
  simp only [add_sub_cancel] at hadd
  have hg₂ := ae_all_iff.2 fun j ↦ littlewoodPaleyBlockLp_mFourierCoeff_ae_eq (φ := φ) j hg
  have hle : eLpNorm (fun z ↦ (∑ j ∈ Finset.range J,
        ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      eLpNorm ((fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) +
        ∑ j ∈ Finset.range J, fun z ↦
          ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(f - g)) z‖ₑ) p volume := by
    refine eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_
    filter_upwards [hadd, hg₂] with z hz hz₂
    simp only [Pi.add_apply, Finset.sum_apply, eNorm_eq_self]
    have key := ENNReal.Lp_add_le (Finset.range J)
      (fun j ↦ ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff g) z‖ₑ)
      (fun j ↦ ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(f - g)) z‖ₑ) one_le_two
    simp only [ENNReal.rpow_two, one_div, hz₂] at key
    refine le_trans ?_ (key.trans (add_le_add ?_ ?_))
    · gcongr with j
      rw [← hz₂ j]
      exact hz j
    · gcongr
      exact sum_le_tsum _
    · -- An `ℓ²` norm is at most the `ℓ¹` norm.
      refine (ENNReal.rpow_sum_le_sum_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ by
        exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero _
  refine hle.trans ((eLpNorm_add_le Fact.out).trans
    (add_le_add le_rfl ((eLpNorm_sum_le Fact.out).trans_eq ?_)))
  exact Finset.sum_congr rfl fun j _ ↦ eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)

/-- *Splitting off an $`L^2` part.* Write $`g \in L^p(\mathbb{T}^d)`, which is also a function
$`g_2 \in L^2(\mathbb{T}^d)`, as $`f + (g - f)`. Then the square function of {lean}`g₂` is at most
that of {lean}`f` plus that of $`g - f`, by Minkowski's inequality in $`\mathcal{l}^2`. -/
private theorem eLpNorm_tsum_littlewoodPaleyBlock_le
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus d))) {g₂ : L²(UnitAddTorus d)}
    (hg : g =ᵐ[volume] g₂) :
    eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlock φ j g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume +
        eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(g - f)) z‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume := by
  have hadd := ae_forall_enorm_littlewoodPaleyBlockLp_add_le φ f (g - f)
  simp only [add_sub_cancel] at hadd
  have hg₂ := ae_all_iff.2 fun j ↦ littlewoodPaleyBlockLp_mFourierCoeff_ae_eq (φ := φ) j hg
  refine (eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun j ↦
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_).trans
      (eLpNorm_add_le Fact.out)
  filter_upwards [hadd, hg₂] with z hz hz₂
  simp only [Pi.add_apply, eNorm_eq_self]
  have key := ENNReal.Lp_add_le_tsum (fun j ↦ ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ)
    (fun j ↦ ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(g - f)) z‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at key
  refine le_trans ?_ key
  gcongr with j
  rw [← hz₂ j]
  exact hz j

/-- *The Littlewood–Paley square function inequality on $`L^p(\mathbb{T}^d)`.* Let {lean}`φ` be a
smooth bump function on $`\mathbb{R}^d` and $`1 < p < \infty`. There is a constant $`C` such that
for every $`f \in L^p(\mathbb{T}^d)`, with $`\Delta_j f` the periodic Littlewood–Paley blocks of its
Fourier coefficients,

$`\|(\sum_j |\Delta_j f|^2)^{1/2}\|_p \le C \|f\|_p`.

For $`f \in L^2(\mathbb{T}^d)` this is
{name}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le`; for $`p < 2`
the functions in $`L^p(\mathbb{T}^d)` need not lie in $`L^2(\mathbb{T}^d)`. -/
theorem exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow_le φ hp hp_top
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  -- The bound on single blocks, in `[0, ∞]`.
  have hB (j : ℕ) (u : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
      eLpNorm (littlewoodPaleyBlockLp φ p j (mFourierCoeff u)) p volume ≤
        ENNReal.ofReal C₁ * ‖u‖ₑ := by
    have h := ENNReal.ofReal_le_ofReal (hC₁ p j u)
    rwa [ENNReal.ofReal_mul hC₁0, ofReal_norm, ofReal_norm, Lp.eNorm_def] at h
  refine ⟨C, fun f ↦ ?_⟩
  rw [eLpNorm_tsum_enorm_sq_rpow_eq_iSup fun j ↦ Lp.aestronglyMeasurable _, ← Lp.eNorm_def]
  refine iSup_le fun J ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate `f` by `g`, which is also a function `g₂ ∈ L²(𝕋ᵈ)`, closely enough for the error
  -- `(C + J C₁) ‖f - g‖_p` to be at most `ε`.
  set K : ℝ≥0∞ := C + J * ENNReal.ofReal C₁
  have hK : K ≠ ∞ := by simp [K, ENNReal.mul_eq_top]
  obtain ⟨g, g₂, hg, hfg⟩ := exists_ae_eq_L2_eNorm_sub_le hp_top f
    (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hK)
  calc _ ≤ C * eLpNorm g₂ p volume + J * (ENNReal.ofReal C₁ * ‖f - g‖ₑ) :=
        (eLpNorm_sum_littlewoodPaleyBlockLp_le φ J f g hg).trans (add_le_add (hC g₂)
          ((Finset.sum_le_sum fun j _ ↦ hB j (f - g)).trans_eq (by simp)))
    _ ≤ C * (‖f‖ₑ + ε / K) + J * ENNReal.ofReal C₁ * (ε / K) := by
        rw [eLpNorm_congr_ae hg.symm, ← Lp.eNorm_def, mul_assoc]
        gcongr
        calc ‖g‖ₑ = ‖f - (f - g)‖ₑ := by rw [sub_sub_cancel]
          _ ≤ ‖f‖ₑ + ‖f - g‖ₑ := eNorm_sub_le
          _ ≤ ‖f‖ₑ + ε / K := by gcongr
    _ = C * ‖f‖ₑ + K * (ε / K) := by ring
    _ ≤ C * ‖f‖ₑ + ε := by gcongr; exact ENNReal.mul_div_le

/-- *The reverse Littlewood–Paley inequality on $`L^p(\mathbb{T}^d)`.* With the notation of
{name}`TauCeti.UnitAddTorus.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le`, for
$`1 < p < \infty` there is a constant $`C` such that for every $`f \in L^p(\mathbb{T}^d)`,

$`\|f\|_p \le C \|(\sum_j |\Delta_j f|^2)^{1/2}\|_p`.

With the direct inequality, the $`L^p` norm of the square function of $`f` is comparable to that of
$`f`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      eLpNorm f p volume ≤ C * eLpNorm (fun z ↦
        (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlock_sq_rpow φ hp hp_top
  obtain ⟨C', hC'⟩ := exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le φ hp hp_top
  refine ⟨C, fun f ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  -- Approximate `f` by `g`, which is also a function `g₂ ∈ L²(𝕋ᵈ)`, closely enough for the error
  -- `(C C' + 1) ‖f - g‖_p` to be at most `ε`.
  set K : ℝ≥0∞ := C * C' + 1
  have hK : K ≠ ∞ := by simp [K, ENNReal.mul_eq_top]
  obtain ⟨g, g₂, hg, hfg⟩ := exists_ae_eq_L2_eNorm_sub_le hp_top f
    (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hK)
  -- The square function of `g₂` is at most that of `f` plus that of `g - f`, and the latter is at
  -- most `C' ‖g - f‖_p ≤ C' ε / K`.
  have hS₁ := eLpNorm_tsum_littlewoodPaleyBlock_le φ f g hg
  have hgf : ‖g - f‖ₑ ≤ ε / K := by rwa [← eNorm_neg, neg_sub]
  have hS₂ : eLpNorm (fun z ↦
      (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff ⇑(g - f)) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C' * (ε / K) :=
    (hC' (g - f)).trans (mul_le_mul_right ((Lp.eNorm_def _).symm.trans_le hgf) _)
  rw [← Lp.eNorm_def]
  calc ‖f‖ₑ = ‖g + (f - g)‖ₑ := by rw [add_sub_cancel]
    _ ≤ eLpNorm g₂ p volume + ε / K := by
        refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) hfg)
        rw [Lp.eNorm_def, eLpNorm_congr_ae hg]
    _ ≤ C * (eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume + C' * (ε / K)) + ε / K := by
        gcongr
        exact (hC g₂).trans (mul_le_mul_right (hS₁.trans (add_le_add le_rfl hS₂)) _)
    _ = C * eLpNorm (fun z ↦ (∑' j, ‖littlewoodPaleyBlockLp φ p j (mFourierCoeff f) z‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) p volume + K * (ε / K) := by ring
    _ ≤ _ := by gcongr; exact ENNReal.mul_div_le

end Lp

end TauCeti.UnitAddTorus
