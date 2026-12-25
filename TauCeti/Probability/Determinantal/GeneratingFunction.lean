/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.ExponentialMoment
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import Mathlib.Data.ENat.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Generating functions of counts of determinantal point processes

Let $`N` be a determinantal point process with an almost everywhere positive semidefinite kernel
$`K` with respect to $`\mu`, and let $`B 0, \ldots, B (m - 1)` be pairwise disjoint bounded windows
on which the diagonal of $`K` has finite integral. The joint probability generating function of the
counts $`N(B_j)` is a Fredholm determinant: for every $`z`,

$`\mathbb{E} \prod_j z_j^{N(B_j)} = \det(I + K M_g)`,

where $`W = \bigcup_j B_j`, $`g = \sum_j (z_j - 1) 1_{B_j}`, and $`\det(I + K M_g)` is Fredholm's
series ({name}`TauCeti.fredholmDet`) of the kernel $`-K(x, y) g(y)` with respect to $`\mu`
restricted to $`W`; it keeps the blocks of $`K` between different windows. With one window this is
$`\mathbb{E} z^N(W) = \det(I - (1 - z) K)`, and at $`z = 0` the void probability: the probability
that $`W` holds no point is Fredholm's series $`\det(I - K)` of $`K` with respect to $`\mu`
restricted to $`W`. Since a law on $`\mathbb{N}^m` is determined by its generating function, the
kernel determines the joint law of the counts.

Fredholm's series is computed from the values of the kernel on the diagonals, which may be null
sets, so these identities concern the kernel and not only its integral operator on $`L^2(W)`. For
instance, the Poisson process of a nonatomic intensity $`\mu` has the kernel $`1_{x = y}`, whose
integral operator is zero, while its void probability $`e^{-\mu(W)}` is Fredholm's series of
$`1_{x = y}`. For suitable kernels, such as continuous positive semidefinite ones, the series is
the determinant of the integral operator on $`L^2(W)`.

The proof expands $`\prod_j (1 + w_j)^{a_j}`, with $`w_j = z_j - 1` and counts $`a_j`, in the
factorial count moments $`\prod_j (a_j)^{(n_j)}` of the assignments $`c` of $`k` indices to the
windows, $`n_j` being the number of indices assigned to $`B_j`: realizing the counts by labels, the
sum over the assignments is a sum over injective tuples of labels, and these group into $`k!` copies
of each $`k`-element set of labels
({name}`TauCeti.sum_prod_mul_prod_descFactorial_eq_sum_embedding`,
{name}`TauCeti.sum_embedding_prod_eq_factorial_mul_sum_powersetCard`). The absolute series is at
most $`(1 + M)^N(W)` with $`M = \sum_j \|w_j\|`, by Vandermonde's identity for falling factorials,
which has finite expectation by the exponential moment bound; so the expansion may be integrated
term by term, and the factorial count moments integrate to the integrals of the kernel determinants
over the products of the windows
({name}`TauCeti.IsDeterminantal.integral_prod_descFactorial_count`). Expanding $`\prod_p g(x_p)`
over the assignments turns the resulting series into the Fredholm series of $`-K(x, y) g(y)`
({forward}`TauCeti.neg_one_pow_div_factorial_mul_integral_det_submatrix_neg_mul_sum_indicator`).

## Main results

* {forward}`TauCeti.IsDeterminantal.integral_prod_pow_count_eq_tsum`: the joint generating function
  as a series of factorial count moments.
* {forward}`TauCeti.IsDeterminantal.integral_prod_pow_count_eq_fredholmDet`: the joint generating
  function is Fredholm's series $`\det(I + K M_g)` with respect to $`\mu` restricted to $`W`.
* {forward}`TauCeti.IsDeterminantal.integral_pow_count_eq_fredholmDet`:
  $`\mathbb{E} z^N(W) = \det(I - (1 - z) K)`, as Fredholm's series with respect to $`\mu` restricted
  to $`W`.
* {forward}`TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_fredholmDet`:
  $`P(N(W) = 0) = \det(I - K)`, as Fredholm's series with respect to $`\mu` restricted to $`W`.
* {forward}`TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_tsum`: the void probability series
  $`P(N(W) = 0) = \sum_n \frac{(-1)^n}{n!} \int_{W^n} \det [K(x_i, x_j)] \, d\mu^n`, in real form.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press, 2010, §4.2.1.
* A. Soshnikov, _Determinantal random point fields_, Russian Math. Surveys 55 (2000), Theorem 2
  and (1.28).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexOrder Finset

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {W : Set S}

namespace IsDeterminantal

/-- The kernel determinants of a determinantal point process are almost everywhere real. -/
private theorem ae_ofReal_re_det_eq (h : IsDeterminantal P N K μ) (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ μ),
      ((RCLike.re ((Matrix.of K).submatrix x x).det : ℝ) : 𝕜) = ((Matrix.of K).submatrix x x).det :=
  (h.ae_det_nonneg k).mono fun x hx ↦
    RCLike.ext (by simp) (by simp [(RCLike.nonneg_iff.1 hx).2])

/-- The integral of a kernel determinant over a box $`s 0 \times \cdots \times s (k - 1)` is real:
the kernel determinants of a determinantal point process are almost everywhere nonnegative. -/
private theorem setIntegral_det_eq_ofReal (h : IsDeterminantal P N K μ) {k : ℕ}
    (s : Fin k → Set S) :
    ∫ x in univ.pi s, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) =
      ((∫ x in univ.pi s, RCLike.re ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
  rw [← integral_ofReal]
  exact integral_congr_ae ((ae_restrict_of_ae (h.ae_ofReal_re_det_eq k)).mono fun _ hx ↦ hx.symm)

end IsDeterminantal

/-- The terms of the expansion of $`\prod_j (1 + w_j)^{a_j}` in factorial count moments are bounded
by those of $`(1 + M)^{\sum_j a_j}`, where $`M = \sum_j \|w_j\|`. -/
private theorem enorm_inv_factorial_mul_sum_le {m : ℕ} (a : Fin m → ℕ) (w : Fin m → 𝕜) (k : ℕ) :
    ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
        (∏ p, w (c p)) * ((∏ j, (a j).descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ≤
      ((∑ j, a j).descFactorial k : ℝ≥0∞) * (((∑ j, ‖w j‖₊ : ℝ≥0) : ℝ≥0∞) ^ k / k.factorial) := by
  set M : ℝ≥0 := ∑ j, ‖w j‖₊ with hM
  have hwM (j : Fin m) : ‖w j‖ ≤ M := by
    simpa [hM] using Finset.single_le_sum (f := fun j ↦ ‖w j‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
  have hreal : ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
      (∏ p, w (c p)) * ((∏ j, (a j).descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ ≤
      (k.factorial : ℝ)⁻¹ * ((M : ℝ) ^ k * (∑ j, a j).descFactorial k) := by
    rw [norm_mul, norm_inv, RCLike.norm_natCast, ← sum_prod_descFactorial_eq_descFactorial_sum,
      Nat.cast_sum, Finset.mul_sum]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_prod, RCLike.norm_natCast]
    gcongr
    calc ∏ p, ‖w (c p)‖ ≤ ∏ _p : Fin k, (M : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ hwM _
      _ = M ^ k := by simp
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, div_eq_mul_inv]
  ring

omit [TopologicalSpace S] [MeasurableSpace S] in
/-- The kernel determinant of $`-K(x, y) g(y)` with $`g = \sum_j w_j 1_{B_j}` expands over the
assignments $`c` of the points to the windows. -/
private theorem det_submatrix_neg_mul_sum_indicator {m k : ℕ} (K : S → S → 𝕜) (B : Fin m → Set S)
    (w : Fin m → 𝕜) (x : Fin k → S) :
    ((Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ w j) y)).submatrix x x).det =
      (-1) ^ k * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
        (univ.pi fun p ↦ B (c p)).indicator (fun x ↦ ((Matrix.of K).submatrix x x).det) x := by
  classical
  have hM : (Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ w j) y)).submatrix
      x x = Matrix.of fun a b ↦ (-∑ j, (B j).indicator (fun _ ↦ w j) (x b)) *
        (Matrix.of K).submatrix x x a b := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    ring
  rw [hM, Matrix.det_mul_row, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_assoc,
    Fintype.prod_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hx : x ∈ univ.pi fun p ↦ B (c p)
  · rw [indicator_of_mem hx]
    congr 1
    exact Finset.prod_congr rfl fun p _ ↦ indicator_of_mem (hx p (mem_univ p)) _
  · rw [indicator_of_notMem hx, mul_zero]
    obtain ⟨p, hp⟩ : ∃ p, x p ∉ B (c p) := by simpa [Set.mem_pi] using hx
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (indicator_of_notMem hp _), zero_mul]

omit [TopologicalSpace S] in
/-- *The Fredholm terms of $`-K(x, y) g(y)`*, $`g = \sum_j w_j 1_{B_j}`, as sums over the
assignments $`c` of the points to the measurable windows: if the kernel determinants of {lean}`K`
are integrable with respect to {lean}`ν` on every box $`B (c 0) \times \cdots \times B (c (k - 1))`,
then $`(-1)^k / k!` times the integral of $`\det [-K (x_p, x_q) g (x_q)]` is
$`\frac{1}{k!} \sum_c \left(\prod_p w(c(p))\right) \int_{B(c(0)) \times \cdots \times B(c(k - 1))} \det [K(x_p, x_q)] \, d\nu`.
-/
theorem neg_one_pow_div_factorial_mul_integral_det_submatrix_neg_mul_sum_indicator {m k : ℕ}
    {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j)) {ν : Measure (Fin k → S)}
    (hint : ∀ c : Fin k → Fin m, IntegrableOn (fun x ↦ ((Matrix.of K).submatrix x x).det)
      (univ.pi fun p ↦ B (c p)) ν) (w : Fin m → 𝕜) :
    (-1) ^ k / k.factorial * ∫ x, ((Matrix.of fun x y ↦
      -(K x y * ∑ j, (B j).indicator (fun _ ↦ w j) y)).submatrix x x).det ∂ν =
      (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
        ∫ x in univ.pi fun p ↦ B (c p), ((Matrix.of K).submatrix x x).det ∂ν := by
  have hbox (c : Fin k → Fin m) : MeasurableSet (univ.pi fun p ↦ B (c p)) :=
    MeasurableSet.univ_pi fun p ↦ hB (c p)
  simp_rw [det_submatrix_neg_mul_sum_indicator K B w]
  rw [integral_const_mul, integral_finsetSum _ fun c _ ↦
    ((hint c).integrable_indicator (hbox c)).const_mul _, ← mul_assoc]
  congr 1
  · rw [div_mul_eq_mul_div, ← mul_pow]
    simp
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, integral_indicator (hbox c)]

namespace IsDeterminantal

/-- Absolute convergence of the expansion of $`\prod_j (1 + w_j)^{N(B_j)}` in factorial count
moments: its absolute series is at most $`(1 + M)^{N(\bigcup_j B_j)}`, of finite expectation. -/
private theorem tsum_lintegral_enorm_ne_top [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (w : Fin m → 𝕜) :
    ∑' k, ∫⁻ ω, ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ∂P ≠ ∞ := by
  have hWm : MeasurableSet (⋃ j, B j) := MeasurableSet.iUnion hB
  have hWc : IsCompact (closure (⋃ j, B j)) := by
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion hBc
  have hWfin : ∫⁻ x in ⋃ j, B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun j _ ↦ hfin j)
      (lintegral_iUnion_le _ _)
  have hcount (ω : Ω) :
      ((N ω).count (⋃ j, B j)).toNat = ∑ j, ((N ω).count (B j)).toNat := by
    rw [PointMeasure.count_iUnion _ hd hB, tsum_fintype,
      ENat.toNat_sum fun j _ ↦ ((N ω).count_lt_top (hBc j)).ne]
  have hmeas (k : ℕ) :
      Measurable fun ω ↦ (((N ω).count (⋃ j, B j)).toNat.descFactorial k : ℝ≥0∞) :=
    (PointMeasure.measurable_comp_toNat_count hWm fun a ↦ (a.descFactorial k : ℝ≥0∞)).comp
      h.measurable
  have hle (k : ℕ) : ∫⁻ ω, ‖(k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, w (c p)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜)‖ₑ ∂P ≤
      ∫⁻ ω, (((N ω).count (⋃ j, B j)).toNat.descFactorial k : ℝ≥0∞) *
        (((∑ j, ‖w j‖₊ : ℝ≥0) : ℝ≥0∞) ^ k / k.factorial) ∂P :=
    lintegral_mono fun ω ↦ by
      rw [hcount ω]
      exact enorm_inv_factorial_mul_sum_le _ w k
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← lintegral_tsum fun k ↦ ((hmeas k).mul_const _).aemeasurable]
  simp_rw [← ENNReal.one_add_pow_eq_tsum_descFactorial]
  exact ((h.lintegral_one_add_pow_count_le hK hWm hWc hWfin _).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- *The joint generating function of the counts of disjoint windows*, in factorial-moment form. For
an almost everywhere positive semidefinite kernel, pairwise disjoint bounded windows $`B_j` on which
the diagonal of {lean}`K` has finite integral, and every {lean}`z : Fin m → 𝕜`,
$`\mathbb{E} \prod_j z_j^{N(B_j)} = \sum_k \frac{1}{k!} \sum_{c : \operatorname{Fin} k \to \operatorname{Fin} m} \left(\prod_p (z(c(p)) - 1)\right) \int \det [K(x_i, x_j)] \, d\mu^k`,
the integral being over $`B (c 0) \times \cdots \times B (c (k - 1))`. -/
theorem integral_prod_pow_count_eq_tsum [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : Fin m → 𝕜) :
    ∫ ω, ∏ j, z j ^ ((N ω).count (B j)).toNat ∂P =
      ∑' k, (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m, (∏ p, (z (c p) - 1)) *
        ((∫ x in univ.pi fun p ↦ B (c p), RCLike.re ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
  -- The terms of the expansion of `∏ⱼ z j ^ N(B j)` in factorial count moments.
  set f : ℕ → Ω → 𝕜 := fun k ω ↦ (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
    (∏ p, (z (c p) - 1)) *
      ((∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} : ℕ) : 𝕜) with hf
  have hfm (k : ℕ) : Measurable (f k) :=
    (Finset.measurable_sum _ fun c _ ↦ (((Measurable.of_discrete (f := (Nat.cast : ℕ → 𝕜))).comp
      (h.measurable_prod_descFactorial_count hB c)).const_mul _)).const_mul _
  have hpt (ω : Ω) : ∏ j, z j ^ ((N ω).count (B j)).toNat = ∑' k, f k ω := by
    rw [tsum_eq_sum (s := Finset.range (∑ j, ((N ω).count (B j)).toNat + 1)) fun k hk ↦ ?_]
    · have := sum_range_inv_factorial_mul_sum_prod_mul_prod_descFactorial
        (fun j ↦ ((N ω).count (B j)).toNat) fun j ↦ z j - 1
      simp only [add_sub_cancel] at this
      rw [← this]
      simp [hf, Nat.cast_prod]
    · -- Beyond `∑ⱼ N(B j)`, every product of falling factorials vanishes, by Vandermonde.
      have h0 (c : Fin k → Fin m) :
          ∏ j, ((N ω).count (B j)).toNat.descFactorial #{p | c p = j} = 0 :=
        Finset.sum_eq_zero_iff.1 ((sum_prod_descFactorial_eq_descFactorial_sum _ k).trans
          (Nat.descFactorial_eq_zero_iff_lt.2 (by simpa [Nat.lt_succ_iff] using hk))) c
          (Finset.mem_univ _)
      simp only [hf, h0, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  have hterm (k : ℕ) : ∫ ω, f k ω ∂P = (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
      (∏ p, (z (c p) - 1)) * ((∫ x in univ.pi fun p ↦ B (c p),
        RCLike.re ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) : ℝ) : 𝕜) := by
    simp only [hf]
    rw [integral_const_mul, integral_finsetSum _ fun c _ ↦
      (h.integrable_prod_descFactorial_count hK hB hBc hd hfin c).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, ← h.integral_prod_descFactorial_count hB hBc hd c,
      ← integral_ofReal]
    simp only [RCLike.ofReal_natCast]
  have habs : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂P ≠ ∞ :=
    h.tsum_lintegral_enorm_ne_top hK hB hBc hd hfin fun j ↦ z j - 1
  rw [show (fun ω ↦ ∏ j, z j ^ ((N ω).count (B j)).toNat) = fun ω ↦ ∑' k, f k ω from
      funext hpt, integral_tsum (fun k ↦ (hfm k).aestronglyMeasurable) habs]
  exact tsum_congr hterm

/-- *The joint generating function of the counts of disjoint windows is a Fredholm determinant.* For
an almost everywhere positive semidefinite kernel, pairwise disjoint bounded windows $`B_j` on which
the diagonal of {lean}`K` has finite integral, and every {lean}`z : Fin m → 𝕜`,
$`\mathbb{E} \prod_j z_j^{N(B_j)} = \det(I + K M_g)`: Fredholm's series of the kernel
$`-K(x, y) g(y)` with respect to {lean}`μ` restricted to $`W = \bigcup_j B_j`, where
$`g = \sum_j (z_j - 1) 1_{B_j}`. The series keeps the blocks of {lean}`K` between different windows.
-/
theorem integral_prod_pow_count_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m : ℕ} {B : Fin m → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : Fin m → 𝕜) :
    ∫ ω, ∏ j, z j ^ ((N ω).count (B j)).toNat ∂P =
      fredholmDet (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y))
        (μ.restrict (⋃ j, B j)) := by
  rw [h.integral_prod_pow_count_eq_tsum hK hB hBc hd hfin z, fredholmDet_restrict]
  refine tsum_congr fun k ↦ ?_
  rw [neg_one_pow_div_factorial_mul_integral_det_submatrix_neg_mul_sum_indicator hB
    fun c ↦ (hK.integrableOn_det h.measurable_kernel _ fun p ↦ hfin (c p)).restrict]
  refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ congrArg _ ?_)
  -- Each box lies in `Wᵏ`, so integrating over it with respect to `μᵏ` restricted to `Wᵏ`
  -- integrates over it with respect to `μᵏ`.
  rw [Measure.restrict_restrict (MeasurableSet.univ_pi fun p ↦ hB (c p)),
    inter_eq_left.2 (pi_mono fun p _ ↦ subset_iUnion B (c p)), h.setIntegral_det_eq_ofReal]

/-- *The generating function of a count is a Fredholm determinant.* For an almost everywhere
positive semidefinite kernel whose diagonal has finite integral over a bounded window {lean}`W`, and
every {lean}`z`, $`\mathbb{E} z^N(W) = \det(I - (1 - z) K)`: Fredholm's series of the kernel
{lean}`fun x y ↦ (1 - z) * K x y` with respect to {lean}`μ` restricted to {lean}`W`. -/
theorem integral_pow_count_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (z : 𝕜) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P =
      fredholmDet (fun x y ↦ (1 - z) * K x y) (μ.restrict W) := by
  have := h.integral_prod_pow_count_eq_fredholmDet hK (B := fun _ : Fin 1 ↦ W) (fun _ ↦ hW)
    (fun _ ↦ hWc) (Subsingleton.pairwise) (fun _ ↦ hfin) fun _ ↦ z
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, iUnion_const] at this
  rw [this]
  refine fredholmDet_congr (ae_restrict_mem hW) fun x _ y hy ↦ ?_
  rw [indicator_of_mem hy]
  ring

/-- *The void probability is a Fredholm determinant.* For an almost everywhere positive semidefinite
kernel whose diagonal has finite integral over a bounded window {lean}`W`, the probability that
{lean}`W` holds no point is $`\det(I - K)`: Fredholm's series of {lean}`K` with respect to {lean}`μ`
restricted to {lean}`W`. -/
theorem measureReal_count_eq_zero_eq_fredholmDet [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    (P.real {ω | (N ω).count W = 0} : 𝕜) = fredholmDet K (μ.restrict W) := by
  have hmeas : MeasurableSet {ω | (N ω).count W = 0} :=
    measurableSet_eq_fun ((PointMeasure.measurable_count hW).comp h.measurable) measurable_const
  have hzero (ω : Ω) : (0 : 𝕜) ^ ((N ω).count W).toNat =
      {ω | (N ω).count W = 0}.indicator (fun _ ↦ (1 : 𝕜)) ω := by
    simp [Set.indicator_apply, zero_pow_eq, ENat.toNat_eq_zero, ((N ω).count_lt_top hWc).ne]
  have := h.integral_pow_count_eq_fredholmDet hK hW hWc hfin 0
  simp only [sub_zero, one_mul, hzero, integral_indicator_const _ hmeas] at this
  rw [← this, RCLike.real_smul_eq_coe_mul, mul_one]

/-- *The void probability series*: for an almost everywhere positive semidefinite kernel whose
diagonal has finite integral over a bounded window {lean}`W`, the probability that {lean}`W` holds
no point is $`\sum_n \frac{(-1)^n}{n!} \int_{W^n} \det [K(x_i, x_j)] \, d\mu^n`. This is the real
form of {name}`TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_fredholmDet`. -/
theorem measureReal_count_eq_zero_eq_tsum [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    P.real {ω | (N ω).count W = 0} =
      ∑' n : ℕ, (-1) ^ n / n.factorial *
        (∫ x in univ.pi fun _ : Fin n ↦ W, RCLike.re ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ)) := by
  have := h.measureReal_count_eq_zero_eq_fredholmDet hK hW hWc hfin
  simp_rw [fredholmDet_restrict, h.setIntegral_det_eq_ofReal] at this
  exact_mod_cast this

end IsDeterminantal

end TauCeti
