/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Measure.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Local inverse estimates and discrete trace inequalities on shape-regular cells

Let $`\hat{P}` be a set of $`C^l` functions on $`\mathbb{R}^d`, such as the reference space of shape
functions of a finite element, and for a $`d`-simplex $`K` of $`\mathbb{R}^d` let $`P_K` be the
functions $`v` with $`v \circ F_K \in \hat{P}`, where $`F_K` is the cell map from the reference
simplex $`\hat{K}` onto $`K`. Suppose that $`m \le l` and that an inverse inequality

$`\|D^l w\|_{L^q(\hat{K})} \le C_0 \|D^m w\|_{L^p(\hat{K})}` for $`w \in \hat{P}`

holds on the reference simplex. Then the *local inverse estimate*

$`\|D^l v\|_{L^q(K)} \le C h_K^{m - l + d (1/q - 1/p)} \|D^m v\|_{L^p(K)}` for $`v \in P_K`

holds on every cell $`K` with $`h_K \le \sigma \rho_K`, with a constant $`C` depending only on
$`C_0`, $`l`, $`m`, $`p`, $`q`, $`\sigma` and $`d`
({forward}`TauCeti.exists_inverse_estimate_of_fullSimplex`). Here $`h_K` is the diameter of the
closed cell, $`\rho_K` that of its inscribed ball, derivatives are classical
({name}`iteratedFDeriv`), the norms are {name}`MeasureTheory.eLpNorm` against Lebesgue measure on
the closed cell, and $`1/p` is $`0` at $`p = \infty`.

The estimate is transferred from $`\hat{K}` to $`K` by the affine scaling of the cell map: the
$`l`-th derivative costs $`\|J_K^{-1}\|^l \lesssim h_K^{-l}`, the $`m`-th one gains
$`\|J_K\|^m \lesssim h_K^m`, and the change of variables contributes $`|\det J_K|^{1/q - 1/p}` with
$`|\det J_K| \approx h_K^d`, whatever the sign of $`1/q - 1/p`.

For the Lagrange element $`\hat{P}` is the space of polynomials of degree at most $`k`, on which the
reference inverse inequality holds because the space is finite-dimensional and, since $`m \le l`,
every polynomial $`w` with $`D^m w = 0` also has $`D^l w = 0`, so that on it the seminorm
$`\|D^m \cdot\|` controls $`\|D^l \cdot\|`
({name}`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv`). There $`P_K` is the
same space, polynomials being invariant under affine changes of variables, which gives the local
inverse estimate for polynomials ({forward}`TauCeti.exists_inverse_estimate`).

The same two steps give the *discrete trace inequality* ({forward}`TauCeti.exists_discrete_trace`):
for $`1 \le p \le \infty`, a polynomial $`v` of degree at most $`k` and a facet $`F` of a cell $`K`
with $`h_K \le \sigma \rho_K`,

$`\|v\|_{L^p(F)} \le C h_K^{-1/p} \|v\|_{L^p(K)}`,

where $`F` carries the $`(d - 1)`-dimensional Hausdorff measure. On $`\hat{K}` the norm on a facet
is controlled by the norm on $`\hat{K}` by finite-dimensionality. The cell map carries the facets of
$`\hat{K}` onto those of $`K` and is $`\|J_K\|`-Lipschitz, so it costs at most
$`\|J_K\|^{d-1} \lesssim h_K^{d-1}` in the $`(d - 1)`-dimensional measure, while the volume changes
by $`|\det J_K| \approx h_K^d`. Such inequalities bound the face terms of nonconforming and
discontinuous Galerkin methods.

## References

* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021, Lemma 12.1, and Lemma 12.8 for the discrete trace inequality.
* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer, 2008, Lemma 4.5.3.
* D. A. Di Pietro and A. Ern, _Mathematical Aspects of Discontinuous Galerkin Methods_, Springer,
  2012, Lemma 1.46.
-/

public section

open Metric Set MeasureTheory Affine
open scoped ENNReal NNReal

namespace TauCeti

/-- Transfer of an inverse inequality from the reference simplex to a cell {lean}`K`: an estimate
$`\|D^l(v \circ F_K)\|_{L^q(\hat{K})} \le C_0 \|D^m(v \circ F_K)\|_{L^p(\hat{K})}` gives
$`\|D^l v\|_{L^q(K)} \le C_0 \|J_K^{-1}\|^l \|J_K\|^m |\det J_K|^{1/q - 1/p} \|D^m v\|_{L^p(K)}`. -/
private theorem eLpNorm_iteratedFDeriv_le_of_comp_cellMap {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {v : EuclideanSpace ℝ (Fin d) → F} {l m : ℕ} (hv : ContDiff ℝ l v) (hml : m ≤ l)
    {p q : ℝ≥0∞} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (href : eLpNorm (iteratedFDeriv ℝ l (v ∘ K.cellMap)) q (volume.restrict (fullSimplex d)) ≤
      ENNReal.ofReal C₀ *
        eLpNorm (iteratedFDeriv ℝ m (v ∘ K.cellMap)) p (volume.restrict (fullSimplex d))) :
    eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
      ENNReal.ofReal (C₀ *
        ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ l *
        ‖(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
        (|(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| ^
            (1 / q).toReal *
          |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det|⁻¹ ^
            (1 / p).toReal)) *
        eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set Ji := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set D := |J.det|
  have (k : ℕ) : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin d))
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) F) :=
    secondCountableTopologyEither_of_left _ _
  have hcont : Continuous fun x ↦ iteratedFDeriv ℝ l v (K.cellMap x) :=
    (hv.continuous_iteratedFDeriv le_rfl).comp K.cellMap.continuous_of_finiteDimensional
  calc eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior)
      = ENNReal.ofReal D ^ (1 / q).toReal *
          eLpNorm (iteratedFDeriv ℝ l v ∘ K.cellMap) q (volume.restrict (fullSimplex d)) :=
        K.eLpNorm_restrict_closedInterior_eq _ q
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) *
          eLpNorm (iteratedFDeriv ℝ l (v ∘ K.cellMap)) q (volume.restrict (fullSimplex d))) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcont.aestronglyMeasurable
          (ae_of_all _ fun x ↦
            K.norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_cellMap v x l) q
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) * (ENNReal.ofReal C₀ *
          eLpNorm (iteratedFDeriv ℝ m (v ∘ K.cellMap)) p (volume.restrict (fullSimplex d)))) := by
        gcongr
    _ ≤ ENNReal.ofReal D ^ (1 / q).toReal * (ENNReal.ofReal (‖Ji‖ ^ l) * (ENNReal.ofReal C₀ *
          (ENNReal.ofReal (‖J‖ ^ m) * eLpNorm (iteratedFDeriv ℝ m v ∘ K.cellMap) p
            (volume.restrict (fullSimplex d))))) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((K.contDiff_comp_cellMap_iff.2 hv).continuous_iteratedFDeriv
            (by exact_mod_cast hml)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ K.norm_iteratedFDeriv_comp_cellMap_le v x m) p
    _ = ENNReal.ofReal (C₀ * ‖Ji‖ ^ l * ‖J‖ ^ m * (D ^ (1 / q).toReal * D⁻¹ ^ (1 / p).toReal)) *
          eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
        rw [K.eLpNorm_comp_cellMap, abs_inv, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (abs_nonneg _))
          ENNReal.toReal_nonneg]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-- *Local inverse estimate* on shape-regular cells. Let $`\hat{P}` be a set of $`C^l` functions on
$`\mathbb{R}^d` with $`d \ge 1`, let $`m \le l`, and suppose that
$`\|D^l w\|_{L^q(\hat{K})} \le C_0 \|D^m w\|_{L^p(\hat{K})}` for every $`w \in \hat{P}` on the
reference simplex $`\hat{K}`. Then for every real {lean}`σ` there is $`C \ge 0` such that for every
{lean}`d`-simplex $`K` of $`\mathbb{R}^d` with $`h_K \le \sigma \rho_K` and every function $`v` with
$`v \circ F_K \in \hat{P}`,
$`\|D^l v\|_{L^q(K)} \le C h_K^{m - l + d (1/q - 1/p)} \|D^m v\|_{L^p(K)}`. -/
theorem exists_inverse_estimate_of_fullSimplex {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set (EuclideanSpace ℝ (Fin d) → F)} {l m : ℕ}
    (hX : ∀ w ∈ X, ContDiff ℝ l w) (hml : m ≤ l) {p q : ℝ≥0∞} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : ∀ w ∈ X,
      eLpNorm (iteratedFDeriv ℝ l w) q (volume.restrict (fullSimplex d)) ≤
        ENNReal.ofReal C₀ * eLpNorm (iteratedFDeriv ℝ m w) p (volume.restrict (fullSimplex d)))
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v : EuclideanSpace ℝ (Fin d) → F, v ∘ K.cellMap ∈ X →
        eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal))) *
            eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  -- `‖J_K⁻¹‖ ≤ c / h_K` with `c = 4 diam K̂ σ`, and `|det J_K| / h_Kᵈ` lies in `[c⁻ᵈ, dᵈ]`.
  obtain ⟨c, hcdef⟩ : ∃ c, c = 4 * diam (fullSimplex d) * |σ| := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = max (((c ^ d)⁻¹) ^ ((1 / q).toReal - (1 / p).toReal))
      (((d : ℝ) ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ by positivity [diam_nonneg (s := fullSimplex d)]
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    positivity
  refine ⟨C₀ * c ^ l * (d : ℝ) ^ m * T, by positivity, fun K hK v hv ↦ ?_⟩
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  have hcσ : c = 4 * diam (fullSimplex d) * σ := by rw [hcdef, abs_of_pos hσ]
  have hc : 0 < c := hcσ ▸ by positivity [diam_fullSimplex_pos d]
  have hJi := hcσ ▸ K.norm_cellJacobian_symm_le_of_cellDiam_le hK
  -- `|det J_K| ^ (1/q) |det J_K|⁻¹ ^ (1/p) = |det J_K| ^ (1/q - 1/p) ≤ T (h_Kᵈ) ^ (1/q - 1/p)`.
  have hDl := (inv_mul_le_iff₀ (pow_pos hc d)).2
    (hcσ ▸ K.cellDiam_pow_le_mul_abs_det_cellJacobian hK)
  have hD := K.abs_det_cellJacobian_pos
  have hDs : |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| ^
        (1 / q).toReal *
      |(K.cellJacobian : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det|⁻¹ ^
        (1 / p).toReal ≤ T * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal) := by
    rw [Real.inv_rpow hD.le, ← div_eq_mul_inv, ← Real.rpow_sub hD, hTdef]
    exact Real.rpow_le_max_mul_rpow (inv_pos.2 (pow_pos hc d)) (pow_pos hh d).le hDl
      (K.abs_det_cellJacobian_le.trans_eq (mul_pow _ _ _)) _
  -- Transfer the reference estimate to `K` and bound the Jacobian factors by powers of `h_K`.
  refine (eLpNorm_iteratedFDeriv_le_of_comp_cellMap K
    (K.contDiff_comp_cellMap_iff.1 (hX _ hv)) hml hC₀ (hC _ hv)).trans ?_
  gcongr ENNReal.ofReal ?_ * _
  have hhr : h ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal)) =
      h ^ m / h ^ l * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal) := by
    rw [Real.rpow_add hh, Real.rpow_sub hh, Real.rpow_natCast_mul hh.le]
    simp only [Real.rpow_natCast, one_div]
  rw [hhr]
  calc _ ≤ C₀ * (c / h) ^ l * ((d : ℝ) * h) ^ m *
          (T * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := by
        gcongr
        exact K.norm_cellJacobian_le
    _ = C₀ * c ^ l * (d : ℝ) ^ m * T *
          (h ^ m / h ^ l * (h ^ d) ^ ((1 / q).toReal - (1 / p).toReal)) := by
        rw [div_pow]
        field_simp
        ring

/-- *Local inverse estimate* for polynomials on shape-regular cells. Let $`m \le l`,
$`1 \le p, q \le \infty` and $`d \ge 1`. For every real {lean}`σ` there is $`C \ge 0` such that for
every {lean}`d`-simplex $`K` of $`\mathbb{R}^d` with $`h_K \le \sigma \rho_K` and every polynomial
$`v` of total degree at most {lean}`k`,
$`\|D^l v\|_{L^q(K)} \le C h_K^{m - l + d (1/q - 1/p)} \|D^m v\|_{L^p(K)}`. -/
theorem exists_inverse_estimate {d : ℕ} [NeZero d] (k : ℕ) {l m : ℕ} (hml : m ≤ l)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k,
        eLpNorm (iteratedFDeriv ℝ l v) q (volume.restrict K.closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ ((m : ℝ) - l + d * (q⁻¹.toReal - p⁻¹.toReal))) *
            eLpNorm (iteratedFDeriv ℝ m v) p (volume.restrict K.closedInterior) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (fun v hv ↦ analyticOnNhd_of_mem_polynomialsDegLE hv) hml hp hq
    (μ := volume) (nonempty_interior_fullSimplex d) (ν := volume)
    (isCompact_fullSimplex d).isBounded (isCompact_fullSimplex d).measure_lt_top.ne
  obtain ⟨C, hC, hCK⟩ := exists_inverse_estimate_of_fullSimplex
    (fun w hw ↦ contDiff_of_mem_polynomialsDegLE hw) hml C₀.coe_nonneg
    (fun w hw ↦ by simpa only [ENNReal.ofReal_coe_nnreal] using hC₀ w hw) σ
  exact ⟨C, hC, fun K hK v hv ↦ hCK K hK v (comp_affineMap_mem_polynomialsDegLE hv K.cellMap)⟩

/-- Transfer of a trace inequality from the reference simplex to a cell {lean}`K`: an estimate
$`\|v \circ F_K\|_{L^p(\hat{F}_i)} \le C_0 \|v \circ F_K\|_{L^p(\hat{K})}` on the facet $`\hat{F}_i`
of $`\hat{K}` opposite its vertex {lean}`i` gives
$`\|v\|_{L^p(F_i)} \le (\|J_K\|^n |\det J_K|^{-1})^{1/p} C_0 \|v\|_{L^p(K)}` on the facet $`F_i` of
{lean}`K`, both facets carrying the {lean}`n`-dimensional Hausdorff measure. -/
private theorem eLpNorm_faceOpposite_le_of_comp_cellMap {n : ℕ}
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) (i : Fin (n + 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : Continuous v) {p : ℝ≥0∞} {C₀ : ℝ≥0}
    (href : eLpNorm (v ∘ K.cellMap) p
        (μH[(n : ℝ)].restrict ((refSimplex (n + 1)).faceOpposite i).closedInterior) ≤
      C₀ * eLpNorm (v ∘ K.cellMap) p (volume.restrict (fullSimplex (n + 1)))) :
    eLpNorm v p (μH[(n : ℝ)].restrict (K.faceOpposite i).closedInterior) ≤
      ENNReal.ofReal ((‖(K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))‖ ^ n *
        |(K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).det|⁻¹) ^ p⁻¹.toReal * C₀) *
        eLpNorm v p (volume.restrict K.closedInterior) := by
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  -- The scaling factor in `ℝ≥0∞`, from the Hausdorff and Lebesgue measures, as a real number.
  have hJ : ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal * ENNReal.ofReal |J.det⁻¹| ^ (1 / p).toReal =
      ENNReal.ofReal ((‖J‖ ^ n * |J.det|⁻¹) ^ p⁻¹.toReal) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ ‖J‖ ^ n * |J.det|⁻¹)
        ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity), abs_inv,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_natCast, eNorm_eq_nnNorm]
  calc eLpNorm v p (μH[(n : ℝ)].restrict (K.faceOpposite i).closedInterior)
      ≤ ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
          eLpNorm (v ∘ K.cellMap) p (μH[(n : ℝ)].restrict
            ((refSimplex (n + 1)).faceOpposite i).closedInterior) := by
        rw [← K.cellMap_image_closedInterior_faceOpposite i]
        have hLip := K.lipschitzWith_cellMap.lipschitzOnWith
          (s := ((refSimplex (n + 1)).faceOpposite i).closedInterior)
        simpa only [one_smul] using hLip.eLpNorm_restrict_image_smul_hausdorffMeasure_le
          (c := 1) K.cellMap.continuous_of_finiteDimensional.aemeasurable n.cast_nonneg
          hv.aestronglyMeasurable p
    _ ≤ ((‖J‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
          (C₀ * eLpNorm (v ∘ K.cellMap) p (volume.restrict (fullSimplex (n + 1)))) := by
        gcongr
    _ = _ := by
        rw [K.eLpNorm_comp_cellMap, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
          ← hJ]
        ring

/-- *Discrete trace inequality* on shape-regular cells. Let $`1 \le p \le \infty` and $`d \ge 1`.
For every real {lean}`σ` there is $`C \ge 0` such that for every {lean}`d`-simplex $`K` of
$`\mathbb{R}^d` with $`h_K \le \sigma \rho_K`, every polynomial $`v` of total degree at most
{lean}`k` and every facet $`F` of $`K`, $`\|v\|_{L^p(F)} \le C h_K^{-1/p} \|v\|_{L^p(K)}`, where
$`F` carries the $`(d - 1)`-dimensional Hausdorff measure. -/
theorem exists_discrete_trace {d : ℕ} [NeZero d] (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k, ∀ i : Fin (d + 1),
        eLpNorm v p (μH[(d : ℝ) - 1].restrict (K.faceOpposite i).closedInterior) ≤
          ENNReal.ofReal (C * K.cellDiam ^ (-p⁻¹.toReal)) *
            eLpNorm v p (volume.restrict K.closedInterior) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne d)
  have hs : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  simp only [hs]
  -- The trace inequality on each facet `F̂ᵢ` of the reference simplex, with a common constant `C₁`.
  have href (i : Fin (n + 2)) := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (fun v hv ↦ analyticOnNhd_of_mem_polynomialsDegLE (m := k) hv) le_rfl hp hp
    (μ := volume) (nonempty_interior_fullSimplex (n + 1)) (ν := μH[(n : ℝ)])
    ((refSimplex (n + 1)).faceOpposite i).isCompact_closedInterior.isBounded
    (((refSimplex (n + 1)).faceOpposite i).hausdorffMeasure_closedInterior_lt_top
      (by simp)).ne (l := 0)
  choose C₀ hC₀ using href
  simp only [eLpNorm_iteratedFDeriv_zero] at hC₀
  set C₁ := Finset.univ.sup C₀
  -- `‖J_K‖ ≤ (n + 1) h_K` and `|det J_K|⁻¹ ≤ c ^ (n + 1) / h_K ^ (n + 1)` bound the scaling
  -- factor, with `c = 4 diam K̂ σ`. The constant is stated with `|σ|` to be nonnegative for every
  -- `σ`; this changes nothing, since a cell with `h_K ≤ σ ρ_K` forces `σ > 0`.
  set c := 4 * Metric.diam (fullSimplex (n + 1)) * |σ|
  set t := p⁻¹.toReal
  refine ⟨C₁ * (((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1)) ^ t, by positivity, fun K hK v hv i ↦ ?_⟩
  set J := (K.cellJacobian : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hb : ‖J‖ ^ n * |J.det|⁻¹ ≤ ((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1) * h⁻¹ :=
    K.pow_norm_cellJacobian_mul_inv_abs_det_le hK
  refine (eLpNorm_faceOpposite_le_of_comp_cellMap K i
    (contDiff_of_mem_polynomialsDegLE hv (n := 0)).continuous
    ((hC₀ i _ (comp_affineMap_mem_polynomialsDegLE hv K.cellMap)).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i))) _))).trans ?_
  gcongr ENNReal.ofReal ?_ * _
  calc (‖J‖ ^ n * |J.det|⁻¹) ^ t * C₁
      ≤ (((n + 1 : ℕ) : ℝ) ^ n * c ^ (n + 1) * h⁻¹) ^ t * C₁ := by gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hh.le,
          Real.rpow_neg hh.le]
        ring

end TauCeti
