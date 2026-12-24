/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized operator along the input-exchange family is Fredholm

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
$`K_c`, given by {name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c`,
$`0 \le c \le 1`, on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`. Each member is the
pair-of-pants datum far out on the two input ends, and on the output end it is the pair-of-pants
datum translated by $`c`: it is $`H_{\infty}(t) dt` in the end chart $`c + \varphi'_{\infty}`
recentred at $`c`, not in the standard end chart $`\varphi'_{\infty}`. The realization
$`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of its linearized operator for the cylindrical metric has
finite-dimensional kernel and closed range
({name}`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered`).
This file proves that its cokernel is finite too, so that $`D_u` is Fredholm, for data with a
recentred output end
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_recentered`) and along
the whole input-exchange family
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation`).

The finiteness of the cokernel comes from a right parametrix spliced from local inverses, as for the
pair of pants
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_endParametrix`). The core
pieces are those of the pair of pants, and so are the pieces of the two input ends
({name (full := TauCeti.SymplecticForm.hasEndParametrixPiece_floerConformalJetCoeff_of_isNondegenerateFixedPt)}`hasEndParametrixPiece_floerConformalJetCoeff_of_isNondegenerateFixedPt`,
in the namespace {name}`TauCeti.SymplecticForm`). The new piece is the output end, where the
parametrix is still transferred along the standard end chart $`\varphi'_{\infty}`, so its inverse
must be that of the end model in the standard chart
({name}`TauCeti.Floer.hasEndParametrixPiece_of_tendsto_endModelCoeff`). This needs the coefficient
field of $`D_u` read in the standard chart to converge to that end model
({forward (full := TauCeti.SymplecticForm.exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered)}`exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`,
in the namespace {name}`TauCeti.SymplecticForm`), which gives the end piece of the output end
({forward (full := TauCeti.SymplecticForm.hasEndParametrixPiece_floerConformalJetCoeff_of_recentered)}`hasEndParametrixPiece_floerConformalJetCoeff_of_recentered`,
in the same namespace).

* *Translating the data.* The translates by $`c` of the data and of $`u` are, far out, the
  pair-of-pants datum and a solution of its Floer equation in the standard chart, so their
  coefficient field converges to the end model there
  ({name (full := TauCeti.SymplecticForm.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt)}`eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`,
  in the namespace {name}`TauCeti.SymplecticForm`). At the point $`\varphi'_{\infty}(\zeta')` it is
  the coefficient field of the original data at $`z = \varphi'_{\infty}(\zeta') + c`, except that
  the weight is read at $`\varphi'_{\infty}(\zeta')` rather than at $`z`.
* *Comparing the charts.* The point $`z = \varphi'_{\infty}(\zeta)` is also
  $`\varphi'_{\infty}(\zeta') + c`. Writing $`Z` for $`z` as a complex number, far out the
  translation by $`c` changes $`|Z|^2 \rho(Z)`, which tends to $`2`, the weight $`\rho(Z)` relative
  to $`\rho(Z - c)`, and the direction $`Z / |Z|`, by vanishing amounts ($`|c| \le 1` while
  $`|Z| \to \infty`). The direction is $`\exp(2\pi i t)` at $`\zeta = (s, t)`
  ({name}`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_div_norm`), so the angular
  coordinates of $`\zeta` and $`\zeta'` are close on the circle, and the end model, a continuous
  function of period one in $`t`, is uniformly continuous in $`\exp(2\pi i t)`. The jet coefficients
  of the transfer along the chart at $`\zeta` and $`\zeta'` differ by the difference of the weighted
  conformal scales $`r \sqrt{\rho}` and of the unit tangents of the chart
  ({name}`TauCeti.Floer.norm_transferCoeff_one_sub_le`).
* *Uniformly in the translation.* These amounts vanish uniformly for $`|c| \le 1`, so far out on the
  output end the coefficient field of data translated by any $`|c| \le 1` is uniformly close to that
  of the data themselves
  ({forward}`TauCeti.SymplecticForm.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le`):
  both are close to the end model in the standard chart, and the jet coefficient of the transfer
  along the chart has a right inverse of norm at most $`2`. This is what makes the linearized
  operators along the input-exchange family depend continuously on $`c`.

The index of $`D_u` is not computed here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its graded
  commutativity.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on real Cauchy–Riemann operators on surfaces with cylindrical ends and their
  parametrices spliced from local inverses.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.Floer

/-- In the variable $`w = Z^{-1}` and for $`c` near {lean}`c₀`, the quantities compared in
{forward}`TauCeti.Floer.exists_forall_le_norm_normSqMulCylindricalWeight` are close to their values
at $`w = 0`: there both weights $`|Z|^2 \rho(Z) = 1 + |(1 - w)^{-1}|^2` and $`|Z - c|^2 \rho(Z - c)`
are $`2`, and $`g = 1 - c w = (Z - c) / Z` is $`1`. -/
private theorem eventually_nhds_normSqMulCylindricalWeight {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (c₀ : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 ((0 : ℂ), c₀),
      |√(1 + ‖(1 - p.1)⁻¹‖ ^ 2) - √(1 + ‖(1 - p.1 / (1 - (p.2 : ℂ) * p.1))⁻¹‖ ^ 2)| < η ∧
      |1 - √(1 + ‖(1 - p.1)⁻¹‖ ^ 2) / √(1 + ‖(1 - p.1 / (1 - (p.2 : ℂ) * p.1))⁻¹‖ ^ 2) *
        ‖1 - (p.2 : ℂ) * p.1‖| < η ∧
      ‖1 - (1 - (p.2 : ℂ) * p.1) / (‖1 - (p.2 : ℂ) * p.1‖ : ℂ)‖ < δ ∧
      1 + ‖(1 - p.1)⁻¹‖ ^ 2 < 4 ∧ ‖p.1‖ < 1 / 2 ∧ ‖p.1 / (1 - (p.2 : ℂ) * p.1)‖ < 1 / 2 ∧
      1 / 2 < ‖1 - (p.2 : ℂ) * p.1‖ := by
  set g : ℂ × ℝ → ℂ := fun p ↦ 1 - (p.2 : ℂ) * p.1
  set A : ℂ × ℝ → ℝ := fun p ↦ √(1 + ‖(1 - p.1)⁻¹‖ ^ 2)
  set B : ℂ × ℝ → ℝ := fun p ↦ √(1 + ‖(1 - p.1 / g p)⁻¹‖ ^ 2)
  set D : ℂ × ℝ → ℝ := fun p ↦ ‖1 - g p / (‖g p‖ : ℂ)‖
  have hg : ContinuousAt g ((0 : ℂ), c₀) := by fun_prop
  have hg0 : g ((0 : ℂ), c₀) = 1 := by simp [g]
  have hgn : ‖g ((0 : ℂ), c₀)‖ ≠ 0 := by simp [hg0]
  have h1 : ContinuousAt (fun p : ℂ × ℝ ↦ 1 + ‖(1 - p.1)⁻¹‖ ^ 2) ((0 : ℂ), c₀) :=
    continuousAt_const.add (((continuousAt_const.sub continuousAt_fst).inv₀ (by simp)).norm.pow 2)
  have hA : ContinuousAt A ((0 : ℂ), c₀) := h1.sqrt
  have hB : ContinuousAt B ((0 : ℂ), c₀) :=
    (continuousAt_const.add (((continuousAt_const.sub (continuousAt_fst.div hg
      (by simp [hg0]))).inv₀ (by simp [hg0])).norm.pow 2)).sqrt
  have hD : ContinuousAt D ((0 : ℂ), c₀) :=
    (continuousAt_const.sub (hg.div (Complex.continuous_ofReal.continuousAt.comp hg.norm)
      (by simpa using hgn))).norm
  have hs2 : (0 : ℝ) < √(1 + 1) := by positivity
  have hA0 : A ((0 : ℂ), c₀) = √(1 + 1) := by simp [A]
  have hB0 : B ((0 : ℂ), c₀) = √(1 + 1) := by simp [B, hg0]
  refine (hA.sub hB).abs.eventually_lt continuousAt_const ?_ |>.and <|
    ((continuousAt_const.sub ((hA.div hB (by rw [hB0]; exact hs2.ne')).mul
      hg.norm)).abs.eventually_lt continuousAt_const ?_).and <|
    (hD.eventually_lt continuousAt_const ?_).and <|
    (h1.eventually_lt continuousAt_const ?_).and <|
    (continuousAt_fst.norm.eventually_lt continuousAt_const ?_).and <|
    ((continuousAt_fst.div hg (by simp [hg0])).norm.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt hg.norm ?_)
  · simpa [hA0, hB0] using hη
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, hA0, hB0, hg0, div_self hs2.ne',
      norm_one, mul_one, sub_self, abs_zero]
    exact hη
  · simpa [D, hg0] using hδ
  · norm_num
  · norm_num
  · simp
  · norm_num [hg0]

/-- *Far out, a translation by at most $`1` barely changes the weight and the direction.* For
tolerances $`\eta, \delta > 0` there is a radius $`R` beyond which, for every real $`c` with
$`|c| \le 1`, $`\sqrt{|Z|^2 \rho(Z)}` and $`\sqrt{|Z - c|^2 \rho(Z - c)}` differ by less than
{lean}`η`, their ratio times $`|1 - c Z^{-1}| = |Z - c| / |Z|` (which is
$`\sqrt{\rho}(Z) / \sqrt{\rho}(Z - c)`) is within {lean}`η` of $`1`, the directions of $`Z` and
$`Z - c` differ by less than {lean}`δ`, $`|Z|^2 \rho(Z) \le 4` and $`|Z| \ge 2`. In the variable
$`w = Z^{-1}` these quantities are continuous at $`w = 0` jointly in $`c`
({name}`eventually_nhds_normSqMulCylindricalWeight`), so the radius can be chosen uniformly on the
compact interval $`|c| \le 1`. -/
private theorem exists_forall_le_norm_normSqMulCylindricalWeight {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ R, ∀ c : ℝ, |c| ≤ 1 → ∀ Z : ℂ, R ≤ ‖Z‖ →
      |√(normSqMulCylindricalWeight Z) - √(normSqMulCylindricalWeight (Z - c))| < η ∧
      |1 - √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
        ‖1 - c * Z⁻¹‖| < η ∧
      ‖Z / ‖Z‖ - (Z - c) / ‖Z - c‖‖ < δ ∧ normSqMulCylindricalWeight Z ≤ 4 ∧ 2 ≤ ‖Z‖ := by
  -- On the compact interval `|c| ≤ 1` this holds uniformly for `w` near `0`.
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun w c ↦ |√(1 + ‖(1 - w)⁻¹‖ ^ 2) - √(1 + ‖(1 - w / (1 - (c : ℂ) * w))⁻¹‖ ^ 2)| < η ∧
        |1 - √(1 + ‖(1 - w)⁻¹‖ ^ 2) / √(1 + ‖(1 - w / (1 - (c : ℂ) * w))⁻¹‖ ^ 2) *
          ‖1 - (c : ℂ) * w‖| < η ∧
        ‖1 - (1 - (c : ℂ) * w) / (‖1 - (c : ℂ) * w‖ : ℂ)‖ < δ ∧ 1 + ‖(1 - w)⁻¹‖ ^ 2 < 4 ∧
        ‖w‖ < 1 / 2 ∧ ‖w / (1 - (c : ℂ) * w)‖ < 1 / 2 ∧ 1 / 2 < ‖1 - (c : ℂ) * w‖)
      fun c₀ _ ↦ eventually_nhds_normSqMulCylindricalWeight hη hδ c₀)
  refine ⟨2 / r, fun c hc Z hZ ↦ ?_⟩
  have hZpos : 0 < ‖Z‖ := (by positivity : (0 : ℝ) < 2 / r).trans_le hZ
  have hZ0 : Z ≠ 0 := norm_pos_iff.1 hZpos
  have hw : dist Z⁻¹ 0 < r := by
    rw [dist_zero_right, norm_inv]
    calc ‖Z‖⁻¹ ≤ (2 / r)⁻¹ := inv_anti₀ (by positivity) hZ
      _ < r := by rw [inv_div]; linarith
  obtain ⟨hab, hq, hd, h4, hw2, hwg, hg2⟩ := hball hw c (abs_le.1 hc)
  have hg0 : 1 - (c : ℂ) * Z⁻¹ ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans hg2)
  -- `Z - c = Z g`, so `(Z - c)⁻¹ = w / g`, and both `Z` and `Z - c` lie off the unit disc.
  have hZc : Z - c = Z * (1 - c * Z⁻¹) := by field_simp
  have hinv : (Z - c)⁻¹ = Z⁻¹ / (1 - c * Z⁻¹) := by rw [hZc, mul_inv, div_eq_mul_inv]
  have h2Z : 2 < ‖Z‖ := by
    rw [norm_inv] at hw2
    rwa [inv_lt_comm₀ hZpos (by norm_num), one_div, inv_inv] at hw2
  have h2Zc : 2 < ‖Z - c‖ := by
    have hZc0 : Z - c ≠ 0 := by rw [hZc]; exact mul_ne_zero hZ0 hg0
    rw [← hinv, norm_inv] at hwg
    rwa [inv_lt_comm₀ (norm_pos_iff.2 hZc0) (by norm_num), one_div, inv_inv] at hwg
  have hne0 {W : ℂ} (hW : 2 < ‖W‖) : W ≠ 0 := by rintro rfl; norm_num at hW
  have hfZ : normSqMulCylindricalWeight Z = 1 + ‖(1 - Z⁻¹)⁻¹‖ ^ 2 :=
    normSqMulCylindricalWeight_eq_one_add hZ0
  have hfZc : normSqMulCylindricalWeight (Z - c) = 1 + ‖(1 - Z⁻¹ / (1 - c * Z⁻¹))⁻¹‖ ^ 2 := by
    rw [normSqMulCylindricalWeight_eq_one_add (hne0 h2Zc), hinv]
  refine ⟨by rwa [hfZ, hfZc], by rwa [hfZ, hfZc], ?_, by rw [hfZ]; exact h4.le, h2Z.le⟩
  -- The directions differ by the factor `g / |g|`.
  have hdir : Z / ‖Z‖ - (Z - c) / ‖Z - c‖ =
      Z / ‖Z‖ * (1 - (1 - c * Z⁻¹) / (‖1 - c * Z⁻¹‖ : ℂ)) := by
    have hgn : (‖1 - (c : ℂ) * Z⁻¹‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hg0)
    have hZn : (‖Z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZpos.ne'
    rw [hZc, norm_mul, Complex.ofReal_mul]
    field_simp [hgn, hZn]
  rw [hdir, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self hZpos.ne', one_mul]
  exact hd

/-- With $`|Z|^2 \rho(Z) \le 4` at $`Z = \varphi'_{\infty}(\zeta)`, the jet coefficient of the
transfer along the output end chart with the cutoff $`1` has norm at most $`4\pi + 2`. -/
private theorem norm_transferCoeff_inf_one_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ζ : ℝ × ℝ}
    (h4 : normSqMulCylindricalWeight (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) ≤
      4) :
    ‖(positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ‖ ≤
      4 * π + 2 := by
  have h := (positiveEndBandChart inf).norm_transferCoeff_le (V := V) cylindricalWeight
    (fun _ ↦ 1) ζ
  simp only [positiveEndBandChart_chart, positiveEndBandChart_scale, abs_one, mul_one,
    fderiv_const_apply, norm_zero, mul_zero, add_zero,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight] at h
  have hs : √(normSqMulCylindricalWeight
      (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt h4
  nlinarith [Real.pi_pos]

/-- If $`\varphi'_{\infty}(\zeta) = \varphi'_{\infty}(\zeta') + c`, the jet coefficients of the
transfer along the output end chart with the cutoff $`1` at {lean}`ζ` and {lean}`ζ'` differ by at
most $`2\pi \eta + 2\eta`, when the weighted scales $`\sqrt{|Z|^2 \rho(Z)}` at
$`Z = \varphi'_{\infty}(\zeta)` and $`Z - c` and the unit tangents at {lean}`ζ` and {lean}`ζ'`
differ by less than {lean}`η`. -/
private theorem norm_transferCoeff_inf_one_sub_le_of_eq_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {c η : ℝ} {ζ ζ' : ℝ × ℝ} {Z : ℂ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0))
    (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(normSqMulCylindricalWeight Z) - √(normSqMulCylindricalWeight (Z - c))| < η)
    (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η) :
    ‖(positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ -
        (positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ'‖ ≤
      2 * π * η + 2 * η := by
  subst hZ
  refine (norm_transferCoeff_one_sub_le inf ζ ζ').trans ?_
  rw [positiveEndChartScale_inf_mul_sqrt_cylindricalWeight,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight,
    equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ', ← mul_sub, abs_mul,
    abs_of_pos (by positivity)]
  gcongr

/-- *Assembling four comparisons.* If {lean}`a` is within $`\eta B` of {lean}`a'` with
$`\|a'\| \le 2B`, {lean}`T` has norm at most $`4\pi + 2` and is within $`2\pi \eta + 2\eta` of
{lean}`T'`, {lean}`a'.comp T'` is within $`\varepsilon / 4` of {lean}`g'` and {lean}`g'` within
{lean}`η` of {lean}`g`, and $`\eta (40 B + 1) \le \varepsilon / 4`, then {lean}`a.comp T` is within
{lean}`ε` of {lean}`g`.
-/
private theorem norm_comp_sub_le_of_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a a' : F →L[ℝ] G} {T T' : E →L[ℝ] F} {g g' : E →L[ℝ] G} {B η ε : ℝ} (hη : 0 ≤ η)
    (hB : 0 ≤ B) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4) (ha : ‖a - a'‖ ≤ η * B)
    (ha' : ‖a'‖ ≤ 2 * B) (hT : ‖T‖ ≤ 4 * π + 2) (hTT : ‖T - T'‖ ≤ 2 * π * η + 2 * η)
    (h' : ‖a'.comp T' - g'‖ ≤ ε / 4) (hg : ‖g' - g‖ ≤ η) : ‖a.comp T - g‖ ≤ ε := by
  have hsplit :
      a.comp T - g = (a - a').comp T + a'.comp (T - T') + (a'.comp T' - g') + (g' - g) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [hsplit]
  refine norm_add₄_le.trans ?_
  have hηB : 0 ≤ η * B := mul_nonneg hη hB
  have hc1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ha hT (norm_nonneg _) hηB)
  have hc2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ha' hTT (norm_nonneg _) (by linarith))
  have hπ := mul_le_mul_of_nonneg_left Real.pi_le_four hηB
  have hsum : η * B * (4 * π + 2) + 2 * B * (2 * π * η + 2 * η) ≤ η * B * 38 := by
    calc η * B * (4 * π + 2) + 2 * B * (2 * π * η + 2 * η) = 8 * (η * B * π) + 6 * (η * B) := by
          ring
      _ ≤ 8 * (η * B * 4) + 6 * (η * B) := by gcongr
      _ = η * B * 38 := by ring
  have hηε' : η * B * 38 + η ≤ ε / 4 := by nlinarith only [hηε, hηB]
  linarith only [hc1, hc2, h', hg, hsum, hηε', hε]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The pointwise comparison with the end model across the recentring.* Let
$`z = \varphi'_{\infty}(\zeta) = \varphi'_{\infty}(\zeta') + c`, with $`Z = z` read in
$`\mathbb{C}`. Suppose that at {lean}`Z` the translation by {lean}`c` changes
$`\sqrt{|Z|^2 \rho(Z)}` by less than {lean}`η` and the weight by a factor within {lean}`η` of $`1`,
with $`|Z|^2 \rho(Z) \le 4`; that the unit tangents of the chart at {lean}`ζ` and {lean}`ζ'`, and
the values of {lean}`G` there, differ by less than {lean}`η`; that the coefficient field of the data
translated by {lean}`c`, read at {lean}`ζ'` in the standard chart, is within $`\varepsilon / 4` of
{lean}`G`; and that $`\|M(z)\| \le B` with $`\eta (40 B + 1) \le \varepsilon / 4`, $`\eta \le 1`.
Then $`M` read at {lean}`ζ` in the standard chart is within {lean}`ε` of {lean}`G`. -/
private theorem norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    {c : ℝ} (G : ℝ × ℝ → V × V × V →L[ℝ] V) {ζ ζ' : ℝ × ℝ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {B η ε : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4)
    (hMB : ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)‖ ≤ B)
    {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(normSqMulCylindricalWeight Z) - √(normSqMulCylindricalWeight (Z - c))| < η)
    (h2 : |1 - √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
      ‖1 - (c : ℂ) * Z⁻¹‖| < η)
    (h4 : normSqMulCylindricalWeight Z ≤ 4)
    (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η)
    (hg : ‖G ζ' - G ζ‖ < η)
    (h5 : ‖(ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z + (c, 0)))
        (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
        (positiveEndChart inf ζ')).comp
            ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ') - G ζ'‖ ≤
          ε / 4) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)).comp
        ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) - G ζ‖ ≤ ε := by
  set M := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
  set M' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z + (c, 0)))
    (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
  set T := fun ζ ↦ (positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ
  subst hZ
  have hW := equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ'
  have hZ0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
    rw [endCenter_inf] at this
    exact norm_pos_iff.2 this
  have hW0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ'
    rw [endCenter_inf, hW] at this
    exact norm_pos_iff.2 this
  have hfZ := sqrt_normSqMulCylindricalWeight_eq (positiveEndChart inf ζ)
  have hfW := sqrt_normSqMulCylindricalWeight_eq (positiveEndChart inf ζ')
  rw [hW] at hfW
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hMB
  have hρz := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ
  have hρw := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ'
  -- (a) The weight: `√(f Z) / √(f (Z - c)) |1 - c Z⁻¹| = √ρ(z) / √ρ(w)`.
  have hq : √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
      ‖1 - (c : ℂ) * Z⁻¹‖ =
      √(cylindricalWeight (positiveEndChart inf ζ)) /
        √(cylindricalWeight (positiveEndChart inf ζ')) := by
    rw [hfZ, hfW, show (1 : ℂ) - c * Z⁻¹ = (Z - c) / Z by field_simp [norm_pos_iff.1 hZ0], norm_div]
    field_simp
  have ha1 : ‖M (positiveEndChart inf ζ) - M' (positiveEndChart inf ζ')‖ ≤ η * B :=
    (norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le ω cylindricalWeight J Ks Kt
      u hζζ'.symm hρz).trans (mul_le_mul (hq ▸ h2).le hMB (norm_nonneg _) hη.le)
  -- (b) Assemble with the comparison of the transfer coefficients at `ζ` and `ζ'`.
  have ha3 : ‖M' (positiveEndChart inf ζ')‖ ≤ 2 * B := by
    have h := norm_sub_le (M (positiveEndChart inf ζ))
      (M (positiveEndChart inf ζ) - M' (positiveEndChart inf ζ'))
    rw [sub_sub_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_right hη1 hB0]
  exact norm_comp_sub_le_of_le hη.le hB0 hε hηε ha1 ha3 (norm_transferCoeff_inf_one_le h4)
    (norm_transferCoeff_inf_one_sub_le_of_eq_add hζζ' rfl h1 he) h5 hg.le

/-- *The translated data converge to the end model in the standard chart.* Under the hypotheses of
{forward}`exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`, the
translates by {lean}`c` of the data and of {lean}`u` are, beyond the height {lean}`R₁` of the
standard chart $`\varphi'_{\infty}`, the pair-of-pants data and a solution of their Floer equation,
so their coefficient field read along $`\varphi'_{\infty}` is eventually uniformly within {lean}`ε`
of the end model of {lean}`x`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_comp_add_comp_transferCoeff_sub_lt
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (z + (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (z + (c, 0))) (fun z ↦ Kt (z + (c, 0))) (fun z ↦ u (z + (c, 0)))
          (positiveEndChart inf (s, t))).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff inf (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (s, t)‖ < ε :=
  ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
    (J := fun z ↦ J (z + (c, 0))) (Ks := fun z ↦ Ks (z + (c, 0)))
    (Kt := fun z ↦ Kt (z + (c, 0))) (u := fun z ↦ u (z + (c, 0))) (T := R₁) hJeq
    (fun ζ hζ ↦ hK _ (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (fun ζ hζ ↦ DifferentiableAt.comp (positiveEndChart inf ζ) (hu ζ hζ)
      (differentiableAt_id.add_const ((c, 0) : ℝ × ℝ)))
    (fun ζ hζ ↦ by
      rw [ω.perturbedFDeriv_comp_add_right]
      exact hF _ (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (β := fun _ ↦ 1) (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ hε

/-- Along a continuous loop {lean}`x`, the end data of the output end, the structures
$`t \mapsto J_{\infty}(t, x(t))` of a $`C^1` family and the linearizations
$`t \mapsto dX_{H_{\infty}(t)}(x(t))` of a jointly $`C^2` Hamiltonian, are continuous. -/
private theorem continuous_endData (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hxc : Continuous x) :
    (Continuous fun t ↦ (Je t (x t)).toLinearMap.toContinuousLinearMap) ∧
      Continuous fun t ↦
        fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t) :=
  ⟨hJe.continuous.comp (continuous_id.prodMk hxc),
    ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc⟩

/-- *Far out, translating by at most $`1` barely changes the chart data.* Let {lean}`x` be a
continuous loop of period one along which the structures $`J_{\infty}(t, x(t))` have period one. For
every $`\eta > 0` there is a height $`T_0` such that, for every real $`c` with $`|c| \le 1`, every
$`T \ge 0` and every $`\zeta` beyond the height $`\max (T + 1) T_0` of the output end, the point
$`z = \varphi'_{\infty}(\zeta)`, read as $`Z` in $`\mathbb{C}`, is $`\varphi'_{\infty}(\zeta') + c`
for some $`\zeta'` beyond the height $`T` with $`t \in [0, 1)`; at $`Z` the translation by $`c`
changes $`\sqrt{|Z|^2 \rho(Z)}` by less than {lean}`η` and the weight by a factor within {lean}`η`
of $`1`, $`|Z|^2 \rho(Z) \le 4`, and the unit tangents of the chart and the end models of {lean}`x`
at $`\zeta` and $`\zeta'` differ by less than {lean}`η`. -/
private theorem exists_forall_exists_positiveEndChart_inf_eq_add_and_lt (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hJxp : Periodic (fun t ↦ Je t (x t)) 1) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ c : ℝ, |c| ≤ 1 → ∀ T : ℝ, 0 ≤ T → ∀ ζ : ℝ × ℝ, max (T + 1) T₀ < ζ.1 →
      ∀ Z : ℂ, Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z →
      ∃ ζ' : ℝ × ℝ, T < ζ'.1 ∧ ζ'.2 ∈ Ico (0 : ℝ) 1 ∧
        positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0) ∧
        |√(normSqMulCylindricalWeight Z) - √(normSqMulCylindricalWeight (Z - c))| < η ∧
        |1 - √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
          ‖1 - (c : ℂ) * Z⁻¹‖| < η ∧
        normSqMulCylindricalWeight Z ≤ 4 ∧ ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η ∧
        ‖endModelCoeff inf (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)) ζ -
          endModelCoeff inf (fun t ↦ Je t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
            ζ'‖ < η := by
  obtain ⟨hJxc, hSc⟩ := continuous_endData ω hHs hJe hxc
  obtain ⟨δ, hδpos, hang⟩ := exists_pos_forall_norm_endModelCoeff_sub_lt inf hJxc hSc hJxp
    (fun t ↦ by simp only [hxp t, periodic_positiveEndHamiltonian (hH inf) t]) hη
  obtain ⟨R, hR⟩ := exists_forall_le_norm_normSqMulCylindricalWeight hη hδpos
  refine ⟨R, fun c hc T hT ζ hζ Z hZ ↦ ?_⟩
  subst hZ
  -- Read the point `z = φ'_∞(ζ)` in the recentred chart: `z = φ'_∞(ζ') + c`; far out
  -- `|z| = 2 exp (2π ζ₁)` exceeds `R`.
  obtain ⟨ζ', hζ'1, hζ'2, hζζ'⟩ := exists_positiveEndChart_inf_eq_add hc hT
    ((le_max_left _ _).trans_lt hζ)
  have hRZ := le_norm_equivRealProdCLM_symm_positiveEndChart_inf (R := R) (ζ := ζ)
    (max_le ((le_max_right _ _).trans hζ.le) (by linarith [(le_max_left (T + 1) R).trans hζ.le]))
  obtain ⟨h1, h2, h3, h4, -⟩ := hR c hc _ hRZ
  obtain ⟨he, hg⟩ := hang ζ ζ' (by
    rw [Circle.coe_exp, Circle.coe_exp, ← equivRealProdCLM_symm_positiveEndChart_inf_div_norm,
      ← equivRealProdCLM_symm_positiveEndChart_inf_div_norm,
      equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ']
    exact h3)
  exact ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩

/-- *The linearized operator with a recentred output end converges to the end model in the standard
end chart.* Let $`|c| \le 1`, and far out on the output end, beyond the height {lean}`R₁` of the end
chart $`c + \varphi'_{\infty}` recentred at {lean}`c`, let the Floer data be cylindrical,
$`J(\varphi'_{\infty}(s, t) + c) = J_{\infty}(t)` for a $`C^1` family $`J_{\infty}`, with the
pair-of-pants perturbation of period-one Hamiltonians $`H_q` (with $`H_{\infty}` jointly $`C^2`)
translated by {lean}`c`; let {lean}`u` be differentiable and solve the Floer equation there, and let
the loops of {lean}`u` read in the recentred chart converge uniformly to a continuous loop {lean}`x`
of period one, with slice defect tending uniformly to zero. If the coefficient field $`M` of the
linearized operator on the conformal jets of the cylindrical weight is essentially bounded on $`S`,
then $`M` read in the standard end chart $`\varphi'_{\infty}` with the cutoff $`1` converges in
$`L^{\infty}` to the end model {name}`TauCeti.Floer.endModelCoeff` of the orbit {lean}`x`: for every
$`\varepsilon > 0`, beyond some height it is within {lean}`ε` of the end model almost everywhere.

The two charts differ by the translation by {lean}`c`, which far out on the end moves points by an
amount that is small compared with their distance to the centre: it changes the weighted
conformal scale $`r \sqrt{\rho}`, the direction of the chart and the angular coordinate by vanishing
amounts, while the translated data are the pair-of-pants data in the standard chart. -/
theorem exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc : |c| ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ᵐ ζ ∂stripMeasure, T₀ < ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        endModelCoeff inf (fun t ↦ Je t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          ζ‖ ≤ ε := by
  -- The coefficient field is essentially bounded along the end chart, by `B ≥ 1`.
  have hφ := quasiMeasurePreserving_positiveEndChart inf
  have hMb := ae_le_lpNorm_exponent_top (hM.comp_quasiMeasurePreserving_top hφ)
  set B := lpNorm (ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ∘ positiveEndChart inf) ∞
      stripMeasure + 1
  -- Choose the tolerance `η`, then the height `R` beyond which the charts are close and `T₄`.
  set η := min 1 (ε / (4 * (40 * B + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity [show (1 : ℝ) ≤ B by simp [B]])
  have hηε : η * (40 * B + 1) ≤ ε / 4 := by
    rw [← le_div_iff₀ (by positivity [show (1 : ℝ) ≤ B by simp [B]]), div_div]
    exact min_le_right _ _
  obtain ⟨R, hR⟩ := exists_forall_exists_positiveEndChart_inf_eq_add_and_lt ω hH hHs hJe hxc hxp
    (periodic_apply_of_forall_positiveEndChart_add_eq inf (c, 0) hJeq hxp) hη
  -- Far out, the translated data are those of the pair of pants in the standard chart.
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_add_comp_transferCoeff_sub_lt hH hHs
      hJe hJeq hK hu hF hxc hux hδ (by positivity : 0 < ε / 4))
  set T₁ := max T₄ (max R₁ 0)
  refine ⟨max (T₁ + 1) R, ?_⟩
  filter_upwards [hMb] with ζ hζM hζ
  -- Read the point `z = φ'_∞(ζ)` in the recentred chart: `z = φ'_∞(ζ') + c`.
  have hT₁ : 0 ≤ T₁ := (le_max_right R₁ 0).trans (le_max_right _ _)
  obtain ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩ := hR c hc T₁ hT₁ ζ hζ _ rfl
  have h5 := hT₄ ζ'.1 ((le_max_left _ _).trans hζ'1.le) ζ'.2 (Ico_subset_Icc_self hζ'2)
  rw [Prod.mk.eta] at h5
  exact norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add ω _ Ks Kt u _ hζζ' hη
    (min_le_left _ _) hε hηε (hζM.trans (le_add_of_nonneg_right zero_le_one)) rfl h1 h2 h4 he
    (by rw [norm_sub_rev]; exact hg) h5.le

/-- *Translating the data barely changes the weight in front of the zeroth-order term.* Let
$`z = \varphi'_{\infty}(\zeta) = \varphi'_{\infty}(\zeta') + c` with $`Z = z` read in $`\mathbb{C}`,
and suppose that at {lean}`Z` the translation by {lean}`c` changes the weight by a factor within
$`\eta \le 1/2` of $`1`. Then the coefficient field on conformal jets at $`z` of the data and map
translated by {lean}`c` is at most twice the coefficient field of the data at $`z - c`: only the
weight is read at a different point, and the two weights differ by a factor less than $`2`. -/
private theorem norm_floerConformalJetCoeff_comp_sub_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ}
    {ζ ζ' : ℝ × ℝ} (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {η : ℝ}
    (hη : η ≤ 1 / 2) {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h2 : |1 - √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
      ‖1 - (c : ℂ) * Z⁻¹‖| < η) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0))) (fun z ↦ Ks (z - (c, 0)))
        (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) (positiveEndChart inf ζ)‖ ≤
      2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')‖ := by
  subst hZ
  have hW := equivRealProdCLM_symm_positiveEndChart_inf_eq_sub hζζ'
  have hZ0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
    rw [endCenter_inf] at this
    exact norm_pos_iff.2 this
  have hW0 : 0 < ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - c‖ := by
    have := equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ'
    rw [endCenter_inf, hW] at this
    exact norm_pos_iff.2 this
  have hfZ := sqrt_normSqMulCylindricalWeight_eq (positiveEndChart inf ζ)
  have hfW := sqrt_normSqMulCylindricalWeight_eq (positiveEndChart inf ζ')
  rw [hW] at hfW
  have hρz := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ
  have hρw := sqrt_cylindricalWeight_positiveEndChart_pos inf ζ'
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  -- The ratio of the weights is `q = √ρ(z) / √ρ(z - c)`, within `1/2` of `1`.
  have hq : √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
      ‖1 - (c : ℂ) * Z⁻¹‖ =
      √(cylindricalWeight (positiveEndChart inf ζ)) /
        √(cylindricalWeight (positiveEndChart inf ζ')) := by
    rw [hfZ, hfW, show (1 : ℂ) - c * Z⁻¹ = (Z - c) / Z by field_simp [norm_pos_iff.1 hZ0], norm_div]
    field_simp
  rw [hq] at h2
  set q := √(cylindricalWeight (positiveEndChart inf ζ)) /
    √(cylindricalWeight (positiveEndChart inf ζ'))
  have hq2 : 1 / 2 < q := by linarith [(abs_lt.1 h2).2]
  have hinv : |1 - √(cylindricalWeight (positiveEndChart inf ζ')) /
      √(cylindricalWeight (positiveEndChart inf ζ))| ≤ 1 := by
    have hqi : √(cylindricalWeight (positiveEndChart inf ζ')) /
        √(cylindricalWeight (positiveEndChart inf ζ)) = q⁻¹ := by rw [inv_div]
    have hq0 : 0 < q := by linarith
    rw [hqi, abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ hq0 (by norm_num)]
      norm_num; linarith
    · linarith [inv_pos.2 hq0]
  have h := norm_floerConformalJetCoeff_comp_add_le_two_mul ω cylindricalWeight J Ks Kt u
    (v := -(c, 0)) (w := positiveEndChart inf ζ) (z := positiveEndChart inf ζ')
    (by rw [hζζ', add_neg_cancel_right]) hρw hinv
  simp only [← sub_eq_add_neg] at h
  exact h

/-- Far out on the output end the coefficient field of pair-of-pants data, read in the standard
chart over a period, is bounded: it converges to the end model, which is bounded, and the jet
coefficient of the transfer along the chart has a right inverse of norm at most $`2`. -/
private theorem exists_forall_norm_floerConformalJetCoeff_positiveEndChart_inf_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x 1) ∧
      Kt (positiveEndChart inf ζ) = fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ B T : ℝ, 0 ≤ B ∧ ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ)‖ ≤
          B := by
  set Jx : ℝ → AlmostComplexStructure V := fun t ↦ Je t (x t)
  set S : ℝ → V →L[ℝ] V :=
    fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)
  set G := endModelCoeff inf Jx S
  obtain ⟨hJxc, hSc⟩ := continuous_endData ω hHs hJe hxc
  -- The end model only depends on the angle, continuously, so it is bounded.
  obtain ⟨BG, hBG⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) (f := G) (by
      rw [show G = fun ζ ↦ (endModelRotation inf Jx ζ).comp (stationaryJetCoeff Jx S ζ) from
        funext fun ζ ↦ endModelCoeff_def inf Jx S ζ]
      exact ((continuous_endModelRotation inf hJxc).clm_comp
        (continuous_stationaryJetCoeff hJxc hSc)).continuousOn)
  have hG {ζ : ℝ × ℝ} (h : ζ.2 ∈ Icc (0 : ℝ) 1) : ‖G ζ‖ ≤ BG := by
    rw [show G ζ = G (0, ζ.2) from endModelCoeff_eq_of_snd_eq inf Jx S rfl]
    exact hBG _ ⟨rfl, h⟩
  have hBG0 : 0 ≤ BG := (norm_nonneg _).trans (hG (ζ := (0, 0)) ⟨le_rfl, zero_le_one⟩)
  -- Far out the field read in the chart is within `1` of the end model.
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
      (β := fun _ ↦ 1) hJeq hK hu hF (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ one_pos)
  refine ⟨2 * (BG + 1), T, by positivity, fun ζ h1 h2 ↦ ?_⟩
  have h := hT ζ.1 h1 ζ.2 h2
  rw [Prod.mk.eta] at h
  refine ((positiveEndBandChart inf).norm_le_two_mul_norm_comp_transferCoeff_one
    (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight inf ζ) _).trans ?_
  linarith [norm_le_insert' ((ω.floerConformalJetCoeff cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ)) (G ζ), hG h2]

/-- *The pointwise comparison of a translate with the data.* Let
$`z = \varphi'_{\infty}(\zeta) = \varphi'_{\infty}(\zeta') + c` with $`Z = z` read in $`\mathbb{C}`.
Suppose that at {lean}`Z` the translation by {lean}`c` changes $`\sqrt{|Z|^2 \rho(Z)}` by less than
{lean}`η` and the weight by a factor within $`\eta \le 1/2` of $`1`, with $`|Z|^2 \rho(Z) \le 4`;
that the unit tangents of the chart at {lean}`ζ` and {lean}`ζ'`, and the values of {lean}`G` there,
differ by less than {lean}`η`; that the coefficient field $`M` of the data, read in the standard
chart, is within $`\varepsilon / 16` of {lean}`G` at {lean}`ζ` and at {lean}`ζ'`; and that
$`2 \|M(\varphi'_{\infty}(\zeta'))\| \le B` with $`\eta (40 B + 1) \le \varepsilon / 16`. Then at
$`z` the coefficient fields of the data translated by {lean}`c` and of the data themselves differ by
at most {lean}`ε`. -/
private theorem norm_floerConformalJetCoeff_comp_sub_sub_le_of_eq_add (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ}
    (G : ℝ × ℝ → V × V × V →L[ℝ] V) {ζ ζ' : ℝ × ℝ}
    (hζζ' : positiveEndChart inf ζ = positiveEndChart inf ζ' + (c, 0)) {B η ε : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hε : 0 < ε) (hηε : η * (40 * B + 1) ≤ ε / 4 / 4)
    (hMB : 2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')‖ ≤ B)
    {Z : ℂ} (hZ : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) = Z)
    (h1 : |√(normSqMulCylindricalWeight Z) - √(normSqMulCylindricalWeight (Z - c))| < η)
    (h2 : |1 - √(normSqMulCylindricalWeight Z) / √(normSqMulCylindricalWeight (Z - c)) *
      ‖1 - (c : ℂ) * Z⁻¹‖| < η)
    (h4 : normSqMulCylindricalWeight Z ≤ 4)
    (he : ‖endUnitTangent inf ζ - endUnitTangent inf ζ'‖ < η)
    (hg : ‖G ζ - G ζ'‖ < η)
    (hζM : ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) - G ζ‖ < ε / 4 / 4)
    (hζ'M : ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ')).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ') - G ζ'‖ <
        ε / 4 / 4) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0)))
        (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0)))
        (positiveEndChart inf ζ) -
      ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (positiveEndChart inf ζ)‖ ≤ ε := by
  set M := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
  set Mc := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (z - (c, 0)))
    (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0)))
  set T := (positiveEndBandChart inf).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1)
  -- The translated field at `ζ` is bounded, so it is within `ε / 4` of the end model.
  have hcM := norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_eq_add ω
    (fun z ↦ J (z - (c, 0))) (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0)))
    (fun z ↦ u (z - (c, 0))) G hζζ' hη (hη2.trans (by norm_num)) (by positivity) hηε
    ((norm_floerConformalJetCoeff_comp_sub_le ω J Ks Kt u hζζ' hη2 hZ h2).trans hMB) hZ h1 h2 h4 he
    (by rw [norm_sub_rev]; exact hg) (by simp only [add_sub_cancel_right]; exact hζ'M.le)
  -- Both fields are within `ε / 4` of the end model in the chart, hence within `ε` of each other.
  refine ((positiveEndBandChart inf).norm_le_two_mul_norm_comp_transferCoeff_one
    (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight inf ζ) _).trans ?_
  rw [ContinuousLinearMap.sub_comp]
  have := norm_sub_le_norm_sub_add_norm_sub ((Mc (positiveEndChart inf ζ)).comp (T ζ)) (G ζ)
    ((M (positiveEndChart inf ζ)).comp (T ζ))
  rw [norm_sub_rev (G ζ)] at this
  linarith

/-- *Far out on the output end, translating the data by at most $`1` barely changes the linearized
operator.* Let the Floer data be, beyond the height {lean}`R₁` of the output end chart
$`\varphi'_{\infty}`, the structures $`J(\varphi'_{\infty}(s, t)) = J_{\infty}(t)` of a $`C^1`
family and the pair-of-pants perturbation of period-one Hamiltonians $`H_q` with $`H_{\infty}`
jointly $`C^2`, and let {lean}`u` be differentiable and solve the Floer equation there, with loops
converging uniformly to a continuous loop {lean}`x` of period one and slice defect tending uniformly
to zero. Then for every $`\varepsilon > 0` there is a height $`T` beyond which, for every real $`c`
with $`|c| \le 1`, the coefficient field on conformal jets of the data and map translated by $`c`,
$`z \mapsto (J, K_s, K_t, u)(z - c)`, is within {lean}`ε` of that of the data and map themselves.

Both coefficient fields, read in the standard chart, converge to the end model of {lean}`x`, and
this convergence is uniform in $`c`: far out, the translation by $`c` changes the weighted conformal
scale, the direction of the chart and the angular coordinate by amounts which vanish uniformly for
$`|c| \le 1`. -/
theorem exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x 1) ∧
      Kt (positiveEndChart inf ζ) = fun x ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ c : ℝ, |c| ≤ 1 → ∀ z : ℝ × ℝ, T < (positiveEndCoord inf z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (z - (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε := by
  -- Far out the field of the data is bounded by `B₀` and within `ε / 16` of the end model.
  obtain ⟨B₀, T₂, hB₀, hMB₀⟩ := exists_forall_norm_floerConformalJetCoeff_positiveEndChart_inf_le
    ω hH hHs hJe hJeq hK hu hF hxc hux hδ
  obtain ⟨T₄, hT₄⟩ := eventually_atTop.1
    (ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH hHs hJe
      (β := fun _ ↦ 1) hJeq hK hu hF (fun _ _ ↦ ⟨rfl, by simp⟩) hxc hux hδ
      (by positivity : 0 < ε / 4 / 4))
  -- Choose the tolerance `η`, then the height `R` beyond which the charts are close.
  have hB : 0 < 40 * (2 * B₀) + 1 := by positivity
  set η := min (1 / 2) (ε / 4 / (4 * (40 * (2 * B₀) + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηε : η * (40 * (2 * B₀) + 1) ≤ ε / 4 / 4 := by
    rw [← le_div_iff₀ hB, div_div]
    exact min_le_right _ _
  obtain ⟨R, hR⟩ := exists_forall_exists_positiveEndChart_inf_eq_add_and_lt ω hH hHs hJe hxc hxp
    (periodic_apply_of_forall_positiveEndChart_add_eq inf 0
      (fun ζ hζ ↦ by rw [add_zero]; exact hJeq ζ hζ) hxp) hη
  set T₁ := max T₄ (max T₂ (max R₁ 0))
  have hT₁ : 0 ≤ T₁ := (le_max_right R₁ 0).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (T₁ + 1) R, fun c hc z hz ↦ ?_⟩
  -- Read `z` as `φ'_∞(ζ)` with `t ∈ [0, 1)`, and as `φ'_∞(ζ') + c` in the recentred chart.
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at hz
    linarith [le_max_left (T₁ + 1) R]
  have h2z : 2 < ‖Complex.equivRealProdCLM.symm z‖ := by
    have h := (lt_fst_positiveEndCoord_inf_iff (r := 0) hz0).1
      (by linarith [le_max_left (T₁ + 1) R])
    rwa [mul_zero, Real.exp_zero, mul_one] at h
  obtain ⟨ζ, ⟨-, hζ2⟩, rfl⟩ := mem_image_positiveEndChart_inf_of_two_lt_norm h2z
  rw [fst_positiveEndCoord_positiveEndChart] at hz
  obtain ⟨ζ', hζ'1, hζ'2, hζζ', h1, h2, h4, he, hg⟩ := hR c hc T₁ hT₁ ζ hz _ rfl
  have hT₄T₁ : T₄ ≤ T₁ := le_max_left _ _
  have hT₂T₁ : T₂ ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hζM := hT₄ ζ.1 (by linarith [le_max_left (T₁ + 1) R]) ζ.2 (Ico_subset_Icc_self hζ2)
  have hζ'M := hT₄ ζ'.1 (by linarith) ζ'.2 (Ico_subset_Icc_self hζ'2)
  rw [Prod.mk.eta] at hζM hζ'M
  exact norm_floerConformalJetCoeff_comp_sub_sub_le_of_eq_add ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u _ hζζ' hη
    (min_le_left _ _) hε hηε (by linarith [hMB₀ ζ' (by linarith) (Ico_subset_Icc_self hζ'2)]) rfl
    h1 h2 h4 he hg hζM hζ'M

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The output-end contribution to a right parametrix for a recentred output end.* Under the
hypotheses of {name}`exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered`,
if the stationary cylinder operator
$`\partial_s + J_{\infty}(t, x(t)) (\partial_t - dX_{H'_{\infty}(t)}(x(t)))` is invertible on
$`W^{1,2}(\mathbb{R} \times S^1, F)`, then the output end carries an end piece of a right parametrix
of $`D_u` in the standard end chart $`\varphi'_{\infty}`
({name}`TauCeti.Floer.HasEndParametrixPiece`): an operator $`Q` such that $`D_u` applied to the
transfer $`\beta \cdot (Q h \circ \psi)` along $`\varphi'_{\infty}`, for a cutoff $`\beta` living
far enough out on the end, is the transfer of $`\beta(\varphi'_{\infty}) h + K h + E h` with $`K`
compact and $`\|E\| \le B \varepsilon`. This is the recentred counterpart of
{name}`hasEndParametrixPiece_floerConformalJetCoeff`. -/
theorem hasEndParametrixPiece_floerConformalJetCoeff_of_recentered
    (ω : SymplecticForm F) {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc : |c| ≤ 1)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
    (hJe : ContDiff ℝ 1 fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {x : ℝ → F} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) x atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hD : (stationarySobolevOperator (fun t ↦ Je t (x t)) fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t)).IsInvertible) :
    HasEndParametrixPiece inf (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) :=
  hasEndParametrixPiece_of_tendsto_endModelCoeff inf hM
    (hJe.continuous.comp (continuous_id.prodMk hxc))
    (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian hHs hxc) hD
    fun _ hε ↦ ω.exists_ae_norm_floerConformalJetCoeff_comp_transferCoeff_sub_le_of_recentered hH
      hHs hc hJe hJeq hK hu hF hM hxc hxp hux hδ hε

/-- *The linearized operator with a recentred output end is Fredholm.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`H_q` be jointly $`C^3` period-one
Hamiltonians on the three ends of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, with
nondegenerate one-periodic orbits $`x_q` of the end Hamiltonians, and let $`0 \le c \le 1`. Let
$`(J, K_s, K_t)` be Floer data on $`S` which far out on the input ends are the structures $`J_q(t)`
of a $`C^1` family and the pair-of-pants perturbation of the $`H_q` in the positive end charts
$`\varphi'_q`, and far out on the output end are the structures $`J_{\infty}(t)` and the
pair-of-pants perturbation translated by {lean}`c`, in the end chart $`c + \varphi'_{\infty}`
recentred at {lean}`c`; the structures $`J_q(t)` are compatible with {lean}`ω` and $`C^2` in $`t`
along $`x_q`. Let {lean}`u` be $`C^1` on $`S`, solve the Floer equation far out on the ends, and
converge there, in these end charts, to the orbits $`x_q`, while on all of $`S` the structures
$`J(z, u(z))` are {lean}`ω`-compatible and the data are regular along {lean}`u`. Then the
realization $`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized Floer operator for the
cylindrical metric is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_of_recentered
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hM := ω.memLp_floerConformalJetCoeff_of_recentered hH hHs₂ hcabs
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn) hJe hJeq
    hJeq_inf hK hK_inf hJ hKs hKt hu hF hF_inf hux hux_inf hδ hδ_inf
  refine isFredholm_floerConformalSobolevOperator_of_endParametrix ω hω (hX zero)
    (contDiff_uncurry_positiveEndHamiltonian (hHs zero)) (periodic_positiveEndHamiltonian (hH zero))
    (hx zero) (hxp zero) (hnd zero) (fun z hz ↦ (hJ z hz).continuousAt.comp
      (f := fun z ↦ (z, u z)) (continuousAt_id.prodMk (hu z hz).continuousAt)) hc hM
    (ω.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered hH hHs₂ hc₀ hc₁ hX hx hnd
      hJe hJex hJeq hJeq_inf hK hK_inf hJ hKs hKt hu hc hF hF_inf hux hux_inf hδ hδ_inf)
    fun q ↦ ?_
  set R := max R₁ 1
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_right _ _
  by_cases hq : q = inf
  · -- The output end: the end model is reached in the standard chart by translating by `c`.
    subst hq
    exact ω.hasEndParametrixPiece_floerConformalJetCoeff_of_recentered
      hH (hHs₂ inf) hcabs (hJe inf) (R₁ := R) (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
      (fun z hz ↦ hK_inf z (hR₁.trans hz))
      (fun ζ hζ ↦ (hu _ (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hcabs
        (zero_lt_one.trans_le (hR1.trans hζ)))).differentiableAt one_ne_zero)
      (fun z hz ↦ hF_inf z (hR₁.trans hz)) hM
      (continuous_iff_continuousAt.2 fun t ↦ (hx inf t).continuousAt) (hxp inf) hux_inf hδ_inf
      (isInvertible_stationarySobolevOperator_of_compatible ω hω (hX inf)
        (contDiff_uncurry_positiveEndHamiltonian (hHs inf))
        (periodic_positiveEndHamiltonian (hH inf)) (hx inf) (hxp inf) (hnd inf) (hJex inf)
        (hJx inf) (periodic_apply_of_forall_positiveEndChart_add_eq inf (c, 0) hJeq_inf (hxp inf)))
  · -- An input end: far out the data are those of the pair of pants.
    exact ω.hasEndParametrixPiece_floerConformalJetCoeff_of_isNondegenerateFixedPt hω hH (hHs q)
      (hX q) (hx q) (hxp q) (hnd q) (hJe q) (hJex q) (hJx q) (hJeq q hq) (hK q hq)
      (fun z hz _ ↦ (hu z hz).differentiableAt one_ne_zero) (hF q hq) hM (hux q hq) (hδ q hq)

/-- *The linearized operator along the input-exchange family is Fredholm.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`H_q` be jointly $`C^3` period-one
Hamiltonians on the three ends of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, with
nondegenerate one-periodic orbits $`x_q` of the end Hamiltonians, and let $`0 \le c \le 1`. For the
member $`K_c`, given by {name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c` of the
input-exchange family, whose output end is recentred at {lean}`c`, and structures {lean}`J` which
far out on the ends are $`C^1` families $`J_q(t)`, compatible with {lean}`ω` and $`C^2` in $`t`
along $`x_q`, let {lean}`u` be $`C^1` on $`S`, solve the Floer equation of $`(J, K_c)` far out on
the ends and converge there, in the end charts of $`K_c`, to the orbits $`x_q`, while $`J(z, u(z))`
is {lean}`ω`-compatible on all of $`S`. Then the realization $`D_u : W^{1,2}_0(S, F) \to L^2(S, F)`
of the linearized Floer operator of $`(J, K_c)` for the cylindrical metric is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_exchangePerturbation
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Beyond the height `max R₁ 2`, `K_c` is the pair-of-pants datum on the input ends and its
  -- translate by `c` on the output end.
  have hR₁ : R₁ ≤ max R₁ 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁ 2 ≤ r) : 1 < r := by linarith [le_max_right R₁ 2]
  exact ω.isFredholm_floerConformalSobolevOperator_of_recentered hω hH hHs hc₀ hc₁ hX hx hxp hnd
    hJe hJex hJx (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁.trans hζ))
    (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
    (fun q hq _ _ hz ↦ by
      have h := exchangePerturbation_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
        (by linarith [h1 hz])
      exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩)
    (fun _ hz ↦ by
      have h := exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H) hc₀ hc₁ (h1 hz)
      exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩) hJ
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) Complex.I) hu hc
    (fun q hq z hz hzR ↦ hF q hq z hz (hR₁.trans hzR)) (fun z hz ↦ hF_inf z (hR₁.trans hz)) hux
    hux_inf hδ hδ_inf

end Fredholm

end TauCeti.SymplecticForm
