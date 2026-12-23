/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.AlmostSharpSobolev
public import TauCeti.Analysis.PDE.Yamabe.Subcritical
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Dichotomy
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.MeasureTheory.Integral.BrezisLieb
import TauCeti.Order.Filter.Extr
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of Yamabe minimizing sequences below the sphere threshold

Let $`(M, g)` be a closed smooth Riemannian manifold of dimension $`n > 2`, with energy form
$`E_g(w, w) = a_n \int |\nabla w|^2 \, dV + \int \operatorname{Scal}_g w^2 \, dV` on $`H^1(M)`
({name}`TauCeti.Yamabe.energyForm`), critical exponent $`p_n = 2 n / (n - 2)` and weak Yamabe
quotient $`Q_g(w) = E_g(w, w) / \left(\int |w|^{p_n} \, dV\right)^{2 / p_n}`
({name}`TauCeti.Yamabe.weakYamabeQuotient`). Let $`Y` be the infimum of $`Q_g` over the nonzero
elements of $`H^1(M)`, and $`Y(S^n)` the Yamabe constant of the round sphere
({name}`TauCeti.Yamabe.sphereYamabeConstant`). Since $`H^1(M) \to L^{p_n}(M)` is not compact, a
minimizing sequence of $`Q_g` may lose its $`L^{p_n}` mass by concentrating at points. This file
shows that this cannot happen when $`Y < Y(S^n)`, which is the analytic core of the theorem of
Yamabe, Trudinger and Aubin (Theorem A).

Let $`w_k` be a minimizing sequence with $`\int |w_k|^{p_n} \, dV = 1`. It is bounded in $`H^1(M)`,
so after passing to a subsequence it converges weakly in $`H^1(M)` to some $`z`, in $`L^2(M)` by
Rellich's theorem, and almost everywhere. Write $`v_k = w_k - z` and
$`\alpha = \int |z|^{p_n} \, dV`.

* By the Brezis–Lieb lemma ({name}`TauCeti.tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow`),
  $`\int |v_k|^{p_n} \, dV \to 1 - \alpha`.
* By weak convergence, $`E_g(v_k, v_k) \to Y - E_g(z, z)`
  ({name}`TauCeti.Yamabe.tendsto_energyForm_sub_self`).
* By the sharp Sobolev inequality on $`M` up to $`\varepsilon`
  ({name}`TauCeti.Yamabe.exists_integral_abs_toLp_rpow_rpow_le_mul_dirichletForm_add_mul_of_lt`),
  applied with a leading constant $`a_n / c` for some $`c` with $`\max Y 0 < c < Y(S^n)`, and since
  $`v_k \to 0` in $`L^2(M)`, $`c (1 - \alpha)^{2 / p_n} \le Y - E_g(z, z)`.
* By definition of $`Y`, $`Y \alpha^{2 / p_n} \le E_g(z, z)`
  ({name}`TauCeti.Yamabe.sInf_weakYamabeQuotient_mul_le_energyForm`).

Hence $`c (1 - \alpha)^{2 / p_n} + Y \alpha^{2 / p_n} \le Y`, and since $`2 / p_n < 1` and
{forward_lean}`c > max Y 0`, this forces $`\alpha = 1`
({name}`Real.eq_one_of_mul_rpow_add_mul_rpow_le`): no mass is lost. Then $`z \ne 0` and
$`E_g(z, z) \le Y` by weak lower semicontinuity, so $`z` minimizes $`Q_g`; and
$`E_g(v_k, v_k) \to 0` upgrades the weak convergence to convergence in $`H^1(M)`.

## Main results

* {forward}`TauCeti.Yamabe.tendsto_subseq_of_tendsto_weakYamabeQuotient`: if $`Y < Y(S^n)`, every
  minimizing sequence of $`Q_g` with unit $`p_n`-th moments has a subsequence converging in
  $`H^1(M)` to a minimizer of $`Q_g` with unit $`p_n`-th moment.
* {forward}`TauCeti.Yamabe.exists_isMinOn_weakYamabeQuotient_of_lt`: if $`Y < Y(S^n)`, the weak
  Yamabe quotient attains its infimum at a nonnegative $`w \in H^1(M)` with
  $`\int w^{p_n} \, dV = 1`.
* {forward}`TauCeti.Yamabe.exists_weakYamabeQuotient_eq_sInf_and_energyForm_eq_of_lt`: such a
  minimizer weakly solves the Yamabe equation $`L_g w = Y w^{p_n - 1}`.

The minimizer is not shown here to be smooth or positive; that is the critical regularity bootstrap
of Lee–Parker, Theorem 4.1.

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorem 4.5.
* T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. 55 (1976), 269–296.
* H. Brezis and E. Lieb, *A relation between pointwise convergence of functions and convergence of
  functionals*, Proc. Amer. Math. Soc. 88 (1983), 486–490.
-/

public section

open Bundle Filter MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- *Splitting of the critical moment.* If $`w_k \to z` almost everywhere and every $`w_k` has unit
$`p_n`-th moment, then $`\int |w_k - z|^{p_n} \, dV \to 1 - \int |z|^{p_n} \, dV`, by the
Brezis–Lieb lemma. -/
private theorem tendsto_integral_abs_toLp_sub_rpow (hn : 2 < finrank ℝ E)
    {w : ℕ → SobolevH1 I M} {z : SobolevH1 I M}
    (hw1 : ∀ k, ∫ x, |SobolevH1.toLp (w k) x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1)
    (hae : ∀ᵐ x ∂riemannianVolume I M,
      Tendsto (fun k ↦ SobolevH1.toLp (w k) x) atTop (𝓝 (SobolevH1.toLp z x))) :
    Tendsto (fun k ↦ ∫ x, |SobolevH1.toLp (w k - z) x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M) atTop
      (𝓝 (1 - ∫ x, |SobolevH1.toLp z x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I M)) := by
  have hP := criticalExponent_pos hn
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (criticalExponent (finrank ℝ E))) :=
    ⟨ENNReal.one_le_ofReal.2 (one_le_two.trans (two_lt_criticalExponent hn).le)⟩
  have hq : ENNReal.ofReal (criticalExponent (finrank ℝ E)) ≤
      ENNReal.ofReal (2 * finrank ℝ E / (finrank ℝ E - 2)) :=
    ENNReal.ofReal_le_ofReal (criticalExponent_def _).le
  -- Unit moments are unit `L^{pₙ}` norms.
  have hbdd (k : ℕ) : eLpNorm (SobolevH1.toLp (w k))
      (ENNReal.ofReal (criticalExponent (finrank ℝ E))) (riemannianVolume I M) ≤ 1 := by
    have h := SobolevH1.integral_abs_toLp_rpow_eq_norm_toLpOfLE_rpow hn hq (w k)
    rw [ENNReal.toReal_ofReal hP.le, hw1 k] at h
    have hnorm : ‖SobolevH1.toLpOfLE hn hq (w k)‖ = 1 := by
      rw [← Real.rpow_rpow_inv (norm_nonneg _) hP.ne', ← h, Real.one_rpow]
    rw [← SobolevH1.coeFn_toLpOfLE hn hq, ← Lp.eNorm_def, ← ofReal_norm, hnorm,
      ENNReal.ofReal_one]
  have hBL := TauCeti.tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow hP ENNReal.one_ne_top
    (f := fun k ↦ ⇑(SobolevH1.toLp (w k))) hbdd hae
  simp only [Real.norm_eq_abs, hw1] at hBL
  refine (tendsto_const_nhds.sub hBL).congr fun k ↦ ?_
  rw [map_sub, integral_congr_ae ((Lp.coeFn_sub (SobolevH1.toLp (w k)) (SobolevH1.toLp z)).mono
    fun x hx ↦ congrArg (|·| ^ criticalExponent (finrank ℝ E)) hx)]
  simp only [Pi.sub_apply]
  ring

/-- *No loss of mass below the sphere threshold.* In dimension $`n > 2`, suppose $`Y < Y(S^n)`. If
$`w_k` has unit $`p_n`-th moments and energies converging to $`Y`, and $`w_k \to z` weakly in
$`H^1(M)`, in $`L^2(M)` and almost everywhere, then {lean}`z` has unit $`p_n`-th moment. -/
private theorem integral_abs_toLp_rpow_eq_one_of_lt (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E))
    {w : ℕ → SobolevH1 I M} {z : SobolevH1 I M}
    (hw1 : ∀ k, ∫ x, |SobolevH1.toLp (w k) x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1)
    (hE : Tendsto (fun k ↦ energyForm I (w k) (w k)) atTop
      (𝓝 (sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}))))
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) z)))
    (hL2 : Tendsto (fun k ↦ SobolevH1.toLp (w k)) atTop (𝓝 (SobolevH1.toLp z)))
    (hae : ∀ᵐ x ∂riemannianVolume I M,
      Tendsto (fun k ↦ SobolevH1.toLp (w k) x) atTop (𝓝 (SobolevH1.toLp z x))) :
    ∫ x, |SobolevH1.toLp z x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 := by
  set P := criticalExponent (finrank ℝ E)
  set Y := sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})
  set S := sphereYamabeConstant (finrank ℝ E)
  set a := conformalCoefficient (finrank ℝ E)
  set α := ∫ x, |SobolevH1.toLp z x| ^ P ∂riemannianVolume I M
  have hP := two_lt_criticalExponent hn
  have hS0 : 0 < S := sphereYamabeConstant_pos (by omega)
  -- Compare with the sharp Sobolev inequality at a constant `c` with `max Y 0 < c < Y(Sⁿ)`.
  set c := (max Y 0 + S) / 2
  have hc0 : 0 < c := by simp only [c]; linarith [le_max_right Y 0]
  have hYc : Y < c := by simp only [c]; linarith [le_max_left Y 0]
  have hcS : c < S := by simp only [c]; linarith [max_lt hY hS0]
  obtain ⟨C, hC⟩ := exists_integral_abs_toLp_rpow_rpow_le_mul_dirichletForm_add_mul_of_lt
    (I := I) (M := M) hn (div_lt_div_of_pos_left (conformalCoefficient_pos hn) hc0 hcS)
  obtain ⟨K, -, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  have hN := tendsto_integral_abs_toLp_sub_rpow hn hw1 hae
  have hr : Tendsto (fun k ↦ ‖SobolevH1.toLp (w k - z)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [map_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_iff_norm_sub_tendsto_zero.1 hL2).pow 2
  have he : Tendsto (fun k ↦ energyForm I (w k - z) (w k - z) +
      (K + c * C) * ‖SobolevH1.toLp (w k - z)‖ ^ 2) atTop (𝓝 (Y - energyForm I z z)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_energyForm_sub_self hw hE).add (hr.const_mul (K + c * C))
  -- In the limit, the escaping mass `1 - α` costs at least `c (1 - α) ^ (2 / pₙ)` energy.
  have hlim : c * (1 - α) ^ (2 / P) ≤ Y - energyForm I z z := by
    refine le_of_tendsto_of_tendsto' ((hN.rpow_const (Or.inr (by positivity))).const_mul c) he
      fun k ↦ ?_
    have h1 := hC (w k - z)
    have h2 := conformalCoefficient_mul_dirichletForm_le hS (w k - z)
    calc c * (∫ x, |SobolevH1.toLp (w k - z) x| ^ P ∂riemannianVolume I M) ^ (2 / P)
        ≤ c * (a / c * SobolevH1.dirichletForm (w k - z) (w k - z) +
            C * ‖SobolevH1.toLp (w k - z)‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = a * SobolevH1.dirichletForm (w k - z) (w k - z) +
            c * C * ‖SobolevH1.toLp (w k - z)‖ ^ 2 := by field_simp
      _ ≤ _ := by linarith
  have hα1 : α ≤ 1 := sub_nonneg.1 (ge_of_tendsto' hN fun k ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  exact Real.eq_one_of_mul_rpow_add_mul_rpow_le (by positivity) ((div_le_one (by linarith)).2 hP.le)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα1 hc0 hYc
    (by linarith [sInf_weakYamabeQuotient_mul_le_energyForm hn z])

/-- *Compactness of Yamabe minimizing sequences below the sphere threshold.* On a closed manifold of
dimension $`n > 2`, let $`Y` be the infimum of the weak Yamabe quotient $`Q_g` over the nonzero
elements of $`H^1(M)`, and suppose $`Y < Y(S^n)`. Then every sequence $`u_k` in $`H^1(M)` with
$`\int |u_k|^{p_n} \, dV = 1` and $`Q_g(u_k) \to Y` has a subsequence converging in $`H^1(M)` to
some $`z` with $`\int |z|^{p_n} \, dV = 1` which minimizes $`Q_g`. -/
theorem tendsto_subseq_of_tendsto_weakYamabeQuotient (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E))
    {u : ℕ → SobolevH1 I M}
    (hu1 : ∀ k, ∫ x, |SobolevH1.toLp (u k) x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1)
    (hu : Tendsto (fun k ↦ weakYamabeQuotient I (u k)) atTop
      (𝓝 (sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})))) :
    ∃ z : SobolevH1 I M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) ∧
      ∫ x, |SobolevH1.toLp z x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      IsMinOn (weakYamabeQuotient I) {w : SobolevH1 I M | w ≠ 0} z := by
  have hQ {v : SobolevH1 I M} (hv : ∫ x, |SobolevH1.toLp v x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1) : weakYamabeQuotient I v = energyForm I v v := by
    rw [← subcriticalYamabeQuotient_criticalExponent,
      subcriticalYamabeQuotient_eq_of_integral_eq_one hv]
  have hE := hu.congr fun k ↦ hQ (hu1 k)
  -- A subsequence converges weakly in `H¹(M)`, in `L²(M)` by Rellich's theorem, and a.e.
  obtain ⟨z, φ₁, hφ₁, hz⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ)
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (isBounded_range_of_integral_eq_one hn (two_lt_criticalExponent hn).le hu1 hE.bddAbove_range))
    (mem_range_self (f := u))
  have hL2 : Tendsto (fun k ↦ SobolevH1.toLp (u (φ₁ k))) atTop (𝓝 (SobolevH1.toLp z)) :=
    ContinuousLinearMap.isDunfordPettis_def.1 SobolevH1.isCompactOperator_toLp.isDunfordPettis hz
  obtain ⟨φ₂, hφ₂, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hw := hz.comp hφ₂.tendsto_atTop
  have hL2w := hL2.comp hφ₂.tendsto_atTop
  have hEw := hE.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hzN := integral_abs_toLp_rpow_eq_one_of_lt hn hY (fun k ↦ hu1 _) hEw hw hL2w hae
  have hz0 : z ≠ 0 := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (criticalExponent_pos hn)
    (criticalExponent_def _).le).1 (hzN ▸ one_pos)
  -- The limit has energy at most `Y` by weak lower semicontinuity, so it minimizes.
  have hEz := le_antisymm (energyForm_self_le_of_tendsto hw hEw)
    (by simpa only [hzN, Real.one_rpow, mul_one] using
      sInf_weakYamabeQuotient_mul_le_energyForm hn z)
  refine ⟨z, φ₁ ∘ φ₂, hφ₁.comp hφ₂, tendsto_of_tendsto_energyForm hn hw hL2w (hEz ▸ hEw), hzN,
    (isMinOn_iff_eq_csInf hz0 (bddBelow_image_weakYamabeQuotient hn)).2 (hQ hzN ▸ hEz)⟩

/-- *Existence of a weak Yamabe minimizer below the sphere threshold.* On a nonempty closed
manifold of dimension $`n > 2`, if the infimum $`Y` of the weak Yamabe quotient $`Q_g` over the
nonzero elements of $`H^1(M)` satisfies $`Y < Y(S^n)`, then $`Q_g` attains $`Y` at a nonnegative
$`w \in H^1(M)` with $`\int |w|^{p_n} \, dV = 1`. -/
theorem exists_isMinOn_weakYamabeQuotient_of_lt [Nonempty M] (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E)) :
    ∃ w : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x) ∧
      ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      IsMinOn (weakYamabeQuotient I) {w : SobolevH1 I M | w ≠ 0} w := by
  have hfun : subcriticalYamabeQuotient I (criticalExponent (finrank ℝ E)) =
      weakYamabeQuotient I (M := M) := funext subcriticalYamabeQuotient_criticalExponent
  obtain ⟨u, huN, hu⟩ := exists_seq_integral_eq_one_tendsto_sInf (I := I) (M := M)
    (two_lt_criticalExponent hn).le le_rfl
  rw [hfun] at hu
  obtain ⟨z, -, -, -, hzN, hmin⟩ := tendsto_subseq_of_tendsto_weakYamabeQuotient hn hY huN hu
  -- The absolute value of `z` has the same moment and no larger quotient.
  obtain ⟨z', hz'abs, hz'Q⟩ := exists_toLp_eq_abs_and_weakYamabeQuotient_le z
  have hae : ⇑(SobolevH1.toLp z') =ᵐ[riemannianVolume I M] fun y ↦ |SobolevH1.toLp z y| :=
    hz'abs ▸ Lp.coeFn_abs _
  have hz'N : ∫ y, |SobolevH1.toLp z' y| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1 :=
    hzN ▸ integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy, abs_abs])
  exact ⟨z', hae.mono fun y hy ↦ hy ▸ abs_nonneg _, hz'N,
    isMinOn_iff.2 fun v hv ↦ hz'Q.trans (isMinOn_iff.1 hmin v hv)⟩

/-- *The Yamabe equation below the sphere threshold.* On a nonempty closed manifold of dimension
$`n > 2`, if the infimum $`Y` of the weak Yamabe quotient over the nonzero elements of $`H^1(M)`
satisfies $`Y < Y(S^n)`, there is a nonnegative $`w \in H^1(M)` with $`\int w^{p_n} \, dV = 1` and
$`Q_g(w) = Y` which weakly solves the Yamabe equation $`L_g w = Y w^{p_n - 1}`:
$`E_g(w, v) = Y \int w^{p_n - 1} v \, dV` for every $`v \in H^1(M)`. -/
theorem exists_weakYamabeQuotient_eq_sInf_and_energyForm_eq_of_lt [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E)) :
    ∃ w : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x) ∧
      ∫ x, SobolevH1.toLp w x ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      weakYamabeQuotient I w = sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ∧
      ∀ v : SobolevH1 I M, energyForm I w v =
        sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) *
          ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) * SobolevH1.toLp v x
            ∂riemannianVolume I M := by
  have hP := two_lt_criticalExponent hn
  have hfun : subcriticalYamabeQuotient I (criticalExponent (finrank ℝ E)) =
      weakYamabeQuotient I (M := M) := funext subcriticalYamabeQuotient_criticalExponent
  obtain ⟨w, hw0, hwN, hmin⟩ := exists_isMinOn_weakYamabeQuotient_of_lt (I := I) (M := M) hn hY
  have hw : w ≠ 0 := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (criticalExponent_pos hn)
    (criticalExponent_def _).le).1 (hwN ▸ one_pos)
  have hY' := (isMinOn_iff_eq_csInf hw (bddBelow_image_weakYamabeQuotient hn)).1 hmin
  refine ⟨w, hw0, ?_, hY', fun v ↦ ?_⟩
  · rw [← hwN]
    exact integral_congr_ae (hw0.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])
  have hloc : IsLocalMin (subcriticalYamabeQuotient I (criticalExponent (finrank ℝ E))) w :=
    hfun ▸ hmin.isLocalMin (isOpen_ne.mem_nhds hw)
  rw [energyForm_eq_of_isLocalMin_subcriticalYamabeQuotient (by linarith) le_rfl hloc v, hwN,
    Real.one_rpow, mul_one, hfun, hY']
  congr 1
  refine integral_congr_ae (hw0.mono fun x hx ↦ ?_)
  dsimp only
  rw [abs_of_nonneg hx, ← Real.rpow_add_one' hx (by linarith)]
  ring_nf

end TauCeti.Yamabe
