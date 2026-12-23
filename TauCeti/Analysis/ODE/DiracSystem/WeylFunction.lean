/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
public import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weyl discs and the Weyl function of the Dirac system

Let $`q` be a potential and let $`\Theta = (A, C)` and $`\Phi = (B, D)` be the Neumann and Dirichlet
solutions of the Dirac system $`\Omega X' = z X - Q_q X`, the columns of the fundamental matrix
$`M_q(t, z) = [[A, B], [C, D]]` ({name}`TauCeti.diracFundamentalMatrix`). For $`w \in \mathbb{C}`
the solution $`\Phi + w\Theta = M_q(\cdot, z)(w, 1)` is written $`(u, v)`.

For $`z` in the upper half-plane and $`t \ge 0`, the *Weyl disc* ({forward}`TauCeti.diracWeylDisc`)
is
$`D_t(z) = \{w : \operatorname{Im} z \int_0^t |\Phi(s, z) + w\Theta(s, z)|^2 \, ds \le \operatorname{Im} w\}`.
By the Christoffel–Darboux identity ({name}`TauCeti.im_conj_mul_diracFundamentalMatrix_mulVec`),
$`\operatorname{Im}(\operatorname{conj}(u(t)) v(t))` equals
$`-\operatorname{Im} w + \operatorname{Im} z \int_0^t |\Phi + w\Theta|^2`, so $`D_t(z)` is also
described at the single time $`t`:

* {forward}`TauCeti.mem_diracWeylDisc_iff_im_conj_mul_nonpos`: $`w \in D_t(z)` iff
  $`\operatorname{Im}(\operatorname{conj}(u(t)) v(t)) \le 0`;
* {forward}`TauCeti.mem_diracWeylDisc_iff_norm_le`: $`w \in D_t(z)` iff
  $`|\tilde{E}(t, z) + w E(t, z)|` is at most $`|\tilde{E}^\#(t, z) + w E^\#(t, z)|`, for the
  Hermite–Biehler functions $`E = A - iC` and $`\tilde{E} = B - iD`
  ({name}`TauCeti.diracHermiteBiehler`, {name}`TauCeti.diracHermiteBiehlerDirichlet`), since
  $`u - iv` and $`u + iv` are $`\tilde{E} + wE` and $`\tilde{E}^\# + wE^\#` at time $`t`;
* {forward}`TauCeti.diracWeylDisc_eq_closedBall`: for $`t > 0` and $`\operatorname{Im} z > 0`,
  $`D_t(z)` is a closed disc of radius
  $`1 / (2 \operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds)`, because
  $`|E|^2 - |E^\#|^2 = 4 \operatorname{Im} z \int_0^t |\Theta|^2` and
  $`E \tilde{E}^\# - \tilde{E} E^\# = 2i`;
* {forward}`TauCeti.neg_div_mem_diracWeylDisc`: the point $`-\tilde{E}(t, z) / E(t, z)`, where
  $`u - iv` vanishes, lies in $`D_t(z)`;
* {forward}`TauCeti.diracWeylDisc_subset_diracWeylDisc`: the discs decrease in $`t`.

*The limit point property.* For $`\operatorname{Im} z > 0` the Neumann solution is not
square-integrable on $`(0, \infty)`
({forward}`TauCeti.not_integrableOn_norm_sq_diracFundamentalMatrix`), so
$`\int_0^t |\Theta(s, z)|^2 \, ds \to \infty`
({forward}`TauCeti.tendsto_integral_norm_sq_diracFundamentalMatrix_atTop`), the radii shrink to
$`0`, and the nested discs meet in a single point, the *Weyl function* $`m(z)`
({forward}`TauCeti.diracWeylFunction`, {forward}`TauCeti.iInter₂_diracWeylDisc_eq_singleton`). It is
the unique $`w` for which $`\Phi + w\Theta` is square-integrable on $`(0, \infty)`
({forward}`TauCeti.integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff`),
$`\operatorname{Im} m(z) > 0` ({forward}`TauCeti.im_diracWeylFunction_pos`), and
$`-\tilde{E}(t, z) / E(t, z) \to m(z)` as $`t \to \infty` with error at most the diameter of
$`D_t(z)` ({forward}`TauCeti.norm_neg_div_sub_diracWeylFunction_le`,
{forward}`TauCeti.tendsto_neg_div_diracWeylFunction`). For the zero potential $`m = i`
({forward}`TauCeti.diracWeylFunction_zero_potential`).

The proof of the limit point property is the classical one. If $`\Theta` were square-integrable,
pick $`w` in every disc; then $`\Phi + w\Theta`, and hence $`\Phi`, would be square-integrable too,
while $`1 = |AD - BC| \le (|A|^2 + |B|^2 + |C|^2 + |D|^2) / 2` at every time, by $`\det M = 1`.

## References

* R. Romanov, _Canonical systems and de Branges spaces_, arXiv:1408.6022, §8, Theorem 15 and
  Lemma 23.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate Filter Topology Metric

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z w : ℂ}

/-- The *Weyl disc* $`D_t(z)` of the Dirac system with potential {lean}`q`: the set of
$`w \in \mathbb{C}` with
$`\operatorname{Im} z \int_0^t |\Phi(s, z) + w \Theta(s, z)|^2 \, ds \le \operatorname{Im} w`, where
$`\Theta = (A, C)` and $`\Phi = (B, D)` are the Neumann and Dirichlet solutions, so that
$`\Phi + w\Theta = M_q(\cdot, z)(w, 1)`. -/
def diracWeylDisc (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : Set ℂ :=
  {w | z.im * ∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im}

/-- Membership in the Weyl disc: $`w \in D_t(z)` iff
$`\operatorname{Im} z \int_0^t |\Phi(s, z) + w \Theta(s, z)|^2 \, ds \le \operatorname{Im} w`. -/
@[simp]
theorem mem_diracWeylDisc :
    w ∈ diracWeylDisc q t z ↔
      z.im * ∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
        ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) ≤ w.im :=
  Iff.rfl

/-- $`w \in D_t(z)` exactly when the solution $`(u, v) = \Phi + w\Theta` satisfies
$`\operatorname{Im}(\operatorname{conj}(u, v)) \le 0` at time {lean}`t`. -/
theorem mem_diracWeylDisc_iff_im_conj_mul_nonpos (hq : IntegrableOn q (uIcc 0 t)) :
    w ∈ diracWeylDisc q t z ↔
      (conj ((diracFundamentalMatrix q t z *ᵥ ![w, 1]) 0) *
        (diracFundamentalMatrix q t z *ᵥ ![w, 1]) 1).im ≤ 0 := by
  have h := im_conj_mul_diracFundamentalMatrix_mulVec hq z ![w, 1]
  simp only [cons_val_zero, cons_val_one, mul_one, conj_im] at h
  rw [mem_diracWeylDisc, ← h]
  constructor <;> intro h' <;> linarith

/-- $`w \in D_t(z)` exactly when
$`|\tilde{E}(t, z) + w E(t, z)| \le |\tilde{E}^\#(t, z) + w E^\#(t, z)|`, with the Hermite–Biehler
functions $`E = A - iC`, $`\tilde{E} = B - iD` and their reflections
$`E^\#(t, z) = \operatorname{conj}(E(t, \operatorname{conj}(z)))`,
$`\tilde{E}^\#(t, z) = \operatorname{conj}(\tilde{E}(t, \operatorname{conj}(z)))`. -/
theorem mem_diracWeylDisc_iff_norm_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    w ∈ diracWeylDisc q t z ↔
      ‖diracHermiteBiehlerDirichlet q t z + w * diracHermiteBiehler q t z‖ ≤
        ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
          w * conj (diracHermiteBiehler q t (conj z))‖ := by
  rw [mem_diracWeylDisc_iff_im_conj_mul_nonpos (uIcc_of_le ht ▸ hq),
    conj_diracHermiteBiehler_conj hq ht, conj_diracHermiteBiehlerDirichlet_conj hq ht,
    diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_one]
  -- With `(u, v) = Φ + wΘ` at time `t`, `|u - iv|² - |u + iv|² = 4 Im (conj u v)`.
  generalize diracFundamentalMatrix q t z 0 0 = a
  generalize diracFundamentalMatrix q t z 0 1 = b
  generalize diracFundamentalMatrix q t z 1 0 = c
  generalize diracFundamentalMatrix q t z 1 1 = d
  have key : ‖b - I * d + w * (a - I * c)‖ ^ 2 - ‖b + I * d + w * (a + I * c)‖ ^ 2 =
      4 * (conj (a * w + b) * (c * w + d)).im := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      I_re, I_im, conj_re, conj_im]
    ring
  constructor <;> intro h <;> linarith

/-- The Weyl disc $`D_t(z)` is closed. -/
theorem isClosed_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    IsClosed (diracWeylDisc q t z) := by
  have h : diracWeylDisc q t z = {w | ‖diracHermiteBiehlerDirichlet q t z +
      w * diracHermiteBiehler q t z‖ ≤ ‖conj (diracHermiteBiehlerDirichlet q t (conj z)) +
        w * conj (diracHermiteBiehler q t (conj z))‖} :=
    Set.ext fun _ ↦ mem_diracWeylDisc_iff_norm_le hq ht
  rw [h]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- In the closed upper half-plane, the point $`-\tilde{E}(t, z) / E(t, z)`, where $`u - iv`
vanishes for the solution $`(u, v) = \Phi + w\Theta`, lies in the Weyl disc $`D_t(z)`. -/
theorem neg_div_mem_diracWeylDisc (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z ∈ diracWeylDisc q t z := by
  rw [mem_diracWeylDisc_iff_norm_le hq ht, div_mul_cancel₀ _ (diracHermiteBiehler_ne_zero hq ht hz),
    add_neg_cancel, norm_zero]
  exact norm_nonneg _

/-- *The Weyl disc is a disc.* For $`t > 0` and $`\operatorname{Im} z > 0`, $`D_t(z)` is the closed
disc of radius $`1 / (2 \operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds)` centred at
$`-(\operatorname{conj}(E) \tilde{E} - \operatorname{conj}(E^\#) \tilde{E}^\#) / (|E|^2 - |E^\#|^2)`,
with $`E = E(t, z)`, $`\tilde{E} = \tilde{E}(t, z)` and the reflections
$`E^\#(t, z) = \operatorname{conj}(E(t, \operatorname{conj}(z)))`,
$`\tilde{E}^\#(t, z) = \operatorname{conj}(\tilde{E}(t, \operatorname{conj}(z)))`. -/
theorem diracWeylDisc_eq_closedBall (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t) (hz : 0 < z.im) :
    diracWeylDisc q t z = closedBall
      (-(conj (diracHermiteBiehler q t z) * diracHermiteBiehlerDirichlet q t z -
          diracHermiteBiehler q t (conj z) * conj (diracHermiteBiehlerDirichlet q t (conj z))) /
        (‖diracHermiteBiehler q t z‖ ^ 2 - ‖diracHermiteBiehler q t (conj z)‖ ^ 2 : ℝ))
      (2 * z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  ext w
  rw [mem_diracWeylDisc_iff_norm_le hq ht.le, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  -- `k = |E|² - |E#|² = 4 Im z ∫₀ᵗ |Θ|²` is positive, and `|E E~# - E~ E#| = |2i| = 2`.
  have hk := norm_sub_I_mul_sq_sub_norm_conj_sq_diracFundamentalMatrix hq ht.le z 0
  rw [← diracHermiteBiehler_def, ← diracHermiteBiehler_def, RCLike.norm_conj] at hk
  have hdet := diracHermiteBiehler_mul_conj_sub_mul_conj hq ht.le (z := z)
  have hpos := mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z 0)
  generalize ∫ s in (0 : ℝ)..t,
    (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2) = J
    at hk hpos ⊢
  generalize diracHermiteBiehler q t z = b at hk hdet ⊢
  generalize diracHermiteBiehlerDirichlet q t z = a at hdet ⊢
  generalize diracHermiteBiehler q t (conj z) = d at hk hdet ⊢
  generalize diracHermiteBiehlerDirichlet q t (conj z) = c at hdet ⊢
  set k : ℝ := ‖b‖ ^ 2 - ‖d‖ ^ 2 with hk'
  have hk0 : 0 < k := by rw [hk, mul_assoc]; exact mul_pos four_pos hpos
  -- Completing the square: `k (|a + wb|² - |c + wd|²) = |kw + β|² - |bc - ad|²` for the
  -- reflected `c`, `d`, with `β = conj b a - conj d c` and `bc - ad = 2i`.
  have key : k * (‖a + w * b‖ ^ 2 - ‖conj c + w * conj d‖ ^ 2) =
      ‖(k : ℂ) * w + (conj b * a - d * conj c)‖ ^ 2 - ‖b * conj c - a * conj d‖ ^ 2 := by
    simp only [hk', ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
      mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [hdet, norm_mul, Complex.norm_two, norm_I, mul_one] at key
  -- `|w - c₀| = |kw + β| / k` for the centre `c₀ = -β / k`, and the radius is `2 / k`.
  have hw : w - -(conj b * a - d * conj c) / (k : ℂ) =
      ((k : ℂ) * w + (conj b * a - d * conj c)) / k := by
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    field_simp
    ring
  have hr : (2 * z.im * J)⁻¹ = 2 / k := by
    rw [hk]
    field_simp
    ring
  rw [hw, norm_div, norm_real, Real.norm_of_nonneg hk0.le, hr, div_le_div_iff_of_pos_right hk0]
  have hN := norm_nonneg ((k : ℂ) * w + (conj b * a - d * conj c))
  generalize ‖(k : ℂ) * w + (conj b * a - d * conj c)‖ = N at key hN ⊢
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- *The Weyl discs are nested.* In the closed upper half-plane, $`D_t(z) \subseteq D_s(z)` for
$`0 \le s \le t`. -/
theorem diracWeylDisc_subset_diracWeylDisc {s : ℝ} (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hz : 0 ≤ z.im) : diracWeylDisc q t z ⊆ diracWeylDisc q s z := fun w hw ↦ by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hz) hw
  exact intervalIntegral.integral_mono_interval le_rfl hs hst
    (Eventually.of_forall fun _ ↦ by positivity)
    (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec hq (hs.trans hst) z _)

/-- In the upper half-plane, the Weyl discs $`D_t(z)`, $`t \ge 0`, have a common point. -/
theorem exists_forall_mem_diracWeylDisc (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    ∃ w, ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z := by
  -- The discs `D_{n + 1}(z)` are nested, nonempty and closed, and `D_1(z)` is compact.
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ ↦ diracWeylDisc q (n + 1) z)
    (fun n ↦ diracWeylDisc_subset_diracWeylDisc (hq.integrableOn_Icc_of_Ici _) (by positivity)
      (by simp) hz.le)
    (fun n ↦ ⟨_, neg_div_mem_diracWeylDisc (hq.integrableOn_Icc_of_Ici _) (by positivity) hz.le⟩)
    (by
      simp only [Nat.cast_zero, zero_add]
      rw [diracWeylDisc_eq_closedBall (hq.integrableOn_Icc_of_Ici 1) one_pos hz]
      exact isCompact_closedBall _ _)
    (fun n ↦ isClosed_diracWeylDisc (hq.integrableOn_Icc_of_Ici _) (by positivity))
  refine ⟨w, fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact diracWeylDisc_subset_diracWeylDisc (hq.integrableOn_Icc_of_Ici _) ht (by linarith) hz.le
    (mem_iInter.1 hw n)

/-- $`|Y(s)|^2` is almost everywhere strongly measurable on $`(0, \infty)` for every solution
$`Y(s) = M(s, z) v`. -/
private theorem aestronglyMeasurable_norm_sq_diracFundamentalMatrix_mulVec
    (hq : LocallyIntegrableOn q (Ici 0)) (z : ℂ) (v : Fin 2 → ℂ) :
    AEStronglyMeasurable (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ v) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ v) 1‖ ^ 2) (volume.restrict (Ioi 0)) := by
  have hc (i : Fin 2) := (continuous_apply i).comp_continuousOn
    (isDiracSolution_diracFundamentalMatrix_mulVec hq z v).continuousOn
  exact (((((hc 0).norm).pow 2).add (((hc 1).norm).pow 2)).mono Ioi_subset_Ici_self)
    |>.aestronglyMeasurable measurableSet_Ioi

/-- If the solutions $`M(\cdot, z) v` and $`M(\cdot, z) v'` are square-integrable on $`(0, \infty)`,
so is $`M(\cdot, z) (a v + b v')`. -/
private theorem integrableOn_norm_sq_diracFundamentalMatrix_mulVec_smul_add_smul
    (hq : LocallyIntegrableOn q (Ici 0)) {v v' : Fin 2 → ℂ}
    (hv : IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ v) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ v) 1‖ ^ 2) (Ioi 0))
    (hv' : IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ v') 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ v') 1‖ ^ 2) (Ioi 0)) (a b : ℂ) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ (a • v + b • v')) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ (a • v + b • v')) 1‖ ^ 2) (Ioi 0) := by
  refine ((hv.const_mul (2 * ‖a‖ ^ 2)).add (hv'.const_mul (2 * ‖b‖ ^ 2))).mono'
    (aestronglyMeasurable_norm_sq_diracFundamentalMatrix_mulVec hq z _)
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h (i : Fin 2) := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
    (a * (diracFundamentalMatrix q s z *ᵥ v) i) (b * (diracFundamentalMatrix q s z *ᵥ v') i))
    2).trans add_sq_le
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
    mul_pow] at h ⊢
  nlinarith [h 0, h 1]

/-- If {lean}`w` lies in every Weyl disc $`D_t(z)`, $`\operatorname{Im} z > 0`, then
$`\Phi + w\Theta` is square-integrable on $`(0, \infty)`. -/
private theorem integrableOn_norm_sq_of_forall_mem_diracWeylDisc
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (hw : ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (w.im / z.im) 0
    (fun n ↦ ?_) tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).1
      (intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec (hq.integrableOn_Icc_of_Ici n)
        n.cast_nonneg z _)
  · rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (by positivity),
      le_div_iff₀ hz, mul_comm]
    exact hw n n.cast_nonneg

/-- At every time, $`|A|^2 + |B|^2 + |C|^2 + |D|^2 \ge 2` for the entries of the fundamental matrix,
because $`AD - BC = 1`. -/
private theorem two_le_norm_sq_diracFundamentalMatrix (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) :
    2 ≤ ‖diracFundamentalMatrix q t z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q t z 1 0‖ ^ 2 +
      (‖diracFundamentalMatrix q t z 0 1‖ ^ 2 + ‖diracFundamentalMatrix q t z 1 1‖ ^ 2) := by
  have hdet := det_diracFundamentalMatrix hq z
  rw [det_fin_two] at hdet
  have h1 := congrArg norm hdet
  rw [norm_one] at h1
  have h2 : (1 : ℝ) ≤ _ := h1 ▸ norm_sub_le _ _
  rw [norm_mul, norm_mul] at h2
  nlinarith [sq_nonneg (‖diracFundamentalMatrix q t z 0 0‖ - ‖diracFundamentalMatrix q t z 1 1‖),
    sq_nonneg (‖diracFundamentalMatrix q t z 0 1‖ - ‖diracFundamentalMatrix q t z 1 0‖)]

/-- *The limit point property.* In the upper half-plane the Neumann solution $`\Theta = (A, C)` of
the Dirac system is not square-integrable on $`(0, \infty)`. -/
theorem not_integrableOn_norm_sq_diracFundamentalMatrix (hq : LocallyIntegrableOn q (Ici 0))
    (hz : 0 < z.im) :
    ¬ IntegrableOn (fun s ↦ ‖diracFundamentalMatrix q s z 0 0‖ ^ 2 +
      ‖diracFundamentalMatrix q s z 1 0‖ ^ 2) (Ioi 0) := by
  intro hΘ
  obtain ⟨w, hw⟩ := exists_forall_mem_diracWeylDisc hq hz
  have hY := integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz hw
  -- `Φ = (Φ + wΘ) - wΘ` is square-integrable too.
  have hΦ := integrableOn_norm_sq_diracFundamentalMatrix_mulVec_smul_add_smul hq hY
    (v' := Pi.single 0 1) (by simpa only [mulVec_single_one, col_apply] using hΘ) 1 (-w)
  have h01 : (1 : ℂ) • ![w, 1] + (-w) • Pi.single 0 1 = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  simp only [h01, mulVec_single_one, col_apply] at hΦ
  -- But `|Θ|² + |Φ|² ≥ 2` at every time, by `det M = 1`.
  exact MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm two_pos 0
    ((eventually_gt_atTop 0).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (two_le_norm_sq_diracFundamentalMatrix (hq.integrableOn_uIcc_of_Ici hs.le) z).trans
        (le_abs_self _))
    (hΘ.add hΦ)

/-- The Neumann energy $`\int_0^t |\Theta(r, z)|^2 \, dr` is monotone in $`t \ge 0`, for the Neumann
solution $`\Theta = (A, C)`. -/
theorem integral_norm_sq_diracFundamentalMatrix_mono {s : ℝ} (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (z : ℂ) :
    ∫ r in (0 : ℝ)..s, (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 +
      ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) ≤
    ∫ r in (0 : ℝ)..t, (‖diracFundamentalMatrix q r z 0 0‖ ^ 2 +
      ‖diracFundamentalMatrix q r z 1 0‖ ^ 2) := by
  have hi := intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec hq (hs.trans hst) z
    (Pi.single 0 1)
  simp only [mulVec_single_one, col_apply] at hi
  exact intervalIntegral.integral_mono_interval le_rfl hs hst
    (Eventually.of_forall fun _ ↦ by positivity) hi

/-- In the upper half-plane, $`\int_0^t |\Theta(s, z)|^2 \, ds \to \infty` as $`t \to \infty`, for
the Neumann solution $`\Theta = (A, C)`. -/
theorem tendsto_integral_norm_sq_diracFundamentalMatrix_atTop
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))
      atTop atTop := by
  have hi (T : ℝ) (hT : 0 ≤ T) := by
    simpa only [mulVec_single_one, col_apply] using
      intervalIntegrable_norm_sq_diracFundamentalMatrix_mulVec (hq.integrableOn_Icc_of_Ici T) hT z
        (Pi.single 0 1)
  -- The integral is monotone in `t ≥ 0`; if it were bounded, `Θ` would be square-integrable.
  refine tendsto_atTop_atTop.2 fun B ↦ ?_
  by_contra! h
  refine not_integrableOn_norm_sq_diracFundamentalMatrix hq hz <|
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 (fun n ↦ ?_)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).1 (hi n n.cast_nonneg)
  · obtain ⟨t, hnt, ht⟩ := h n
    rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (by positivity)]
    exact (integral_norm_sq_diracFundamentalMatrix_mono (hq.integrableOn_Icc_of_Ici t)
      n.cast_nonneg hnt z).trans ht.le

/-- Two points of the Weyl disc $`D_t(z)`, $`t > 0`, $`\operatorname{Im} z > 0`, are at distance at
most its diameter $`1 / (\operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds)`. -/
theorem norm_sub_le_of_mem_diracWeylDisc {w' : ℂ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (hz : 0 < z.im) (hw : w ∈ diracWeylDisc q t z) (hw' : w' ∈ diracWeylDisc q t z) :
    ‖w - w'‖ ≤ (z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  rw [diracWeylDisc_eq_closedBall hq ht hz, mem_closedBall] at hw hw'
  have h := (dist_triangle_right w w' _).trans (add_le_add hw hw')
  rw [dist_eq_norm] at h
  refine h.trans_eq ?_
  rw [← two_mul, mul_assoc, mul_inv, mul_inv_cancel_left₀ two_ne_zero]

/-- The *Weyl function* $`m(z)` of the Dirac system with potential {lean}`q`. For {lean}`z` in the
upper half-plane and {lean}`q` locally integrable on $`[0, \infty)` it is the unique point common to
all Weyl discs $`D_t(z)`, $`t \ge 0` ({forward}`TauCeti.iInter₂_diracWeylDisc_eq_singleton`);
outside the upper half-plane its value is not meaningful. -/
noncomputable def diracWeylFunction (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  Classical.epsilon fun w ↦ ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z

/-- The Weyl function lies in every Weyl disc. -/
theorem diracWeylFunction_mem_diracWeylDisc (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (ht : 0 ≤ t) : diracWeylFunction q z ∈ diracWeylDisc q t z :=
  Classical.epsilon_spec (exists_forall_mem_diracWeylDisc hq hz) t ht

/-- The Weyl function is the only point lying in every Weyl disc. -/
theorem eq_diracWeylFunction_of_forall_mem (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im)
    (hw : ∀ t, 0 ≤ t → w ∈ diracWeylDisc q t z) : w = diracWeylFunction q z := by
  -- The diameters `1 / (Im z ∫₀ᵗ |Θ|²)` of the discs tend to `0`.
  have hlim := ((tendsto_integral_norm_sq_diracFundamentalMatrix_atTop hq hz).const_mul_atTop
    hz).inv_tendsto_atTop
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim ?_))
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact norm_sub_le_of_mem_diracWeylDisc (hq.integrableOn_Icc_of_Ici t) ht hz (hw t ht.le)
    (diracWeylFunction_mem_diracWeylDisc hq hz ht.le)

/-- *The limit point property.* In the upper half-plane the Weyl discs $`D_t(z)`, $`t \ge 0`, meet
in the single point $`m(z)`. -/
theorem iInter₂_diracWeylDisc_eq_singleton (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    ⋂ t ≥ (0 : ℝ), diracWeylDisc q t z = {diracWeylFunction q z} := by
  ext w
  simp only [mem_iInter₂, mem_singleton_iff, ge_iff_le]
  exact ⟨eq_diracWeylFunction_of_forall_mem hq hz,
    fun h t ht ↦ h ▸ diracWeylFunction_mem_diracWeylDisc hq hz ht⟩

/-- *The Weyl solution.* $`\Phi + m(z) \Theta` is square-integrable on $`(0, \infty)`, and $`m(z)`
is the only {lean}`w` with $`\Phi + w\Theta` square-integrable on $`(0, \infty)`. -/
theorem integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff
    (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix q s z *ᵥ ![w, 1]) 1‖ ^ 2) (Ioi 0) ↔ w = diracWeylFunction q z := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz
    fun t ht ↦ diracWeylFunction_mem_diracWeylDisc hq hz ht⟩
  by_contra hne
  have hm := integrableOn_norm_sq_of_forall_mem_diracWeylDisc hq hz
    fun t ht ↦ diracWeylFunction_mem_diracWeylDisc hq hz ht
  set m := diracWeylFunction q z
  -- `Θ = ((Φ + wΘ) - (Φ + mΘ)) / (w - m)` would be square-integrable.
  have hΘ := integrableOn_norm_sq_diracFundamentalMatrix_mulVec_smul_add_smul hq hw hm
    (w - m)⁻¹ (-(w - m)⁻¹)
  have h10 : (w - m)⁻¹ • ![w, 1] + (-(w - m)⁻¹) • ![m, 1] = Pi.single 0 1 := by
    have := sub_ne_zero.2 hne
    ext i
    fin_cases i
    · simp [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ this]
    · simp
  rw [h10] at hΘ
  exact not_integrableOn_norm_sq_diracFundamentalMatrix hq hz
    (by simpa only [mulVec_single_one, col_apply] using hΘ)

/-- The Weyl function lies in the upper half-plane. -/
theorem im_diracWeylFunction_pos (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    0 < (diracWeylFunction q z).im := by
  refine lt_of_lt_of_le (mul_pos hz ?_) (diracWeylFunction_mem_diracWeylDisc hq hz zero_le_one)
  exact integral_norm_sq_diracFundamentalMatrix_mulVec_pos (hq.integrableOn_Icc_of_Ici 1) one_pos
    z fun h ↦ by simpa using congrFun h 1

/-- *Approximation of the Weyl function.* For $`t > 0` and $`\operatorname{Im} z > 0`,
$`-\tilde{E}(t, z) / E(t, z)` is within the diameter
$`1 / (\operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds)` of the Weyl disc $`D_t(z)` from
$`m(z)`. -/
theorem norm_neg_div_sub_diracWeylFunction_le (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 < t)
    (hz : 0 < z.im) :
    ‖-diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z - diracWeylFunction q z‖ ≤
      (z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 0‖ ^ 2))⁻¹ := by
  exact norm_sub_le_of_mem_diracWeylDisc (hq.integrableOn_Icc_of_Ici t) ht hz
    (neg_div_mem_diracWeylDisc (hq.integrableOn_Icc_of_Ici t) ht.le hz.le)
    (diracWeylFunction_mem_diracWeylDisc hq hz ht.le)

/-- In the upper half-plane, $`-\tilde{E}(t, z) / E(t, z) \to m(z)` as $`t \to \infty`. -/
theorem tendsto_neg_div_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) (hz : 0 < z.im) :
    Tendsto (fun t ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z) atTop
      (𝓝 (diracWeylFunction q z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_integral_norm_sq_diracFundamentalMatrix_atTop hq hz).const_mul_atTop
      hz).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact norm_neg_div_sub_diracWeylFunction_le hq ht hz

/-- *The free Dirac system.* For the zero potential the Weyl function is $`m(z) = i` in the upper
half-plane, since $`-\tilde{E}(t, z) / E(t, z) = i` for every $`t \ge 0`. -/
theorem diracWeylFunction_zero_potential (hz : 0 < z.im) : diracWeylFunction 0 z = I := by
  have hq : LocallyIntegrableOn (0 : ℝ → ℂ) (Ici 0) := locallyIntegrableOn_zero
  refine (eq_diracWeylFunction_of_forall_mem hq hz fun t ht ↦ ?_).symm
  have hqt : IntegrableOn (0 : ℝ → ℂ) (Icc 0 t) := integrableOn_zero
  have hE := diracHermiteBiehler_ne_zero hqt ht hz.le
  convert neg_div_mem_diracWeylDisc hqt ht hz.le using 1
  rw [eq_div_iff hE]
  simp only [diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    diracFundamentalMatrix_zero_potential]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    neg_sub, sub_neg_eq_add]
  linear_combination (-sin (t * z)) * I_sq

end TauCeti
