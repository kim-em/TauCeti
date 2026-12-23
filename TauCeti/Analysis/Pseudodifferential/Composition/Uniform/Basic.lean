/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.LatticeDecomposition
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition of symbols with uniform estimates

Let $`p` and $`a` be symbols of orders $`m'` and $`m` on $`\mathbb{R}^n` whose estimates
$`\|\partial_x^\alpha \partial_\xi^\beta a(x, \xi)\| \le C_{\alpha,\beta} \langle\xi\rangle^{m - |\beta|}`
hold uniformly in the position ({name}`TauCeti.Symbol.IsUniform`). Their quantizations act on
Schwartz space ({name}`TauCeti.Symbol.quantizeUniformCLM`), and this file shows that
$`\operatorname{Op}(p) \circ \operatorname{Op}(a)` is again the quantization of a symbol of order
$`m' + m` with estimates uniform in the position
({forward}`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`, realized explicitly by
{name}`TauCeti.Symbol.uniformSharp` in
{module}`TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp`). The composition symbol
$`p \# a` of {name}`TauCeti.Symbol.sharp` is only defined when $`a` has compact spatial support,
since it is built from the Fourier transforms of the position slices of $`a`; a uniform symbol such
as $`a = 1` has no such Fourier transforms. With this theorem the uniform symbols form an algebra
under composition; for instance $`J^t \circ \operatorname{Op}(a)` is the quantization of a uniform
symbol for every Bessel multiplier $`J^t`, which gives the Sobolev mapping of uniform symbols at
every order
({name (scope := "TauCeti.Analysis.Pseudodifferential.UniformSobolev")}`TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`).

## The construction

Cut $`a` into the pieces $`a_j(x, \xi) = \chi(x - j) a(x, \xi)`, $`j \in \mathbb{Z}^n`, by the
integer translates of the bump $`\chi = \operatorname{latticeBump}(n)`, a smooth partition of unity.
The pieces have compact spatial support in balls of radius $`\sqrt{n}` about the lattice points,
with symbol estimates independent of $`j`, so $`p \# a_j` is defined. Its estimates are uniform in
$`j`, because the Fourier transforms of the slices of $`a_j` are bounded by the $`L^1` norms of the
slices and their derivatives, which do not depend on where the piece sits. Away from $`j`,
$`p \# a_j` decays faster than every power of the distance: the commutator identity

$`(x - z)_j (p \# b) = p \# ((y - z)_j b) + i (\partial_{\xi_j} p) \# b`,

which comes from the commutator of $`\operatorname{Op}(p)` with a coordinate function
({name}`TauCeti.Symbol.coordSub_smul_coefficient_sharp`), trades a factor $`(x - j)_k` for a
frequency derivative of $`p` or a factor bounded on the support of $`a_j`. So every mixed derivative
of $`p \# a_j` is bounded by $`C \langle x - j\rangle^{-2n} \langle\xi\rangle^{m' + m - |\beta|}`,
and these bounds are summable over the lattice uniformly in $`x`. The series $`c = \sum_j p \# a_j`
therefore converges, with all its derivatives, to a symbol of order $`m' + m` with uniform
estimates; the derivatives of the sum are the sums of the derivatives because the bounds are
summable near each point ({name}`TauCeti.Symbol.exists_isUniform_hasSum_coefficient`). The pieces
$`a_j`, the uniform decay of the Fourier transforms of their slices and the summation of the series
are the lattice decomposition of {module}`TauCeti.Analysis.Pseudodifferential.LatticeDecomposition`.

Finally $`\operatorname{Op}(c) = \operatorname{Op}(p) \circ \operatorname{Op}(a)`. On a Schwartz
function $`u`, $`\operatorname{Op}(p \# a_j) u = \operatorname{Op}(p) (\chi(\cdot - j) w)` with
$`w = \operatorname{Op}(a) u`, and the series $`\sum_j \chi(\cdot - j) w` converges to $`w` in
Schwartz space ({name}`SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub`), on which
$`\operatorname{Op}(p)` is continuous. On the other side
$`\sum_j \operatorname{Op}(p \# a_j) u (x) = \operatorname{Op}(c) u (x)` by dominated convergence in
the frequency.

## Main results

* {forward}`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`: *composition of uniform
  symbols*. The composition of the quantizations of two uniform symbols of orders $`m'` and $`m` is
  the quantization of a uniform symbol of order $`m' + m`. The symbol is unique
  ({name}`TauCeti.Symbol.quantizeSchwartzValue_injective`); when $`a` has compact spatial support it
  is $`p \# a` ({name}`TauCeti.Symbol.coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq`).
* {forward}`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq` and
  {forward}`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_uniformSharp`: *the asymptotic expansion
  of the composition*. The symbol $`c`, given by {name}`TauCeti.Symbol.uniformSharp` applied to
  $`p`, $`a` and the uniformity proof $`ha`, of $`\operatorname{Op}(p) \circ \operatorname{Op}(a)`
  satisfies $`c \sim \sum_k \operatorname{sharpTerm}(p, a, k)` with remainders
  $`c - \sum_{k < N} \operatorname{sharpTerm}(p, a, k)` of order $`m' + m - N` whose estimates are
  uniform in the position.

## The expansion

The remainder of $`c` after $`N` terms is the series $`\sum_j r_j` of the remainders
$`r_j = p \# a_j - \sum_{k < N} \operatorname{sharpTerm}(p, a_j, k)` of the pieces, because near
each position only finitely many pieces are nonzero and they sum to $`a`. The remainder estimates of
the composition expansion hold uniformly over the pieces
({name}`TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_sharpRemainder_le`), since its proof only
uses bounds on the Fourier transforms of the slices of $`a_j`. Away from $`j` the terms
$`\operatorname{sharpTerm}(p, a_j, k)` vanish, so $`r_j = p \# a_j` there for every $`N`: it is
bounded both by $`C \|x - j\|^{-4n} \langle\xi\rangle^{m' + m}` and by
$`C \langle\xi\rangle^{m' + m - 2N}`, and the geometric mean of these bounds gives
$`C \|x - j\|^{-2n} \langle\xi\rangle^{m' + m - N}`. The same holds for all derivatives, so the
series $`\sum_j r_j` converges to a uniform symbol of order $`m' + m - N`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1,
  Theorem 18.1.8 (composition in the symbol classes with estimates uniform on $`\mathbb{R}^n`).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The composition with a member of a ball family -/

section Sharp

variable {ι : Type*} {z : ι → CoordinateSpace n} {r : ℝ}

/-- *The shifted composition integrals are bounded uniformly in the family.* If {lean}`p` is a
symbol of order {lean}`m'` with estimates uniform in the position and {lean}`c` is a ball family of
order {lean}`m`, then
$`\left\|\int \operatorname{sharpIntegrand}(p, c_i, s, (x, \xi), \eta)\, d\eta\right\| \le C \langle\xi\rangle^{m' + m}`
with $`C` independent of $`i`, of $`x` and of the frequency scaling $`|s| \le R`. -/
private theorem IsBallFamily.exists_norm_integral_sharpIntegrand_le {p : Symbol n W U m'}
    (hp : p.IsUniform) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ R → ∀ x ξ,
      ‖∫ η, sharpIntegrand p (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  obtain ⟨Cp, hCp0, hCp⟩ := hp.exists_bound_coefficient
  obtain ⟨D, hD⟩ := hc.exists_norm_fourier_le_rpow (|m'| + n + 1)
  set I := ∫ η : CoordinateSpace n, (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hI : 0 ≤ I := integral_nonneg fun η ↦ by positivity
  set K := Cp * 2 ^ (|m'| / 2) * R ^ |m'| * max D 0
  have hK : 0 ≤ K := by have := zero_le_one.trans hR; positivity
  refine ⟨K * I, mul_nonneg hK hI, fun i s hs x ξ ↦ ?_⟩
  have hbound (η : CoordinateSpace n) : ‖sharpIntegrand p (c i) s (x, ξ) η‖ ≤
      K * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    rw [sharpIntegrand_apply, norm_smul, Circle.norm_coe, one_mul]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hshift : (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) ≤
        2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖ ^ 2) ^ (|m'| / 2) := by
      refine (one_add_norm_add_sq_rpow_le_mul m' ξ (s • η)).trans ?_
      have hsη : (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2) ≤ R ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2) := by
        have hle : ‖s • η‖ ≤ ‖R • η‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hR)]
          gcongr
        refine (Real.rpow_le_rpow (by positivity)
          (show 1 + ‖s • η‖ ^ 2 ≤ 1 + ‖R • η‖ ^ 2 by gcongr) (by positivity)).trans ?_
        simpa only [abs_abs] using one_add_norm_smul_sq_rpow_le hR |m'| η
      calc 2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2)
          ≤ 2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
              (R ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2)) := by gcongr
        _ = _ := by ring
    have hξ : (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    have hη : (1 + ‖η‖ ^ 2) ^ (|m'| / 2) * (1 + ‖η‖ ^ 2) ^ (-(|m'| + n + 1) / 2) =
        (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    calc ‖p.coefficient (x, ξ + s • η)‖ * ‖𝓕 (fun y ↦ (c i).coefficient (y, ξ)) η‖
        ≤ (Cp * (2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
            (1 + ‖η‖ ^ 2) ^ (|m'| / 2))) *
          (max D 0 * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖ ^ 2) ^ (-(|m'| + n + 1) / 2)) := by
          gcongr
          · exact (hCp x _).trans (mul_le_mul_of_nonneg_left hshift hCp0)
          · exact (hD i η ξ).trans (by gcongr; exact le_max_left _ _)
      _ = K * ((1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖η‖ ^ 2) ^ (|m'| / 2) * (1 + ‖η‖ ^ 2) ^ (-(|m'| + n + 1) / 2)) := by ring
      _ = _ := by rw [hξ, hη]
  refine (norm_integral_le_of_norm_le (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul
    (K * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))) (.of_forall hbound)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- *The composition symbol is bounded uniformly in the family.* If {lean}`p` is a symbol of order
{lean}`m'` with estimates uniform in the position and {lean}`c` is a ball family of order {lean}`m`,
then $`\|(p \# c_i)(x, \xi)\| \le C \langle\xi\rangle^{m' + m}` with $`C` independent of $`i` and
$`x`. -/
private theorem IsBallFamily.exists_norm_sharp_le {p : Symbol n W U m'} (hp : p.IsUniform)
    {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) :
    ∃ C, ∀ i x ξ, ‖(p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  obtain ⟨C, -, hC⟩ := hc.exists_norm_integral_sharpIntegrand_le hp (R := 2 * π)
    (by linarith [Real.two_le_pi])
  refine ⟨C, fun i x ξ ↦ ?_⟩
  simpa only [coefficient_sharp, sharpIntegrand_apply] using
    hC i (2 * π) (abs_of_pos Real.two_pi_pos).le x ξ

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

/-- Applying the commutator with a coordinate function twice:
$`(x - z)_j^2 (p \# b) = p \# ((y - z)_j^2 b) + 2i (\partial_{\xi_j} p) \# ((y - z)_j b) - (\partial_{\xi_j}^2 p) \# b`,
which bounds $`(x - z)_j^2 \|(p \# b)(x, \xi)\|` by the norms of the three terms. -/
private theorem sq_coordSub_mul_norm_coefficient_sharp_le (p : Symbol n W U m')
    {b : Symbol n V W m} (hb : b.HasCompactSpatialSupport) (z : CoordinateSpace n) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    ((x - z) j) ^ 2 * ‖(p.sharp b hb).coefficient (x, ξ)‖ ≤
      ‖(p.sharp ((coordSubSymbol z j).comp ((coordSubSymbol z j).comp b))
          ((hb.comp_left _).comp_left _)).coefficient (x, ξ)‖ +
        2 * ‖((frequencyDeriv j p).sharp ((coordSubSymbol z j).comp b)
          (hb.comp_left _)).coefficient (x, ξ)‖ +
        ‖((frequencyDeriv j (frequencyDeriv j p)).sharp b hb).coefficient (x, ξ)‖ := by
  set a : ℂ := ((x - z) j : ℂ)
  have e₁ := coordSub_smul_coefficient_sharp p hb z j x ξ
  have e₂ := coordSub_smul_coefficient_sharp p (hb.comp_left (coordSubSymbol z j)) z j x ξ
  have e₃ := coordSub_smul_coefficient_sharp (frequencyDeriv j p) hb z j x ξ
  have hsq : a • a • (p.sharp b hb).coefficient (x, ξ) =
      (p.sharp ((coordSubSymbol z j).comp ((coordSubSymbol z j).comp b))
        ((hb.comp_left _).comp_left _)).coefficient (x, ξ) +
      (2 * Complex.I) • ((frequencyDeriv j p).sharp ((coordSubSymbol z j).comp b)
        (hb.comp_left _)).coefficient (x, ξ) -
      ((frequencyDeriv j (frequencyDeriv j p)).sharp b hb).coefficient (x, ξ) := by
    rw [e₁, smul_add, e₂, smul_comm a Complex.I, e₃, smul_add, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, two_mul, add_smul, neg_one_smul]
    abel
  have hnorm : ‖a • a • (p.sharp b hb).coefficient (x, ξ)‖ =
      ((x - z) j) ^ 2 * ‖(p.sharp b hb).coefficient (x, ξ)‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← sq, sq_abs]
  have h2I : ‖(2 * Complex.I)‖ = 2 := by simp
  rw [← hnorm, hsq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) le_rfl)
  rw [norm_smul, h2I]

/-- *Decay away from the centres.* If {lean}`p` is a symbol of order {lean}`m'` with estimates
uniform in the position and {lean}`c` is a ball family of order {lean}`m`, then
$`(p \# c_i)(x, \xi)` decays in the distance from $`x` to the centre $`z_i` faster than every power,
uniformly in $`i`: $`\|x - z_i\|^{2N} \|(p \# c_i)(x, \xi)\| \le C \langle\xi\rangle^{m' + m}`. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_sharp_le (N : ℕ) :
    ∀ {m' : ℝ} {p : Symbol n W U m'}, p.IsUniform → ∀ {m : ℝ} {c : ι → Symbol n V W m}
      (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ, ‖x - z i‖ ^ (2 * N) *
        ‖(p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  induction N with
  | zero =>
    intro m' p hp m c hc
    obtain ⟨C, hC⟩ := hc.exists_norm_sharp_le hp
    refine ⟨max C 0, le_max_right _ _, fun i x ξ ↦ ?_⟩
    rw [mul_zero, pow_zero, one_mul]
    exact (hC i x ξ).trans (by gcongr; exact le_max_left _ _)
  | succ N ih =>
    intro m' p hp m c hc
    have hc' (j : Fin n) := hc.comp_coordSubSymbol j
    have hp' (j : Fin n) := hp.frequencyDeriv j
    choose A hA0 hA using fun j ↦ ih hp ((hc' j).comp_coordSubSymbol j)
    choose B hB0 hB using fun j ↦ ih (hp' j) (hc' j)
    choose C hC0 hC using fun j ↦ ih ((hp' j).frequencyDeriv j) hc
    refine ⟨∑ j, (A j + 2 * B j + C j), Finset.sum_nonneg fun j _ ↦ by
      linarith [hA0 j, hB0 j, hC0 j], fun i x ξ ↦ ?_⟩
    set w := (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2)
    have hci := hc.hasCompactSpatialSupport i
    have hj (j : Fin n) : ‖x - z i‖ ^ (2 * N) * (((x - z i) j) ^ 2 *
        ‖(p.sharp (c i) hci).coefficient (x, ξ)‖) ≤ (A j + 2 * B j + C j) * w := by
      have hA' := hA j i x ξ
      have ewA : (m' + (0 + (0 + m))) / 2 = (m' + m) / 2 := by ring
      rw [ewA] at hA'
      have hwB : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + (0 + m)) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      have hwC : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 - 1 + m) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      refine (mul_le_mul_of_nonneg_left (sq_coordSub_mul_norm_coefficient_sharp_le p hci (z i) j
        x ξ) (by positivity)).trans ?_
      rw [mul_add, mul_add, mul_left_comm _ 2]
      exact (add_le_add (add_le_add hA' (mul_le_mul_of_nonneg_left
        ((hB j i x ξ).trans (mul_le_mul_of_nonneg_left hwB (hB0 j))) zero_le_two))
        ((hC j i x ξ).trans (mul_le_mul_of_nonneg_left hwC (hC0 j)))).trans_eq (by ring)
    calc ‖x - z i‖ ^ (2 * (N + 1)) * ‖(p.sharp (c i) hci).coefficient (x, ξ)‖
        = ‖x - z i‖ ^ ENNReal.toReal 2 *
            (‖x - z i‖ ^ (2 * N) * ‖(p.sharp (c i) hci).coefficient (x, ξ)‖) := by
          rw [ENNReal.toReal_ofNat, Real.rpow_two]
          ring
      _ ≤ ∑ j, (A j + 2 * B j + C j) * w :=
          PiLp.norm_rpow_mul_le_sum (x - z i) (by simp) fun j ↦ by
            rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            exact (mul_left_comm _ _ _).trans_le (hj j)
      _ = _ := by rw [Finset.sum_mul]

/-- *Decay of the derivatives away from the centres.* Every mixed derivative
$`\partial_x^\alpha \partial_\xi^\beta (p \# c_i)` satisfies
$`\|x - z_i\|^{2N} \|\partial_x^\alpha \partial_\xi^\beta (p \# c_i)(x, \xi)\| \le C \langle\xi\rangle^{m' + m - |\beta|}`,
uniformly in $`i`.
-/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le (N : ℕ)
    (α β : List (Fin n)) :
    ∀ {m' : ℝ} {p : Symbol n W U m'}, p.IsUniform → ∀ {m : ℝ} {c : ι → Symbol n V W m}
      (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ, ‖x - z i‖ ^ (2 * N) *
        ‖mixedDeriv α β (p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m' p hp m c hc
    simpa using IsBallFamily.exists_norm_sub_pow_mul_norm_sharp_le N hp hc
  | succ D ih =>
    intro m' p hp m c hc
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C₁, hC₁0, hC₁⟩ := ih α' [] (by simpa using hD) (hp.spatialDeriv j) hc
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih α' [] (by simpa using hD) hp (hc.map_spatialDeriv j)
        refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x ξ ↦ ?_⟩
        rw [← mixedDeriv_spatialDeriv, spatialDeriv_sharp, coefficient_add,
          mixedDeriv_add (Symbol.contDiff_coefficient _) (Symbol.contDiff_coefficient _)]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
        rw [mul_add, add_mul]
        exact add_le_add (hC₁ i x ξ) (hC₂ i x ξ)
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih α β' hlen (hp.frequencyDeriv j) hc
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih α β' hlen hp (hc.map_frequencyDeriv j)
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x ξ ↦ ?_⟩
      have hci := hc.hasCompactSpatialSupport i
      have hfun : (frequencyDeriv j (p.sharp (c i) hci)).coefficient =
          ((frequencyDeriv j p).sharp (c i) hci).coefficient +
            (p.sharp (frequencyDeriv j (c i)) (hci.frequencyDeriv j)).coefficient :=
        funext fun q ↦ coefficient_frequencyDeriv_sharp hci j q.1 q.2
      have e₁ : (m' - 1 + m - β'.length) / 2 = (m' + m - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - β'.length) / 2 = (m' + m - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have h₁ := hC₁ i x ξ
      have h₂ := hC₂ i x ξ
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [← mixedDeriv_frequencyDeriv, hfun,
        mixedDeriv_add (Symbol.contDiff_coefficient _) (Symbol.contDiff_coefficient _)]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add h₁ h₂

/-- The derivative estimates of $`p \# c_i` with the weight $`(1 + \|x - z_i\|^2)^{-n}` in the
position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharp_le {p : Symbol n W U m'}
    (hp : p.IsUniform) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β (p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le 0 α β hp hc
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le n α β hp hc
  refine ⟨2 ^ (n - 1) * (C₀ + C₁), by positivity, fun i x ξ ↦ ?_⟩
  have h₀ := hC₀ i x ξ
  rw [mul_zero, pow_zero, one_mul] at h₀
  exact (Real.le_mul_one_add_sq_pow_inv ‖x - z i‖ (norm_nonneg _) h₀ (hC₁ i x ξ)).trans_eq
    (by ring)


omit [CompleteSpace V] in
/-- Away from the closed ball of a member of a ball family, the remainders of the composition
expansion are the composition symbol itself, with all their derivatives: the terms of the expansion
only involve the member near the position, where it vanishes. -/
private theorem IsBallFamily.mixedDeriv_sharpRemainder_eq {p : Symbol n W U m'}
    {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ) (α β : List (Fin n)) {i : ι}
    {x : CoordinateSpace n} (hx : r < dist x (z i)) (ξ : CoordinateSpace n) :
    mixedDeriv α β (p.sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ =
      mixedDeriv α β (p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ := by
  refine mixedDeriv_congr_of_eventually ?_ α β ξ
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx]
    with y hy η
  rw [coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ ↦ coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right
    (((hc.eventually_eq_zero i hy).prod_inl_nhds η).mono fun q hq ↦ hq q.2) p k

omit [CompleteSpace V] in
/-- The remainder estimates of the composition expansion hold uniformly over a ball family: every
mixed derivative of $`p \# c_i - \sum_{k < N} \operatorname{sharpTerm}(p, c_i, k)` is bounded by
$`C \langle\xi\rangle^{m' + m - N - |\beta|}`, with $`C` independent of $`i` and the position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharpRemainder_le_rpow {p : Symbol n W U m'}
    (hp : p.IsUniform) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β (p.sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  hp.exists_norm_mixedDeriv_sharpRemainder_le (fun c ↦ IsBallFamily z r c)
    (fun hc i ↦ hc.hasCompactSpatialSupport i) (fun hc j ↦ hc.map_spatialDeriv j)
    (fun hc j ↦ hc.map_frequencyDeriv j)
    (fun ha hc ↦ hc.exists_norm_integral_sharpIntegrand_le ha (by linarith [Real.two_le_pi]))
    hc N α β

/-- *Decay of the composition away from the centres, at every order.* Outside the closed ball of
radius {lean}`r` about $`z_i`, the mixed derivatives of $`p \# c_i` satisfy
$`\|x - z_i\|^{2n} \|\partial_x^\alpha \partial_\xi^\beta (p \# c_i)(x, \xi)\| \le C \langle\xi\rangle^{m' + m - N - |\beta|}`
for every {lean}`N`, uniformly in $`i`. There $`p \# c_i` agrees with the remainder after $`2N`
terms, of order $`m' + m - 2N`, and it decays like
$`\|x - z_i\|^{-4n} \langle\xi\rangle^{m' + m - |\beta|}`; the bound is the geometric mean of these
two. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le_of_lt
    {p : Symbol n W U m'} (hp : p.IsUniform) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c)
    (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ, r < dist x (z i) → ‖x - z i‖ ^ (2 * n) *
      ‖mixedDeriv α β (p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨B, hB0, hB⟩ := hc.exists_norm_mixedDeriv_sharpRemainder_le_rpow hp (2 * N) α β
  obtain ⟨A, hA0, hA⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le (2 * n) α β hp hc
  refine ⟨√(A * B), Real.sqrt_nonneg _, fun i x ξ hx ↦ ?_⟩
  set F := ‖mixedDeriv α β (p.sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2)
  have hFB : F ≤ B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((2 * N : ℕ) : ℝ) - β.length) / 2) := by
    simpa only [F, hc.mixedDeriv_sharpRemainder_eq _ _ _ hx] using hB i x ξ
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) *
      (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((2 * N : ℕ) : ℝ) - β.length) / 2) = w * w := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hsq : (‖x - z i‖ ^ (2 * n) * F) ^ 2 ≤ (√(A * B) * w) ^ 2 := by
    calc (‖x - z i‖ ^ (2 * n) * F) ^ 2 = (‖x - z i‖ ^ (2 * (2 * n)) * F) * F := by ring
      _ ≤ (A * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2)) *
          (B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((2 * N : ℕ) : ℝ) - β.length) / 2)) :=
        mul_le_mul (hA i x ξ) hFB (norm_nonneg _) (by positivity)
      _ = (√(A * B) * w) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hB0), pow_two w, ← hw]
        ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- *The remainders decay away from the centres.* If {lean}`p` is a symbol of order {lean}`m'` with
estimates uniform in the position and {lean}`c` is a ball family of order {lean}`m`, every mixed
derivative $`\partial_x^\alpha \partial_\xi^\beta` of the remainder
$`p \# c_i - \sum_{k < N} \operatorname{sharpTerm}(p, c_i, k)` is bounded by
$`C (1 + \|x - z_i\|^2)^{-n} \langle\xi\rangle^{m' + m - N - |\beta|}`, with $`C` independent of
$`i`: near the centre by the uniform remainder estimate, and away from it, where the remainder is
$`p \# c_i`, by {name}`IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le_of_lt`. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharpRemainder_le {p : Symbol n W U m'}
    (hp : p.IsUniform) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β (p.sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨B, hB0, hB⟩ := hc.exists_norm_mixedDeriv_sharpRemainder_le_rpow hp N α β
  obtain ⟨A, hA0, hA⟩ := hc.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le_of_lt hp N α β
  refine ⟨2 ^ (n - 1) * (B + (|r| ^ (2 * n) * B + A)), by positivity, fun i x ξ ↦ ?_⟩
  set F := ‖mixedDeriv α β (p.sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient
    x ξ‖
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2)
  have h₁ : ‖x - z i‖ ^ (2 * n) * F ≤ (|r| ^ (2 * n) * B + A) * w := by
    rcases le_or_gt (dist x (z i)) r with hx | hx
    · have hxr : ‖x - z i‖ ^ (2 * n) ≤ |r| ^ (2 * n) :=
        pow_le_pow_left₀ (norm_nonneg _) ((dist_eq_norm x (z i) ▸ hx).trans (le_abs_self r)) _
      calc ‖x - z i‖ ^ (2 * n) * F ≤ |r| ^ (2 * n) * (B * w) :=
            mul_le_mul hxr (hB i x ξ) (norm_nonneg _) (by positivity)
        _ ≤ (|r| ^ (2 * n) * B + A) * w := by
            rw [← mul_assoc, add_mul]
            exact le_add_of_nonneg_right (by positivity)
    · calc ‖x - z i‖ ^ (2 * n) * F ≤ A * w := by
            simpa only [F, hc.mixedDeriv_sharpRemainder_eq _ _ _ hx] using hA i x ξ hx
        _ ≤ (|r| ^ (2 * n) * B + A) * w :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  exact (Real.le_mul_one_add_sq_pow_inv ‖x - z i‖ (norm_nonneg _) (hB i x ξ) h₁).trans_eq
    (by ring)

end Sharp

/-! ### The composition of two uniform symbols -/

section Composition

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

/-- The lattice piece $`\chi(x - j) a(x, \xi)` of a symbol {lean}`a`, cut off by the integer
translate of the bump $`\chi = \operatorname{latticeBump}(n)` centred at the lattice point
$`j \in \mathbb{Z}^n`. -/
private def latticePiece (a : Symbol n V W m) (j : Fin n → ℤ) : Symbol n V W m :=
  smulLeft (Complex.ofRealCLM.contDiff.comp (contDiff_latticeBump_sub j)) a

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace U] in
private theorem coefficient_latticePiece (a : Symbol n V W m) (j : Fin n → ℤ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (latticePiece a j).coefficient q =
      latticeBump n (q.1 - latticePoint j) • a.coefficient q := by
  rw [latticePiece, coefficient_smulLeft_ofReal]

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace U] in
/-- The lattice pieces of a uniform symbol {lean}`a` form a ball family centred at the lattice
points, with radius $`\sqrt{n}`. -/
private theorem isBallFamily_latticePiece {a : Symbol n V W m} (ha : a.IsUniform) :
    IsBallFamily (fun j : Fin n → ℤ ↦ latticePoint j) √n (latticePiece a) :=
  isBallFamily_smulLeft_latticeBump ha

omit [CompleteSpace V] in
/-- The quantization of $`p \# (\chi(\cdot - j) a)` is $`\operatorname{Op}(p)` applied to
$`\chi(\cdot - j) \operatorname{Op}(a) u`. -/
private theorem quantizeSchwartzValue_sharp_latticePiece (p : Symbol n W U m')
    {a : Symbol n V W m} (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) (j : Fin n → ℤ) :
    quantizeSchwartzValue (p.sharp _
      ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j)).coefficient u x =
      quantizeSchwartzValue p.coefficient (SchwartzMap.smulLeftCLM W
        (fun y ↦ latticeBump n (y - latticePoint j)) (quantizeUniformCLM a ha u)) x := by
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
  congr 1
  ext y
  simp [latticePiece, quantizeSchwartzValue_smulLeft,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_latticeBump_sub j),
    quantizeUniformCLM_apply]

/-- The series $`\sum_j p \# \chi_j a` over the lattice pieces of {lean}`a` converges to a symbol of
order $`m' + m` with estimates uniform in the position, whose quantization is
$`\operatorname{Op}(p) \circ \operatorname{Op}(a)`. -/
private theorem IsUniform.exists_hasSum_sharp_latticePiece {p : Symbol n W U m'}
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ (c : Symbol n V U (m' + m)) (hc : c.IsUniform),
      (∀ q, HasSum (fun j ↦ (p.sharp (latticePiece a j)
        ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j)).coefficient q)
          (c.coefficient q)) ∧
      quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc := by
  have hfam := isBallFamily_latticePiece ha
  set F : (Fin n → ℤ) → Symbol n V U (m' + m) := fun j ↦ p.sharp _
    (hfam.hasCompactSpatialSupport j)
  obtain ⟨b, hb, hbsum⟩ := exists_isUniform_hasSum_coefficient F
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le (hfam.exists_norm_mixedDeriv_sharp_le hp)
  refine ⟨b, hb, hbsum, ?_⟩
  ext u x
  rw [ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply, quantizeUniformCLM_apply]
  -- Both sides are the sum of the series `∑ⱼ Op(p # χⱼ a) u (x)`.
  obtain ⟨C, -, hC⟩ := hfam.exists_norm_mixedDeriv_sharp_le hp [] []
  simp only [mixedDeriv_nil_nil, List.length_nil, CharP.cast_eq_zero, sub_zero] at hC
  refine ((hasSum_quantizeSchwartzValue_of_hasSum_coefficient hbsum
    (summable_one_add_norm_sub_latticePoint_sq_pow_inv x) (hC · x) u).unique ?_).symm
  -- The lattice partition of unity converges in Schwartz space, on which `Op(p)` is continuous.
  simp only [F, quantizeSchwartzValue_sharp_latticePiece p ha u x]
  have h := (SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub (F := W)
    (quantizeUniformCLM a ha u)).mapL ((BoundedContinuousFunction.evalCLM ℂ x) ∘L
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) U) ∘L
        quantizeUniformCLM p hp)
  simp only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    SchwartzMap.toBoundedContinuousFunctionCLM_apply, quantizeUniformCLM_apply] at h
  exact h

/-- *Composition of uniform symbols.* If {lean}`p` and {lean}`a` are symbols of orders {lean}`m'`
and {lean}`m` whose estimates hold uniformly in the position, then
$`\operatorname{Op}(p) \circ \operatorname{Op}(a)` is the quantization of a symbol of order
$`m' + m` whose estimates hold uniformly in the position. No compact spatial support is assumed for
either symbol. The symbol has the asymptotic expansion $`\sum_k \operatorname{sharpTerm}(p, a, k)`
({forward}`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq`). -/
theorem IsUniform.exists_quantizeUniformCLM_comp {p : Symbol n W U m'} (hp : p.IsUniform)
    {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ (c : Symbol n V U (m' + m)) (hc : c.IsUniform),
      quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc :=
  let ⟨c, hc, _, h⟩ := hp.exists_hasSum_sharp_latticePiece ha
  ⟨c, hc, h⟩

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace U] in
/-- The terms of the composition expansion with the lattice pieces of {lean}`b` sum to the terms
with {lean}`b`: near each position only finitely many pieces are nonzero, and they sum to {lean}`b`
there. -/
private theorem hasSum_coefficient_sharpTerm_latticePiece (p : Symbol n W U m')
    (b : Symbol n V W m) (k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j ↦ (p.sharpTerm (latticePiece b j) k).coefficient q)
      ((p.sharpTerm b k).coefficient q) := by
  obtain ⟨x, ξ⟩ := q
  set R := ‖x‖ + √n + 1
  have hfin := finite_setOf_norm_latticePoint_le (ι := Fin n) R
  have hs : ∀ j, ‖latticePoint j‖ < R → j ∈ hfin.toFinset := fun j hj ↦ hfin.mem_toFinset.2 hj.le
  have hnear : ∀ᶠ y in 𝓝 x, ‖y‖ + √n < R :=
    (isOpen_lt (continuous_norm.add continuous_const) continuous_const).mem_nhds (by simp [R])
  -- Near `x`, the pieces centred at the lattice points of `hfin.toFinset` sum to `b`.
  have hsum : (p.sharpTerm b k).coefficient (x, ξ) =
      ∑ j ∈ hfin.toFinset, (p.sharpTerm (latticePiece b j) k).coefficient (x, ξ) := by
    rw [← coefficient_sharpTerm_congr_of_eventually
      (b' := ∑ j ∈ hfin.toFinset, latticePiece b j) ?_ p k ξ]
    · simpa using congrFun (coefficient_sharpTerm_eq_sum_right hfin.toFinset (fun _ ↦ 1)
        (latticePiece b) (b₀ := ∑ j ∈ hfin.toFinset, latticePiece b j)
        (by simp [coefficient_sum]) p k) (x, ξ)
    · filter_upwards [hnear] with y hy η
      rw [coefficient_sum, Finset.sum_apply]
      simp only [coefficient_latticePiece]
      rw [← Finset.sum_smul, sum_latticeBump_sub_eq_one hs hy, one_smul]
  rw [hsum]
  -- The other pieces vanish near `x`.
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦
    coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right ?_ p k
  filter_upwards [hnear.prod_inl_nhds ξ] with ⟨y, η⟩ hy
  rw [Pi.zero_apply, coefficient_latticePiece,
    latticeBump_sub_eq_zero_of_notMem (s := (hfin.toFinset : Set (Fin n → ℤ))) hs hy hj, zero_smul]

/-- *The asymptotic expansion of the composition of uniform symbols.* Let {lean}`p` and {lean}`a` be
symbols of orders {lean}`m'` and {lean}`m` whose estimates hold uniformly in the position, and let
{lean}`c` be the symbol of order $`m' + m` with
$`\operatorname{Op}(p) \circ \operatorname{Op}(a) = \operatorname{Op}(c)`
({name}`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`). Then
$`c \sim \sum_k \operatorname{sharpTerm}(p, a, k)` in the uniform symbol classes: for every
{lean}`N`, the remainder $`c - \sum_{k < N} \operatorname{sharpTerm}(p, a, k)` is a symbol of order
$`m' + m - N` whose estimates hold uniformly in the position. No compact spatial support is assumed
for either symbol; with compact spatial support of {lean}`a`, {lean}`c` is the composition symbol
$`p \# a` and this is {name}`TauCeti.Symbol.IsUniform.sharpRemainder`. -/
theorem IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq {p : Symbol n W U m'}
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) {c : Symbol n V U (m' + m)}
    (hc : c.IsUniform)
    (h : quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (Symbol.inclusion (by simp) c)
      (p.sharpTerm a) := by
  obtain ⟨b, hb, hbsum, hbq⟩ := hp.exists_hasSum_sharp_latticePiece ha
  -- By uniqueness of symbols, `c` is the sum `b` of the series `∑ⱼ p # χⱼ a`.
  obtain rfl : c = b := quantizeSchwartzValue_injective <| funext fun u ↦ funext fun x ↦ by
    simpa only [quantizeUniformCLM_apply] using congrArg (fun T ↦ T u x) (h.symm.trans hbq)
  have hfam := isBallFamily_latticePiece ha
  refine isUniformAsymptoticSum_iff.2 fun N ↦ ?_
  -- The remainders of the pieces decay away from their lattice points, so their series converges
  -- to a uniform symbol of order `m' + m - N`.
  obtain ⟨r, hr, hrsum⟩ := exists_isUniform_hasSum_coefficient
    (fun j ↦ p.sharpRemainder (latticePiece a j) (hfam.hasCompactSpatialSupport j) N)
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (hfam.exists_norm_mixedDeriv_sharpRemainder_le hp N)
  refine ⟨Symbol.inclusion (by simp) r, hr.inclusion _, funext fun q ↦ ?_⟩
  have hq := hrsum q
  simp only [coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply] at hq
  simp only [coefficient_inclusion, Pi.sub_apply, Finset.sum_apply]
  exact ((hbsum q).sub (hasSum_sum fun k _ ↦
    hasSum_coefficient_sharpTerm_latticePiece p a k q)).unique hq

/-- *Asymptotic expansion of {name}`uniformSharp`.* For uniform symbols {lean}`p` and {lean}`a`,
their explicit composition {lean}`p.uniformSharp a ha` has the uniform asymptotic expansion
$`\sum_k \operatorname{sharpTerm}(p, a, k)`. -/
theorem IsUniform.isUniformAsymptoticSum_uniformSharp {p : Symbol n W U m'} (hp : p.IsUniform)
    {a : Symbol n V W m} (ha : a.IsUniform) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (p.uniformSharp a ha)) (p.sharpTerm a) :=
  hp.isUniformAsymptoticSum_sharpTerm_of_comp_eq ha (hp.uniformSharp ha)
    (quantizeUniformCLM_uniformSharp hp ha).symm

end Composition

end Symbol

end TauCeti
