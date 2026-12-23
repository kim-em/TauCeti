/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of finite $`\mathcal{l}^q` sums:
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \subseteq [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`

Let $`(X_0, X_1)` be a compatible couple of complex normed spaces, $`\iota` a finite index type,
$`1 \le q_0, q_1 \le \infty`, $`0 \le \theta \le 1` and
$`1 / q = (1 - \theta) / q_0 + \theta / q_1`, with $`q < \infty` unless $`q_0 = q_1 = \infty`. Every
finite family $`u` of elements of $`[X_0, X_1]_{\theta}` is an element of the complex interpolation
space of the couple $`(\ell^{q_0}(\iota; X_0), \ell^{q_1}(\iota; X_1))`
({name}`TauCeti.CompatibleCouple.piLp`), with

$`\|u\|_{[\ell^{q_0}(X_0), \ell^{q_1}(X_1)]_{\theta}} \le \|(\|u(k)\|_{\theta})_k\|_{\ell^q}`.

This is one of the two inclusions of the identity
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta} = \mathcal{l}^q([X_0, X_1]_{\theta})`
with equal norms (Bergh–Löfström, Theorem 5.1.2, for finite sequences). Conversely, every element of
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}` has its coordinates in
$`[X_0, X_1]_{\theta}`, each of norm at most its own norm
({forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`); the reverse norm inequality for
the whole family is not proved here.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`: the inclusion
  $`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`,
  a continuous linear map of norm at most one
  ({forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.norm_ofPiLp_le)}`norm_ofPiLp_le`)
  lying over the identity of $`\iota \to V`
  ({forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.sumSpaceEmbed_toSum_ofPiLp)}`sumSpaceEmbed_toSum_ofPiLp`).
* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`: the coordinate projections
  $`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta} \to [X_0, X_1]_{\theta}`, of norm at
  most one, which are left inverse to
  {forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp)}`ofPiLp`
  ({forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj_ofPiLp)}`piLpProj_ofPiLp`).

## The argument

Normalize so that $`N = \|(c k)_k\|_{\mathcal{l}^q}` with $`c k > \|u k\|_{\theta}`, and pick
bounded-boundary strip functions $`F(k)` with $`F k \theta = u k` and boundary traces of norm less
than $`c(k)`. Put $`b(k) = c(k) / N` and $`r_j = q / q_j` (with $`q / \infty = 0`; $`r_j = 1` when
$`q = \infty`), so that $`(1 - \theta) r_0 + \theta r_1 = 1`. The family

$`z \mapsto (b k^{(z - \theta) (r_1 - r_0)} F k z)_k`

is a bounded-boundary strip function for the couple of $`\mathcal{l}^q` sums with value $`u` at
$`\theta`. On the line $`\operatorname{re} z = j` its $`k`-th coordinate has norm at most
$`b(k)^{(j - \theta)(r_1 - r_0)} c(k) = N b(k)^{r_j}`, and
$`\|(N b(k)^{r_j})_k\|_{\ell^{q_j}} = N \left(\sum_k b(k)^q\right)^{1 / q_j} = N`. Letting
$`c(k) \downarrow \|u(k)\|_{\theta}` gives the bound.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.2).
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {ι : Type*} [Fintype ι]
  {q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {θ : ℝ}

/-! ### The scalar multipliers $`b^{(z - \theta) s}` -/

section Coefficient

/-- On a boundary line {lean}`re w = j`, the multiplier $`b^{(w - \theta) s}` turns a bound
$`\|x\| \le c` with {lean}`c = N * b` into $`\|b^{(w - \theta) s} \cdot x\| \le N b^r` for the
exponent $`r = (j - \theta) s + 1`. -/
private theorem norm_cpow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b N c : ℝ} (hb : 0 < b) (hc : c = N * b) {w : ℂ} {j s r : ℝ} (hw : w.re = j)
    (hr : (j - θ) * s + 1 = r) {x : E} (hx : ‖x‖ ≤ c) :
    ‖(b : ℂ) ^ ((w - θ) * (s : ℂ)) • x‖ ≤ ‖N * b ^ r‖ := by
  have hre : ((w - θ) * (s : ℂ)).re = (j - θ) * s := by
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hw]
  calc ‖(b : ℂ) ^ ((w - θ) * (s : ℂ)) • x‖ = b ^ ((j - θ) * s) * ‖x‖ := by
        rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hb, hre]
    _ ≤ b ^ ((j - θ) * s) * c := by gcongr
    _ = N * b ^ r := by rw [← hr, Real.rpow_add_one hb.ne', hc]; ring
    _ ≤ ‖N * b ^ r‖ := Real.le_norm_self _

end Coefficient

/-! ### The inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \subseteq [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`
-/

section Inclusion

/-- Coordinatewise bounded-boundary strip functions $`F(k)`, multiplied by entire scalars $`m(k)`
bounded on the strip, assemble into a bounded-boundary strip function
$`z \mapsto (m k z \cdot F k z)_k` of the couple
$`(\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1))`. -/
private theorem isBoundedStripFunction_sum_sumSingle_smul [DecidableEq ι]
    {F : ι → ℂ → C.SumSpace}
    {g : ι → BoundedContinuousFunction ℝ X₀ × BoundedContinuousFunction ℝ X₁}
    (hF : ∀ k, C.IsBoundedStripFunction (F k) (g k)) {m : ι → ℂ → ℂ}
    (hm : ∀ k, Differentiable ℂ (m k)) {K : ι → ℝ}
    (hK : ∀ k, ∀ z ∈ verticalClosedStrip 0 1, ‖m k z‖ ≤ K k)
    {G : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) ×
      BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁)}
    (hG₀ : ∀ t, G.1 t = WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t)
    (hG₁ : ∀ t, G.2 t = WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t) :
    (C.piLp ι q₀ q₁).IsBoundedStripFunction
      (∑ k, fun z => C.sumSingle q₀ q₁ k (m k z • F k z)) G := by
  choose M hM using fun k => (hF k).exists_norm_le
  refine ⟨Finset.sum_induction _ (fun f => DiffContOnCl ℂ f (verticalStrip 0 1))
      (fun _ _ => DiffContOnCl.add) diffContOnCl_const fun k _ =>
        (C.sumSingle q₀ q₁ k).differentiable.comp_diffContOnCl
          ((hm k).diffContOnCl.smul (hF k).diffContOnCl),
    isBounded_iff_forall_norm_le.2 ⟨∑ k : ι, ‖C.sumSingle q₀ q₁ k‖ * (K k * M k), ?_⟩,
    fun t => ?_, fun t => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine ((C.sumSingle q₀ q₁ k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul]
    exact mul_le_mul (hK k z hz) (hM k z hz) (norm_nonneg _) ((norm_nonneg _).trans (hK k z hz))
  · conv_rhs => rw [← PiLp.univ_sum_single (G.1 t)]
    simp [hG₀, map_sum, (hF _).apply_mul_I]
  · conv_rhs => rw [← PiLp.univ_sum_single (G.2 t)]
    simp [hG₁, map_sum, (hF _).apply_one_add_mul_I]

/-- The core estimate: if $`c k > \|u k\|_{\theta}` and the families $`(N (c k / N)^r_j)_k` have
$`\mathcal{l}^{q_j}` norm at most {lean}`N`, for exponents with
$`(1 - \theta) r_0 + \theta r_1 = 1`, then {lean}`u` is an element of
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}` of norm at most {lean}`N`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt (hθ : θ ∈ Icc 0 1) {r₀ r₁ : ℝ}
    (hr : (1 - θ) * r₀ + θ * r₁ = 1) (u : ι → C.ComplexMethodSpace θ) {c : ι → ℝ}
    (hc : ∀ k, ‖u k‖ < c k) {N : ℝ} (hN : 0 < N)
    (h₀ : ‖WithLp.toLp q₀ fun k => N * (c k / N) ^ r₀‖ ≤ N)
    (h₁ : ‖WithLp.toLp q₁ fun k => N * (c k / N) ^ r₁‖ ≤ N) :
    ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧ ‖v‖ ≤ N := by
  classical
  choose F g hF hFθ hg using fun k =>
    (ComplexMethodSpace.norm_lt_iff_exists_isBoundedStripFunction hθ).1 (hc k)
  have hb (k : ι) : 0 < c k / N := div_pos ((norm_nonneg _).trans_lt (hc k)) hN
  have hcN (k : ι) : c k = N * (c k / N) := by field_simp
  -- the multiplier `(c k / N) ^ ((z - θ) (r₁ - r₀))` of the `k`-th coordinate
  set m : ι → ℂ → ℂ := fun k z => ((c k / N : ℝ) : ℂ) ^ ((z - θ) * ((r₁ - r₀ : ℝ) : ℂ))
  have hm (k : ι) : Differentiable ℂ (m k) :=
    ((differentiable_id.sub_const _).mul_const _).const_cpow (.inl (by exact_mod_cast (hb k).ne'))
  -- on the line `re z = j`, the `k`-th coordinate has norm at most `N (c k / N) ^ r_j`
  have hb₀ (k : ι) (t : ℝ) : ‖m k (t * I) • (g k).1 t‖ ≤ ‖N * (c k / N) ^ r₀‖ :=
    norm_cpow_smul_le (j := 0) (hb k) (hcN k) (by simp) (by linear_combination -hr)
      (((g k).1.norm_coe_le_norm t).trans ((norm_fst_le _).trans (hg k).le))
  have hb₁ (k : ι) (t : ℝ) : ‖m k (1 + t * I) • (g k).2 t‖ ≤ ‖N * (c k / N) ^ r₁‖ :=
    norm_cpow_smul_le (j := 1) (hb k) (hcN k) (by simp) (by linear_combination -hr)
      (((g k).2.norm_coe_le_norm t).trans ((norm_snd_le _).trans (hg k).le))
  -- the boundary traces of the family, of norm at most `N`
  have hG₀ (t : ℝ) : ‖WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t‖ ≤ N :=
    (PiLp.norm_mono fun k => hb₀ k t).trans h₀
  have hG₁ (t : ℝ) : ‖WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t‖ ≤ N :=
    (PiLp.norm_mono fun k => hb₁ k t).trans h₁
  let G₀ : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) :=
    .ofNormedAddCommGroup (fun t => WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t)
      ((PiLp.continuous_toLp _ _).comp <| continuous_pi fun k =>
        (((hm k).continuous).comp (by fun_prop)).smul (g k).1.continuous)
      N hG₀
  let G₁ : BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁) :=
    .ofNormedAddCommGroup (fun t => WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t)
      ((PiLp.continuous_toLp _ _).comp <| continuous_pi fun k =>
        (((hm k).continuous).comp (by fun_prop)).smul (g k).2.continuous)
      N hG₁
  have hΦ := isBoundedStripFunction_sum_sumSingle_smul (G := (G₀, G₁)) hF hm
    (fun k _ hz => Complex.HadamardThreeLines.norm_ofReal_cpow_sub_mul_le (hb k) hθ (r₁ - r₀) hz)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨v, hv⟩ :=
    (ComplexMethodSpace.exists_toSum_eq_iff_isBoundedStripFunction hθ).2 ⟨_, _, hΦ, rfl⟩
  refine ⟨v, ?_, (ComplexMethodSpace.norm_le_of_isBoundedStripFunction hθ hΦ hv).trans ?_⟩
  · rw [hv]
    simp [m, ← hFθ, map_sum, Finset.univ_sum_single]
  · exact norm_prod_le_iff.2 ⟨BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN.le hG₀,
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN.le hG₁⟩

variable [Fact (1 ≤ q)]

/-- For every family {lean}`c` strictly dominating the coordinate norms of
$`u \in \mathcal{l}^q([X_0, X_1]_{\theta})`, {lean}`u` is an element of
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}` of norm at most
$`\|c\|_{\mathcal{l}^q}`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp [Nonempty ι]
    (hθ : θ ∈ Icc 0 1) (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ)
    {c : ι → ℝ} (hc : ∀ k, ‖u k‖ < c k) : ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧
        ‖v‖ ≤ ‖WithLp.toLp q c‖ := by
  have hc₀ (k : ι) : 0 < c k := (norm_nonneg _).trans_lt (hc k)
  have hN : 0 < ‖WithLp.toLp q c‖ := PiLp.norm_pos_of_norm_apply_pos
    (x := WithLp.toLp q c) (norm_pos_iff.2 (hc₀ (Classical.arbitrary ι)).ne')
  by_cases hqt : q = ∞
  · -- all exponents are infinite: take `r₀ = r₁ = 1`
    obtain ⟨rfl, rfl⟩ := hq_top hqt
    subst hqt
    have hcN : (fun k => ‖WithLp.toLp ∞ c‖ * (c k / ‖WithLp.toLp ∞ c‖) ^ (1 : ℝ)) = c := by
      ext k
      rw [Real.rpow_one]
      field_simp
    exact exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt hθ (r₀ := 1) (r₁ := 1) (by ring) u hc
      hN (by rw [hcN]) (by rw [hcN])
  -- `q < ∞`: take `r_j = q / q_j`
  have hne (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  exact exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt hθ
    (one_sub_mul_toReal_div_add_mul_toReal_div_eq_one (hne q₀) (hne q₁) hθ hq hqt) u hc hN
    (PiLp.norm_toLp_mul_div_rpow (hne q) hqt (hne q₀) (fun k ↦ (hc₀ k).le)).le
    (PiLp.norm_toLp_mul_div_rpow (hne q) hqt (hne q₁) (fun k ↦ (hc₀ k).le)).le

/-- Every family $`u \in \mathcal{l}^q([X_0, X_1]_{\theta})` is an element of
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}` of norm at most $`\|u\|`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le (hθ : θ ∈ Icc 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧ ‖v‖ ≤ ‖u‖ := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, funext isEmptyElim, by simp⟩
  obtain ⟨v, hv, -⟩ := exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp hθ hq hq_top u
    (c := fun k => ‖u k‖ + 1) fun k => by linarith
  refine ⟨v, hv, le_of_forall_pos_lt_add fun δ hδ => ?_⟩
  -- `v` is determined by `u`, so it obeys the bound for `c k = ‖u k‖ + ε` with `ε > 0` small
  set K := ‖WithLp.toLp q fun _ : ι => (1 : ℝ)‖
  have hε : 0 < δ / (K + 1) := div_pos hδ (by positivity)
  obtain ⟨v', hv', hnorm⟩ := exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp hθ hq hq_top u
    (c := fun k => ‖u k‖ + δ / (K + 1)) fun k => by linarith
  obtain rfl : v' = v := ComplexMethodSpace.ext (sumSpace_ext _ (hv'.trans hv.symm))
  have hsplit : (WithLp.toLp q fun k => ‖u k‖ + δ / (K + 1)) =
      WithLp.toLp q (fun k => ‖u k‖) + (δ / (K + 1)) • WithLp.toLp q fun _ : ι => (1 : ℝ) :=
    WithLp.ofLp_injective q <| funext fun k => by simp
  calc ‖v'‖ ≤ ‖WithLp.toLp q fun k => ‖u k‖ + δ / (K + 1)‖ := hnorm
    _ ≤ ‖u‖ + δ / (K + 1) * K := by
        rw [hsplit]
        refine (norm_add_le _ _).trans_eq ?_
        rw [PiLp.norm_norm, norm_smul, Real.norm_of_nonneg hε.le]
    _ < ‖u‖ + δ := by
        have : δ * K / (K + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        rw [div_mul_eq_mul_div]
        linarith

variable (hθ : θ ∈ Icc 0 1) (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞)

private theorem sumSpaceEmbed_toSum_choose (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum
        (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose) =
      fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k)) :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.1

namespace ComplexMethodSpace

/-- *Complex interpolation of finite $`\mathcal{l}^q` sums,
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \subseteq
[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`.*
For $`0 \le \theta \le 1` and $`1 / q = (1 - \theta) / q_0 + \theta / q_1` (with $`q < \infty`
unless $`q_0 = q_1 = \infty`), the inclusion of the finite families of elements of
$`[X_0, X_1]_{\theta}`, normed in $`\mathcal{l}^q`, into the complex interpolation space of the
couple $`(\ell^{q_0}(\iota; X_0), \ell^{q_1}(\iota; X_1))`. It lies over the identity of
$`\iota \to V` ({forward}`sumSpaceEmbed_toSum_ofPiLp`) and has norm at most one
({forward}`norm_ofPiLp_le`). -/
def ofPiLp : (PiLp q fun _ : ι => C.ComplexMethodSpace θ) →L[ℂ]
    (C.piLp ι q₀ q₁).ComplexMethodSpace θ :=
  LinearMap.mkContinuous
    { toFun u := (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose
      map_add' u w := ext <| sumSpace_ext _ <| by
        simp only [map_add, sumSpaceEmbed_toSum_choose hθ hq hq_top]
        ext k
        simp
      map_smul' a u := ext <| sumSpace_ext _ <| by
        simp only [map_smul, sumSpaceEmbed_toSum_choose hθ hq hq_top]
        ext k
        simp }
    1 fun u => by
      simpa using (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.2

/-- The inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`
lies over the identity of $`\iota \to V`: the element it produces has coordinates $`u(k)`. -/
@[simp]
theorem sumSpaceEmbed_toSum_ofPiLp (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    (C.piLp ι q₀ q₁).sumSpaceEmbed (toSum (ofPiLp hθ hq hq_top u)) =
      fun k => C.sumSpaceEmbed (toSum (u k)) :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.1

/-- The inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`
does not increase norms:
$`\|u\|_{[\ell^{q_0}(X_0), \ell^{q_1}(X_1)]_{\theta}} \le \|(\|u(k)\|_{\theta})_k\|_{\ell^q}`. -/
theorem norm_ofPiLp_le (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    ‖ofPiLp hθ hq hq_top u‖ ≤ ‖u‖ :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.2

/-- The inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`
has operator norm at most one. -/
theorem opNorm_ofPiLp_le :
    ‖(ofPiLp hθ hq hq_top : (PiLp q fun _ : ι => C.ComplexMethodSpace θ) →L[ℂ]
      (C.piLp ι q₀ q₁).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using norm_ofPiLp_le hθ hq hq_top u

variable (q₀ q₁) in
/-- The projection
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta} \to [X_0, X_1]_{\theta}` onto the
{lean}`k`-th coordinate, induced by the coordinate projections of $`\mathcal{l}^{q_0}(X_0)` and
$`\mathcal{l}^{q_1}(X_1)`. It lies over the coordinate projection of the sum spaces
({forward}`toSum_piLpProj`) and does not increase norms ({forward}`norm_piLpProj_le`). -/
def piLpProj (k : ι) : (C.piLp ι q₀ q₁).ComplexMethodSpace θ →L[ℂ] C.ComplexMethodSpace θ :=
  map θ (PiLp.proj q₀ (fun _ : ι => X₀) k) (PiLp.proj q₁ (fun _ : ι => X₁) k) fun x =>
    sumSpace_ext _ <| by simpa using congrFun ((C.piLp ι q₀ q₁).embed₀_interFst x) k

/-- The coordinate projection of the complex interpolation spaces lies over the coordinate
projection of the sum spaces. -/
@[simp]
theorem toSum_piLpProj (k : ι) (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    toSum (piLpProj q₀ q₁ k v) = C.sumProj q₀ q₁ k (toSum v) := by
  rw [piLpProj, toSum_map]
  exact DFunLike.congr_fun ((C.piLp ι q₀ q₁).sumLift_unique _ _ _
    (by ext; simp) (by ext; simp)).symm (toSum v)

/-- The coordinate projection
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta} \to [X_0, X_1]_{\theta}` does not
increase norms. -/
theorem norm_piLpProj_le (k : ι) (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    ‖piLpProj q₀ q₁ k v‖ ≤ ‖v‖ :=
  norm_map_le_of_norm_le _ _ _ (fun x => PiLp.norm_apply_le x k) (fun x => PiLp.norm_apply_le x k) v

/-- The coordinate projections are left inverse to the inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`.
-/
@[simp]
theorem piLpProj_ofPiLp (k : ι) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    piLpProj q₀ q₁ k (ofPiLp hθ hq hq_top u) = u k :=
  ext <| sumSpace_ext _ <| by simp

/-- The inclusion
$`\mathcal{l}^q([X_0, X_1]_{\theta}) \to [\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta}`
is injective. -/
theorem ofPiLp_injective :
    Function.Injective (ofPiLp hθ hq hq_top :
      (PiLp q fun _ : ι => C.ComplexMethodSpace θ) → (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :=
  fun u w h => WithLp.ofLp_injective q <| funext fun k => by
    simpa using congrArg (piLpProj q₀ q₁ k) h

end ComplexMethodSpace

end Inclusion

end TauCeti.CompatibleCouple
