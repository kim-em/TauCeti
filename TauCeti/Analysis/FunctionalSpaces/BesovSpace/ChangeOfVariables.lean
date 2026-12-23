/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.OrthonormalBasis
import TauCeti.Analysis.Distribution.SchwartzSpace.ChangeOfVariables
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.MeasureTheory.Function.Jacobian
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback by a diffeomorphism on Besov spaces

Let $`\Phi : E \simeq E` be a bijection such that $`\Phi` and $`\Phi^{-1}` have temperate growth and
bounded derivatives of positive order, say of orders $`1` to $`N + 1` with $`N > |s|`. Pulling
tempered distributions back along $`\Phi` ({name}`TemperedDistribution.compCLM`) maps every
inhomogeneous Besov space $`B^s_{p,q}`, $`1 \le p, q \le \infty`, boundedly to itself
({forward}`TauCeti.BesovSpace.exists_toDistr_eq_compCLM_and_norm_le`), with an operator norm
depending only on the bump function $`\varphi`, on $`s`, $`N` and the derivative bounds, and not on
$`p` or $`q`. Pulling back along $`\Phi^{-1}` inverts it, so it is an isomorphism of $`B^s_{p,q}`
({forward}`TauCeti.BesovSpace.compCLE`). This covers the Hölder–Zygmund scale
$`\mathcal{C}^s = B^s_{\infty,\infty}` and negative orders $`s < 0`. Together with smooth
multipliers
({name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication")}`TauCeti.BesovSpace.smulLeftCLM`),
these give the changes of coordinates and the scalar case of the matrix-valued changes of frame
needed to define Besov norms of sections of vector bundles by finite atlases.

The proof shows that $`\Phi^*` is almost diagonal for the Littlewood–Paley blocks: for every
$`M \le N`,

$`\|\Delta_j (\Phi^* \Delta_k u)\|_p \le K 2^{-M |j - k|} \|\Delta_k u\|_p`

({forward}`TauCeti.exists_littlewoodPaleyBlock_compCLM_eq_and_norm_le`), and then applies
{name}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_le`. The Jacobian of
$`\Phi` is bounded below in terms of the derivative of $`\Phi^{-1}`, so $`\Phi^*` is bounded on
$`L^p` uniformly in $`p`
({name}`TemperedDistribution.exists_compCLM_toTemperedDistribution_eq_and_norm_le`).

* For $`j > k`, the spectrum of $`\Delta_j \Phi^* f`, $`f = \Delta_k u`, lies in the $`j`-th dyadic
  annulus, where the reverse Bernstein inequality bounds a function by $`2^{-jM}` times its
  derivatives of order $`M`. By the chain rule
  $`\partial_v (\Phi^* f) = \sum_i c_i \Phi^* (\partial_{b_i} f)`
  ({name}`TemperedDistribution.lineDerivOp_compCLM`), with coefficients
  $`D\Phi(x) v = \sum_i c_i(x) b_i` bounded with their derivatives, and Bernstein's inequality for
  $`f`, those derivatives are $`O(2^{kM})`.
* For $`j < k`, the block $`f` lies in the $`k`-th annulus, so $`f = \sum_i \partial_{b_i} h_i` with
  $`\|h_i\|_p = O(2^{-k} \|f\|_p)`. By the chain rule for $`\Phi^{-1}`,
  $`\Phi^* (\partial_{b_i} h_i) = \sum_l d_{il} \partial_{b_l} (\Phi^* h_i)`
  ({name}`TemperedDistribution.compCLM_lineDerivOp`), and
  $`d_{il} \partial_{b_l} Y = \partial_{b_l} (d_{il} Y) - (\partial_{b_l} d_{il}) Y` moves the
  derivative onto $`\Delta_j`, where it costs $`2^j`. Repeating this $`M` times, with products of
  such coefficients, gains $`2^{M (j - k)}`.
* For $`j = k` the pullback and the block are bounded on $`L^p`.

## Main declarations

* {forward}`TauCeti.exists_littlewoodPaleyBlock_compCLM_eq_and_norm_le`: the block estimate above,
  the case $`g = 1` of the estimate
  {forward}`TauCeti.exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le` for
  $`\Delta_j (g \Phi^* \Delta_k u)`, whose case $`\Phi = id` gives the one for smooth multipliers.
* {forward}`TauCeti.BesovSpace.exists_toDistr_eq_compCLM_and_norm_le`: $`\Phi^*` maps $`B^s_{p,q}`
  to itself with norm at most a constant depending only on $`\varphi`, $`s`, $`N` and the derivative
  bounds.
* {forward}`TemperedDistribution.MemBesov.compCLM`: $`B^s_{p,q}` is stable under pullback along
  $`\Phi`.
* {forward}`TemperedDistribution.memBesov_compCLM_iff`: $`u \in B^s_{p,q}` if and only if
  $`\Phi^* u \in B^s_{p,q}`.
* {forward}`TauCeti.BesovSpace.compCLE`: the pullback as an isomorphism of $`B^s_{p,q}`, with
  inverse the pullback along $`\Phi^{-1}` ({forward}`TauCeti.BesovSpace.compCLE_symm`),
  contravariantly functorial ({forward}`TauCeti.BesovSpace.compCLE_refl`,
  {forward}`TauCeti.BesovSpace.compCLE_trans`), and with norm bounded uniformly in $`p` and $`q`
  ({forward}`TauCeti.BesovSpace.exists_norm_compCLE_le`).
* {forward}`TauCeti.BesovSpace.compCLM`: the pullback as a bounded operator on $`B^s_{p,q}` under
  the weaker derivative bounds of {forward}`TemperedDistribution.MemBesov.compCLM`, with norm
  bounded uniformly in $`p` and $`q` ({forward}`TauCeti.BesovSpace.exists_norm_compCLM_le`).
* {forward}`TauCeti.BesovSpace.compCLEOfContDiff`: the isomorphism for a smooth diffeomorphism with
  bounded derivatives of every positive order.
* {forward}`TauCeti.BesovSpace.translateEquiv`,
  {forward}`TauCeti.BesovSpace.compContinuousLinearEquiv`: translations, which commute with the
  Littlewood–Paley blocks ({forward}`TauCeti.BesovSpace.block_translateEquiv`) and so are isometries
  ({forward}`TauCeti.BesovSpace.norm_translateEquiv_apply`), and continuous linear automorphisms of
  $`E`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Springer, 1976, §6.4.
* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.10.2 (diffeomorphisms of
  $`\mathbb{R}^n` on Besov spaces).
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform
open scoped ENNReal SchwartzMap LineDeriv ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

open TemperedDistribution

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_iteratedFDeriv_repr_fderiv_comp_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {Φ Ψ : E → E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {M : ℕ}
    {L : ℝ} (hΦL : ∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L)
    (hΨL : ∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Ψ x‖ ≤ L) (v : E) (i : ι) :
    ∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n
      (fun x ↦ ((b.toBasis.repr (fderiv ℝ Ψ (Φ x) v) i : ℝ) : ℂ)) x‖ ≤
        M.factorial * (L * ‖v‖) * max 1 L ^ M := by
  intro n hn x
  obtain ⟨A, hA, hAy⟩ := b.exists_clm_norm_le_one_and_repr_eq i
  have hL0 : 0 ≤ L * ‖v‖ :=
    mul_nonneg ((norm_nonneg _).trans (hΨL 1 le_rfl (by omega) x)) (norm_nonneg v)
  simp only [hAy]
  refine (hΨ.norm_iteratedFDeriv_clm_fderiv_comp_apply_le hΦ (by simp) A hΦL hΨL v n hn x).trans ?_
  gcongr _ * ?_ * _
  exact mul_le_of_le_one_left hL0 hA

/-- The pullback of an $`L^p` function, with the {lean}`p`-independent bound {lean}`max 1 J` for
$`J^{-1} \le |\det D\Phi|`. -/
private theorem exists_compCLM_eq_and_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth) {J : ℝ}
    (hJ : 0 < J) (hdet : ∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) (f : Lp F p (volume : Measure E)) :
    ∃ v : Lp F p (volume : Measure E), compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)) = v ∧
      ‖v‖ ≤ max 1 J * ‖f‖ := by
  obtain ⟨v, hv, -, hvn⟩ := exists_compCLM_toTemperedDistribution_eq_and_norm_le volume hΦ hΨ
    (inv_pos.2 hJ) hdet f
  refine ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [inv_inv]
  have hp : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp
    · exact inv_le_one_of_one_le₀ (by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  -- `J ^ (1 / p) ≤ (max 1 J) ^ (1 / p) ≤ max 1 J`, as `1 / p ≤ 1`.
  calc J ^ p.toReal⁻¹ ≤ max 1 J ^ p.toReal⁻¹ :=
        Real.rpow_le_rpow hJ.le (le_max_right 1 J) (by positivity)
    _ ≤ max 1 J := by simpa using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 J) hp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coefficients $`c_i` of $`D\Phi(x) w = \sum_i c_i(x) b_i`, multiplied by a function {lean}`g`
of temperate growth, have temperate growth, and the derivatives of $`c_i g` of order at most
{lean}`M` are bounded in terms of those of {lean}`Φ` and {lean}`g`. -/
private theorem hasTemperateGrowth_and_norm_iteratedFDeriv_repr_fderiv_mul_le {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {Φ : E → E} (hΦ : Φ.HasTemperateGrowth) {M : ℕ}
    {L : ℝ} (hΦL : ∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) {g : E → ℂ}
    {G : ℝ} (hg : g.HasTemperateGrowth) (hgG : ∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G)
    (w : E) (i : ι) :
    ((fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ x w) i : ℝ) : ℂ)) * g).HasTemperateGrowth ∧
      ∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n
        ((fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ x w) i : ℝ) : ℂ)) * g) x‖ ≤
          2 ^ M * (L * ‖w‖ * G) := by
  have hc : (fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ x w) i : ℝ) : ℂ)).HasTemperateGrowth :=
    hΦ.basis_repr_fderiv_apply b.toBasis w i
  exact ⟨hc.mul hg, fun n hn x ↦ (hc.1.of_le (mod_cast le_top)).norm_iteratedFDeriv_mul_le_two_pow
    (hg.1.of_le (mod_cast le_top)) (fun n hn ↦
      (hΦ.1.norm_iteratedFDeriv_basis_repr_fderiv_apply_le (mod_cast le_top) b w i x).trans
        (mul_le_mul_of_nonneg_right (hΦL (n + 1) (by omega) (by omega) x) (norm_nonneg w)))
    (fun n hn ↦ hgG n hn x) n hn⟩

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- One derivative of $`g \Phi^* T`, by the Leibniz rule and the chain rule:
$`\partial_w (g \Phi^* T) = (\partial_w g) \Phi^* T + \sum_i c_i g \Phi^* (\partial_{b_i} T)`, where
$`D\Phi(x) w = \sum_i c_i(x) b_i`. -/
private theorem lineDerivOp_smulLeftCLM_compCLM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
    (hΨ : (Φ.symm : E → E).HasTemperateGrowth) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (T : 𝓢'(E, F)) (w : E) :
    ∂_{w} (smulLeftCLM F g (compCLM F Φ hΦ hΨ T)) =
      smulLeftCLM F (fun x ↦ fderiv ℝ g x w) (compCLM F Φ hΦ hΨ T) +
        ∑ i, smulLeftCLM F ((fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ x w) i : ℝ) : ℂ)) * g)
          (compCLM F Φ hΦ hΨ (∂_{b i} T)) := by
  rw [lineDerivOp_smulLeftCLM hg, lineDerivOp_compCLM b.toBasis hΦ hΨ, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ x w) i : ℝ) : ℂ)).HasTemperateGrowth :=
    hΦ.basis_repr_fderiv_apply b.toBasis w i
  rw [smulLeftCLM_smulLeftCLM_apply hc hg, OrthonormalBasis.coe_toBasis]

/-- The inductive step of
{forward}`TauCeti.exists_iteratedLineDerivOp_smulLeftCLM_compCLM_eq_and_norm_le`: by the Leibniz and
chain rules,
$`\partial_w (g \Phi^* f) = (\partial_w g) \Phi^* f + \sum_i c_i g \Phi^* (\partial_{b_i} f)`, and
Bernstein's inequality bounds $`\partial_{b_i} f` by $`R \|f\|_p`, so a bound for the derivatives of
order {lean}`M` gives one for those of order $`M + 1`. -/
private theorem exists_iteratedLineDerivOp_smulLeftCLM_compCLM_eq_and_norm_le_succ {J : ℝ}
    (L : ℝ) {M : ℕ}
    (ih :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
        (hΨ : (Φ.symm : E → E).HasTemperateGrowth), (∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
        (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
        ∀ {g : E → ℂ} {G : ℝ},
        (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ {R : ℝ}
        (f : Lp F p (volume : Measure E)),
        IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ → ∀ m : Fin M → E,
        ∃ w : Lp F p (volume : Measure E),
          ∂^{m} (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = w ∧
          ‖w‖ ≤ K * G * max 1 R ^ M * (∏ i, ‖m i‖) * ‖f‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth), (∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
      (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M + 1, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ {R : ℝ}
      (f : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ → ∀ m : Fin (M + 1) → E,
      ∃ w : Lp F p (volume : Measure E),
        ∂^{m} (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = w ∧
        ‖w‖ ≤ K * G * max 1 R ^ (M + 1) * (∏ i, ‖m i‖) * ‖f‖ := by
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨CB, hCB, hB⟩ :=
    exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F)
  obtain ⟨K, hK, hKb⟩ := ih
  set d := Module.finrank ℝ E
  refine ⟨K * (1 + d * 2 ^ M * max L 0 * CB), by positivity,
    fun {p} _ {Φ} hΦ hΨ hdet hΦL {g G} hgG R f hf m ↦ ?_⟩
  wlog hR : 0 < R generalizing R
  · -- For `R ≤ 0` the spectrum also lies in the unit ball, and `max 1 R = max 1 1`.
    have h1 : max 1 R = max 1 (1 : ℝ) := by rw [max_eq_left (by linarith), max_self]
    rw [h1]
    exact this (R := 1)
      (hf.mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))))
      one_pos
  set w := m (Fin.last M)
  have hG : 0 ≤ G := (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG).1
  obtain hg | hg := em' g.HasTemperateGrowth
  · -- Without temperate growth, `g Φ^* f` is the junk value `0`.
    exact ⟨0, by simp [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg], by
      rw [norm_zero]; positivity⟩
  -- The derivatives `∂_{bᵢ} f` are band-limited to the same ball.
  choose f' hf' hf'n using fun i ↦ hB hR f hf (b i)
  have hf'v (i) : IsVanishingOn (𝓕 (f' i : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ := by
    rw [← hf' i]
    exact isVanishingOn_fourier_lineDerivOp hf _
  -- The products `cᵢ g` with the coefficients of the chain rule, `DΦ(x) w = ∑ᵢ cᵢ(x) bᵢ`.
  have hcg (i) := hasTemperateGrowth_and_norm_iteratedFDeriv_repr_fderiv_mul_le b hΦ (M := M)
    hΦL hg (fun n hn ↦ hgG n (by omega)) w i
  have hΦL' : ∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L :=
    fun n h₁ h₂ ↦ hΦL n h₁ (by omega)
  obtain ⟨v₁, hv₁, hv₁n⟩ := hKb hΦ hΨ hdet hΦL'
    (hg.1.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast le_top) hgG w) f hf
    (Fin.init m)
  choose v₂ hv₂ hv₂n using fun i ↦ hKb hΦ hΨ hdet hΦL' (hcg i).2 (f' i)
    (hf'v i) (Fin.init m)
  refine ⟨v₁ + ∑ i, v₂ i, ?_, ?_⟩
  · rw [LineDeriv.iteratedLineDerivOp_succ_right, lineDerivOp_smulLeftCLM_compCLM b hΦ hΨ hg,
      LineDeriv.iteratedLineDerivOp_add, LineDeriv.iteratedLineDerivOp_sum, hv₁,
      Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum]
    simp only [w] at hv₂
    simp_rw [hf', hv₂]
  · -- Each `v₂ i` gains `‖∂_{bᵢ} f‖ ≤ CB R ‖f‖` over `v₁`, and `1 + a R ≤ (1 + a) max 1 R`.
    have hL : 0 ≤ L := (norm_nonneg _).trans (hΦL 1 le_rfl (by omega) 0)
    set P := ∏ i, ‖Fin.init m i‖
    have hR₁ : R ≤ max 1 R := le_max_right 1 R
    calc ‖v₁ + ∑ i, v₂ i‖ ≤ ‖v₁‖ + ∑ i, ‖v₂ i‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ K * (G * ‖w‖) * max 1 R ^ M * P * ‖f‖ + ∑ _i : Fin d,
          K * (2 ^ M * (L * ‖w‖ * G)) * max 1 R ^ M * P * (CB * R * ‖f‖) := by
        refine add_le_add hv₁n (Finset.sum_le_sum fun i _ ↦ (hv₂n i).trans ?_)
        gcongr
        simpa [b.orthonormal.1 i] using hf'n i
      _ ≤ K * G * ‖w‖ * max 1 R ^ M * P * ‖f‖ * ((1 + d * 2 ^ M * max L 0 * CB) * max 1 R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, max_eq_left hL]
        have ha : 0 ≤ d * 2 ^ M * L * CB := by positivity
        have : 1 + d * 2 ^ M * L * CB * R ≤ (1 + d * 2 ^ M * L * CB) * max 1 R := by
          nlinarith [le_max_left 1 R]
        calc _ = K * G * ‖w‖ * max 1 R ^ M * P * ‖f‖ * (1 + d * 2 ^ M * L * CB * R) := by ring
          _ ≤ _ := by gcongr
      _ = K * (1 + d * 2 ^ M * max L 0 * CB) * G * max 1 R ^ (M + 1) * (∏ i, ‖m i‖) * ‖f‖ := by
        rw [Fin.prod_univ_castSucc]
        simp only [P, Fin.init, w]
        ring

/-- *Derivatives of a pulled-back band-limited function.* Let {lean}`M` be a natural number. There
is $`K`, depending only on {lean}`J`, {lean}`L` and {lean}`M`, with the following property. Let
$`J^{-1} \le |\det D\Phi|`, let the derivatives of $`\Phi` of orders $`1` to {lean}`M` be bounded by
{lean}`L`, let $`g` be a function whose derivatives of order at most {lean}`M` are bounded by $`G`,
and let $`f \in L^p` have Fourier transform vanishing outside the closed ball of radius $`R`. Then
$`\partial_{m_1} \cdots \partial_{m_M} (g \Phi^* f)` is an $`L^p` function of norm at most
$`K G (\max 1 R)^M \|m_1\| \cdots \|m_M\| \|f\|_p`. -/
private theorem exists_iteratedLineDerivOp_smulLeftCLM_compCLM_eq_and_norm_le {J : ℝ} (hJ : 0 < J)
    (L : ℝ) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth), (∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
      (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ {R : ℝ}
      (f : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ → ∀ m : Fin M → E,
      ∃ w : Lp F p (volume : Measure E),
        ∂^{m} (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = w ∧
        ‖w‖ ≤ K * G * max 1 R ^ M * (∏ i, ‖m i‖) * ‖f‖ := by
  induction M with
  | zero =>
    refine ⟨max 1 J, zero_le_one.trans (le_max_left 1 J),
      fun {p} _ {Φ} hΦ hΨ hdet _ {g G} hgG R f _ m ↦ ?_⟩
    obtain ⟨v, hv, hvn⟩ := exists_compCLM_eq_and_norm_le (F := F) hΦ hΨ hJ hdet f
    obtain ⟨w, hw, hwn⟩ := Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le
      (.of_forall (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG).2) v
    refine ⟨w, by rw [LineDeriv.iteratedLineDerivOp_fin_zero, hv, hw], ?_⟩
    have hG := (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG).1
    calc ‖w‖ ≤ G * (max 1 J * ‖f‖) := hwn.trans (by gcongr)
      _ = _ := by simp; ring
  | succ M ih => exact exists_iteratedLineDerivOp_smulLeftCLM_compCLM_eq_and_norm_le_succ L ih

/-- There is $`K`, depending only on the bump {lean}`φ` and on {lean}`J`, such that for
$`J^{-1} \le |\det D\Phi|`, a function $`g` bounded by $`G` almost everywhere and $`f \in L^p`,
every block $`\Delta_j (g \Phi^* f)` is an $`L^p` function of norm at most $`K G \|f\|_p`. -/
private theorem exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_norm_le
    (φ : ContDiffBump (0 : E)) {J : ℝ} (hJ : 0 < J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth), (∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
      ∀ {g : E → ℂ} {G : ℝ}, (∀ᵐ x, ‖g x‖ ≤ G) →
      ∀ (j : ℕ) (f : Lp F p (volume : Measure E)), ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
        ‖v‖ ≤ K * G * ‖f‖ := by
  obtain ⟨CΔ, hΔ⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max CΔ 0 * max 1 J, by positivity, fun {p} _ {Φ} hΦ hΨ hdet {g G} hgG j f ↦ ?_⟩
  obtain ⟨u, hu, hun⟩ := exists_compCLM_eq_and_norm_le (F := F) hΦ hΨ hJ hdet f
  obtain ⟨h, hh, hhn⟩ := Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le hgG u
  obtain ⟨w, hw, hwn⟩ := hΔ j h
  refine ⟨w, by rw [hu, hh, hw], ?_⟩
  have hG : 0 ≤ G := (norm_nonneg _).trans hgG.exists.choose_spec
  calc ‖w‖ ≤ max CΔ 0 * (G * (max 1 J * ‖f‖)) :=
        hwn.trans (mul_le_mul (le_max_left _ _) (hhn.trans (by gcongr)) (norm_nonneg _)
          (le_max_right _ _))
    _ = _ := by ring

/-- *High output frequency, low input frequency.* Let {lean}`M` be a natural number. There is $`K`,
depending only on {lean}`φ`, {lean}`J`, {lean}`L` and {lean}`M`, with the following property. Let
$`J^{-1} \le |\det D\Phi|` and let the derivatives of $`\Phi` of orders $`1` to {lean}`M` be bounded
by {lean}`L`. Let $`g` be a function whose derivatives of order at most {lean}`M` are bounded by
$`G`, and let $`f \in L^p` have spectrum in the ball of radius $`2^k` times {lean}`φ.rOut`. Then for
$`j > k` the block $`\Delta_j (g \Phi^* f)` is an $`L^p` function of norm at most
$`K G (2^k / 2^j)^M \|f\|_p`. -/
private theorem exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_lt
    (φ : ContDiffBump (0 : E)) {J : ℝ} (hJ : 0 < J) (L : ℝ) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth), (∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
      (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ {j k : ℕ}, k < j →
      ∀ f : Lp F p (volume : Measure E),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ k * φ.rOut))ᶜ →
      ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
        ‖v‖ ≤ K * G * ((2 : ℝ) ^ k / 2 ^ j) ^ M * ‖f‖ := by
  -- On the annulus carrying `Δⱼ`, the reverse Bernstein inequality bounds `Δⱼ (g Φ^* f)` by
  -- `2^{-jM}` times its derivatives of order `M`, which are `O(2^{kM})`.
  obtain ⟨C, hC, hblock⟩ := exists_norm_littlewoodPaleyBlock_succ_le_of_iteratedLineDerivOp
    (F := F) φ M
  obtain ⟨CL, hCL, hder⟩ :=
    exists_iteratedLineDerivOp_smulLeftCLM_compCLM_eq_and_norm_le (E := E) (F := F) hJ L M
  obtain ⟨K₀, -, h₀⟩ :=
    exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_norm_le (F := F) φ hJ
  refine ⟨C * CL * (2 * max 1 φ.rOut) ^ M, by positivity,
    fun {p} _ {Φ} hΦ hΨ hdet hΦL {g G} hgG {j k} hkj f hf ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hG, hg₀⟩ := nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG
  obtain ⟨w, hw, -⟩ := h₀ hΦ hΨ hdet (.of_forall hg₀) (j + 1) f
  refine ⟨w, hw, ?_⟩
  have hmax : max 1 (2 ^ k * φ.rOut) ≤ 2 ^ k * max 1 φ.rOut := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    refine max_le ?_ ?_
    · nlinarith [le_max_left 1 φ.rOut]
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  refine (hblock j _ w hw (A := CL * G * (2 ^ k * max 1 φ.rOut) ^ M * ‖f‖)
    fun i ↦ ?_).trans_eq ?_
  · obtain ⟨y, hy, hyn⟩ := hder hΦ hΨ hdet hΦL hgG f hf (stdOrthonormalBasis ℝ E ∘ i)
    refine ⟨y, hy, hyn.trans ?_⟩
    simp only [Function.comp_apply, OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
    gcongr
  · rw [div_pow, pow_succ, mul_pow, mul_pow, mul_pow]
    field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coefficients $`d_l` of $`D\Phi^{-1}(\Phi(x)) v = \sum_l d_l(x) b_l`, multiplied by a
function {lean}`g` of temperate growth, have temperate growth, and the derivatives of $`d_l g` of
order at most {lean}`M` are bounded in terms of those of {lean}`Φ`, $`\Phi^{-1}` and {lean}`g`. -/
private theorem hasTemperateGrowth_and_norm_iteratedFDeriv_repr_fderiv_comp_mul_le {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
    (hΨ : (Φ.symm : E → E).HasTemperateGrowth) {M : ℕ} {L : ℝ}
    (hΦL : ∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L)
    (hΨL : ∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) {g : E → ℂ} {G : ℝ}
    (hg : g.HasTemperateGrowth) (hgG : ∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) (v : E)
    (l : ι) :
    ((fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ.symm (Φ x) v) l : ℝ) : ℂ)) * g).HasTemperateGrowth ∧
      ∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n
        ((fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ.symm (Φ x) v) l : ℝ) : ℂ)) * g) x‖ ≤
          2 ^ M * (M.factorial * (L * ‖v‖) * max 1 L ^ M * G) := by
  have hd : (fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ.symm (Φ x) v) l : ℝ) : ℂ)).HasTemperateGrowth :=
    (hΨ.basis_repr_fderiv_apply b.toBasis v l).comp hΦ
  exact ⟨hd.mul hg, fun n hn x ↦ (hd.1.of_le (mod_cast le_top)).norm_iteratedFDeriv_mul_le_two_pow
    (hg.1.of_le (mod_cast le_top))
    (fun n hn ↦ norm_iteratedFDeriv_repr_fderiv_comp_le b hΦ.1 hΨ.1 hΦL hΨL v l n hn x)
    (fun n hn ↦ hgG n hn x) n hn⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] in
/-- The estimate of one term of the inductive step on annuli: if $`\|y\| \le a t Q h` and
$`\|z\| \le Q h`, with $`1 \le t`, then $`\|y - z\| \le (a + 1) t Q h`. -/
private theorem norm_sub_le_add_one_mul {X : Type*} [SeminormedAddCommGroup X] {y z : X}
    {a t Q h : ℝ} (ht : 1 ≤ t) (hQh : 0 ≤ Q * h) (hy : ‖y‖ ≤ a * t * (Q * h))
    (hz : ‖z‖ ≤ Q * h) : ‖y - z‖ ≤ (a + 1) * t * (Q * h) :=
  (norm_sub_le _ _).trans (by nlinarith)

/-- The inductive step of
{forward}`TauCeti.exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_annulus`. On the
annulus, $`f = \sum_i \partial_{b_i} h_i` with $`\|h_i\|_p` of order $`R^{-1} \|f\|_p`. By the chain
rule $`\Phi^* (\partial_{b_i} h_i) = \sum_l d_{il} \partial_{b_l} (\Phi^* h_i)`, and
$`g d_{il} \partial_{b_l} Y = \partial_{b_l} (g d_{il} Y) - \partial_{b_l} (g d_{il}) Y`;
Bernstein's inequality bounds $`\partial_{b_l}` on the spectrum of $`\Delta_j` by $`2^j`. So a bound
of order {lean}`M` gives one of order $`M + 1`. -/
private theorem exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_annulus_succ
    (φ : ContDiffBump (0 : E)) (L B : ℝ) {M : ℕ}
    (ih :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
        (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
        (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
        (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
        ∀ {g : E → ℂ} {G : ℝ},
        (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ (j : ℕ) {R : ℝ}, 0 < R →
        ∀ f : Lp F p (volume : Measure E),
        IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
        ∃ v : Lp F p (volume : Measure E),
          littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
          ‖v‖ ≤ K * G * ((2 : ℝ) ^ j / R) ^ M * ‖f‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ M + 1 + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M + 1, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ (j : ℕ) {R : ℝ}, 0 < R →
      ∀ f : Lp F p (volume : Measure E),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
        ‖v‖ ≤ K * G * ((2 : ℝ) ^ j / R) ^ (M + 1) * ‖f‖ := by
  set b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  obtain ⟨Crep, hCrep, hrep⟩ := b.exists_eq_sum_lineDerivOp_and_norm_le (F := F) B
  obtain ⟨CB, hCB, hB⟩ :=
    exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F)
  obtain ⟨K, hK, hKb⟩ := ih
  refine ⟨d * d * Crep * (CB * φ.rOut + 1) * K *
    (2 ^ (M + 1) * ((M + 1).factorial * max L 0 * max 1 L ^ (M + 1))), by
    have := φ.rOut_pos; positivity,
    fun {p} _ {Φ} hΦ hΨ hΦL hΨL {g G} hgG j R hR f hf ↦ ?_⟩
  have hG : 0 ≤ G := (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG).1
  obtain hg | hg := em' g.HasTemperateGrowth
  · -- Without temperate growth, `g Φ^* f` is the junk value `0`.
    exact ⟨0, by simp [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg], by
      have := φ.rOut_pos; rw [norm_zero]; positivity⟩
  rw [max_eq_left ((norm_nonneg _).trans (hΦL 1 le_rfl (by omega) 0))]
  obtain ⟨h, hfh, hh⟩ := hrep hR f hf
  -- The coefficients `dᵢₗ` of `DΦ⁻¹(Φ x) bᵢ = ∑ₗ dᵢₗ(x) bₗ`, and the products `g dᵢₗ`.
  set c : Fin d → Fin d → E → ℂ := fun i l ↦
    (fun x ↦ ((b.toBasis.repr (fderiv ℝ Φ.symm (Φ x) (b i)) l : ℝ) : ℂ)) * g
  have hc (i l) := hasTemperateGrowth_and_norm_iteratedFDeriv_repr_fderiv_comp_mul_le b hΦ hΨ
    hΦL hΨL hg hgG (b i) l
  simp only [b.orthonormal.1 _, mul_one] at hc
  have hΦL' : ∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L :=
    fun n h₁ h₂ ↦ hΦL n h₁ (by omega)
  have hΨL' : ∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L :=
    fun n h₁ h₂ ↦ hΨL n h₁ (by omega)
  -- `Δⱼ (g dᵢₗ Φ^* hᵢ)` is band-limited to the ball of radius `2^j φ.rOut`.
  choose y hy hyn using fun i l ↦ hKb hΦ hΨ hΦL' hΨL'
    (fun n hn ↦ (hc i l).2 n (by omega)) j hR (h i) (hh i).1
  have hR' : (0 : ℝ) < 2 ^ j * φ.rOut := by have := φ.rOut_pos; positivity
  choose y' hy' hy'n using fun i l ↦ hB hR' (y i l) (by
    rw [← hy i l]; exact isVanishingOn_fourier_littlewoodPaleyBlock φ j _) (b l)
  choose z hz hzn using fun i l ↦ hKb hΦ hΨ hΦL' hΨL'
    ((hc i l).1.1.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast le_top) (hc i l).2 (b l))
    j hR (h i) (hh i).1
  refine ⟨∑ i, ∑ l, (y' i l - z i l), ?_, ?_⟩
  · rw [hfh, map_sum, map_sum, map_sum]
    simp_rw [smulLeftCLM_compCLM_lineDerivOp b.toBasis hΦ hΨ hg, OrthonormalBasis.coe_toBasis,
      map_sum, map_sub,
      littlewoodPaleyBlock_lineDerivOp, hy, hy', hz, Lp.toTemperedDistribution_sum,
      Lp.toTemperedDistribution_sub]
  · -- Each term is at most `(CB φ.rOut + 1) 2^j Q ‖hᵢ‖`, and `‖hᵢ‖ ≤ Crep R⁻¹ ‖f‖`.
    set Q := K * (2 ^ (M + 1) * ((M + 1).factorial * L * max 1 L ^ (M + 1) * G)) *
      ((2 : ℝ) ^ j / R) ^ M
    have hQ : 0 ≤ Q := by
      have := (norm_nonneg _).trans (hΦL 1 le_rfl (by omega) 0); positivity
    have hterm (i l) : ‖y' i l - z i l‖ ≤ (CB * φ.rOut + 1) * 2 ^ j * (Q * (Crep / R * ‖f‖)) := by
      have hy'i := hy'n i l
      rw [b.orthonormal.1 l, mul_one] at hy'i
      have hzi : ‖z i l‖ ≤ Q * ‖h i‖ := by simpa [b.orthonormal.1 l] using hzn i l
      refine (norm_sub_le_add_one_mul (a := CB * φ.rOut) (t := 2 ^ j) (Q := Q) (h := ‖h i‖)
        (one_le_pow₀ one_le_two) (by positivity) (hy'i.trans ?_) hzi).trans ?_
      · rw [show CB * φ.rOut * 2 ^ j * (Q * ‖h i‖) = CB * (2 ^ j * φ.rOut) * (Q * ‖h i‖) by
          ring]
        have := φ.rOut_pos
        gcongr
        exact hyn i l
      · have := φ.rOut_pos
        gcongr
        exact (hh i).2
    calc ‖∑ i, ∑ l, (y' i l - z i l)‖ ≤ ∑ i, ∑ l, ‖y' i l - z i l‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _i : Fin d, ∑ _l : Fin d, (CB * φ.rOut + 1) * 2 ^ j * (Q * (Crep / R * ‖f‖)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i l
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Q]
        rw [pow_succ ((2 : ℝ) ^ j / R)]
        field_simp

/-- *Low output frequency, high input frequency.* Let {lean}`B` be a real number and {lean}`M` a
natural number. There is $`K`, depending only on {lean}`φ`, {lean}`L`, {lean}`B` and {lean}`M`, with
the following property. Let the derivatives of $`\Phi` of orders $`1` to {lean}`M` and those of
$`\Phi^{-1}` of orders $`1` to $`M + 1` be bounded by {lean}`L`. Let $`g` be a function whose
derivatives of order at most {lean}`M` are bounded by $`G`, and let $`f \in L^p` have spectrum in
the annulus $`R \le \|\xi\| \le B R`. Then every block $`\Delta_j (g \Phi^* f)` is an $`L^p`
function of norm at most $`K G (2^j / R)^M \|f\|_p`. -/
private theorem exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_annulus
    (φ : ContDiffBump (0 : E)) (L B : ℝ) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) → ∀ (j : ℕ) {R : ℝ}, 0 < R →
      ∀ f : Lp F p (volume : Measure E),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
        ‖v‖ ≤ K * G * ((2 : ℝ) ^ j / R) ^ M * ‖f‖ := by
  -- Induction on `M`: each step gains `2^j / R`.
  obtain ⟨K₀, hK₀, h₀⟩ :=
    exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_norm_le (F := F) φ
      (J := max 1 L ^ Module.finrank ℝ E) (by positivity)
  induction M with
  | zero =>
    refine ⟨K₀, hK₀, fun {p} _ {Φ} hΦ hΨ _ hΨL {g G} hgG j R _ f _ ↦ ?_⟩
    -- The Jacobian is bounded below in terms of `DΦ⁻¹`.
    have hdet : ∀ x, (max 1 L ^ Module.finrank ℝ E)⁻¹ ≤ |(fderiv ℝ Φ x).det| :=
      Φ.inv_max_one_pow_le_abs_det_fderiv (hΦ.1.differentiable (by simp))
        (hΨ.1.differentiable (by simp)) fun y ↦ by simpa using hΨL 1 le_rfl le_rfl y
    obtain ⟨w, hw, hwn⟩ :=
      h₀ hΦ hΨ hdet (.of_forall (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG).2) j f
    exact ⟨w, hw, by simpa using hwn⟩
  | succ M ih =>
    exact exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_annulus_succ φ L B ih

/-- *Off-diagonal decay of a multiplied pullback between Littlewood–Paley blocks.* Let {lean}`M` be
a natural number. There is $`K`, depending only on {lean}`φ`, {lean}`L` and {lean}`M`, with the
following property. Let $`\Phi` be a bijection such that $`\Phi` and $`\Phi^{-1}` have temperate
growth, the derivatives of $`\Phi` of orders $`1` to {lean}`M` and those of $`\Phi^{-1}` of orders
$`1` to $`M + 1` being bounded by {lean}`L`, and let $`g` be a function whose derivatives of order
at most {lean}`M` are bounded by $`G`. Let $`1 \le p \le \infty`, and let the block $`\Delta_k u` of
a tempered distribution be an $`L^p` function $`f`. Then for every $`j` the block
$`\Delta_j (g \Phi^* f)` is an $`L^p` function of norm at most $`K G 2^{-M |j - k|} \|f\|_p`. If
$`g` does not have temperate growth, $`g \Phi^* f` is the junk value $`0`. For $`g = 1` this is the
block estimate for the pullback
({forward}`TauCeti.exists_littlewoodPaleyBlock_compCLM_eq_and_norm_le`), and for $`\Phi = id` the
one for multiplication
({name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication")}`TauCeti.exists_littlewoodPaleyBlock_smulLeftCLM_eq_and_norm_le`).
-/
theorem exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le (φ : ContDiffBump (0 : E))
    (L : ℝ) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ∀ {g : E → ℂ} {G : ℝ},
      (∀ n ≤ M, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) →
      ∀ (j k : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ k u = f → ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (smulLeftCLM F g (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F)))) = v ∧
        ‖v‖ ≤ K * G * (2 : ℝ) ^ (-(M * |(j : ℝ) - k|)) * ‖f‖ := by
  set J := max 1 L ^ Module.finrank ℝ E
  have hJ : 0 < J := by positivity
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_lt (F := F) φ hJ L M
  obtain ⟨K₂, hK₂, h₂⟩ := exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_annulus
    (F := F) φ L (2 * φ.rOut / φ.rIn) M
  obtain ⟨K₀, hK₀, h₀⟩ :=
    exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le_of_norm_le (F := F) φ hJ
  have hrIn := φ.rIn_pos
  refine ⟨K₁ + K₂ * (2 / φ.rIn) ^ M + K₀, by positivity,
    fun {p} _ {Φ} hΦ hΨ hΦL hΨL {g G} hgG j k u f hf ↦ ?_⟩
  -- The Jacobian is bounded below in terms of `DΦ⁻¹`.
  have hdet : ∀ x, J⁻¹ ≤ |(fderiv ℝ Φ x).det| :=
    Φ.inv_max_one_pow_le_abs_det_fderiv (hΦ.1.differentiable (by simp))
      (hΨ.1.differentiable (by simp)) fun y ↦ by simpa using hΨL 1 le_rfl (by omega) y
  obtain ⟨hG, hg₀⟩ := nonneg_and_norm_le_of_norm_iteratedFDeriv_le hgG
  obtain ⟨v, hv, hvn⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_block_le φ
    (fun T ↦ smulLeftCLM F g (compCLM F Φ hΦ hΨ T)) (mul_nonneg hK₀ hG) (mul_nonneg hK₁ hG)
    (mul_nonneg hK₂ hG) (fun k _ f _ ↦ h₀ hΦ hΨ hdet (.of_forall hg₀) k f)
    (fun hkj u f hf ↦ h₁ hΦ hΨ hdet hΦL hgG hkj f
      (hf ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ _ u))
    (fun j k u f hf ↦ h₂ hΦ hΨ hΦL hΨL hgG j (R := 2 ^ k * φ.rIn) (by positivity) f (by
      rw [φ.two_mul_rOut_div_rIn_mul, ← hf]
      simpa only [Set.compl_sdiff, Set.union_comm] using
        isVanishingOn_fourier_littlewoodPaleyBlock_succ φ k u)) j k u f hf
  exact ⟨v, hv, hvn.trans_eq (by ring)⟩

/-- *Off-diagonal decay of a pullback between Littlewood–Paley blocks.* Let {lean}`M` be a natural
number. There is $`K`, depending only on {lean}`φ`, {lean}`L` and {lean}`M`, with the following
property. Let $`\Phi` be a bijection such that $`\Phi` and $`\Phi^{-1}` have temperate growth, the
derivatives of $`\Phi` of orders $`1` to {lean}`M` and those of $`\Phi^{-1}` of orders $`1` to
$`M + 1` being bounded by {lean}`L`. Let $`1 \le p \le \infty`, and let the block $`\Delta_k u` of a
tempered distribution be an $`L^p` function $`f`. Then for every $`j` the block
$`\Delta_j (\Phi^* f)` is an $`L^p` function of norm at most $`K 2^{-M |j - k|} \|f\|_p`. -/
theorem exists_littlewoodPaleyBlock_compCLM_eq_and_norm_le (φ : ContDiffBump (0 : E)) (L : ℝ)
    (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ n, 1 ≤ n → n ≤ M → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ M + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ∀ (j k : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ k u = f → ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (compCLM F Φ hΦ hΨ (f : 𝓢'(E, F))) = v ∧
        ‖v‖ ≤ K * (2 : ℝ) ^ (-(M * |(j : ℝ) - k|)) * ‖f‖ := by
  -- Multiplication by the constant `1` is the identity.
  obtain ⟨K, hK, h⟩ := exists_littlewoodPaleyBlock_smulLeftCLM_compCLM_eq_and_norm_le (F := F) φ L M
  refine ⟨K, hK, fun {p} _ {Φ} hΦ hΨ hΦL hΨL j k u f hf ↦ ?_⟩
  simpa only [smulLeftCLM_const, one_smul, mul_one] using h hΦ hΨ hΦL hΨL
    (fun n _ x ↦ (norm_iteratedFDeriv_const_le n (1 : ℂ) x).trans_eq norm_one) j k u f hf

/-! ### Pullback on Besov spaces -/

/-- *Pullback by a diffeomorphism is bounded on Besov spaces.* Let {lean}`N` be a natural number
with $`|s| < N`. There is $`C`, depending only on {lean}`φ`, {lean}`s`, {lean}`N` and {lean}`L`,
with the following property. Let $`\Phi` be a bijection such that $`\Phi` and $`\Phi^{-1}` have
temperate growth, the derivatives of $`\Phi` of orders $`1` to {lean}`N` and those of $`\Phi^{-1}`
of orders $`1` to $`N + 1` being bounded by {lean}`L`. Then for all $`1 \le p, q \le \infty` and
every $`u \in B^s_{p,q}`, the pullback $`\Phi^* u` lies in $`B^s_{p,q}` and
$`\|\Phi^* u\| \le C \|u\|`. -/
theorem BesovSpace.exists_toDistr_eq_compCLM_and_norm_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    {N : ℕ} (hN : |s| < N) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Φ : E ≃ E} (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ n, 1 ≤ n → n ≤ N → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ N + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q),
      ∃ v : BesovSpace F φ s p q, v.toDistr = compCLM F Φ hΦ hΨ u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  -- `Φ^*` is almost diagonal: its interaction between the blocks `j` and `k` decays like
  -- `2^{-N |j - k|}`.
  obtain ⟨K, hK, hblock⟩ := exists_littlewoodPaleyBlock_compCLM_eq_and_norm_le (F := F) φ L N
  refine ⟨K * ∑' d : ℤ, ((2 : ℝ) ^ (|s| - N)) ^ d.natAbs, by positivity,
    fun {Φ} hΦ hΨ hΦL hΨL {p q} _ _ u ↦ ?_⟩
  exact exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_le (compCLM F Φ hΦ hΨ) hN hK u
    fun j k ↦ hblock hΦ hΨ hΦL hΨL j k u.toDistr (u.block k) (u.coe_block k).symm

/-- The pullback $`\Phi^*` is bounded on $`B^s_{p,q}` under the derivative bounds of
{forward}`TemperedDistribution.MemBesov.compCLM`. -/
private theorem BesovSpace.exists_toDistr_eq_compCLM_and_norm_le_of_forall_exists
    {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p q, ∃ v : BesovSpace F φ s p q,
      v.toDistr = compCLM F Φ hΦ hΨ u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨L₁, hL₁⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_one_le hΦb
  obtain ⟨L₂, hL₂⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_one_le hΨb
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_compCLM_and_norm_le (F := F) φ
    (N := ⌊|s|⌋₊ + 1) (by push_cast; exact Nat.lt_floor_add_one _) (max L₁ L₂)
  exact ⟨C, fun u ↦ hC hΦ hΨ (fun n h₁ h₂ x ↦ (hL₁ n h₁ h₂ x).trans (le_max_left _ _))
    (fun n h₁ h₂ x ↦ (hL₂ n h₁ h₂ x).trans (le_max_right _ _)) u⟩

end TauCeti

namespace TemperedDistribution

open TauCeti

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Pullback of Besov distributions.* If $`u \in B^s_{p,q}` and {lean}`Φ` is a bijection such that
{lean}`Φ` and $`\Phi^{-1}` have temperate growth, with bounded derivatives of {lean}`Φ` of orders
$`1` to $`\lfloor|s|\rfloor_+ + 1` and of $`\Phi^{-1}` of orders $`1` to $`\lfloor|s|\rfloor_+ + 2`,
then $`\Phi^* u \in B^s_{p,q}`. -/
theorem MemBesov.compCLM {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    (compCLM F Φ hΦ hΨ u).MemBesov φ s p q := by
  obtain ⟨C, hC⟩ := BesovSpace.exists_toDistr_eq_compCLM_and_norm_le_of_forall_exists (F := F)
    (φ := φ) (p := p) (q := q) hΦ hΨ hΦb hΨb
  obtain ⟨v, hv, -⟩ := hC hu.toBesovSpace
  rw [← hu.toDistr_toBesovSpace, ← hv]
  exact v.memBesov_toDistr

/-- *Pullback invariance of {name}`MemBesov`.* If {lean}`Φ` and $`\Phi^{-1}` have temperate growth
and bounded derivatives of orders $`1` to $`\lfloor|s|\rfloor_+ + 2`, a tempered distribution
{lean}`u` lies in $`B^s_{p,q}` if and only if its pullback $`\Phi^* u` does. -/
theorem memBesov_compCLM_iff {u : 𝓢'(E, F)} {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    (compCLM F Φ hΦ hΨ u).MemBesov φ s p q ↔ u.MemBesov φ s p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compCLM hΦ hΨ (fun n h₁ h₂ ↦ hΦb n h₁ (by omega)) hΨb⟩
  simpa only [compCLM_symm_compCLM hΦ hΨ hΦ] using
    h.compCLM hΨ hΦ (fun n h₁ h₂ ↦ hΨb n h₁ (by omega)) hΦb

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The pullback $`\Phi^*` on $`B^s_{p,q}` is bounded, for derivative bounds as in
{name}`TemperedDistribution.MemBesov.compCLM`. -/
private theorem exists_norm_compCLM_toBesovSpace_le {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    ∃ C, ∀ u : BesovSpace F φ s p q,
      ‖(u.memBesov_toDistr.compCLM hΦ hΨ hΦb hΨb).toBesovSpace‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_toDistr_eq_compCLM_and_norm_le_of_forall_exists (F := F) (φ := φ)
    (p := p) (q := q) hΦ hΨ hΦb hΨb
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC u
  have : (u.memBesov_toDistr.compCLM hΦ hΨ hΦb hΨb).toBesovSpace = v := ext (by simp [hv])
  rwa [this]

variable (F φ s p q) in
/-- *Pullback by a diffeomorphism with bounded derivatives*, as an isomorphism of $`B^s_{p,q}`. Here
{lean}`Φ` is a bijection such that {lean}`Φ` and $`\Phi^{-1}` have temperate growth and bounded
derivatives of orders $`1` to $`\lfloor|s|\rfloor_+ + 2`. The inverse is the pullback along
$`\Phi^{-1}` ({forward}`TauCeti.BesovSpace.compCLE_symm`), and the operator norm is bounded in terms
of {lean}`φ`, {lean}`s` and the bounds for these derivatives only
({forward}`TauCeti.BesovSpace.exists_norm_compCLE_le`). -/
def compCLE (Φ : E ≃ E) (hΦ : (Φ : E → E).HasTemperateGrowth)
    (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ s p q :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun u := (u.memBesov_toDistr.compCLM hΦ hΨ (fun n h₁ h₂ ↦ hΦb n h₁ (by omega))
        hΨb).toBesovSpace
      invFun v := (v.memBesov_toDistr.compCLM (Φ := Φ.symm) hΨ hΦ
        (fun n h₁ h₂ ↦ hΨb n h₁ (by omega)) hΦb).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp)
      left_inv u := ext (by simp)
      right_inv v := ext (by simp) }
    _ _ (exists_norm_compCLM_toBesovSpace_le (F := F) (φ := φ) (p := p) (q := q) hΦ hΨ
      (fun n h₁ h₂ ↦ hΦb n h₁ (by omega)) hΨb).choose_spec
    (exists_norm_compCLM_toBesovSpace_le (F := F) (φ := φ) (p := p) (q := q) (Φ := Φ.symm) hΨ hΦ
      (fun n h₁ h₂ ↦ hΨb n h₁ (by omega)) hΦb).choose_spec

variable {Φ : E ≃ E} {hΦ : (Φ : E → E).HasTemperateGrowth}
  {hΨ : (Φ.symm : E → E).HasTemperateGrowth}
  {hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C}
  {hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C}

@[simp]
theorem toDistr_compCLE (u : BesovSpace F φ s p q) :
    (compCLE F φ s p q Φ hΦ hΨ hΦb hΨb u).toDistr =
      TemperedDistribution.compCLM F Φ hΦ hΨ u.toDistr := by
  simp [compCLE, LinearEquiv.toContinuousLinearEquivOfBounds,
    MemBesov.toDistr_toBesovSpace]

/-- The inverse of the pullback along {lean}`Φ` is the pullback along $`\Phi^{-1}`. -/
@[simp]
theorem compCLE_symm :
    (compCLE F φ s p q Φ hΦ hΨ hΦb hΨb).symm = compCLE F φ s p q Φ.symm hΨ hΦ hΨb hΦb := by
  refine ContinuousLinearEquiv.ext (funext fun u ↦ ?_)
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact ext (by simp)

/-- *The norm of the pullback on Besov spaces.* There is $`C`, depending only on {lean}`φ`,
{lean}`s` and {lean}`L`, with the following property. If the derivatives of $`\Phi` and of
$`\Phi^{-1}` of orders $`1` to $`\lfloor|s|\rfloor_+ + 2` are bounded by {lean}`L`, then the
pullback along $`\Phi` has operator norm at most $`C` on $`B^s_{p,q}` for all
$`1 \le p, q \le \infty`. -/
theorem exists_norm_compCLE_le (φ : ContDiffBump (0 : E)) (s L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Φ : E ≃ E}
      (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
      (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
      (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C),
      (∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ‖(compCLE F φ s p q Φ hΦ hΨ hΦb hΨb : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q)‖ ≤
        C := by
  obtain ⟨C, hC, hpull⟩ := exists_toDistr_eq_compCLM_and_norm_le (F := F) φ
    (N := ⌊|s|⌋₊ + 1) (by push_cast; exact Nat.lt_floor_add_one _) L
  refine ⟨C, hC, fun {p q} _ _ Φ hΦ hΨ hΦb hΨb hΦL hΨL ↦
    ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hpull hΦ hΨ (fun n h₁ h₂ ↦ hΦL n h₁ (by omega)) hΨL (p := p) (q := q) u
  have : compCLE F φ s p q Φ hΦ hΨ hΦb hΨb u = v := ext (by simp [hv])
  simpa [this] using hvn

@[simp]
theorem compCLE_refl (h₁ : (Equiv.refl E : E → E).HasTemperateGrowth)
    (h₂ : ((Equiv.refl E).symm : E → E).HasTemperateGrowth)
    (hb₁ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 →
      ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E).symm x‖ ≤ C) :
    compCLE F φ s p q (Equiv.refl E) h₁ h₂ hb₁ hb₂ = ContinuousLinearEquiv.refl ℂ _ := by
  ext u : 3
  simp [TemperedDistribution.compCLM_refl]

/-- *Contravariant functoriality of the pullback on Besov spaces*:
$`(\Phi_2 \circ \Phi_1)^* = \Phi_1^* \circ \Phi_2^*`. -/
theorem compCLE_trans {Φ₁ Φ₂ : E ≃ E}
    (hΦ₁ : (Φ₁ : E → E).HasTemperateGrowth) (hΨ₁ : (Φ₁.symm : E → E).HasTemperateGrowth)
    (hΦ₁b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁ x‖ ≤ C)
    (hΨ₁b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁.symm x‖ ≤ C)
    (hΦ₂ : (Φ₂ : E → E).HasTemperateGrowth) (hΨ₂ : (Φ₂.symm : E → E).HasTemperateGrowth)
    (hΦ₂b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂ x‖ ≤ C)
    (hΨ₂b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂.symm x‖ ≤ C)
    (h₁ : (Φ₁.trans Φ₂ : E → E).HasTemperateGrowth)
    (h₂ : ((Φ₁.trans Φ₂).symm : E → E).HasTemperateGrowth)
    (hb₁ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 →
      ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂).symm x‖ ≤ C) :
    compCLE F φ s p q (Φ₁.trans Φ₂) h₁ h₂ hb₁ hb₂ =
      (compCLE F φ s p q Φ₂ hΦ₂ hΨ₂ hΦ₂b hΨ₂b).trans (compCLE F φ s p q Φ₁ hΦ₁ hΨ₁ hΦ₁b hΨ₁b) := by
  ext u : 3
  simp [TemperedDistribution.compCLM_trans hΦ₁ hΨ₁ hΦ₂ hΨ₂ h₁ h₂]

/-! ### Pullback by a diffeomorphism as a bounded operator -/

variable (F φ s p q) in
/-- *Pullback by a diffeomorphism with bounded derivatives*, as a bounded operator on $`B^s_{p,q}`,
under the derivative bounds of {name}`TemperedDistribution.MemBesov.compCLM`: those of {lean}`Φ` of
orders $`1` to $`\lfloor|s|\rfloor_+ + 1` and those of $`\Phi^{-1}` of orders $`1` to
$`\lfloor|s|\rfloor_+ + 2`. Its norm is bounded uniformly in {lean}`p` and {lean}`q`
({forward}`TauCeti.BesovSpace.exists_norm_compCLM_le`). When {lean}`Φ` also has bounded derivatives
of order $`\lfloor|s|\rfloor_+ + 2`, it is the isomorphism {name}`TauCeti.BesovSpace.compCLE`
({forward}`TauCeti.BesovSpace.compCLE_apply`). -/
def compCLM (Φ : E ≃ E) (hΦ : (Φ : E → E).HasTemperateGrowth)
    (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memBesov_toDistr.compCLM hΦ hΨ hΦb hΨb).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) }
    (exists_norm_compCLM_toBesovSpace_le hΦ hΨ hΦb hΨb)

section CompCLM

variable {Φ : E ≃ E} {hΦ : (Φ : E → E).HasTemperateGrowth}
  {hΨ : (Φ.symm : E → E).HasTemperateGrowth}
  {hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C}
  {hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C}

@[simp]
theorem toDistr_compCLM (u : BesovSpace F φ s p q) :
    (compCLM F φ s p q Φ hΦ hΨ hΦb hΨb u).toDistr =
      TemperedDistribution.compCLM F Φ hΦ hΨ u.toDistr := by
  simp [compCLM]

/-- The isomorphism {name}`TauCeti.BesovSpace.compCLE` acts as the operator
{name}`TauCeti.BesovSpace.compCLM`. -/
theorem compCLE_apply
    (hΦb' : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (u : BesovSpace F φ s p q) :
    compCLE F φ s p q Φ hΦ hΨ hΦb' hΨb u = compCLM F φ s p q Φ hΦ hΨ hΦb hΨb u :=
  ext (by simp)

/-- Pulling back along {lean}`Φ` and then along $`\Phi^{-1}` gives back the Besov element. -/
@[simp]
theorem compCLM_symm_compCLM
    (hΦ' : (Φ.symm.symm : E → E).HasTemperateGrowth)
    (hΨb' : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C)
    (hΦb' : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm.symm x‖ ≤ C)
    (u : BesovSpace F φ s p q) :
    compCLM F φ s p q Φ.symm hΨ hΦ' hΨb' hΦb' (compCLM F φ s p q Φ hΦ hΨ hΦb hΨb u) = u :=
  ext (by simp)

/-- Pulling back along $`\Phi^{-1}` and then along {lean}`Φ` gives back the Besov element. -/
@[simp]
theorem compCLM_compCLM_symm
    (hΦ' : (Φ.symm.symm : E → E).HasTemperateGrowth)
    (hΨb' : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C)
    (hΦb' : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm.symm x‖ ≤ C)
    (u : BesovSpace F φ s p q) :
    compCLM F φ s p q Φ hΦ hΨ hΦb hΨb (compCLM F φ s p q Φ.symm hΨ hΦ' hΨb' hΦb' u) = u :=
  ext (by simp)

end CompCLM

/-- *The norm of the pullback on Besov spaces.* Let {lean}`N` be a natural number with $`|s| < N`.
There is $`C`, depending only on {lean}`φ`, {lean}`s`, {lean}`N` and {lean}`L`, with the following
property. If the derivatives of $`\Phi` of orders $`1` to {lean}`N` and those of $`\Phi^{-1}` of
orders $`1` to $`N + 1` are bounded by {lean}`L`, then {name}`TauCeti.BesovSpace.compCLM` has
operator norm at most $`C` on $`B^s_{p,q}` for all $`1 \le p, q \le \infty`. -/
theorem exists_norm_compCLM_le (φ : ContDiffBump (0 : E)) {N : ℕ} (hN : |s| < N) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Φ : E ≃ E}
      (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
      (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
      (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C),
      (∀ n, 1 ≤ n → n ≤ N → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ N + 1 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ‖compCLM F φ s p q Φ hΦ hΨ hΦb hΨb‖ ≤ C := by
  obtain ⟨C, hC, hpull⟩ := exists_toDistr_eq_compCLM_and_norm_le (F := F) φ hN L
  refine ⟨C, hC, fun {p q} _ _ Φ hΦ hΨ hΦb hΨb hΦL hΨL ↦
    ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hpull hΦ hΨ hΦL hΨL (p := p) (q := q) u
  have : compCLM F φ s p q Φ hΦ hΨ hΦb hΨb u = v := ext (by simp [hv])
  rwa [this]

/-- Pullback along the identity is the identity of $`B^s_{p,q}`. -/
@[simp]
theorem compCLM_refl (h₁ : (Equiv.refl E : E → E).HasTemperateGrowth)
    (h₂ : ((Equiv.refl E).symm : E → E).HasTemperateGrowth)
    (hb₁ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 →
      ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E).symm x‖ ≤ C) :
    compCLM F φ s p q (Equiv.refl E) h₁ h₂ hb₁ hb₂ = ContinuousLinearMap.id ℂ _ := by
  ext u : 2
  simp [TemperedDistribution.compCLM_refl]

/-- *Contravariant functoriality of the pullback on Besov spaces*:
$`(\Phi_2 \circ \Phi_1)^* = \Phi_1^* \circ \Phi_2^*`. -/
theorem compCLM_trans {Φ₁ Φ₂ : E ≃ E}
    (hΦ₁ : (Φ₁ : E → E).HasTemperateGrowth) (hΨ₁ : (Φ₁.symm : E → E).HasTemperateGrowth)
    (hΦ₁b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁ x‖ ≤ C)
    (hΨ₁b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁.symm x‖ ≤ C)
    (hΦ₂ : (Φ₂ : E → E).HasTemperateGrowth) (hΨ₂ : (Φ₂.symm : E → E).HasTemperateGrowth)
    (hΦ₂b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂ x‖ ≤ C)
    (hΨ₂b : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂.symm x‖ ≤ C)
    (h₁ : (Φ₁.trans Φ₂ : E → E).HasTemperateGrowth)
    (h₂ : ((Φ₁.trans Φ₂).symm : E → E).HasTemperateGrowth)
    (hb₁ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 →
      ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂).symm x‖ ≤ C) :
    compCLM F φ s p q (Φ₁.trans Φ₂) h₁ h₂ hb₁ hb₂ =
      compCLM F φ s p q Φ₁ hΦ₁ hΨ₁ hΦ₁b hΨ₁b ∘L compCLM F φ s p q Φ₂ hΦ₂ hΨ₂ hΦ₂b hΨ₂b := by
  ext u : 2
  simp [TemperedDistribution.compCLM_trans hΦ₁ hΨ₁ hΦ₂ hΨ₂ h₁ h₂]

/-! ### Smooth diffeomorphisms with bounded derivatives of every positive order -/

variable (F φ s p q) in
/-- *Pullback by a smooth diffeomorphism with bounded derivatives*, as an isomorphism of
$`B^s_{p,q}`. Here {lean}`Φ` and $`\Phi^{-1}` are smooth with bounded derivatives of every positive
order, so they have temperate growth
({name}`Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos`). This is
{name}`TauCeti.BesovSpace.compCLE` with these hypotheses. -/
def compCLEOfContDiff (Φ : E ≃ E) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Φ.symm)
    (hΦb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ s p q :=
  compCLE F φ s p q Φ (.of_norm_iteratedFDeriv_le_of_pos hΦ hΦb)
    (.of_norm_iteratedFDeriv_le_of_pos hΨ hΨb) (fun n h₁ _ ↦ hΦb n h₁) (fun n h₁ _ ↦ hΨb n h₁)

@[simp]
theorem toDistr_compCLEOfContDiff {Φ : E ≃ E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Φ.symm)
    (hΦb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C)
    (u : BesovSpace F φ s p q) :
    (compCLEOfContDiff F φ s p q Φ hΦ hΨ hΦb hΨb u).toDistr =
      TemperedDistribution.compCLM F Φ (.of_norm_iteratedFDeriv_le_of_pos hΦ hΦb)
        (.of_norm_iteratedFDeriv_le_of_pos hΨ hΨb) u.toDistr := by
  simp [compCLEOfContDiff]

/-- The inverse of the pullback along {lean}`Φ` is the pullback along $`\Phi^{-1}`. -/
@[simp]
theorem compCLEOfContDiff_symm {Φ : E ≃ E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Φ.symm)
    (hΦb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    (compCLEOfContDiff F φ s p q Φ hΦ hΨ hΦb hΨb).symm =
      compCLEOfContDiff F φ s p q Φ.symm hΨ hΦ hΨb hΦb :=
  compCLE_symm

@[simp]
theorem compCLEOfContDiff_refl (h₁ : ContDiff ℝ ∞ (Equiv.refl E))
    (h₂ : ContDiff ℝ ∞ (Equiv.refl E).symm)
    (hb₁ : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Equiv.refl E).symm x‖ ≤ C) :
    compCLEOfContDiff F φ s p q (Equiv.refl E) h₁ h₂ hb₁ hb₂ = ContinuousLinearEquiv.refl ℂ _ :=
  compCLE_refl _ _ _ _

/-- *Contravariant functoriality of the pullback on Besov spaces*:
$`(\Phi_2 \circ \Phi_1)^* = \Phi_1^* \circ \Phi_2^*`. -/
theorem compCLEOfContDiff_trans {Φ₁ Φ₂ : E ≃ E}
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΨ₁ : ContDiff ℝ ∞ Φ₁.symm)
    (hΦ₁b : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁ x‖ ≤ C)
    (hΨ₁b : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₁.symm x‖ ≤ C)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΨ₂ : ContDiff ℝ ∞ Φ₂.symm)
    (hΦ₂b : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂ x‖ ≤ C)
    (hΨ₂b : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ₂.symm x‖ ≤ C)
    (h₁ : ContDiff ℝ ∞ (Φ₁.trans Φ₂)) (h₂ : ContDiff ℝ ∞ (Φ₁.trans Φ₂).symm)
    (hb₁ : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂) x‖ ≤ C)
    (hb₂ : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (Φ₁.trans Φ₂).symm x‖ ≤ C) :
    compCLEOfContDiff F φ s p q (Φ₁.trans Φ₂) h₁ h₂ hb₁ hb₂ =
      (compCLEOfContDiff F φ s p q Φ₂ hΦ₂ hΨ₂ hΦ₂b hΨ₂b).trans
        (compCLEOfContDiff F φ s p q Φ₁ hΦ₁ hΨ₁ hΦ₁b hΨ₁b) :=
  compCLE_trans _ _ _ _ _ _ _ _ _ _ _ _

/-- *The norm of the pullback by a smooth diffeomorphism.* There is $`C`, depending only on
{lean}`φ`, {lean}`s` and {lean}`L`, with the following property. If the derivatives of $`\Phi` and
of $`\Phi^{-1}` of orders $`1` to $`\lfloor|s|\rfloor_+ + 2` are bounded by {lean}`L`, then the
pullback along $`\Phi` and its inverse have operator norm at most $`C` on $`B^s_{p,q}` for all
$`1 \le p, q \le \infty`. -/
theorem exists_norm_compCLEOfContDiff_le (φ : ContDiffBump (0 : E)) (s L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Φ : E ≃ E}
      (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Φ.symm)
      (hΦb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
      (hΨb : ∀ n, 1 ≤ n → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C),
      (∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ L) →
      (∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ L) →
      ‖(compCLEOfContDiff F φ s p q Φ hΦ hΨ hΦb hΨb :
        BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q)‖ ≤ C ∧
      ‖((compCLEOfContDiff F φ s p q Φ hΦ hΨ hΦb hΨb).symm :
        BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q)‖ ≤ C := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_compCLE_le (F := F) φ s L
  refine ⟨C, hC, fun {p q} _ _ Φ hΦ hΨ hΦb hΨb hΦL hΨL ↦ ⟨hnorm _ _ _ _ hΦL hΨL, ?_⟩⟩
  rw [compCLEOfContDiff_symm]
  exact hnorm _ _ _ _ hΨL hΦL

/-! ### Translations and continuous linear automorphisms -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
private theorem compCLM_congr_equiv {Φ₁ Φ₂ : E ≃ E} (h : Φ₁ = Φ₂)
    (hΦ₁ : (Φ₁ : E → E).HasTemperateGrowth) (hΨ₁ : (Φ₁.symm : E → E).HasTemperateGrowth)
    (hΦ₂ : (Φ₂ : E → E).HasTemperateGrowth) (hΨ₂ : (Φ₂.symm : E → E).HasTemperateGrowth) :
    TemperedDistribution.compCLM F Φ₁ hΦ₁ hΨ₁ = TemperedDistribution.compCLM F Φ₂ hΦ₂ hΨ₂ := by
  subst h
  rfl

variable (F φ s p q) in
/-- *Translation on Besov spaces.* Translating by $`a \in E`, $`u \mapsto u(\cdot + a)`, is an
isomorphism of $`B^s_{p,q}`, and an isometry
({forward}`TauCeti.BesovSpace.norm_translateEquiv_apply`). -/
def translateEquiv (a : E) : BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ s p q :=
  compCLE F φ s p q (Equiv.addRight a)
    (by dsimp only [Equiv.coe_addRight]; fun_prop)
    (by dsimp only [Equiv.addRight_symm_apply]; fun_prop)
    (fun _ hn _ ↦ ⟨1, norm_iteratedFDeriv_addRight_le a hn⟩)
    (fun _ hn _ ↦ ⟨1, norm_iteratedFDeriv_addRight_le (-a) hn⟩)

@[simp]
theorem toDistr_translateEquiv (a : E) (u : BesovSpace F φ s p q) :
    (translateEquiv F φ s p q a u).toDistr =
      TemperedDistribution.compCLM F (Equiv.addRight a)
        (by dsimp only [Equiv.coe_addRight]; fun_prop)
        (by dsimp only [Equiv.addRight_symm_apply]; fun_prop) u.toDistr := by
  rw [translateEquiv, toDistr_compCLE]

@[simp]
theorem translateEquiv_zero :
    translateEquiv F φ s p q (0 : E) = ContinuousLinearEquiv.refl ℂ _ := by
  ext u : 3
  have h := DFunLike.congr_fun (compCLM_congr_equiv (F := F)
    (Φ₁ := Equiv.addRight (0 : E)) (Φ₂ := Equiv.refl E) (by ext x; simp)
    (by dsimp only [Equiv.coe_addRight]; fun_prop)
    (by dsimp only [Equiv.addRight_symm_apply]; fun_prop) .id .id) u.toDistr
  exact (toDistr_translateEquiv 0 u).trans
    (h.trans (DFunLike.congr_fun (TemperedDistribution.compCLM_refl .id .id) u.toDistr))

@[simp]
theorem translateEquiv_symm (a : E) :
    (translateEquiv F φ s p q a).symm = translateEquiv F φ s p q (-a) := by
  ext u : 3
  rw [translateEquiv, compCLE_symm, toDistr_compCLE, toDistr_translateEquiv,
    compCLM_congr_equiv (Equiv.addRight_symm a)]

theorem translateEquiv_add (a b : E) :
    translateEquiv F φ s p q (a + b) =
      (translateEquiv F φ s p q b).trans (translateEquiv F φ s p q a) := by
  ext u : 3
  have hab : Equiv.addRight (a + b) = (Equiv.addRight a).trans (Equiv.addRight b) := by
    ext x; simp [add_assoc]
  have h₁ : ((Equiv.addRight a).trans (Equiv.addRight b) : E → E).HasTemperateGrowth := by
    rw [← hab, Equiv.coe_addRight]; fun_prop
  have h₂ : (((Equiv.addRight a).trans (Equiv.addRight b)).symm : E → E).HasTemperateGrowth := by
    rw [← hab, Equiv.addRight_symm, Equiv.coe_addRight]; fun_prop
  rw [ContinuousLinearEquiv.trans_apply, toDistr_translateEquiv, toDistr_translateEquiv,
    toDistr_translateEquiv, compCLM_congr_equiv hab _ _ h₁ h₂,
    TemperedDistribution.compCLM_trans, ContinuousLinearMap.comp_apply]

/-- *Translation commutes with the Littlewood–Paley blocks.* The {lean}`j`-th block of the translate
$`u (\cdot + a)` is the translate of the {lean}`j`-th block of {lean}`u`, as an $`L^p` function. -/
@[simp]
theorem block_translateEquiv (a : E) (u : BesovSpace F φ s p q) (j : ℕ) :
    (translateEquiv F φ s p q a u).block j =
      Lp.compMeasurePreserving (· + a) (measurePreserving_add_right volume a) (u.block j) := by
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, coe_block,
    toDistr_translateEquiv]
  rw [littlewoodPaleyBlock_compCLM_addRight, ← coe_block]
  exact compCLM_toTemperedDistribution_eq_compMeasurePreserving volume _ _
    (measurePreserving_add_right volume a) _

/-- *Translations are isometries of Besov spaces*: $`\|u (\cdot + a)\| = \|u\|` in $`B^s_{p,q}`,
since translation commutes with the Littlewood–Paley blocks and preserves $`L^p` norms. -/
@[simp]
theorem norm_translateEquiv_apply (a : E) (u : BesovSpace F φ s p q) :
    ‖translateEquiv F φ s p q a u‖ = ‖u‖ := by
  rw [← norm_weightedBlockNorms, ← norm_weightedBlockNorms]
  refine congrArg _ (lp.ext (funext fun j ↦ ?_))
  rw [weightedBlockNorms_apply, weightedBlockNorms_apply, block_translateEquiv,
    Lp.norm_compMeasurePreserving]

variable (F φ s p q) in
/-- *Pullback along a continuous linear automorphism* {lean}`e` of {lean}`E`, as an isomorphism of
$`B^s_{p,q}`. -/
def compContinuousLinearEquiv (e : E ≃L[ℝ] E) :
    BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ s p q :=
  compCLE F φ s p q e.toEquiv e.hasTemperateGrowth e.symm.hasTemperateGrowth
    (fun _ hn _ ↦ ⟨‖(e : E →L[ℝ] E)‖, (e : E →L[ℝ] E).norm_iteratedFDeriv_le_norm hn⟩)
    (fun _ hn _ ↦ ⟨‖(e.symm : E →L[ℝ] E)‖, (e.symm : E →L[ℝ] E).norm_iteratedFDeriv_le_norm hn⟩)

@[simp]
theorem toDistr_compContinuousLinearEquiv (e : E ≃L[ℝ] E) (u : BesovSpace F φ s p q) :
    (compContinuousLinearEquiv F φ s p q e u).toDistr =
      TemperedDistribution.compCLM F e.toEquiv e.hasTemperateGrowth e.symm.hasTemperateGrowth
        u.toDistr :=
  toDistr_compCLE u

@[simp]
theorem compContinuousLinearEquiv_symm (e : E ≃L[ℝ] E) :
    (compContinuousLinearEquiv F φ s p q e).symm = compContinuousLinearEquiv F φ s p q e.symm :=
  compCLE_symm

@[simp]
theorem compContinuousLinearEquiv_refl :
    compContinuousLinearEquiv F φ s p q (ContinuousLinearEquiv.refl ℝ E) =
      ContinuousLinearEquiv.refl ℂ _ := by
  ext u : 3
  have h := DFunLike.congr_fun (compCLM_congr_equiv (F := F)
    (Φ₁ := (ContinuousLinearEquiv.refl ℝ E).toEquiv) (Φ₂ := Equiv.refl E) rfl
    (ContinuousLinearEquiv.refl ℝ E).hasTemperateGrowth
    (ContinuousLinearEquiv.refl ℝ E).symm.hasTemperateGrowth .id .id) u.toDistr
  exact (toDistr_compContinuousLinearEquiv _ u).trans
    (h.trans (DFunLike.congr_fun (TemperedDistribution.compCLM_refl .id .id) u.toDistr))

theorem compContinuousLinearEquiv_trans (e₁ e₂ : E ≃L[ℝ] E) :
    compContinuousLinearEquiv F φ s p q (e₁.trans e₂) =
      (compContinuousLinearEquiv F φ s p q e₂).trans (compContinuousLinearEquiv F φ s p q e₁) := by
  ext u : 3
  rw [ContinuousLinearEquiv.trans_apply, toDistr_compContinuousLinearEquiv,
    toDistr_compContinuousLinearEquiv, toDistr_compContinuousLinearEquiv]
  exact DFunLike.congr_fun (TemperedDistribution.compCLM_trans
    (φ := e₁.toEquiv) (χ := e₂.toEquiv)
    e₁.hasTemperateGrowth e₁.symm.hasTemperateGrowth
    e₂.hasTemperateGrowth e₂.symm.hasTemperateGrowth
    (e₁.trans e₂).hasTemperateGrowth (e₁.trans e₂).symm.hasTemperateGrowth) u.toDistr

end TauCeti.BesovSpace
