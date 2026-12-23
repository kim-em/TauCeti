/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Population-gap residual bounds for corresponding eigenblocks

Let $`T` (the population operator) and $`S` (its perturbation) be symmetric endomorphisms of an
$`n`-dimensional inner product space over $`\mathbb{R}` or $`\mathbb{C}`, with decreasingly ordered
eigenvalues $`\lambda_0 \ge \cdots \ge \lambda_{n-1}` of $`T`, $`\mu_0 \ge \cdots \ge \mu_{n-1}` of
$`S`, and orthonormal eigenbases $`(v_k)` of $`T` and $`(u_j)` of $`S`. Fix an index block $`s`. The
Yu–Wang–Samworth variant of the Davis–Kahan theorem measures the motion of the eigenblock
$`(u_j)_{j \in s}` away from $`(v_j)_{j \in s}` by the cross-block overlap
$`\sum_{j \in s} \sum_{k \notin s} |\langle v_k, u_j \rangle|^2`, which is the squared Frobenius
sine of the angles between the two eigenblocks. Unlike the classical theorem, its gap hypothesis is
placed on the population spectrum alone: $`\Delta \le |\lambda_j - \lambda_k|` for $`j \in s` and
$`k \notin s`.

The argument runs through the _residual columns_ $`R_j = \lambda_j u_j - T u_j`, which pair a
population eigenvalue with a perturbed eigenvector, and sandwiches $`\sum_{j \in s} \|R_j\|^2`
between the overlap and the size of $`S - T`.

* Below, in the eigenbasis $`(v_k)`,
  $`\|c x - T x\|^2 = \sum_k (c - \lambda_k)^2 |\langle v_k, x \rangle|^2`; so the population gap
  gives
  $`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, u_j \rangle|^2 \le \sum_{j \in s} \|R_j\|^2`.
  This holds with any vectors in place of the $`u_j`.
* Above, $`R_j = (\lambda_j - \mu_j) u_j + (S - T) u_j`. The Hoffman–Wielandt inequality bounds the
  eigenvalue displacements in Frobenius norm, which gives
  $`\sum_{j \in s} \|R_j\|^2 \le 4 \|S - T\|_F^2`; Weyl's inequality bounds each of them by
  $`\varepsilon` when $`\|(S - T) x\| \le \varepsilon \|x\|`, which gives
  $`\sum_{j \in s} \|R_j\|^2 \le 4 |s| \varepsilon^2`.

Combining the two sides bounds
$`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, u_j \rangle|^2` by both $`4 \|S - T\|_F^2`
and $`4 |s| \varepsilon^2`, with no gap assumed in the spectrum of $`S`.

## Main statements

* {forward}`LinearMap.IsSymmetric.norm_smul_sub_apply_sq_eq_sum`: the eigenbasis expansion
  $`\|c x - T x\|^2 = \sum_k (c - \lambda_k)^2 |\langle v_k, x \rangle|^2`.
* {forward}`LinearMap.IsSymmetric.sq_mul_sum_sum_norm_inner_sq_le_sum_norm_smul_sub_apply_sq`: the
  lower residual bound
  $`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, w_j \rangle|^2 \le \sum_{j \in s} \|\lambda_j w_j - T w_j\|^2`.
* {forward}`LinearMap.IsSymmetric.smul_sub_apply_eigenvectorBasis`: the residual decomposition
  $`c u_j - T u_j = (c - \mu_j) u_j + (S - T) u_j`, with the norm form
  {forward}`LinearMap.IsSymmetric.norm_smul_sub_apply_eigenvectorBasis_le`.
* {forward}`LinearMap.IsSymmetric.sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_frobenius_sq`
  and
  {forward}`LinearMap.IsSymmetric.sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_card_mul_sq`:
  the Frobenius and operator-norm upper residual bounds.
* {forward}`LinearMap.IsSymmetric.sq_mul_sum_sum_norm_inner_sq_le_four_mul_frobenius_sq` and
  {forward}`LinearMap.IsSymmetric.sq_mul_sum_sum_norm_inner_sq_le_four_mul_card_mul_sq`: the
  population-gap bounds on the cross-block overlap.

## References

* Y. Yu, T. Wang, R. J. Samworth, _A useful variant of the Davis–Kahan theorem for statisticians_,
  Biometrika *102* (2015), 315–323, Theorem 1 and its proof.
* C. Davis, W. M. Kahan, _The rotation of eigenvectors by a perturbation. III_, SIAM J. Numer.
  Anal. *7* (1970), 1–46.
-/

public section

open Module (finrank)
open scoped InnerProductSpace
open TauCeti.UnitarilyInvariantSeminorm (sq_frobenius_apply)

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {n : ℕ}

/-! ### The lower residual bound -/

/-- *Eigenbasis expansion of a shifted residual.* For symmetric {lean}`T` with eigenvalues
$`\lambda_k` and orthonormal eigenbasis $`(v_k)`, every real {lean}`c` and vector {lean}`x` satisfy
$`\|c x - T x\|^2 = \sum_k (c - \lambda_k)^2 |\langle v_k, x \rangle|^2`. -/
theorem norm_smul_sub_apply_sq_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (c : ℝ)
    (x : E) :
    ‖(c : 𝕜) • x - T x‖ ^ 2 =
      ∑ k, (c - hT.eigenvalues hn k) ^ 2 * ‖⟪hT.eigenvectorBasis hn k, x⟫_𝕜‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sub_right, inner_smul_right, ← hT, hT.apply_eigenvectorBasis]
  simp [inner_smul_left, ← sub_mul, norm_mul, mul_pow, ← RCLike.ofReal_sub, -map_sub]

/-- *Gap bound for one shifted residual.* If {lean}`c` is at distance at least $`\Delta \ge 0` from
every eigenvalue $`\lambda_k` of {lean}`T` with $`k \in t`, then
$`\Delta^2 \sum_{k \in t} |\langle v_k, x \rangle|^2 \le \|c x - T x\|^2`.
-/
theorem sq_mul_sum_norm_inner_sq_le_norm_smul_sub_apply_sq (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {c Δ : ℝ} (hΔ : 0 ≤ Δ) {t : Finset (Fin n)}
    (hgap : ∀ k ∈ t, Δ ≤ |c - hT.eigenvalues hn k|) (x : E) :
    Δ ^ 2 * ∑ k ∈ t, ‖⟪hT.eigenvectorBasis hn k, x⟫_𝕜‖ ^ 2 ≤ ‖(c : 𝕜) • x - T x‖ ^ 2 := by
  rw [hT.norm_smul_sub_apply_sq_eq_sum hn, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← sq_abs (c - _)]
  exact pow_le_pow_left₀ hΔ (hgap k hk) 2

/-- *The lower residual bound.* Let $`\Delta \ge 0` separate the eigenvalues of {lean}`T` indexed by
{lean}`s` from the remaining ones. Then for every family $`(w_j)`, the residuals
$`\lambda_j w_j - T w_j` bound the overlap of the $`w_j` with the complementary eigenvectors:
$`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, w_j \rangle|^2 \le \sum_{j \in s} \|\lambda_j w_j - T w_j\|^2`.
-/
theorem sq_mul_sum_sum_norm_inner_sq_le_sum_norm_smul_sub_apply_sq (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : Finset (Fin n)}
    (hgap : ∀ j ∈ s, ∀ k ∉ s, Δ ≤ |hT.eigenvalues hn j - hT.eigenvalues hn k|)
    (w : Fin n → E) :
    Δ ^ 2 * ∑ j ∈ s, ∑ k ∈ sᶜ, ‖⟪hT.eigenvectorBasis hn k, w j⟫_𝕜‖ ^ 2 ≤
      ∑ j ∈ s, ‖(hT.eigenvalues hn j : 𝕜) • w j - T (w j)‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ hT.sq_mul_sum_norm_inner_sq_le_norm_smul_sub_apply_sq hn hΔ
    (fun k hk ↦ hgap j hj k (Finset.mem_compl.mp hk)) (w j)

/-! ### The upper residual bounds -/

/-- *The residual decomposition.* For an eigenvector $`u_j` of {lean}`S` with eigenvalue $`\mu_j`
and any real {lean}`c`, $`c u_j - T u_j = (c - \mu_j) u_j + (S - T) u_j`: an eigenvalue displacement
plus the perturbation applied to $`u_j`. -/
theorem smul_sub_apply_eigenvectorBasis (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) (c : ℝ)
    (j : Fin n) :
    (c : 𝕜) • hS.eigenvectorBasis hn j - T (hS.eigenvectorBasis hn j) =
      ((c - hS.eigenvalues hn j : ℝ) : 𝕜) • hS.eigenvectorBasis hn j +
        (S - T) (hS.eigenvectorBasis hn j) := by
  rw [LinearMap.sub_apply, hS.apply_eigenvectorBasis, RCLike.ofReal_sub, sub_smul]
  abel

/-- *The residual norm bound.* For an eigenvector $`u_j` of {lean}`S` with eigenvalue $`\mu_j` and
any real {lean}`c`, $`\|c u_j - T u_j\| \le |c - \mu_j| + \|(S - T) u_j\|`. -/
theorem norm_smul_sub_apply_eigenvectorBasis_le (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (c : ℝ) (j : Fin n) :
    ‖(c : 𝕜) • hS.eigenvectorBasis hn j - T (hS.eigenvectorBasis hn j)‖ ≤
      |c - hS.eigenvalues hn j| + ‖(S - T) (hS.eigenvectorBasis hn j)‖ := by
  rw [hS.smul_sub_apply_eigenvectorBasis hn]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, RCLike.norm_ofReal, (hS.eigenvectorBasis hn).orthonormal.1 j, mul_one]

/-- *The Frobenius upper residual bound.* The residuals $`R_j = \lambda_j(T) u_j - T u_j` of the
eigenvectors $`u_j` of {lean}`S` satisfy $`\sum_{j \in s} \|R_j\|^2 \le 4 \|S - T\|_F^2` for every
index block {lean}`s`. -/
theorem sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_frobenius_sq
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) (s : Finset (Fin n)) :
    ∑ j ∈ s, ‖(hT.eigenvalues hn j : 𝕜) • hS.eigenvectorBasis hn j -
        T (hS.eigenvectorBasis hn j)‖ ^ 2 ≤
      4 * TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (S - T) ^ 2 := by
  set u := hS.eigenvectorBasis hn
  set d := fun j ↦ hT.eigenvalues hn j - hS.eigenvalues hn j
  set F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (S - T)
  have hres (j : Fin n) : ‖(hT.eigenvalues hn j : 𝕜) • u j - T (u j)‖ ^ 2 ≤
      2 * (d j ^ 2 + ‖(S - T) (u j)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (hS.norm_smul_sub_apply_eigenvectorBasis_le hn _ j) 2).trans ?_
    rw [← sq_abs (d j)]
    exact add_sq_le
  -- Hoffman–Wielandt, computed in the eigenbasis `u` of `S`.
  have hHW : ∑ j, d j ^ 2 ≤ F ^ 2 := by
    rw [sq_frobenius_apply u]
    simpa only [LinearMap.sub_apply, norm_sub_rev (S _)] using
      hT.sum_sq_eigenvalues_sub_le_sum_sq_norm_apply hS hn u
  calc ∑ j ∈ s, ‖(hT.eigenvalues hn j : 𝕜) • u j - T (u j)‖ ^ 2
      ≤ ∑ j, 2 * (d j ^ 2 + ‖(S - T) (u j)‖ ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ hres j).trans
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity)
    _ = 2 * (∑ j, d j ^ 2 + F ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sq_frobenius_apply u]
    _ ≤ 4 * F ^ 2 := by linarith

/-- *The operator-norm upper residual bound.* If $`\|(S - T) x\| \le \varepsilon \|x\|` for every
$`x`, then the residuals $`R_j = \lambda_j(T) u_j - T u_j` of the eigenvectors $`u_j` of {lean}`S`
satisfy $`\sum_{j \in s} \|R_j\|^2 \le 4 |s| \varepsilon^2` for every index block {lean}`s`. -/
theorem sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_card_mul_sq
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) {ε : ℝ}
    (hε : ∀ x, ‖(S - T) x‖ ≤ ε * ‖x‖) (s : Finset (Fin n)) :
    ∑ j ∈ s, ‖(hT.eigenvalues hn j : 𝕜) • hS.eigenvectorBasis hn j -
        T (hS.eigenvectorBasis hn j)‖ ^ 2 ≤
      4 * s.card * ε ^ 2 := by
  have hres (j : Fin n) : ‖(hT.eigenvalues hn j : 𝕜) • hS.eigenvectorBasis hn j -
      T (hS.eigenvectorBasis hn j)‖ ^ 2 ≤ 4 * ε ^ 2 := by
    -- Weyl's inequality bounds the eigenvalue displacement by `ε`.
    have hweyl := hS.abs_eigenvalue_sub_eigenvalue_le hT hn hε j
    have hpert := hε (hS.eigenvectorBasis hn j)
    rw [(hS.eigenvectorBasis hn).orthonormal.1 j, mul_one] at hpert
    have h := (hS.norm_smul_sub_apply_eigenvectorBasis_le hn (hT.eigenvalues hn j) j).trans
      (add_le_add ((abs_sub_comm _ _).trans_le hweyl) hpert)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  calc _ ≤ ∑ _j ∈ s, 4 * ε ^ 2 := Finset.sum_le_sum fun j _ ↦ hres j
    _ = 4 * s.card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### The population-gap overlap bounds -/

/-- *The Yu–Wang–Samworth overlap bound, Frobenius form.* If $`\Delta \ge 0` separates the
eigenvalues of the population operator {lean}`T` indexed by {lean}`s` from the remaining ones, then
the eigenvectors $`u_j` of the perturbation {lean}`S` satisfy
$`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, u_j \rangle|^2 \le 4 \|S - T\|_F^2`. No
gap is assumed in the spectrum of {lean}`S`.
-/
theorem sq_mul_sum_sum_norm_inner_sq_le_four_mul_frobenius_sq (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : Finset (Fin n)}
    (hgap : ∀ j ∈ s, ∀ k ∉ s, Δ ≤ |hT.eigenvalues hn j - hT.eigenvalues hn k|) :
    Δ ^ 2 * ∑ j ∈ s, ∑ k ∈ sᶜ,
        ‖⟪hT.eigenvectorBasis hn k, hS.eigenvectorBasis hn j⟫_𝕜‖ ^ 2 ≤
      4 * TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (S - T) ^ 2 :=
  (hT.sq_mul_sum_sum_norm_inner_sq_le_sum_norm_smul_sub_apply_sq hn hΔ hgap _).trans
    (hT.sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_frobenius_sq hS hn s)

/-- *The Yu–Wang–Samworth overlap bound, operator-norm form.* If $`\Delta \ge 0` separates the
eigenvalues of the population operator {lean}`T` indexed by {lean}`s` from the remaining ones and
$`\|(S - T) x\| \le \varepsilon \|x\|` for every $`x`, then the eigenvectors $`u_j` of the
perturbation {lean}`S` satisfy
$`\Delta^2 \sum_{j \in s} \sum_{k \notin s} |\langle v_k, u_j \rangle|^2 \le 4 |s| \varepsilon^2`.
No gap is assumed in the spectrum of {lean}`S`. -/
theorem sq_mul_sum_sum_norm_inner_sq_le_four_mul_card_mul_sq (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) {Δ : ℝ} (hΔ : 0 ≤ Δ) {s : Finset (Fin n)}
    (hgap : ∀ j ∈ s, ∀ k ∉ s, Δ ≤ |hT.eigenvalues hn j - hT.eigenvalues hn k|) {ε : ℝ}
    (hε : ∀ x, ‖(S - T) x‖ ≤ ε * ‖x‖) :
    Δ ^ 2 * ∑ j ∈ s, ∑ k ∈ sᶜ,
        ‖⟪hT.eigenvectorBasis hn k, hS.eigenvectorBasis hn j⟫_𝕜‖ ^ 2 ≤
      4 * s.card * ε ^ 2 :=
  (hT.sq_mul_sum_sum_norm_inner_sq_le_sum_norm_smul_sub_apply_sq hn hΔ hgap _).trans
    (hT.sum_norm_smul_sub_apply_eigenvectorBasis_sq_le_four_mul_card_mul_sq hS hn hε s)

end LinearMap.IsSymmetric
