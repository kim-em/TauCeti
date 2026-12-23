/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.BandTrigPoly
import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# The window method for nonequispaced Fourier sums

A trigonometric polynomial $`f(x) = \sum_k a_k e^{ikx}` on the band $`-n \le k < n` is approximated
by translates of a $`2\pi`-periodic window $`w` on a grid of $`n'` points: with the Fourier
coefficients $`c_k(w)` of $`w` on $`[0, 2\pi]`, the coefficients
$`g_l = n'^{-1} \sum_k a_k / c_k(w) \cdot e^{2\pi i k l / n'}` define
$`s(x) = \sum_{l < n'} g_l w(x - 2\pi l / n')`. Expanding $`w` in its Fourier series, the sum over
the grid keeps exactly the frequencies $`k + r n'`, $`r \in \mathbb{Z}`, so that $`s(x) - f(x)`
collects the aliases with $`r \ne 0`, and
$`|f(x) - s(x)| \le \sum_k |a_k| \sum_{r \ne 0} |c_{k + rn'}(w)| / |c_k(w)|`. No oversampling is
needed for this bound.

The band {name}`TauCeti.band` and its trigonometric polynomials {name}`TauCeti.bandTrigPoly` are
defined in {module}`TauCeti.Analysis.Fourier.BandTrigPoly`.

## Main definitions

* {forward}`TauCeti.nfftCoeffs` applied to $`n`, $`n'`, $`w`, fh and $`l`: the grid coefficient
  $`g_l` of the window method.
* {forward}`TauCeti.nfftApprox` applied to $`n`, $`n'`, $`w` and fh: the approximation
  $`s(x) = \sum_{l < n'} g_l w(x - 2\pi l / n')`.

## Main results

* {forward}`TauCeti.hasSum_fourierCoeffOn_aliases_and_norm_sub_le`: for a $`2\pi`-periodic window
  with absolutely summable coefficients, the grid average
  $`n'^{-1} \sum_{l < n'} e^{2\pi i k l / n'} w(x - 2\pi l / n')` is the sum of the aliases
  $`c_{k + rn'}(w) e^{i(k + rn')x}` over $`r \in \mathbb{Z}`, and differs from $`c_k(w) e^{ikx}` by
  at most $`\sum_{r \ne 0} |c_{k + rn'}(w)|`.
* {forward}`TauCeti.norm_sub_nfftApprox_le`: the aliasing error bound of the window method.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, _Numerical Fourier Analysis_, Birkhäuser, 2018,
  §7.1, (7.1)–(7.11), pp. 377–379, and §7.2, (7.24)–(7.25), pp. 385–386.
-/

public section

open Complex Real Finset

namespace TauCeti

/-! ### The window method -/

/-- The grid coefficient
$`g_l = n'^{-1} \sum_{k \in \operatorname{band}(n)} a_k / c_k(w) e^{2\pi i k l / n'}`,
$`a_k = fh k`, of the window method, for a window {lean}`w` with Fourier coefficients $`c_k(w)` on
$`[0, 2\pi]` and a grid of {lean}`n'` points. A coefficient $`c_k(w) = 0` contributes the junk value
$`a_k / 0 = 0`. -/
noncomputable def nfftCoeffs (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (l : ℕ) : ℂ :=
  (n' : ℂ)⁻¹ * ∑ k ∈ band n,
    fh k / AddCircle.fourierCoeffOn two_pi_pos w k * cexp (2 * π * I * k * l / n')

/-- The defining formula of {name}`nfftCoeffs`. -/
theorem nfftCoeffs_def (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (l : ℕ) :
    nfftCoeffs n n' w fh l = (n' : ℂ)⁻¹ * ∑ k ∈ band n,
      fh k / AddCircle.fourierCoeffOn two_pi_pos w k * cexp (2 * π * I * k * l / n') :=
  (rfl)

/-- The approximation $`s(x) = \sum_{l < n'} g_l w(x - 2\pi l / n')` of the window method. -/
noncomputable def nfftApprox (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ l ∈ range n', nfftCoeffs n n' w fh l * w (x - 2 * π * l / n')

/-- The defining formula of {name}`nfftApprox`. -/
theorem nfftApprox_def (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n n' w fh x = ∑ l ∈ range n', nfftCoeffs n n' w fh l * w (x - 2 * π * l / n') :=
  (rfl)

/-- On the empty grid the approximation of the window method vanishes. -/
@[simp]
theorem nfftApprox_zero_grid (n : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n 0 w fh x = 0 := by
  simp [nfftApprox_def]

/-- On the empty band the approximation of the window method vanishes. -/
@[simp]
theorem nfftApprox_zero_band (n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox 0 n' w fh x = 0 := by
  simp [nfftApprox_def, nfftCoeffs_def]

/-- The approximation of the window method is the combination $`\sum_k a_k / c_k(w) A_k`,
$`a_k = fh k`, over the band, of the grid averages
$`A_k = n'^{-1} \sum_{l < n'} e^{2\pi i k l / n'} w(x - 2\pi l / n')`. -/
theorem nfftApprox_eq_sum (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n n' w fh x = ∑ k ∈ band n, fh k / AddCircle.fourierCoeffOn two_pi_pos w k *
      ((n' : ℂ)⁻¹ * ∑ l ∈ range n', cexp (2 * π * I * k * l / n') * w (x - 2 * π * l / n')) := by
  simp only [nfftApprox_def, nfftCoeffs_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- The grid average of the translates of a $`2\pi`-periodic window with absolutely summable
coefficients $`c_m` keeps the terms $`c_m e^{imx}` of its Fourier series with
$`m \equiv k(\operatorname{mod}(N))`. -/
private theorem hasSum_ite_dvd_grid {w : ℝ → ℂ} (hper : Function.Periodic w (2 * π))
    (hw : ContinuousOn w (Set.Icc 0 (2 * π)))
    (hs : Summable fun m ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w m‖) {N : ℕ} (hN : 0 < N)
    (k : ℤ) (x : ℝ) :
    HasSum (fun m : ℤ ↦ if (N : ℤ) ∣ k - m then
        AddCircle.fourierCoeffOn two_pi_pos w m * cexp (m * x * I) else 0)
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) := by
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hper' : Function.Periodic w (2 * π - 0) := by rwa [sub_zero]
  -- the Fourier series of `w` at the grid point `x - 2πl/N`
  have hnode (l : ℕ) : HasSum (fun m : ℤ ↦ c m * cexp (m * x * I) *
      cexp (-(2 * π * I * m * l / N))) (w (x - 2 * π * l / N)) := by
    refine (hper'.hasSum_fourier_smul_fourierCoeffOn two_pi_pos hw hs _).congr_fun fun m ↦ ?_
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, sub_zero, mul_assoc, ← Complex.exp_add,
      mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  -- the grid average keeps the frequencies `m ≡ k (mod N)`
  have hgrid (m : ℤ) : (N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) *
      (c m * cexp (m * x * I) * cexp (-(2 * π * I * m * l / N))) =
      if (N : ℤ) ∣ k - m then c m * cexp (m * x * I) else 0 := by
    have hterm (l : ℕ) : cexp (2 * π * I * k * l / N) *
        (c m * cexp (m * x * I) * cexp (-(2 * π * I * m * l / N))) =
        c m * cexp (m * x * I) * cexp (2 * π * I * ((l * (k - m : ℤ) / N : ℝ) : ℂ)) := by
      rw [mul_comm, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, sum_range_exp_two_pi_I_mul_div]
    split_ifs
    · field_simp
    · simp
  have h := (hasSum_sum fun l (_ : l ∈ range N) ↦
    (hnode l).mul_left (cexp (2 * π * I * k * l / N))).mul_left (N : ℂ)⁻¹
  exact h.congr_fun fun m ↦ (hgrid m).symm

/-- *Aliasing on a grid of translates.* Let {lean}`w` be $`2\pi`-periodic and continuous on
$`[0, 2\pi]`, with absolutely summable Fourier coefficients $`c_m` on $`[0, 2\pi]`, and let
$`N \ge 1`. Then the grid average $`N^{-1} \sum_{l < N} e^{2\pi i k l / N} w(x - 2\pi l / N)` is the
sum of the aliases $`c_{k + rN} e^{i(k + rN)x}` over $`r \in \mathbb{Z}`, and its distance to
$`c_k e^{ikx}` is at most $`\sum_{r \ne 0} \|c_{k + rN}\|`. -/
theorem hasSum_fourierCoeffOn_aliases_and_norm_sub_le {w : ℝ → ℂ}
    (hper : Function.Periodic w (2 * π)) (hw : ContinuousOn w (Set.Icc 0 (2 * π)))
    (hs : Summable fun m ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w m‖) {N : ℕ} (hN : 0 < N)
    (k : ℤ) (x : ℝ) :
    HasSum (fun r : ℤ ↦ AddCircle.fourierCoeffOn two_pi_pos w (k + r * N) *
        cexp ((k + r * N : ℤ) * x * I))
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) ∧
    ‖(N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N) -
        AddCircle.fourierCoeffOn two_pi_pos w k * cexp (k * x * I)‖ ≤
      ∑' r : ℤ, if r = 0 then 0 else ‖AddCircle.fourierCoeffOn two_pi_pos w (k + r * N)‖ := by
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hinj : Function.Injective fun r : ℤ ↦ k + r * N := fun r s h ↦ by
    simpa [hN.ne'] using h
  have halias : HasSum (fun r : ℤ ↦ c (k + r * N) * cexp ((k + r * N : ℤ) * x * I))
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) := by
    refine ((hinj.hasSum_iff fun m hm ↦ ?_).2
      (hasSum_ite_dvd_grid hper hw hs hN k x)).congr_fun fun r ↦ ?_
    · refine ite_eq_right_iff.2 fun ⟨r, hr⟩ ↦ (hm ⟨-r, ?_⟩).elim
      simp only
      linarith
    · simp [c]
  refine ⟨halias, ?_⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hnorm (r : ℤ) : ‖c (k + r * N) * cexp ((k + r * N : ℤ) * x * I)‖ =
      ‖c (k + r * N)‖ := by
    rw [norm_mul, ← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one]
  simpa only [zero_mul, add_zero] using norm_sub_le_tsum_aliases (N := N) k hs halias hnorm

/-- *The aliasing error of the window method.* Let the window {lean}`w` be $`2\pi`-periodic and
continuous on $`[0, 2\pi]`, with absolutely summable Fourier coefficients $`c_m(w)` on $`[0, 2\pi]`
that do not vanish on the band $`-n \le k < n`, and let $`n' \ge 1`. Then the approximation $`s` of
the window method differs from the trigonometric polynomial $`f(x) = \sum_k a_k e^{ikx}`,
$`a_k = fh k`, on the band by at most
$`\sum_k \|a_k\| \sum_{r \ne 0} \|c_{k + rn'}(w)\| / \|c_k(w)\|`, at every real {lean}`x`. -/
theorem norm_sub_nfftApprox_le (n n' : ℕ) (hn' : 0 < n') (w : ℝ → ℂ)
    (hw : ContinuousOn w (Set.Icc 0 (2 * π))) (hwper : Function.Periodic w (2 * π))
    (hws : Summable fun k ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w k‖)
    (hw0 : ∀ k ∈ band n, AddCircle.fourierCoeffOn two_pi_pos w k ≠ 0) (fh : ℤ → ℂ) (x : ℝ) :
    ‖bandTrigPoly n fh x - nfftApprox n n' w fh x‖ ≤
      ∑ k ∈ band n, ‖fh k‖ * ∑' r : ℤ, if r = 0 then 0 else
        ‖AddCircle.fourierCoeffOn two_pi_pos w (k + r * n')‖ /
          ‖AddCircle.fourierCoeffOn two_pi_pos w k‖ := by
  have hdiff : bandTrigPoly n fh x - nfftApprox n n' w fh x =
      ∑ k ∈ band n, fh k / AddCircle.fourierCoeffOn two_pi_pos w k *
        (AddCircle.fourierCoeffOn two_pi_pos w k * cexp (k * x * I) - (n' : ℂ)⁻¹ *
          ∑ l ∈ range n', cexp (2 * π * I * k * l / n') * w (x - 2 * π * l / n')) := by
    rw [bandTrigPoly_def, nfftApprox_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mul_sub]
    congr 1
    rw [← mul_assoc, div_mul_cancel₀ _ (hw0 k hk)]
  rw [hdiff]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
  have hbound := (hasSum_fourierCoeffOn_aliases_and_norm_sub_le hwper hw hws hn' k x).2
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hite : (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖ / ‖c k‖) =
      (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖) / ‖c k‖ := by
    rw [← tsum_div_const]
    exact tsum_congr fun r ↦ by split_ifs <;> simp
  rw [norm_mul, norm_div, norm_sub_rev, hite, div_mul_eq_mul_div, mul_div_assoc']
  gcongr

end TauCeti
