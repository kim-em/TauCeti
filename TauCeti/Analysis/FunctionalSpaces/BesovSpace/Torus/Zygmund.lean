/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Lacunary
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Translate
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Continuous
import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The periodic Zygmund class $`\mathcal{C}^1(\mathbb{T}^d)` is larger than the Lipschitz functions

For non-integer $`s = k + \alpha` the periodic Hölder–Zygmund space
$`\mathcal{C}^s(\mathbb{T}^d) = B^s_{\infty,\infty}(\mathbb{T}^d)` is the space of $`C^{k,\alpha}`
functions on the torus
({name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Holder")}`TauCeti.UnitAddTorus.memBesov_iff_exists_mFourierCoeff_eq_and_contDiff_and_holderWith`).
At integer order this fails. This file shows it at $`s = 1`, in every positive dimension and for
every bump function: there is an element of $`\mathcal{C}^1(\mathbb{T}^d)` that is the coefficient
sequence of a continuous function on the torus, but not of one whose lift to
{forward_lean}`EuclideanSpace ℝ d` is Lipschitz
({forward}`TauCeti.UnitAddTorus.BesovSpace.exists_coeff_eq_mFourierCoeff_and_forall_lipschitzWith_ne`).
So $`\mathcal{C}^1(\mathbb{T}^d) \ne C^{0,1}(\mathbb{T}^d)`, although Lipschitz functions do lie in
$`\mathcal{C}^1(\mathbb{T}^d)`
({name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Holder")}`TauCeti.UnitAddTorus.exists_coeff_eq_and_norm_le_of_contDiff_of_holderWith`
at $`k = 0`, $`\alpha = 1`). This is the periodic counterpart of
{name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Zygmund")}`TauCeti.BesovSpace.exists_toDistr_eq_toLpTop_and_forall_lipschitzWith_toDistr_ne`
on the line.

The witness is the lacunary series $`W = \sum_j 2^{-j} e_{2^j e_i}` along a coordinate axis, a
Weierstrass-type function. Each of its weighted blocks has norm $`2^j \|2^{-j}\| = 1`
({name}`TauCeti.UnitAddTorus.memBesov_extend_iff`), so $`W \in \mathcal{C}^1(\mathbb{T}^d)`, and its
coefficients are those of a continuous function since
$`\mathcal{C}^1(\mathbb{T}^d) \subseteq C(\mathbb{T}^d)`.

It is not Lipschitz, by Parseval's identity applied to its translates. Translating a function $`g`
on the torus by $`\tau` multiplies its $`n`-th Fourier coefficient by $`e_n(\tau)`, so
$`\sum_n \|(e_n(\tau) - 1) \hat{g}(n)\|^2 = \int \|g(\cdot + \tau) - g\|^2 \le \sup \|g(\cdot + \tau) - g\|^2`
({name}`TauCeti.UnitAddTorus.sum_sq_norm_mFourier_sub_one_mul_mFourierCoeff_le`). For a
$`K`-Lipschitz lift and the translation $`\tau = 2^{-J} e_i` the right side is at most
$`K^2 4^{-J}`. If $`\|\hat{g}(2^j e_i)\| \ge c 2^{-j}` with $`c > 0`, as for $`W` with $`c = 1`, the
frequencies $`2^j e_i` with $`j < J` each contribute at least $`16 c^2 4^{-J}` on the left, since
$`|e^{i\theta} - 1| = 2 |\sin(\theta / 2)| \ge 2\theta / \pi` for $`0 \le \theta \le \pi`
({name}`TauCeti.four_mul_abs_le_norm_exp_two_pi_I_mul_sub_one`). Hence $`16 c^2 J \le K^2` for every
$`J`, which is impossible.

## Main results

* {forward}`TauCeti.UnitAddTorus.not_lipschitzWith_of_mul_inv_two_pow_le_norm_mFourierCoeff`: a
  continuous function on the torus whose coefficients at the frequencies $`2^j e_i` have norm at
  least $`c 2^{-j}` for some $`c > 0` has no Lipschitz lift.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.exists_coeff_eq_mFourierCoeff_and_forall_lipschitzWith_ne`:
  $`\mathcal{C}^1(\mathbb{T}^d)` contains the coefficient sequence of a continuous function without
  Lipschitz representative.

## References

* A. Zygmund, _Trigonometric Series_, 3rd ed., Cambridge University Press, 2002, Chapter II, §3 and
  Chapter V, §3 (the Weierstrass functions $`\sum b^{-n} \cos(b^n x)` and the class $`\Lambda^*`).
* H.-J. Schmeisser and H. Triebel, _Topics in Fourier Analysis and Function Spaces_, Wiley, 1987,
  Chapter 3 (the periodic Hölder–Zygmund spaces).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

/-! ### A lacunary series without Lipschitz representative -/

/-- *A lacunary series is not Lipschitz.* Let {lean}`g` be a continuous function on the torus whose
Fourier coefficient at the frequency $`2^j e_i` has norm at least $`c 2^{-j}` for every $`j`, for
some constant $`c > 0`. Then the lift $`x \mapsto g(x \bmod \mathbb{Z}^d)` of {lean}`g` to
{lean}`EuclideanSpace ℝ d` is not Lipschitz. -/
theorem not_lipschitzWith_of_mul_inv_two_pow_le_norm_mFourierCoeff [DecidableEq d]
    {g : C(UnitAddTorus d, ℂ)} {i : d} {c : ℝ} (hc : 0 < c)
    (hg : ∀ j : ℕ, c * ((2 : ℝ) ^ j)⁻¹ ≤ ‖mFourierCoeff g (Pi.single i (2 ^ j))‖) (K : ℝ≥0) :
    ¬ LipschitzWith K (fun x : EuclideanSpace ℝ d ↦ g fun k ↦ (x k : UnitAddCircle)) := by
  intro hK
  -- Choose `J` with `K² < 16 c² J` and translate by `h = 2^{-J}` along the `i`-th axis.
  obtain ⟨J, hJ⟩ := exists_nat_gt ((K : ℝ) ^ 2 / (16 * c ^ 2))
  set h : ℝ := ((2 : ℝ) ^ J)⁻¹ with h_def
  have hh0 : 0 < h := by positivity
  set τ : UnitAddTorus d := fun k ↦ ((Pi.single i h : d → ℝ) k : UnitAddCircle)
  -- The translation by `τ` moves `g` by at most `K h`.
  have hmove (z : UnitAddTorus d) : ‖g (z + τ) - g z‖ ≤ K * h := by
    choose x hx using fun k ↦ QuotientAddGroup.mk_surjective (z k)
    have hz : z = fun k ↦ ((WithLp.toLp 2 x : EuclideanSpace ℝ d) k : UnitAddCircle) :=
      funext fun k ↦ (hx k).symm
    have hzτ : z + τ = fun k ↦
        ((WithLp.toLp 2 x + EuclideanSpace.single i h : EuclideanSpace ℝ d) k :
          UnitAddCircle) := by
      funext k
      rw [hz]
      simp [τ, Pi.single_apply, PiLp.single_apply]
    rw [hzτ, hz, ← dist_eq_norm]
    refine (hK.dist_le_mul _ _).trans_eq ?_
    rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_of_nonneg hh0.le]
  have hsum := sum_sq_norm_mFourier_sub_one_mul_mFourierCoeff_le hmove
    ((Finset.range J).image fun j ↦ Pi.single i (2 ^ j))
  rw [Finset.sum_image fun j _ j' _ hjj' ↦ by
    simpa using congrFun hjj' i] at hsum
  -- Each frequency `2^j eᵢ`, `j < J`, contributes at least `16 c² h²`.
  have hterm (j : ℕ) (hj : j ∈ Finset.range J) :
      16 * c ^ 2 * h ^ 2 ≤ ‖(mFourier (Pi.single i (2 ^ j)) τ - 1) *
        mFourierCoeff g (Pi.single i (2 ^ j))‖ ^ 2 := by
    have hjJ : j < J := Finset.mem_range.1 hj
    have hx0 : 0 ≤ (2 : ℝ) ^ j * h := by positivity
    have hx1 : (2 : ℝ) ^ j * h ≤ 1 / 2 := by
      rw [h_def, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ j = 1 / 2 * 2 ^ (j + 1) := by ring
        _ ≤ 1 / 2 * 2 ^ J := by gcongr; exacts [one_le_two, hjJ]
    have hmF : mFourier (Pi.single i (2 ^ j)) τ =
        Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ j * h : ℝ) : ℂ)) := by
      rw [mFourier_coe_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      push_cast
      simp
    have hlow := abs_of_nonneg hx0 ▸ four_mul_abs_le_norm_exp_two_pi_I_mul_sub_one
      (abs_of_nonneg hx0 ▸ hx1)
    rw [hmF, norm_mul]
    calc 16 * c ^ 2 * h ^ 2 = (4 * ((2 : ℝ) ^ j * h) * (c * ((2 : ℝ) ^ j)⁻¹)) ^ 2 := by
          field_simp
          ring
      _ ≤ _ := by gcongr; exact hg j
  have hlow := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  have hK2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * c ^ 2)).1 hJ
  nlinarith [hlow.trans hsum, mul_lt_mul_of_pos_right hK2 (pow_pos hh0 2)]

namespace BesovSpace

/-- *The periodic Zygmund class $`\mathcal{C}^1(\mathbb{T}^d)` contains non-Lipschitz functions.* In
positive dimension, for every bump function {lean}`φ`, there is an element $`u` of the periodic
Hölder–Zygmund space $`\mathcal{C}^1(\mathbb{T}^d) = B^1_{\infty,\infty}(\mathbb{T}^d)` which is the
coefficient sequence of a continuous function $`f` on the torus, but not of any continuous function
whose lift to {lean}`EuclideanSpace ℝ d` is Lipschitz. So
$`\mathcal{C}^1(\mathbb{T}^d) \ne C^{0,1}(\mathbb{T}^d)`, unlike the identification
$`\mathcal{C}^{k+\alpha}(\mathbb{T}^d) = C^{k,\alpha}(\mathbb{T}^d)` at non-integer order. -/
theorem exists_coeff_eq_mFourierCoeff_and_forall_lipschitzWith_ne [Nonempty d]
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ (f : C(UnitAddTorus d, ℂ)) (u : BesovSpace φ 1 ∞ ∞), u.coeff = mFourierCoeff f ∧
      ∀ (K : ℝ≥0) (g : C(UnitAddTorus d, ℂ)),
        LipschitzWith K (fun x : EuclideanSpace ℝ d ↦ g fun k ↦ (x k : UnitAddCircle)) →
          mFourierCoeff g ≠ u.coeff := by
  classical
  obtain ⟨i⟩ := ‹Nonempty d›
  -- The lacunary series `∑ⱼ 2^{-j} e_{2^j eᵢ}`, in `𝒞¹(𝕋ᵈ)` for a bump function adapted to the
  -- dyadic shells, hence for every bump function.
  set ν : ℕ → d → ℤ := fun j ↦ Pi.single i (2 ^ j)
  have hν (j : ℕ) : ‖latticePoint (ν j)‖ = 2 ^ j := by
    simp [ν, PiLp.norm_single]
  set a : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ j)⁻¹ : ℝ)
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hmem : MemBesov φ 1 ∞ ∞ (Function.extend ν a 0) := by
    refine MemBesov.of_bump ((memBesov_extend_iff (φ := φ₀) le_rfl le_rfl hν).2
      (memℓp_infty ⟨1, ?_⟩)) φ
    rintro _ ⟨j, rfl⟩
    simp [a, Real.rpow_natCast]
  obtain ⟨f, hf⟩ := hmem.exists_mFourierCoeff_eq (by simp)
  have hcoeff (j : ℕ) : Function.extend ν a 0 (ν j) = a j :=
    (injective_of_norm_latticePoint_eq_two_pow hν).extend_apply _ _ _
  refine ⟨f, ⟨_, hmem⟩, hf.symm, fun K g hK hgu ↦ ?_⟩
  exact not_lipschitzWith_of_mul_inv_two_pow_le_norm_mFourierCoeff (g := g) (i := i) one_pos
    (fun j ↦ by
      rw [show mFourierCoeff g (Pi.single i (2 ^ j)) = a j from
        (congrFun hgu (ν j)).trans (hcoeff j)]
      simp [a]) K hK

end BesovSpace

end TauCeti.UnitAddTorus
