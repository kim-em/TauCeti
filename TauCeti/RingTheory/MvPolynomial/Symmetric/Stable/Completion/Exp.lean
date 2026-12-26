/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm
import scripts.DocRoles

set_option doc.verso true

/-!
# The plethystic exponential as an exponential

Let $`R` be a commutative $`\mathbb{Q}`-algebra and $`B = \bigoplus_n B_n` an $`\mathbb{N}`-graded
commutative $`R`-algebra with a pre-λ structure whose positive λ-operations scale degrees, and let
$`g` be an element of its completion $`\hat{B}` with term of degree $`0` equal to $`0`. The plethysm
$`f \mapsto f[g]` of the completion $`\hat{\Lambda}_R` of the symmetric functions is an algebra
homomorphism $`\hat{\Lambda}_R \to \hat{B}` whose $`N`-jets only depend on $`N`-jets. So it commutes
with the exponential {name}`TauCeti.gradedCompletion.exp`
({name}`TauCeti.gradedCompletion.map_exp_of_jet_congr`), and the relations
$`\Omega = \exp (\Sigma_{k \ge 1} p_k / k)` and
$`\Sigma_n e_n = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k / k)` in $`\hat{\Lambda}_R` give

$`\Omega[g] = \exp (\Sigma_{k \ge 1} p_k[g] / k)` and
$`(\Sigma_n e_n)[g] = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k[g] / k)`.

The sums in the exponentials are the plethysms with $`g` of the formal sums
$`\Sigma_{k \ge 1} c_k p_k` of $`\hat{\Lambda}_R`. Such a plethysm has term of degree $`d` equal to
$`\Sigma_{1 \le k \le d} c_k (p_k[g])_d`, a finite sum because $`p_k[g]` has no terms of degree less
than $`k`. The main case is $`\hat{B} = \hat{\Lambda}_A` for a $`\mathbb{Q}`-algebra $`A` with a
pre-λ structure, with $`g` in the ideal $`\hat{\Lambda}^+` of elements without term of degree $`0`.

## Main results

* {forward}`TauCeti.CompletedSymmetricFunction.plethysm_exp`: over a $`\mathbb{Q}`-algebra,
  $`(\exp f)[g] = \exp (f[g])` for $`f` without term of degree $`0`.
* {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`: the term of
  degree $`d` of $`(\Sigma_{k \ge 1} c_k p_k)[g]` is $`\Sigma_{k \le d} c_k (p_k[g])_d`, with $`p_0`
  read as $`0`.
* {forward}`TauCeti.CompletedSymmetricFunction.plethysticExp_eq_exp`:
  $`\Omega[g] = \exp (\Sigma_{k \ge 1} p_k[g] / k)`.
* {forward}`TauCeti.CompletedSymmetricFunction.plethysm_esymmSum_eq_exp`:
  $`(\Sigma_n e_n)[g] = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k[g] / k)`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2, (2.10) and (2.10'): the logarithmic derivatives of $`H(t)` and $`E(t)`, which integrate
  to $`H(t) = \exp (\Sigma_{k \ge 1} p_k t^k / k)` and the corresponding formula for $`E(t)`.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, Section 2: the plethystic exponential.
-/

public noncomputable section

open _root_.DirectSum

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace CompletedSymmetricFunction

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
  [GradedAlgebra ℬ] {Λ : PreLambdaStructure B}
  (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i))

/-- *The terms of $`(\Sigma_{k \ge 1} c_k p_k)[g]`*: its term of degree {lean}`d` is
$`\Sigma_{k \le d} c_k (p_k[g])_d`, with $`p_0` read as $`0`
({name}`TauCeti.SymmetricFunction.psumOrZero`). -/
theorem coeff_plethysm_mk_smul_stablePsum {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) (c : ℕ → R) (d : ℕ) :
    coeff d (plethysm hΛ g hg (mk fun k => if hk : k = 0 then 0 else c k • stablePsum R hk) :
        PowerSeries B) =
      ∑ k ∈ Finset.range (d + 1), c k • coeff d (SymmetricFunction.plethysm R
        (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g (SymmetricFunction.psumOrZero R k) :
          PowerSeries B) := by
  simp only [coeff_plethysm, trunc_apply, coeff_mk, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, DirectSum.of_smul]

variable [Algebra ℚ R]

/-- *Plethysm commutes with the exponential*: over a $`\mathbb{Q}`-algebra,
$`(\exp f)[g] = \exp (f[g])` for {lean}`f` without term of degree $`0`. -/
@[simp]
theorem plethysm_exp {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (f : CompletedSymmetricFunction R) (hf : HasSubst (f : PowerSeries (SymmetricFunction R)))
    (hf₀ : coeff 0 (f : PowerSeries (SymmetricFunction R)) = 0) :
    plethysm hΛ g hg (gradedCompletion.exp f hf) =
      gradedCompletion.exp (plethysm hΛ g hg f) (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg hf₀])) :=
  map_exp_of_jet_congr (fun N f f' h => by
    rw [jet_plethysm hΛ hg (jet_toGradedCompletion_trunc N f),
      jet_plethysm hΛ hg ((jet_toGradedCompletion_trunc N f).trans h)]) f hf hf₀ _

/-- *The plethystic exponential is an exponential*: over a $`\mathbb{Q}`-algebra,
$`\Omega[g] = \exp (\Sigma_{k \ge 1} p_k[g] / k)`, the sum being the plethysm with {lean}`g` of the
formal sum $`\Sigma_{k \ge 1} p_k / k`, whose terms are given by
{name}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`. -/
theorem plethysticExp_eq_exp {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysticExp hΛ g hg = gradedCompletion.exp (plethysm hΛ g hg (mk fun k =>
      if hk : k = 0 then 0 else algebraMap ℚ R (k : ℚ)⁻¹ • stablePsum R hk))
      (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg (by simp)])) := by
  rw [plethysticExp_def, hsymmSum_eq_exp]
  exact plethysm_exp hΛ hg _ _ (by simp)

/-- *$`(\Sigma_n e_n)[g] = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k[g] / k)`* over a
$`\mathbb{Q}`-algebra, the sum being the plethysm with {lean}`g` of the formal sum
$`\Sigma_{k \ge 1} (-1)^{k - 1} p_k / k`, whose terms are given by
{name}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`. -/
theorem plethysm_esymmSum_eq_exp {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysm hΛ g hg (esymmSum R) = gradedCompletion.exp (plethysm hΛ g hg (mk fun k =>
      if hk : k = 0 then 0 else algebraMap ℚ R ((-1) ^ (k + 1) / k) • stablePsum R hk))
      (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg (by simp)])) := by
  rw [esymmSum_eq_exp]
  exact plethysm_exp hΛ hg _ _ (by simp)

end CompletedSymmetricFunction

end TauCeti
