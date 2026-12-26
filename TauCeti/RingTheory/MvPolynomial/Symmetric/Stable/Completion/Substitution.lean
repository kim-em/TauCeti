/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.OneSub
import scripts.DocRoles

set_option doc.verso true

/-!
# The substitutions $`X \mapsto tX` and $`X \mapsto X(1 - t)` in the completion

Let $`A` be a special λ-ring, $`X = p_1` and $`t` a line element of $`A`. In the completion
$`\hat{\Lambda}_A`, the alphabets $`tX` and $`X(1 - t)` are homogeneous of degree $`1`, so plethysm
with them maps each degree to itself: the term of degree $`d` of $`f[a]` is $`f_d[a]` for $`a` of
degree $`1`
({name}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_toGradedCompletion_of_mem_one`). This
computes the plethysm with these alphabets degree by degree:

* the term of degree $`d` of $`f[tX]` is $`t^d f_d`, so that as a power series over $`\Lambda_A`,
  $`f[tX]` is $`f` with its variable rescaled by $`t`;
* the term of degree $`d` of $`f[X(1 - t)]` is $`f_d[X(1 - t)]`, the image of $`f_d` under the
  substitution {name}`TauCeti.SymmetricFunction.mulOneSub` applied to $`t` of $`\Lambda_A`.

For the plethystic exponential $`\Omega[g] = \Sigma_n h_n[g]` and for $`(\omega \Omega)[g]`, where
$`\omega \Omega = \Sigma_n e_n` ({name}`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`), the
terms of degree $`n` of $`\Omega[tX]`, $`(\omega \Omega)[tX]` and $`\Omega[X(1 - t)]` are
$`t^n h_n`, $`t^n e_n` and $`\Sigma_{i+j=n} (-t)^j h_i e_j`. As power series over $`\Lambda_A`,
$`\Omega = H(T)` and $`\omega \Omega = E(T)` are the generating series of the $`h_n` and the $`e_n`
({name}`TauCeti.CompletedSymmetricFunction.coe_hsymmSum`,
{name}`TauCeti.CompletedSymmetricFunction.coe_esymmSum`), so $`\Omega[tX]` and
$`(\omega \Omega)[tX]` are $`H(tT)` and $`E(tT)`.

## Main results

* {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_smul_stablePsum_one_of_isLine`,
  {forward}`TauCeti.CompletedSymmetricFunction.coe_plethysm_smul_stablePsum_one_of_isLine`: the term
  of degree $`d` of $`f[tX]` is $`t^d f_d`, so $`f[tX]` is $`f` with its variable rescaled by $`t`.
* {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_smul_stablePsum_one_of_isLine`,
  {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_esymmSum_smul_stablePsum_one_of_isLine`:
  the terms of degree $`n` of $`\Omega[tX]` and $`(\omega \Omega)[tX]` are $`t^n h_n` and
  $`t^n e_n`.
* {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine`:
  the term of degree $`d` of $`f[X(1 - t)]` is $`f_d[X(1 - t)]`.
* {forward}`TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_one_sub_smul_stablePsum_one_of_isLine`:
  the term of degree $`n` of $`\Omega[X(1 - t)]` is $`\Sigma_{i+j=n} (-t)^j h_i e_j`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public noncomputable section

open _root_.DirectSum Finset

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace CompletedSymmetricFunction

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-! ### The alphabet $`tX` -/

/-- *Plethysm with $`tX`*: for a line element {lean}`t` of a special λ-ring {lean}`A`, the term of
degree {lean}`d` of $`f[tX]` is $`t^d f_d`. -/
theorem coeff_plethysm_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) (d : ℕ) :
    coeff d (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) f :
        PowerSeries (SymmetricFunction A)) =
      t ^ d • coeff d (f : PowerSeries (SymmetricFunction A)) := by
  obtain ⟨x, hx⟩ := mem_summand.1 ((mem_gradedCompletion_iff _).1 f.property d)
  rw [coeff_plethysm_toGradedCompletion_of_mem_one _
      (Submodule.smul_mem _ t (of_mem_summand 1 _)), ← hx, Algebra.smul_def t,
    SymmetricFunction.plethysm_mul_of_isLine (isSpecial_symmetricFunction hs)
      (isLine_symmetricFunction_algebraMap ht),
    SymmetricFunction.plethysm_stablePsum_one hs.isLine_one, AlgHom.id_apply, ← map_pow,
    Algebra.smul_def]

/-- *Plethysm with $`tX` rescales the variable*: for a line element {lean}`t` of a special λ-ring
{lean}`A`, $`f[tX]` is the power series {lean}`f` over $`\Lambda_A` with its variable $`T` replaced
by $`t T`. -/
theorem coe_plethysm_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) :
    (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) f :
        PowerSeries (SymmetricFunction A)) =
      rescale (algebraMap A (SymmetricFunction A) t) (f : PowerSeries (SymmetricFunction A)) :=
  PowerSeries.ext fun d => by
    rw [coeff_plethysm_smul_stablePsum_one_of_isLine hs ht, coeff_rescale, ← map_pow,
      Algebra.smul_def]

/-- *The terms of $`\Omega[tX]`*: for a line element {lean}`t` of a special λ-ring {lean}`A`, the
term of degree {lean}`n` of the plethystic exponential $`\Omega[tX]` is $`t^n h_n`. -/
theorem coeff_plethysticExp_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) :
        PowerSeries (SymmetricFunction A)) =
      t ^ n • of _ n (stableHsymm A n) := by
  rw [plethysticExp_def, coeff_plethysm_smul_stablePsum_one_of_isLine hs ht,
    coeff_hsymmSum]

/-- *The terms of $`(\omega \Omega)[tX]`*: for a line element {lean}`t` of a special λ-ring
{lean}`A`, the term of degree {lean}`n` of $`(\Sigma_n e_n)[tX]` is $`t^n e_n`. Here
$`\Sigma_n e_n = \omega \Omega` ({name}`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`). -/
theorem coeff_plethysm_esymmSum_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) (esymmSum A) :
        PowerSeries (SymmetricFunction A)) =
      t ^ n • of _ n (stableEsymm A n) := by
  rw [coeff_plethysm_smul_stablePsum_one_of_isLine hs ht, coeff_esymmSum]

/-! ### The alphabet $`X(1 - t)` -/

/-- *Plethysm with $`X(1 - t)`*: for a line element {lean}`t` of a special λ-ring {lean}`A`, the
term of degree {lean}`d` of $`f[X(1 - t)]` is the image $`f_d[X(1 - t)]` of $`f_d` under the
substitution {lean}`TauCeti.SymmetricFunction.mulOneSub t` of $`\Lambda_A`. -/
theorem coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) (d : ℕ) :
    coeff d (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) f :
        PowerSeries (SymmetricFunction A)) =
      SymmetricFunction.mulOneSub t (coeff d (f : PowerSeries (SymmetricFunction A))) := by
  rw [coeff_plethysm_toGradedCompletion_of_mem_one _
      (Submodule.smul_mem _ (1 - t) (of_mem_summand 1 _)), Algebra.smul_def (1 - t), map_sub,
    map_one, ← SymmetricFunction.plethysm_mulOneSub_of_isLine (isSpecial_symmetricFunction hs)
      (isLine_symmetricFunction_algebraMap ht),
    SymmetricFunction.plethysm_stablePsum_one hs.isLine_one, AlgHom.id_apply]

/-- *The terms of $`\Omega[X(1 - t)]`*: for a line element {lean}`t` of a special λ-ring {lean}`A`,
the term of degree {lean}`n` of the plethystic exponential $`\Omega[X(1 - t)]` is
$`\Sigma_{i+j=n} (-t)^j h_i e_j`. -/
theorem coeff_plethysticExp_one_sub_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) :
        PowerSeries (SymmetricFunction A)) =
      ∑ p ∈ antidiagonal n, (-t) ^ p.2 • (of _ p.1 (stableHsymm A p.1) *
        of _ p.2 (stableEsymm A p.2) : SymmetricFunction A) := by
  rw [plethysticExp_def, coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine hs ht,
    coeff_hsymmSum, SymmetricFunction.mulOneSub_of_stableHsymm]

end CompletedSymmetricFunction

end TauCeti
