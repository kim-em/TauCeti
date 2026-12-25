/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Nonvanishing
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Nonvanishing
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.CharacterExpansion
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.Partition
import TauCeti.NumberTheory.LSeries.WienerIkehara.SharpCutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted Chebotarev for cyclotomic extensions

Let $`F = K(\mu_m)` be a cyclotomic extension of a number field $`K`, with group
$`G = \operatorname{Gal}(F/K)`. This file proves the prime-number-theorem form of Chebotarev's
theorem for $`F / K`: for every $`\sigma \in G`,

```
ψ_σ(x) = x / #G + o(x),
```

where $`\psi_{\sigma}` =
{forward_lean (ns := NumberField.Chebotarev)}`frobeniusPsi K F (ConjClasses.mk σ)` counts the prime
powers $`\mathfrak{p}^j` of $`K` with $`\mathfrak{p}` unramified in $`F` and
$`\operatorname{Frob}(\mathfrak{p})^j = \sigma`, weighted by $`\log N\mathfrak{p}`.

The proof applies the Wiener--Ikehara theorem {name}`TauCeti.LSeries.wienerIkehara` to the
nonnegative coefficients of $`\psi_{\sigma}`. By the character expansion
{name}`NumberField.Chebotarev.LSeries_frobeniusVonMangoldtCoeff_eq_sum_logDeriv`, their Dirichlet
series is
$`\frac{1}{\#G} \sum_{\chi} \chi(\sigma)^{-1} \left(-\frac{L_{\chi}'(s)}{L_{\chi}(s)}\right)` on
$`\operatorname{Re} s > 1`, where $`L_{\chi}` is the $`L`-series of the Galois character weight of
$`\chi`. The required boundary behaviour on $`\operatorname{Re} s \ge 1` comes term by term:

* for $`\chi \ne 1`, the continued series $`\operatorname{cyclotomicCharacterSeriesC}(K, F, \chi)`
  is holomorphic across $`\operatorname{Re} s = 1` and nonzero on $`\operatorname{Re} s \ge 1`, so
  $`-L_{\chi}'/L_{\chi}` extends continuously to $`\operatorname{Re} s \ge 1`;
* for $`\chi = 1`, $`L_1` is the Dedekind zeta function of $`K` with the Euler factors at the
  ramified primes deleted. The function $`H(s) = (s - 1) L_1(s)` continues holomorphically across
  $`\operatorname{Re} s = 1`, takes the value
  $`\rho = \operatorname{Res}_{s=1} \zeta_K \cdot \prod_{\mathfrak{p} \text{ ramified}} (1 - N\mathfrak{p}^{-1}) \ne 0`
  at $`s = 1`, and does not vanish elsewhere on $`\operatorname{Re} s \ge 1`. Hence
  $`-L_1'/L_1 - 1/(s - 1) = -H'/H` extends continuously to $`\operatorname{Re} s \ge 1`.

So the Frobenius von Mangoldt series of $`\sigma` minus $`(1 / \#G) / (s - 1)` extends continuously
to $`\operatorname{Re} s \ge 1`, which is exactly the Wiener--Ikehara hypothesis with residue
$`1 / \#G`.

## Main results

* {forward}`NumberField.Chebotarev.frobeniusPsi_asymptotic_of_isCyclotomicExtension`: for
  $`F = K(\mu_m)`, $`\psi_{\sigma}(x) = x / \#\operatorname{Gal}(F/K) + o(x)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §13.
* S. Lang, _Algebraic Number Theory_, Chapter XV.
* The regularization $`(s - 1) L(s)`, holomorphic near $`\operatorname{Re} s \ge 1`, follows
  Mathlib's
  {name (scope := "Mathlib.NumberTheory.LSeries.DirichletContinuation")}`DirichletCharacter.LFunctionTrivChar₁`
  and
  {name (scope := "Mathlib.NumberTheory.LSeries.DirichletContinuation")}`DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁`
  ({module -checked}`Mathlib.NumberTheory.LSeries.DirichletContinuation`), used there for
  Dirichlet's theorem on primes in arithmetic progressions.
* The character-sum boundary function follows Mathlib's
  {name (scope := "Mathlib.NumberTheory.LSeries.PrimesInAP")}`ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux`
  and its continuity and agreement theorems in
  {module -checked}`Mathlib.NumberTheory.LSeries.PrimesInAP`.
-/

public section

open Asymptotics Complex Filter IsDedekindDomain NumberField TauCeti
open scoped Topology

namespace NumberField.Chebotarev

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

variable (K F) in
/-- *Weighted Chebotarev for cyclotomic extensions.* For $`F = K(\mu_m)` and
$`\sigma \in \operatorname{Gal}(F/K)`, the Frobenius $`\psi` function of {lean}`σ` satisfies
$`\psi_{\sigma}(x) = x / \#\operatorname{Gal}(F/K) + o(x)`. -/
theorem frobeniusPsi_asymptotic_of_isCyclotomicExtension (m : ℕ)
    [IsCyclotomicExtension {m} K F] (σ : F ≃ₐ[K] F) :
    (fun x : ℝ ↦ frobeniusPsi K F (ConjClasses.mk σ) x -
      (1 / Nat.card (F ≃ₐ[K] F) : ℝ) * x) =o[atTop] fun x : ℝ ↦ x := by
  classical
  have := IsCyclotomicExtension.isMulCommutative {m} K F
  obtain ⟨G₁, hG₁, hG₁L⟩ := exists_continuousOn_eq_neg_logDeriv_galoisCharacterWeight_one_sub K F
  -- The boundary function of the character `χ`: the regularized one for `χ = 1`, and the negative
  -- logarithmic derivative of the continued series otherwise.
  let Φ : ((F ≃ₐ[K] F) →* ℂˣ) → ℂ → ℂ := fun χ ↦
    if χ = 1 then G₁ else fun s ↦ -logDeriv (cyclotomicCharacterSeriesC K F χ) s
  have hΦ (χ : (F ≃ₐ[K] F) →* ℂˣ) : ContinuousOn (Φ χ) {s | 1 ≤ s.re} := by
    by_cases hχ : χ = 1
    · simpa [Φ, hχ] using hG₁
    · simp only [Φ, hχ, ↓reduceIte]
      exact (continuousOn_logDeriv_cyclotomicCharacterSeriesC K F m χ hχ).neg
  have hΦL (χ : (F ≃ₐ[K] F) →* ℂˣ) {s : ℂ} (hs : 1 < s.re) : Φ χ s =
      -logDeriv (LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction)) s -
        if χ = 1 then 1 / (s - 1) else 0 := by
    by_cases hχ : χ = 1
    · subst hχ
      simp [Φ, hG₁L s hs]
    · simp [Φ, hχ, logDeriv_cyclotomicCharacterSeriesC K F χ hs]
  have hmain := LSeries.wienerIkehara (a := frobeniusVonMangoldtCoeff K F (ConjClasses.mk σ))
    (κ := 1 / Nat.card (F ≃ₐ[K] F))
    (G := fun s ↦ (Nat.card (F ≃ₐ[K] F) : ℂ)⁻¹ * ∑ χ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * Φ χ s)
    (frobeniusVonMangoldtCoeff_nonneg _)
    (fun s hs ↦ (LSeriesSummable_frobeniusVonMangoldtCoeff _ hs).LSeriesHasSum)
    (continuousOn_const.mul (continuousOn_finsetSum _ fun χ _ ↦ continuousOn_const.mul (hΦ χ)))
    fun s hs ↦ by
      -- Only the trivial character contributes to the pole, with coefficient `1 / #G`.
      simp only [LSeries_frobeniusVonMangoldtCoeff_eq_sum_logDeriv σ hs, hΦL _ hs, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        MonoidHom.one_apply, inv_one, Units.val_one, one_mul]
      push_cast
      ring
  refine (isLittleO_iff_tendsto' ((eventually_ne_atTop (0 : ℝ)).mono fun _ hx hzero ↦
    (hx hzero).elim)).2 ?_
  have h := hmain.sub_const (1 / Nat.card (F ≃ₐ[K] F) : ℝ)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [frobeniusPsi_eq_sum_Icc]
  field_simp

end NumberField.Chebotarev
