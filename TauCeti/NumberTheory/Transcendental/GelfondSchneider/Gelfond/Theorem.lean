/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.AnalyticBound
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Value
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gelfond–Schneider theorem for complex numbers

This file proves the Gelfond–Schneider theorem in its complex form: if $`\lambda \ne 0` is a complex
number with $`\exp \lambda` algebraic and $`\beta` is an algebraic number that is not rational, then
$`\exp(\beta \lambda)` is transcendental ({forward}`TauCeti.transcendental_exp_mul`). In particular,
for algebraic $`\alpha \ne 0, 1` and algebraic irrational $`\beta`, every value
$`\exp(\beta \log \alpha)` of $`\alpha^{\beta}` is transcendental; for the principal branch
$`\alpha^{\beta}` this is {forward}`TauCeti.transcendental_cpow`.

The proof is Gelfond's. Suppose that $`\gamma = \exp(\beta \lambda)` is algebraic and let
$`K = \mathbb{Q}(\exp \lambda, \beta, \gamma)`, a number field of degree $`h` embedded in
$`\mathbb{C}` by $`\sigma`, and put $`m = 2 h + 2`. For $`q^2 = 2 m n`, Siegel's lemma gives
algebraic integers $`\eta_{ab}`, not all zero, of house at most $`c^n n^{(n + 1) / 2}`, such that
the values
$`y_k(t) = \sum_{a, b} \eta_{ab} ((a + 1) + (b + 1) \beta)^k (\exp \lambda)^{(a + 1) t} \gamma^{(b + 1) t}`
vanish for $`k < n` and $`1 \le t \le m` ({name}`TauCeti.exists_gelfond_auxiliary_algebraic`). Let
$`r` be the first order with $`\rho = y_r(t_0) \ne 0` for some $`1 \le t_0 \le m`
({name}`TauCeti.exists_gelfond_value_ne_zero`), so that $`r \ge n`. Then

* $`1 \le c_2^r r^{(h - 1) r} |\sigma \rho|` by Liouville's inequality
  ({name}`TauCeti.exists_one_le_pow_mul_norm_gelfond_value`);
* $`|\sigma \rho| \le c_3^r r^{((3 - m) r + 1) / 2}` by Schwarz's lemma
  ({name}`RingHom.exists_norm_gelfond_value_le`).

Since $`m = 2 h + 2`, together they give $`1 \le (c_2 c_3)^r r^{(1 - r) / 2}`, which fails once
$`n`, and hence $`r`, is at least $`4 (c_2 c_3)^2`
({name}`Real.pow_mul_rpow_lt_one_of_four_mul_sq_le`).

## Main results

* {forward}`TauCeti.transcendental_exp_mul`: the Gelfond–Schneider theorem for an arbitrary nonzero
  logarithm $`\lambda` of an algebraic number.
* {forward}`TauCeti.transcendental_cpow`: the Gelfond–Schneider theorem for {name}`Complex.cpow`.

## References

* M. Karatarakis and F. Wiedijk, _A formalization of the Gelfond–Schneider theorem_,
  arXiv:2603.24823 (2026), §3.
* K. Soundararajan (notes by I. Petrow), _Transcendental number theory_, Stanford Math 249A
  course notes (2011).
-/

public section

open Finset Module NumberField

namespace TauCeti

/-- *Gelfond's contradiction.* No number field {lean}`K` with an embedding {lean}`σ : K →+* ℂ`
contains elements $`\alpha, \beta, \gamma` with {lean}`β` irrational,
$`\sigma(\alpha) = \exp \lambda` and $`\sigma(\gamma) = \exp(\sigma(\beta) \lambda)` for some
$`\lambda \ne 0`. -/
private theorem gelfond_false {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {l : ℂ}
    (hl : l ≠ 0) {α β γ : K} (hα : σ α = Complex.exp l) (hγ : σ γ = Complex.exp (σ β * l))
    (hβ : ∀ r : ℚ, (r : K) ≠ β) : False := by
  set h := finrank ℚ K
  have hh : 1 ≤ h := finrank_pos
  set m := 2 * h + 2
  have hm : 1 ≤ m := by omega
  have hα₀ : α ≠ 0 := fun h ↦ Complex.exp_ne_zero l (by rw [← hα, h, map_zero])
  have hγ₀ : γ ≠ 0 := fun h ↦ Complex.exp_ne_zero (σ β * l) (by rw [← hγ, h, map_zero])
  obtain ⟨c, -, haux⟩ := exists_gelfond_auxiliary_algebraic α β γ hm
  obtain ⟨c₂, hc₂, hlow⟩ := exists_one_le_pow_mul_norm_gelfond_value α β γ m c
  obtain ⟨c₃, -, hup⟩ := σ.exists_norm_gelfond_value_le hl hα hγ m c
  set N := ⌈4 * (c₂ * c₃) ^ 2⌉₊
  -- Take `n = 2 m (N + 1) ^ 2 ≥ N` and `q = 2 m (N + 1)`, so that `q ^ 2 = 2 m n`.
  set n := 2 * m * (N + 1) ^ 2
  have hNn : N ≤ n := by
    calc N ≤ (N + 1) ^ 2 := (Nat.le_succ N).trans (Nat.le_self_pow two_ne_zero _)
      _ ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hn : 1 ≤ n := Nat.mul_pos (by omega) (by positivity)
  have hq : (2 * m * (N + 1)) ^ 2 = 2 * m * n := by ring
  obtain ⟨η, hη, hηle, hzero⟩ := haux n _ hn hq
  have hη' : (fun a b ↦ (η a b : K)) ≠ 0 := fun h ↦
    hη (funext₂ fun a b ↦ RingOfIntegers.coe_eq_zero_iff.1 (congr_fun₂ h a b))
  -- The first order `r` at which some value `ρ = y_r(t₀)` is nonzero; `r ≥ n` since the values of
  -- lower order vanish.
  obtain ⟨r, -, t₀, ht₀, hzero', hρ⟩ :=
    exists_gelfond_value_ne_zero hα₀ hγ₀ hβ hη' (T := Icc 1 m) ⟨1, mem_Icc.2 ⟨le_rfl, hm⟩⟩
  have hnr : n ≤ r := by
    by_contra! hrn
    exact hρ (hzero r hrn t₀ ht₀)
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hn.trans hnr
  have hL := hlow σ n _ r t₀ η hq hnr (mem_Icc.1 ht₀).2 hηle hρ
  have hU := hup n _ r t₀ (fun a b ↦ (η a b : K)) hn hq.le hnr ht₀
    (fun a b ↦ (norm_embedding_le_house _ σ).trans (hηle a b)) hzero'
  -- With `m = 2 h + 2`, the exponents of `r` add up to `(1 - r) / 2`.
  have hexp : (((h - 1) * r : ℕ) : ℝ) + ((3 - m : ℝ) * r + 1) / 2 = (1 - (r : ℝ)) / 2 := by
    simp only [m]
    push_cast [hh]
    ring
  refine (Real.pow_mul_rpow_lt_one_of_four_mul_sq_le (c₂ * c₃)
    (Nat.ceil_le.1 (hNn.trans hnr))).not_ge ?_
  calc (1 : ℝ) ≤ c₂ ^ r * (r : ℝ) ^ ((h - 1) * r) * ‖σ (∑ a, ∑ b, (η a b : K) *
        (((a + 1 : ℕ) : K) + (b + 1 : ℕ) * β) ^ r *
          (α ^ ((a + 1 : ℕ) * t₀) * γ ^ ((b + 1 : ℕ) * t₀)))‖ := hL
    _ ≤ c₂ ^ r * (r : ℝ) ^ ((h - 1) * r) * (c₃ ^ r * (r : ℝ) ^ (((3 - m : ℝ) * r + 1) / 2)) := by
        gcongr
    _ = (c₂ * c₃) ^ r * (r : ℝ) ^ ((1 - (r : ℝ)) / 2) := by
        rw [← hexp, Real.rpow_add hr₀, Real.rpow_natCast, mul_pow]
        ring

/-- *The Gelfond–Schneider theorem* (Karatarakis–Wiedijk, §3). Let $`\lambda \ne 0` be a complex
number such that $`\exp \lambda` is algebraic, and let {lean}`β` be an algebraic number that is not
rational. Then $`\exp(\beta \lambda)` is transcendental. -/
theorem transcendental_exp_mul {l β : ℂ} (hl : l ≠ 0) (hα : IsAlgebraic ℚ (Complex.exp l))
    (hβ : IsAlgebraic ℚ β) (hirr : ∀ q : ℚ, β ≠ q) :
    Transcendental ℚ (Complex.exp (β * l)) := by
  intro hγ
  -- The number field `K = ℚ(exp λ, β, exp (β λ)) ⊂ ℂ`, with its inclusion `σ` into `ℂ`.
  set K := IntermediateField.adjoin ℚ ({Complex.exp l, β, Complex.exp (β * l)} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin <| by
    rintro x (rfl | rfl | rfl)
    exacts [hα.isIntegral, hβ.isIntegral, hγ.isIntegral]
  have : NumberField K := { }
  let α' : K := ⟨Complex.exp l, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let β' : K := ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let γ' : K := ⟨Complex.exp (β * l), IntermediateField.subset_adjoin _ _ (by simp)⟩
  refine gelfond_false K.val.toRingHom hl (α := α') (β := β') (γ := γ') rfl rfl fun q hq ↦
    hirr q ?_
  simpa [β'] using congrArg Subtype.val hq.symm

/-- *The Gelfond–Schneider theorem for {name}`Complex.cpow`.* If $`\alpha \ne 0, 1` and {lean}`β`
are algebraic numbers and {lean}`β` is not rational, then the principal value
{lean}`α ^ β = Complex.exp (β * Complex.log α)` is transcendental. -/
theorem transcendental_cpow {α β : ℂ} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (h1 : α ≠ 1)
    (hβ : IsAlgebraic ℚ β) (hirr : ∀ q : ℚ, β ≠ q) : Transcendental ℚ (α ^ β) := by
  have hl : Complex.log α ≠ 0 := fun h ↦ h1 (by rw [← Complex.exp_log h0, h, Complex.exp_zero])
  rw [Complex.cpow_def_of_ne_zero h0, mul_comm]
  exact transcendental_exp_mul hl (by rwa [Complex.exp_log h0]) hβ hirr

end TauCeti
