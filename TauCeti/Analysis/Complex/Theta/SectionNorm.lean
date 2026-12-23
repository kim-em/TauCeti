/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThetaLine.Basic
public import TauCeti.Analysis.Complex.Theta.Sections
import TauCeti.Analysis.Complex.Theta.Vanishing
import scripts.DocRoles

set_option doc.verso true

/-!
# Unconditional translation invariance of the Hermitian norm on theta sections

For a holomorphic theta section {forward_lean (ns := TauCeti)}`s ∈ thetaSections k τ α β`, the
pointwise Hermitian norm squared $`\operatorname{thetaMetric}(k, \tau, z) \cdot \|s(z)\|^2` is
invariant under translations $`z \mapsto z + m + n \cdot \tau` ($`m, n : \mathbb{Z}`)
unconditionally in $`\tau : \mathbb{C}`: when {forward_lean (ns := TauCeti)}`(τ : ℂ).im ≠ 0`,
$`\mathbb{Z} + \tau\mathbb{Z}` is a lattice and this expresses double periodicity and descent to the
complex torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`
({name}`TauCeti.thetaMetric_add_mul_norm_sq`); when {forward_lean (ns := TauCeti)}`(τ : ℂ).im = 0`,
either $`k = 0` (where {forward_lean (ns := TauCeti)}`thetaMetric` is $`1` and the multiplier has
modulus $`1`) or $`k > 0` (where $`s = 0` by {name}`TauCeti.thetaSections_eq_bot_of_im_nonpos`).

## Main results

* {forward}`TauCeti.thetaMetric_add_mul_norm_sq_of_mem_thetaSections`: unconditional invariance of
  the pointwise Hermitian norm squared on {forward_lean (ns := TauCeti)}`thetaSections` under
  translations $`z \mapsto z + m + n \cdot \tau`.

## References

* David Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983,
  Chapter I, §1–§4.
* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 2 and Chapter 3.
-/

public section

namespace TauCeti

/-- For every theta section {lean}`s`, the pointwise Hermitian norm squared
$`\operatorname{thetaMetric}(k, \tau, z) \cdot \|s(z)\|^2` is invariant under all translations
$`z \mapsto z + m + n \cdot \tau` ($`m, n : \mathbb{Z}`), unconditionally in {lean}`τ`. When
{lean}`τ.im ≠ 0`, $`\mathbb{Z} + \tau\mathbb{Z}` is a lattice and this expresses double periodicity
(descent to the complex torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`). -/
theorem thetaMetric_add_mul_norm_sq_of_mem_thetaSections {k : ℕ} {τ : ℂ}
    {α β : ℝ} {s : ℂ → ℂ} (hs : s ∈ thetaSections k τ α β) (m n : ℤ) (z : ℂ) :
    thetaMetric k τ (z + m + n * τ) * ‖s (z + m + n * τ)‖ ^ 2 =
      thetaMetric k τ z * ‖s z‖ ^ 2 := by
  by_cases hτ : τ.im = 0
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [add_eq_thetaFactor_mul_of_mem_thetaSections hs m n z, norm_mul, mul_pow,
        norm_thetaFactor]
      simp [thetaMetric_def]
    · rw [thetaSections_eq_bot_of_im_nonpos k hk τ hτ.le α β, Submodule.mem_bot] at hs
      simp [hs]
  · exact thetaMetric_add_mul_norm_sq hτ
      (add_eq_thetaFactor_mul_of_mem_thetaSections hs m n z)

end TauCeti
