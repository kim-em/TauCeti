/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sequences realized as $`q`-expansions of cusp forms

Let $`R` be a semiring with a ring homomorphism $`\iota` from $`R` to $`\mathbb{C}`, for instance
the ring of integers of a number field, or its localization at a prime, embedded into $`\mathbb{C}`.
A sequence $`b : \mathbb{N} \to R` is _realized_ through $`\iota` by a cusp form of integer weight
$`k` on $`\Gamma_1(N)`, for a level $`N \ge 1`, when, read through $`\iota`, it is the
$`q`-expansion of that cusp form. This is how a form with coefficients in $`R` is recorded before
its coefficients are reduced modulo a prime of $`R`.

The predicate imposes neither eigen-ness nor a nebentypus: a use in a character space carries
that membership separately. The realizing cusp form is unique, by injectivity of the
$`q`-expansion, and the realized sequences are closed under the $`R`-linear operations. A
realization can be transported along a factorization $`\iota = j \circ \varphi` of the embedding.

## Main definitions

* {forward_lean}`TauCeti.IsCuspFormRealization N k ι b`: $`b` is realized through $`\iota` by a
  cusp form of weight $`k` on $`\Gamma_1(N)`.

## Main results

* {forward}`TauCeti.isCuspFormRealization_of_qExpansion_coeff_eq`: a cusp form realizes its
  $`q`-expansion coefficients.
* {forward}`TauCeti.IsCuspFormRealization.existsUnique`: the realizing cusp form is unique.
* {forward}`TauCeti.isCuspFormRealization_comp_iff`: transport along $`\iota = j \circ \varphi`.
* {forward}`TauCeti.isCuspFormRealization_zero`, {forward}`TauCeti.IsCuspFormRealization.add`,
  {forward}`TauCeti.IsCuspFormRealization.smul`: the realized sequences are closed under the
  $`R`-linear operations.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

variable {R S : Type*} [Semiring R] [Semiring S] {N : ℕ} {k : ℤ}

/-- The sequence $`b : \mathbb{N} \to R` is *realized through {lean}`ι : R →+* ℂ`* by a cusp form of
weight {lean}`k` on $`\Gamma_1(N)`: the level is positive, and there is such a cusp form whose
$`n`-th $`q`-expansion coefficient is $`\iota(b(n))` for every $`n`. The level $`N = 0` is excluded,
since $`\Gamma_1(0)` is not a congruence subgroup. -/
def IsCuspFormRealization (N : ℕ) (k : ℤ) (ι : R →+* ℂ) (b : ℕ → R) : Prop :=
  0 < N ∧
    ∃ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, ∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n)

/-- Unfolding {name}`TauCeti.IsCuspFormRealization`. -/
theorem isCuspFormRealization_iff {ι : R →+* ℂ} {b : ℕ → R} :
    IsCuspFormRealization N k ι b ↔
      0 < N ∧
        ∃ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, ∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n) :=
  Iff.rfl

/-- At a positive level, a sequence is realized by every cusp form whose $`q`-expansion it gives
through {lean}`ι`. -/
theorem isCuspFormRealization_of_qExpansion_coeff_eq [NeZero N] {ι : R →+* ℂ} {b : ℕ → R}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hb : ∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n)) : IsCuspFormRealization N k ι b :=
  ⟨Nat.pos_of_neZero N, f, hb⟩

/-- At a positive level, the $`q`-expansion coefficients of a cusp form are realized by that cusp
form. -/
theorem isCuspFormRealization_qExpansion_coeff [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    IsCuspFormRealization N k (RingHom.id ℂ) fun n ↦ (qExpansion 1 f).coeff n :=
  isCuspFormRealization_of_qExpansion_coeff_eq f fun _ ↦ rfl

/-- *Transport of a realization* along a factorization $`\iota = j \circ \varphi` of the embedding:
{lean}`b` is realized through {lean}`ι` exactly when $`\varphi \circ b` is realized through
{lean}`j`. -/
theorem isCuspFormRealization_comp_iff {ι : R →+* ℂ} {φ : R →+* S} {j : S →+* ℂ}
    (h : j.comp φ = ι) {b : ℕ → R} :
    IsCuspFormRealization N k j (φ ∘ b) ↔ IsCuspFormRealization N k ι b := by
  subst h
  simp only [isCuspFormRealization_iff, Function.comp_apply, RingHom.comp_apply]

/-- At a positive level, the zero sequence is realized, by the zero cusp form. A realized
sequence need not be a normalized eigensystem. -/
@[simp]
theorem isCuspFormRealization_zero [NeZero N] (ι : R →+* ℂ) : IsCuspFormRealization N k ι 0 :=
  isCuspFormRealization_of_qExpansion_coeff_eq 0 fun n ↦ by simp [qExpansion_zero]

namespace IsCuspFormRealization

variable {ι : R →+* ℂ} {b c : ℕ → R}

/-- *The realizing cusp form is unique*, by injectivity of the $`q`-expansion. -/
theorem existsUnique (hb : IsCuspFormRealization N k ι b) :
    ∃! f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, ∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n) := by
  obtain ⟨-, f, hf⟩ := hb
  refine ⟨f, hf, fun g hg ↦ CuspForm.qExpansion_injective one_pos
    (one_mem_strictPeriods_Gamma1_map N) (PowerSeries.ext fun n ↦ ?_)⟩
  rw [hg n, hf n]

/-- The sum of two realized sequences is realized, by the sum of the realizing cusp forms. -/
theorem add (hb : IsCuspFormRealization N k ι b) (hc : IsCuspFormRealization N k ι c) :
    IsCuspFormRealization N k ι (b + c) := by
  obtain ⟨hN, f, hf⟩ := hb
  obtain ⟨-, g, hg⟩ := hc
  refine ⟨hN, f + g, fun n ↦ ?_⟩
  rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_add,
    CuspForm.qExpansionCoeffₗ_apply, CuspForm.qExpansionCoeffₗ_apply, hf n, hg n, Pi.add_apply,
    map_add]

/-- A multiple $`r \cdot b` of a sequence realized by $`f` is realized, by $`\iota r \cdot f`. -/
theorem smul (hb : IsCuspFormRealization N k ι b) (r : R) :
    IsCuspFormRealization N k ι (r • b) := by
  obtain ⟨hN, f, hf⟩ := hb
  refine ⟨hN, ι r • f, fun n ↦ ?_⟩
  rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_smul,
    CuspForm.qExpansionCoeffₗ_apply, hf n, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

end IsCuspFormRealization

end TauCeti
