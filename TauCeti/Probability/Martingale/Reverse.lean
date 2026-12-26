/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reverse martingale infrastructure (finite horizon)

Reversing time on a finite horizon $`N` turns an antitone family of σ-algebras $`\mathbb{F}` into a
_forward_ filtration {forward (full := MeasureTheory.revFiltration)}`revFiltration`, on which the
time-reversed conditional-expectation process $`n \mapsto \mu[f | \mathbb{F} (N - n)]` is a genuine
forward martingale (via Mathlib's
{name (full := MeasureTheory.martingale_condExp)}`martingale_condExp`). This finite-horizon reversal
is the base step of the reverse (Lévy-downward) martingale convergence argument.

## Main definitions

- {forward (full := MeasureTheory.revFiltration)}`revFiltration`: the time-reversed filtration on a
  finite horizon $`N` ($`k \mapsto \mathbb{F} (N - k)`).

Adapted from [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability)
({module}`TauCeti.Probability.Martingale.Reverse`, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).
Written Mathlib-shaped for eventual upstreaming.
-/

public section

noncomputable section

open MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Reverse filtration on a finite horizon {lean}`N`: its level $`n` is $`\mathbb{F} (N - n)`. Used
for finite-horizon time reversal of an antitone family {lean}`𝔽`. -/
def revFiltration (𝔽 : ℕ → MeasurableSpace Ω) (h_antitone : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ m0)
    (N : ℕ) : Filtration ℕ m0 where
  seq n := 𝔽 (N - n)
  mono' := Antitone.comp h_antitone antitone_const_tsub
  le' _ := h_le _

/-- Levels of the reverse filtration: {lean}`revFiltration 𝔽 h_antitone h_le N` at {lean}`n` is
{lean}`𝔽 (N - n)`. -/
@[simp]
lemma revFiltration_apply (𝔽 : ℕ → MeasurableSpace Ω) (h_antitone : Antitone 𝔽)
    (h_le : ∀ n, 𝔽 n ≤ m0) (N n : ℕ) : (revFiltration 𝔽 h_antitone h_le N) n = 𝔽 (N - n) :=
  (rfl)

end MeasureTheory
