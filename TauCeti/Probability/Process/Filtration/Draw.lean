/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Process.Cylinder
import scripts.DocRoles

set_option doc.verso true

/-!
# The filtration of past draws

For a process $`X : \mathbb{N} \to \Omega \to \iota` with measurable values,
{forward}`TauCeti.Probability.drawFiltration` applied to $`X`, the measurability proof hX and $`n`
is the σ-algebra $`\sigma(X 0, \ldots, X (n - 1))` of the values strictly before time $`n`. It is
the natural filtration of $`X` delayed by one step: the value $`X(i)` becomes measurable at time
$`i + 1`
({forward (full := TauCeti.Probability.measurable_drawFiltration)}`measurable_drawFiltration`), and
{forward}`TauCeti.Probability.drawFiltration` applied to $`X` and hX is the least filtration with
this property
({forward (full := TauCeti.Probability.drawFiltration_le_iff)}`drawFiltration_le_iff`). At time $`n`
it is the preimage of the product σ-algebra under the prefix map
$`\omega \mapsto (X 0 \omega, \ldots, X (n - 1) \omega)`
({forward (full := TauCeti.Probability.drawFiltration_eq_comap)}`drawFiltration_eq_comap`), and the
prefix events $`\{\omega \mid \forall i : \operatorname{Fin}(n),\ X(i, \omega) = w(i)\}` are
measurable at time $`n`
({forward (full := TauCeti.Probability.measurableSet_drawFiltration_prefix)}`measurableSet_drawFiltration_prefix`).

## Main definitions

* {forward}`TauCeti.Probability.drawFiltration` applied to $`X` and hX: the filtration of the values
  strictly before $`n`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace ι] [mΩ : MeasurableSpace Ω]

/-- The filtration of the draws strictly before time $`n`: $`\sigma(X 0, \ldots, X (n - 1))`,
trivial at $`n = 0`. -/
def drawFiltration (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ where
  seq n := ⨆ i < n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (hX i).comap_le

/-- The σ-algebra of {lean}`drawFiltration X hX` at time {lean}`n` is
$`\bigvee_{i < n} \sigma(X(i))`. -/
theorem drawFiltration_apply (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n = ⨆ i < n, MeasurableSpace.comap (X i) inferInstance :=
  (rfl)

/-- At time $`0` no draw has been seen: the filtration is trivial. -/
@[simp]
theorem drawFiltration_zero (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) :
    drawFiltration X hX 0 = ⊥ := by
  simp [drawFiltration_apply]

/-- The σ-algebra of the first {lean}`n` draws is the preimage of the product σ-algebra under the
prefix map $`\omega \mapsto (X 0 \omega, \ldots, X (n - 1) \omega)`. -/
theorem drawFiltration_eq_comap (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n =
      MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) MeasurableSpace.pi := by
  rw [drawFiltration_apply, MeasurableSpace.comap_process_pi fun i : Fin n => X i]
  exact le_antisymm (iSup₂_le fun i hi => le_iSup_of_le ⟨i, hi⟩ le_rfl)
    (iSup_le fun i => le_iSup₂_of_le i.val i.isLt le_rfl)

/-- The draw {lean}`X i` is measurable for the σ-algebra of the draws before any time $`n > i`. -/
theorem measurable_drawFiltration {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i)) {i n : ℕ}
    (hin : i < n) : Measurable[drawFiltration X hX n] (X i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hin le_rfl)

/-- The filtration of past draws is the least filtration in which each draw at time $`i`
is measurable at time $`i + 1`. -/
theorem drawFiltration_le_iff {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i))
    {𝓖 : Filtration ℕ mΩ} :
    drawFiltration X hX ≤ 𝓖 ↔ ∀ i, Measurable[𝓖 (i + 1)] (X i) := by
  constructor
  · exact fun h i => (measurable_drawFiltration hX (Nat.lt_succ_self i)).mono (h _) le_rfl
  · intro h n
    rw [drawFiltration_apply]
    exact iSup₂_le fun i hi => (h i).comap_le.trans (𝓖.mono (Nat.succ_le_of_lt hi))

/-- The event that the first {lean}`n` draws form the word {lean}`w` is measurable at time {lean}`n`
in the filtration of past draws. -/
theorem measurableSet_drawFiltration_prefix [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) {n : ℕ} (w : Fin n → ι) :
    MeasurableSet[drawFiltration X hX n] {ω | ∀ i : Fin n, X i ω = w i} :=
  measurableSet_setOf_forall_fin_eq (fun i => measurable_drawFiltration hX i.isLt) w

end TauCeti.Probability
