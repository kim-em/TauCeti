/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AutSeminorm
public import TauCeti.LinearAlgebra.Finsupp.BoundedCombination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral vacuum and vacuum combinations

Let $`W` be Weil data for a CM type of a CM field $`E`, $`s : n \to \mathbb{Z}^x` a signature of
rank $`\#n`, and $`\operatorname{vac} \in \mathcal{S}(V)` the vacuum of the space of data
({name}`TauCeti.WeilData.dataVacuum`). For a scale $`c : \mathbb{C}`, the _integral vacuum_ is
$`\operatorname{vac}^\circ := c^{\#n} \cdot \operatorname{vac}`. A datum $`F \in \mathcal{S}(V)` is
a *vacuum combination of size $`B`* if $`F = \Sigma_x r_x \varrho_f(x) \operatorname{vac}^\circ` for
finitely many finite adelic vectors $`x` ($`\varrho_f` is {name}`TauCeti.WeilData.finHeisenbergOp`),
with $`\Sigma_x |\sigma(r_x)| \le B` for every automorphism $`\sigma` of $`\mathbb{C}`.

The scale is an explicit parameter. It is meant to be a vacuum scale $`c_0`
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale")}`TauCeti.WeilData.IsVacuumScale`),
chosen at each level $`q_1` for a fixed theta functional $`\theta` of the standard line: a nonzero
scalar such that, for every finite adelic vector $`x`, the theta value
$`c_0 \cdot \theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac}_1)` of the vacuum
$`\operatorname{vac}_1` of rank one at the point $`\operatorname{finVec}(x)` (archimedean part $`0`,
finite part $`\alpha x`) is an algebraic integer, each of whose conjugates under the automorphisms
of $`\mathbb{C}` has absolute value at most $`\exp (C \cdot q_1^2)`.
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale") (full := TauCeti.WeilData.IsVacuumScale)}`IsVacuumScale`
checks one level at a time; the construction needs one common constant $`C`, depending only on the
fixed parameters, for the scales at all levels. Integrality alone does not determine $`c_0`; it is a
choice. Every statement here holds for an arbitrary $`c`, so in particular for $`c_0`.

Vacuum combinations are bounded combinations in the sense of {name}`TauCeti.IsBoundedCombination`,
with denominator $`1`, the subring {lean}`⊤ : Subring ℂ` (so every complex coefficient is allowed:
there is no integrality condition) and the seminorms $`x \mapsto \|\sigma x\|`, so the calculus of
bounded combinations applies to them. {forward}`TauCeti.WeilData.isVacuumCombination_iff` states the
definition directly in terms of a coefficient family.

## Main definitions

* {forward_lean}`Complex.autSeminorm σ` (from {module}`TauCeti.Analysis.Complex.AutSeminorm`): the
  ring seminorm $`x \mapsto \|\sigma x\|` on $`\mathbb{C}` of an automorphism $`\sigma` of
  $`\mathbb{C}`, used for the size condition.
* {forward}`TauCeti.WeilData.integralVacuum` applied to $`c` and $`s`: the integral vacuum
  $`c^{\#n} \cdot \operatorname{vac}`.
* {forward}`TauCeti.WeilData.IsVacuumCombination` applied to $`c`, $`s`, $`B` and $`F`: $`F` is a
  vacuum combination of size $`B`.

## Main results

* {forward}`TauCeti.WeilData.IsVacuumCombination.finHeisenbergOp_integralVacuum`: each translate
  $`\varrho_f(x) \operatorname{vac}^\circ` is a vacuum combination of size $`1`.
* {forward}`TauCeti.WeilData.IsVacuumCombination.zero`,
  {forward}`TauCeti.WeilData.IsVacuumCombination.add`,
  {forward}`TauCeti.WeilData.IsVacuumCombination.sum`,
  {forward}`TauCeti.WeilData.IsVacuumCombination.mono`: $`0` and sums of vacuum combinations are
  vacuum combinations, the sum of the bounds being a bound for the sum; a bound can be raised.
* {forward}`TauCeti.WeilData.IsVacuumCombination.smul_of_le`: if all conjugates of $`a` have
  absolute value at most $`C`, then $`C \cdot B` is a bound for $`a \cdot F` when $`B` is one for
  $`F` (so $`C` is a bound for a single scaled translate
  $`a \cdot \varrho_f(x) \operatorname{vac}^\circ`).
* {forward}`TauCeti.WeilData.IsVacuumCombination.mem_finitePart`: a vacuum combination lies in the
  finite part $`\mathcal{S}_f(V)` of the space of data, for any scale $`c`.

## Provenance

The definition follows the source's definition New.Parameters.IsVacuumCombination in
[src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean][JetConjugatesAndBounds] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). Adapted, not copied: there the scale is the fixed vacuum scale; here it is a parameter, and
the size condition is phrased through {name}`TauCeti.IsBoundedCombination`.

[JetConjugatesAndBounds]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-- The *integral vacuum* $`\operatorname{vac}^\circ = c^{\#n} \cdot \operatorname{vac}` of scale
{lean}`c`. It is meant for {lean}`c` the vacuum scale $`c_0 \ne 0` of the integral vacuum of rank
one; nothing here depends on that choice.
-/
noncomputable def integralVacuum (c : ℂ) (s : n → ℤˣ) : W.spaceOfData s :=
  c ^ Fintype.card n • W.dataVacuum s

/-- The integral vacuum of rank $`\#n` and scale {lean}`c` is $`c^{\#n}` times
$`\operatorname{dataVacuum}(s)`. -/
theorem integralVacuum_def (c : ℂ) (s : n → ℤˣ) :
    W.integralVacuum c s = c ^ Fintype.card n • W.dataVacuum s :=
  (rfl)

/-- The integral vacuum of scale $`1` is the vacuum. -/
@[simp]
theorem integralVacuum_one (s : n → ℤˣ) : W.integralVacuum 1 s = W.dataVacuum s := by
  simp [integralVacuum_def]

/-- *Vacuum combinations of size {lean}`B`.*
$`F = \Sigma_x r_x \varrho_f(x) \operatorname{vac}^\circ` for a finitely supported $`r` in
{lean}`(n → 𝔸ᶠ[E]) →₀ ℂ` with $`\Sigma_x \|\sigma (r x)\| \le B` for every automorphism $`\sigma` of
$`\mathbb{C}`, where $`\operatorname{vac}^\circ` is the integral vacuum of scale {lean}`c`
({name}`TauCeti.WeilData.integralVacuum`). -/
def IsVacuumCombination (c : ℂ) (s : n → ℤˣ) (B : ℝ) (F : W.spaceOfData s) : Prop :=
  IsBoundedCombination (⊤ : Subring ℂ) Complex.autSeminorm
    (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) Set.univ 1 B F

/-- A datum is a vacuum combination of size {lean}`B` if and only if it is the linear combination
$`\Sigma_x r_x \varrho_f(x) \operatorname{vac}^\circ` of a finitely supported family $`r` of complex
coefficients with $`\Sigma_x \|\sigma (r x)\| \le B` for every automorphism $`\sigma` of
$`\mathbb{C}`. -/
theorem isVacuumCombination_iff {c : ℂ} {s : n → ℤˣ} {B : ℝ} {F : W.spaceOfData s} :
    W.IsVacuumCombination c s B F ↔
      ∃ r : (n → 𝔸ᶠ[E]) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, r.sum (fun _ a ↦ ‖σ a‖) ≤ B) ∧
        F = Finsupp.linearCombination ℂ
          (fun x : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s x (W.integralVacuum c s)) r := by
  rw [IsVacuumCombination, isBoundedCombination_iff]
  refine ⟨fun ⟨r, hr, hF⟩ ↦ ⟨r, fun σ ↦ by simpa using hr.sum_le σ, hF⟩,
    fun ⟨r, hr, hF⟩ ↦ ⟨r, ⟨by simp, fun _ ↦ Subring.mem_top _, fun σ ↦ by simpa using hr σ⟩, hF⟩⟩

namespace IsVacuumCombination

variable {W} {c : ℂ} {s : n → ℤˣ} {B B' : ℝ} {F F' : W.spaceOfData s}

/-- Each translate $`\varrho_f(x) \operatorname{vac}^\circ` of the integral vacuum is a vacuum
combination of size $`1`. -/
theorem finHeisenbergOp_integralVacuum (x : n → 𝔸ᶠ[E]) :
    W.IsVacuumCombination c s 1 (W.finHeisenbergOp s x (W.integralVacuum c s)) :=
  IsBoundedCombination.of_mem (Set.mem_univ x) (Subring.mem_top _) fun σ ↦ by simp

/-- $`0` is a vacuum combination of every size $`B \ge 0`. -/
theorem zero (hB : 0 ≤ B) : W.IsVacuumCombination c s B 0 :=
  IsBoundedCombination.zero fun _ ↦ hB

/-- The sum of two vacuum combinations is a vacuum combination: the sum of their sizes is a valid
size for it. -/
theorem add (hF : W.IsVacuumCombination c s B F) (hF' : W.IsVacuumCombination c s B' F') :
    W.IsVacuumCombination c s (B + B') (F + F') :=
  IsBoundedCombination.add hF hF'

/-- A finite sum of vacuum combinations is a vacuum combination: the sum of their sizes is a valid
size for it. -/
theorem sum {β : Type*} {t : Finset β} {f : β → W.spaceOfData s} {C : β → ℝ}
    (hf : ∀ j ∈ t, W.IsVacuumCombination c s (C j) (f j)) :
    W.IsVacuumCombination c s (∑ j ∈ t, C j) (∑ j ∈ t, f j) :=
  IsBoundedCombination.sum hf

/-- If all conjugates of {lean}`a` have absolute value at most {lean}`C` and {lean}`F` is a vacuum
combination of size {lean}`B`, then $`C \cdot B` is a valid size for $`a \cdot F`. With $`C = 1`
(for instance {lean}`a` a root of unity) {lean}`B` stays a valid size; applied to
{name}`finHeisenbergOp_integralVacuum`, {lean}`C` is a valid size for
$`a \cdot \varrho_f(x) \operatorname{vac}^\circ`. -/
theorem smul_of_le (hF : W.IsVacuumCombination c s B F) {a : ℂ} {C : ℝ}
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ C) : W.IsVacuumCombination c s (C * B) (a • F) := by
  have h := (IsBoundedCombination.mono hF subset_rfl (Subring.mem_top a) le_rfl).denominator_smul
    (C := C) fun σ ↦ by simpa using ha σ
  rwa [mul_one] at h

/-- The size of a vacuum combination is an upper bound, so it can be raised. -/
theorem mono (hF : W.IsVacuumCombination c s B F) (hB : B ≤ B') :
    W.IsVacuumCombination c s B' F := by
  have h := IsBoundedCombination.mono hF subset_rfl (Subring.mem_top (1 : ℂ)) hB
  rwa [mul_one] at h

/-- *Vacuum combinations lie in the finite part* $`\mathcal{S}_f(V)` of the space of data, whatever
the scale {lean}`c`: each translate
$`\varrho_f(x) \operatorname{vac}^\circ = c^{\#n} \cdot \varrho_f(x) \operatorname{vac}` does. -/
theorem mem_finitePart (hF : W.IsVacuumCombination c s B F) : F ∈ W.finitePart s := by
  simpa using hF.smul_mem (M := (W.finitePart s).restrictScalars (⊤ : Subring ℂ)) fun x _ ↦ by
    simpa only [integralVacuum_def, map_smul, Submodule.restrictScalars_mem] using
      (W.finitePart s).smul_mem _ (W.finHeisenbergOp_vacuum_mem_finitePart s x)

end IsVacuumCombination

end WeilData

end TauCeti
