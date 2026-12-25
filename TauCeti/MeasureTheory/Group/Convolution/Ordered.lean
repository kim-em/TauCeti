/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordered multiplicative convolutions of measure sequences

Iterated multiplicative convolutions of a sequence
$`\sigma : \mathbb{N} \to \operatorname{Measure}(M)` on a measurable monoid $`M`, in ascending and
in descending order of the indices.

## Main definitions

* {forward_lean}`TauCeti.ascConv σ j`: the ascending convolution
  $`\sigma(0) \ast_m \cdots \ast_m \sigma(j - 1)`, built up from $`\operatorname{dirac}(1)` by
  $`\operatorname{ascConv}(\sigma, j + 1) = \operatorname{ascConv}(\sigma, j) \ast_m \sigma(j)`.
* {forward_lean}`TauCeti.descConv σ a i`: the descending convolution of the $`i` terms from
  index $`a` on, the left-nested
  $`((\operatorname{dirac}(1) \ast_m \sigma(a + i - 1)) \ast_m \cdots) \ast_m \sigma(a)`, from the
  recursion
  $`\operatorname{descConv}(\sigma, a, i + 1) = \operatorname{descConv}(\sigma, a + 1, i) \ast_m \sigma(a)`
  ($`\operatorname{dirac}(1)` for $`i = 0`). If {name}`MeasurableMul₂` for $`M` holds and the
  factors are s-finite, then {name (full := MeasureTheory.Measure.mconv)}`mconv` is associative on
  them, and for $`i > 0` this is the product $`\sigma(a + i - 1) \ast_m \cdots \ast_m \sigma(a)` in
  any bracketing.

## Main results

* {forward}`TauCeti.sfinite_ascConv`: ascending convolutions of s-finite measures are s-finite.
* {forward}`TauCeti.sfinite_descConv`: descending convolutions are s-finite, for any $`\sigma`.
* {forward}`TauCeti.ascConv_one`: a single-term ascending convolution is its term, if that term is
  s-finite.
* {forward}`TauCeti.ae_mem_ascConv`: concentration on a measurable submonoid.
* {forward}`TauCeti.mconv_ascConv_comm`: commutation with a measure commuting with each factor.
* {forward}`TauCeti.descConv_one`: a single-term descending convolution is its term, if that term is
  s-finite.
* {forward}`TauCeti.descConv_add`: a descending convolution of $`i + j` terms splits after the first
  $`i` indices, for any $`\sigma`.
* {forward}`TauCeti.descConv_succ'`: a descending convolution gains its next term $`\sigma (a + i)`
  on the left, if $`\sigma (a + i)` is s-finite.
* {forward}`TauCeti.ae_mem_descConv`: concentration on a measurable submonoid.
* {forward}`TauCeti.ae_mem_descConv_of_antitone`: if each factor $`\sigma l` is carried by $`C(l)`,
  for sets $`C(l)` that decrease in $`l` from $`l = a` on, and $`C(a)` is a measurable submonoid,
  then $`\operatorname{descConv}(\sigma, a, i)` is carried by $`C(a)`.

## Provenance

These statements follow the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
[grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures] (the source's counterpart of
{forward}`TauCeti.ascConv`, the source's counterpart of {forward}`TauCeti.descConv`, the source's
counterpart of {forward}`TauCeti.descConv_add`, the source's counterpart of
{forward}`TauCeti.descConv_succ`, the source's counterpart of {forward}`TauCeti.ae_mem_descConv`).
There the measures live on a unitary group and the sets $`C(l)` are its floor groups; here $`M` is
any measurable monoid and $`C` any sequence of sets that decreases from the index $`a` on and whose
term $`C(a)` is a measurable submonoid.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory Pointwise

namespace TauCeti

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- Ascending convolution $`\sigma(0) \ast_m \cdots \ast_m \sigma(j - 1)` of the first $`j` terms
({lean}`dirac 1` at $`0`).
-/
def ascConv (σ : ℕ → Measure M) : ℕ → Measure M
  | 0 => dirac 1
  | j + 1 => ascConv σ j ∗ₘ σ j

/-- The empty ascending convolution is {lean}`dirac 1`. -/
@[simp] theorem ascConv_zero (σ : ℕ → Measure M) : ascConv σ 0 = dirac 1 := (rfl)

/-- A successor ascending convolution appends {lean}`σ j` on the right. -/
@[simp] theorem ascConv_succ (σ : ℕ → Measure M) (j : ℕ) :
    ascConv σ (j + 1) = ascConv σ j ∗ₘ σ j := (rfl)

/-- Ascending convolutions of s-finite measures are s-finite. -/
instance sfinite_ascConv (σ : ℕ → Measure M) [∀ k, SFinite (σ k)] (j : ℕ) :
    SFinite (ascConv σ j) := by fun_induction ascConv <;> infer_instance

/-- Descending convolution of the $`i` terms from index $`a` on: the left-nested convolution
$`((\operatorname{dirac}(1) \ast_m \sigma(a + i - 1)) \ast_m \cdots) \ast_m \sigma(a)`, from the
recursion
$`\operatorname{descConv}(\sigma, a, i + 1) = \operatorname{descConv}(\sigma, a + 1, i) \ast_m \sigma(a)`,
with {lean}`dirac 1` for $`i = 0`. If {lean}`[MeasurableMul₂ M]` holds and the factors are s-finite,
then {name}`mconv` is associative on them, and for $`i > 0` this is the product
$`\sigma(a + i - 1) \ast_m \cdots \ast_m \sigma(a)` in any bracketing. -/
def descConv (σ : ℕ → Measure M) : ℕ → ℕ → Measure M
  | _, 0 => dirac 1
  | a, i + 1 => descConv σ (a + 1) i ∗ₘ σ a

/-- The empty descending convolution is {lean}`dirac 1`. -/
@[simp] theorem descConv_zero (σ : ℕ → Measure M) (a : ℕ) : descConv σ a 0 = dirac 1 := (rfl)

/-- A successor descending convolution from {lean}`a` ends with {lean}`σ a` on the right. -/
@[simp] theorem descConv_succ (σ : ℕ → Measure M) (a i : ℕ) :
    descConv σ a (i + 1) = descConv σ (a + 1) i ∗ₘ σ a := (rfl)

/-- Descending convolutions are s-finite, for any {lean}`σ`: a convolution whose right factor is not
s-finite is zero. -/
instance sfinite_descConv (σ : ℕ → Measure M) (a i : ℕ) : SFinite (descConv σ a i) := by
  induction i generalizing a with
  | zero => rw [descConv_zero]; infer_instance
  | succ i ih =>
    have := ih (a + 1)
    rw [descConv_succ]
    by_cases h : SFinite (σ a)
    · infer_instance
    · rw [mconv_eq_zero_of_not_sfinite_right _ h]; infer_instance

variable [MeasurableMul₂ M]

/-- A single-term ascending convolution is {lean}`σ 0`. -/
theorem ascConv_one (σ : ℕ → Measure M) [SFinite (σ 0)] : ascConv σ 1 = σ 0 := by
  rw [ascConv_succ, ascConv_zero, dirac_one_mconv]

/-- If each factor $`\sigma l` with $`l < j` is a.e. in a measurable set {lean}`C` with $`1 \in C`
and $`C \cdot C \subseteq C`, then {lean}`ascConv σ j` is a.e. in {lean}`C`. -/
theorem ae_mem_ascConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {j : ℕ} (hσ : ∀ l < j, ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂ascConv σ j, x ∈ C := by
  induction j with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ j ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul (ih fun l hl ↦ hσ l (by omega)) (hσ j (by omega))

/-- If an s-finite measure {lean}`ρ` commutes with each factor $`\sigma l` ($`l < j`), then
{lean}`ρ` commutes with {lean}`ascConv σ j`. -/
theorem mconv_ascConv_comm {σ : ℕ → Measure M} {ρ : Measure M} [SFinite ρ] {j : ℕ}
    (hσ : ∀ k < j, SFinite (σ k)) (h : ∀ l < j, ρ ∗ₘ σ l = σ l ∗ₘ ρ) :
    ρ ∗ₘ ascConv σ j = ascConv σ j ∗ₘ ρ := by
  suffices SFinite (ascConv σ j) ∧ ρ ∗ₘ ascConv σ j = ascConv σ j ∗ₘ ρ from this.2
  induction j with
  | zero => exact ⟨by rw [ascConv_zero]; infer_instance,
      by rw [ascConv_zero, mconv_dirac_one, dirac_one_mconv]⟩
  | succ j ih =>
    obtain ⟨h_sf, h_comm⟩ := ih (fun k hk ↦ hσ k (by omega)) (fun l hl ↦ h l (by omega))
    have : SFinite (σ j) := hσ j (by omega)
    exact ⟨by rw [ascConv_succ]; infer_instance, by
      rw [ascConv_succ, ← mconv_assoc, h_comm, mconv_assoc, h j (by omega), ← mconv_assoc]⟩

/-- A single-term descending convolution from {lean}`a` is {lean}`σ a`, if {lean}`σ a` is s-finite.
-/
theorem descConv_one (σ : ℕ → Measure M) (a : ℕ) [SFinite (σ a)] : descConv σ a 1 = σ a := by
  rw [descConv_succ, descConv_zero, dirac_one_mconv]

/-- A descending convolution of $`i + j` terms splits after the first {lean}`i` indices. No
s-finiteness is needed: if some factor $`\sigma l`, $`a \le l < a + i + j`, is not s-finite, both
sides are zero. -/
theorem descConv_add (σ : ℕ → Measure M) (a i j : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add, Nat.add_zero, descConv_zero, mconv_dirac_one]
  | succ i ih =>
    rw [Nat.add_right_comm, descConv_succ, ih, descConv_succ, Nat.add_right_comm a 1 i,
      Nat.add_assoc]
    by_cases h : SFinite (σ a)
    · rw [mconv_assoc]
    · simp only [mconv_eq_zero_of_not_sfinite_right _ h, mconv_zero]

/-- A successor descending convolution from {lean}`a` gains {lean}`σ (a + i)` on the left, if
{lean}`σ (a + i)` is s-finite. -/
theorem descConv_succ' (σ : ℕ → Measure M) (a i : ℕ) [SFinite (σ (a + i))] :
    descConv σ a (i + 1) = σ (a + i) ∗ₘ descConv σ a i := by
  rw [descConv_add, descConv_one]

/-- If each factor $`\sigma l` with $`a \le l < a + i` is a.e. in a measurable set {lean}`C` with
$`1 \in C` and $`C \cdot C \subseteq C`, then {lean}`descConv σ a i` is a.e. in {lean}`C`. -/
theorem ae_mem_descConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {a i : ℕ} (hσ : ∀ l, a ≤ l → l < a + i → ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂descConv σ a i, x ∈ C := by
  induction i generalizing a with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ i ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul (ih fun l hl hl' ↦ hσ l (by omega) (by omega))
      (hσ a le_rfl (by omega))

/-- If each factor $`\sigma l` with $`a \le l < a + i` is a.e. in $`C(l)`, where the $`C(l)`
decrease in $`l` for $`l \ge a` and {lean}`C a` is measurable, contains $`1` and satisfies
{lean}`C a * C a ⊆ C a`, then {lean}`descConv σ a i` is a.e. in {lean}`C a`. -/
theorem ae_mem_descConv_of_antitone {σ : ℕ → Measure M} {C : ℕ → Set M} {a i : ℕ}
    (hC : MeasurableSet (C a)) (h1 : 1 ∈ C a) (hmul : C a * C a ⊆ C a)
    (hanti : AntitoneOn C (Set.Ici a))
    (hσ : ∀ l, a ≤ l → l < a + i → ∀ᵐ x ∂σ l, x ∈ C l) : ∀ᵐ x ∂descConv σ a i, x ∈ C a :=
  ae_mem_descConv hC h1 hmul fun l hl hl' ↦
    (hσ l hl hl').mono fun _ hx ↦ hanti Set.self_mem_Ici (Set.mem_Ici.2 hl) hl hx

end TauCeti
