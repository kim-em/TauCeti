/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Algebra.BigOperators.Expect
public import TauCeti.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Block averages of a process

The empirical mean of a process over a finite selection of coordinates, with its elementary algebra
and preorder bounds. Nothing here involves a measure, the real numbers, or dynamics:
{forward (full := TauCeti.Probability.blockAverage)}`blockAverage` of $`X` and $`k` is defined for
any process $`X : \iota \to \Omega \to E` valued in an additive commutative monoid with a
$`\mathbb{Q}\ge0`-module structure. Its canonical pointwise {attr}`@[simp]` form is the finite
expectation {forward (full := TauCeti.Probability.blockAverage_apply)}`blockAverage_apply`,
alongside {forward (full := TauCeti.Probability.blockAverage_def)}`blockAverage_def`, the
module-valued scaled-sum forms
{forward (full := TauCeti.Probability.blockAverage_eq_smul_sum)}`blockAverage_eq_smul_sum` and
{forward (full := TauCeti.Probability.blockAverage_apply_eq_smul_sum)}`blockAverage_apply_eq_smul_sum`,
the constant-block identity
{forward (full := TauCeti.Probability.blockAverage_apply_of_forall_eq)}`blockAverage_apply_of_forall_eq`,
and the function-level product expansion
{forward (full := TauCeti.Probability.prod_blockAverage_eq_smul_sum)}`prod_blockAverage_eq_smul_sum`.
The general finite-expectation lemmas live in {module}`TauCeti.Algebra.BigOperators.Expect` and
{module}`TauCeti.Algebra.Order.BigOperators.Expect`.

For $`\mathbb{N}`-indexed processes,
{forward (full := TauCeti.Probability.prefixAverage)}`prefixAverage` of $`X` and $`n` averages the
first $`n` coordinates and
{forward (full := TauCeti.Probability.followingAverage)}`followingAverage` of $`X` and $`n` the
$`n` after them, with their defining and pointwise-expectation formulas. The identification with
Mathlib's Birkhoff averages lives in
{module -checked}`TauCeti.Probability.Process.BlockAverage.Birkhoff`.

{forward_lean (ns := TauCeti.Probability)}`fixedStart r` is the fixed-start window in
_moving-selection_ form — a family {lean}`∀ n, Fin (n + 1) → ℕ` rather than a single block — which
is the shape the $`L^2` convergence theorems quantify over. It belongs here because it is a generic
block selection with no disjointness content; the disjoint windows those theorems also accept are
{name (scope := "TauCeti.Probability.Process.DisjointWindow")}`TauCeti.Probability.disjointWindow`
in {module -checked}`TauCeti.Probability.Process.DisjointWindow`.
{forward (full := TauCeti.Probability.fixedStart_injective)}`fixedStart_injective` gives injectivity
at each length and
{forward (full := TauCeti.Probability.fixedStart_eventually_injective)}`fixedStart_eventually_injective`
the eventual form the limit theorems take.

Measurability of these averages lives in
{module -checked}`TauCeti.Probability.Process.BlockAverage.Measurable`, and measurability with
respect to future σ-algebras in {module -checked}`TauCeti.Probability.Process.BlockAverage.Tail`.
Integrability and conditional expectations live in
{module -checked}`TauCeti.Probability.Process.BlockAverage.Measure`. Variance and covariance
identities under contractability live in
{module -checked}`TauCeti.Probability.Exchangeability.L2.BlockAverages` and
{module -checked}`TauCeti.Probability.Exchangeability.L2.LongTailAverages`. Keeping the algebra
separate lets averaging arguments use it without importing measure theory or dynamics.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators

namespace TauCeti

namespace Probability

section BlockAverage

variable {ι Ω E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] {X : ι → Ω → E}

/-- The *block average* of a process {lean}`X` over a finite selection {lean}`k : Fin n → ι`:
the empirical mean {lean}`𝔼 i, X (k i)` of the block $`(X (k i))_i`. -/
def blockAverage (X : ι → Ω → E) {n : ℕ} (k : Fin n → ι) : Ω → E :=
  𝔼 i, X (k i)

/-- A block average is the finite expectation of the selected coordinates. -/
theorem blockAverage_def (X : ι → Ω → E) {n : ℕ} (k : Fin n → ι) :
    blockAverage X k = 𝔼 i, X (k i) := (rfl)

/-- *The pointwise formula for a block average*: at each {lean}`ω` it is the finite expectation
{lean}`𝔼 i, X (k i) ω`. -/
@[simp]
theorem blockAverage_apply {n : ℕ} (k : Fin n → ι) (ω : Ω) :
    blockAverage X k ω = 𝔼 i, X (k i) ω := by
  rw [blockAverage_def, TauCeti.expect_apply]

/-- A block average as a scaled finite sum over any division semiring acting on the codomain. -/
theorem blockAverage_eq_smul_sum (R : Type*) [DivisionSemiring R] [Module R E]
    {n : ℕ} (k : Fin n → ι) :
    blockAverage X k = (n : R)⁻¹ • ∑ i, X (k i) := by
  rw [blockAverage, Finset.expect, Finset.card_univ, Fintype.card_fin]
  exact inv_natCast_smul_eq ℚ≥0 R n _

/-- Pointwise evaluation of a block average as a scaled finite sum over any division semiring
acting on the codomain. -/
theorem blockAverage_apply_eq_smul_sum (R : Type*) [DivisionSemiring R] [Module R E]
    {n : ℕ} (k : Fin n → ι) (ω : Ω) :
    blockAverage X k ω = (n : R)⁻¹ • ∑ i, X (k i) ω := by
  rw [blockAverage_eq_smul_sum R, Pi.smul_apply, Finset.sum_apply]

/-- *A block average of a constant block.* If every coordinate of a nonempty block takes the value
{lean}`c` at {lean}`ω`, then so does the block average: the normalisation $`n^{-1}` cancels the
{lean}`n` terms. -/
theorem blockAverage_apply_of_forall_eq {n : ℕ} (hn : 0 < n) {k : Fin n → ι} {ω : Ω} {c : E}
    (h : ∀ i, X (k i) ω = c) : blockAverage X k ω = c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [blockAverage_apply, Finset.expect_congr rfl fun i _ => h i, Fintype.expect_const]

end BlockAverage

/-- *A product of block averages as a scaled sum of products.* The pointwise product
{lean}`fun ω ↦ ∏ i, blockAverage (Y i) (k i) ω` equals {lean}`(Fintype.card (∀ i, Fin (n i)) : R)⁻¹`
times the sum of {lean}`fun (js : ∀ i, Fin (n i)) ω ↦ ∏ i, Y i (k i (js i)) ω` over all choices
$`js` of type {lean}`∀ i, Fin (n i)` selecting one position from each block; each factor may have
its own block length, with no disjointness requirement. -/
theorem prod_blockAverage_eq_smul_sum (R : Type*) {α ι Ω E : Type*} [Fintype α] [DecidableEq α]
    [DivisionSemiring R] [CommSemiring E] [Module R E] [Module ℚ≥0 E] {n : α → ℕ}
    (Y : α → ι → Ω → E) (k : ∀ i, Fin (n i) → ι) :
    (fun ω => ∏ i, blockAverage (Y i) (k i) ω) =
      (Fintype.card (∀ i, Fin (n i)) : R)⁻¹ •
        ∑ js : ∀ i, Fin (n i), fun ω => ∏ i, Y i (k i (js i)) ω := by
  funext ω
  simp_rw [blockAverage_apply, TauCeti.prod_expect, Finset.expect, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply]
  exact inv_natCast_smul_eq ℚ≥0 R _ _

/-! ## Prefix, following, and fixed-start selections -/

section Selections

variable {Ω E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] {X : ℕ → Ω → E}

/-- The average of the first {lean}`n` coordinates of a $`\mathbb{N}`-indexed process. -/
def prefixAverage (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  blockAverage X fun i : Fin n => i

/-- The average of the {lean}`n` coordinates immediately following the first {lean}`n` coordinates.
-/
def followingAverage (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  blockAverage X fun i : Fin n => n + i

/-- A prefix average is the block average over the selection $`i \mapsto i`. -/
theorem prefixAverage_def (X : ℕ → Ω → E) (n : ℕ) :
    prefixAverage X n = blockAverage X fun i : Fin n => (i : ℕ) := (rfl)

/-- A following-block average is the block average over the selection $`i \mapsto n + i`. -/
theorem followingAverage_def (X : ℕ → Ω → E) (n : ℕ) :
    followingAverage X n = blockAverage X fun i : Fin n => n + (i : ℕ) := (rfl)

/-- *The pointwise formula for a prefix average* as a finite expectation. -/
@[simp]
theorem prefixAverage_apply (n : ℕ) (ω : Ω) :
    prefixAverage X n ω = 𝔼 i : Fin n, X i ω := by
  simp [prefixAverage_def]

/-- *The pointwise formula for a following-block average* as a finite expectation. -/
@[simp]
theorem followingAverage_apply (n : ℕ) (ω : Ω) :
    followingAverage X n ω = 𝔼 i : Fin n, X (n + i) ω := by
  simp [followingAverage_def]

end Selections

/-- The *fixed-start selection*: the window of length $`n + 1` beginning at {lean}`r`. -/
def fixedStart (r : ℕ) : ∀ n : ℕ, Fin (n + 1) → ℕ := fun _ j => r + (j : ℕ)

/-- Pointwise evaluation of the fixed-start selection. -/
@[simp]
theorem fixedStart_apply (r n : ℕ) (j : Fin (n + 1)) : fixedStart r n j = r + (j : ℕ) := (rfl)

/-- The fixed-start selection is injective at each length. -/
theorem fixedStart_injective (r n : ℕ) : Function.Injective (fixedStart r n) :=
  (add_right_injective r).comp Fin.val_injective

/-- The eventual form, as the moving-selection theorems take it. -/
theorem fixedStart_eventually_injective (r : ℕ) :
    ∀ᶠ n in atTop, Function.Injective (fixedStart r n) :=
  Eventually.of_forall (fixedStart_injective r)

/-! ### Order bounds

In any preordered $`\mathbb{Q}\ge0`-module whose addition and nonnegative rational scalar
multiplication are monotone ({name}`IsOrderedAddMonoid` for $`E` and {name}`PosSMulMono` for
$`\mathbb{Q}_{\ge0}` acting on $`E`), pointwise coordinate bounds pass to the block average for
nonempty blocks. For an empty block the average is $`0`, so nonnegativity holds unconditionally
while an upper bound requires $`0 \le c` to cover the empty case. This is pure order algebra — no
measure and no norm is involved, so $`\|\cdot\| \le C` forms are left to
consumers with a normed structure in scope. -/

section Order

variable {ι Ω E : Type*} [AddCommMonoid E] [Preorder E] [IsOrderedAddMonoid E]
  [Module ℚ≥0 E] [PosSMulMono ℚ≥0 E] {X : ι → Ω → E}

/-- A block average of nonnegative coordinates is nonnegative, including for the empty block.
Only the sampled coordinates at the one point {lean}`ω` are constrained. -/
theorem blockAverage_nonneg {n : ℕ} {k : Fin n → ι} {ω : Ω}
    (hX : ∀ i, 0 ≤ X (k i) ω) : 0 ≤ blockAverage X k ω := by
  rw [blockAverage_apply]
  exact TauCeti.expect_nonneg fun i _ => hX i

/-- A nonempty block average of coordinates bounded above by {lean}`c` is at most {lean}`c`. Only
the sampled coordinates at the one point {lean}`ω` are constrained. -/
theorem blockAverage_le {n : ℕ} (hn : 0 < n) {k : Fin n → ι} {ω : Ω} {c : E}
    (hX : ∀ i, X (k i) ω ≤ c) : blockAverage X k ω ≤ c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [blockAverage_apply]
  exact TauCeti.expect_le Finset.univ_nonempty fun i _ => hX i

/-- A block average of coordinates bounded above by a nonnegative bound {lean}`c` is at most
{lean}`c`, including for the empty block (where the average is $`0`). Only the sampled coordinates
at the one point {lean}`ω` are constrained. -/
theorem blockAverage_le_of_nonneg {n : ℕ} {k : Fin n → ι} {ω : Ω} {c : E}
    (hc : 0 ≤ c) (hX : ∀ i, X (k i) ω ≤ c) : blockAverage X k ω ≤ c := by
  rw [blockAverage_apply]
  exact TauCeti.expect_le_of_nonneg hc fun i _ => hX i

end Order

end Probability

end TauCeti
