/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Combinatorics.Young.OfRowLens
import scripts.DocRoles

set_option doc.verso true

/-!
# Dominant weights for the general linear group

The irreducible rational representations of $`\operatorname{GL} n` are indexed by the weakly
decreasing integer sequences $`\lambda_1 \ge \cdots \ge \lambda_n`, the *dominant weights* of the
diagonal torus. This file builds that index type and its dictionary with Young diagrams, before any
representation is attached to a weight: the combinatorics is exactly the bookkeeping that separates
the _polynomial_ representations from the general _rational_ ones.

Two facts organize the file. First, the dominant weights with nonnegative entries — the
{forward}`TauCeti.DominantWeight.IsPolynomial` ones — are precisely the Young diagrams with at most
$`n` rows, an equivalence {forward}`TauCeti.shapeEquivPolynomialWeight`. Second, every dominant
weight is a *determinant twist* of a polynomial one: writing $`m = \lambda_n` for its last entry
({forward}`TauCeti.DominantWeight.detShift`) and subtracting it leaves a weight with nonnegative
entries whose own last entry vanishes, so its Young diagram
{forward}`TauCeti.DominantWeight.detShiftShape` has at most $`n - 1` rows, and $`\lambda` is
recovered from that diagram by shifting back by $`m`. The vanishing last entry is what makes the
pair $`(m, \mu)` unique: without the row bound the same $`\lambda` is $`\mu + m\cdot(1, \ldots, 1)`
for many pairs. Downstream this is the statement that a rational irreducible is $`\det^m` tensored
with a polynomial one.

A third fact ties the weights to the symmetric group acting on $`\mathbb{Z}^n` by permuting
coordinates: every orbit of that action contains exactly one dominant weight
({forward}`TauCeti.existsUnique_dominantWeight`), the weakly decreasing rearrangement
{forward}`TauCeti.dominantWeightOf` of any of its members. So a dominant weight is the canonical
representative of its orbit; that these representatives index the irreducibles of
$`\operatorname{GL} n` is the highest-weight classification, which is not proved here.

The last entry $`\lambda_n` is read through the dedicated accessor
{forward}`TauCeti.DominantWeight.detShift`, which is $`0` for $`n = 0`, so that the empty weight
needs no special casing at the use sites. Being an accessor rather than a shift, it is compatible
with {forward}`TauCeti.DominantWeight.shift` only for a nonempty weight
({forward}`TauCeti.DominantWeight.detShift_shift`).

## Main definitions

* {forward}`TauCeti.DominantWeight`: the weakly decreasing sequences {forward_lean}`Fin n → ℤ`,
  forming an additive commutative monoid under pointwise addition.
* {forward}`TauCeti.DominantWeight.shift`: translating a weight by an integer multiple of
  $`(1, \ldots, 1)`.
* {forward}`TauCeti.DominantWeight.rhoShift` and {forward}`TauCeti.DominantWeight.ofRhoShift`:
  subtracting the staircase to obtain a strictly decreasing row, and recovering the weight from such
  a row.
* {forward}`TauCeti.DominantWeight.dual`: the contragredient weight
  $`\lambda^*_i = -\lambda_{n-1-i}`.
* {forward}`TauCeti.DominantWeight.Dominates`: the $`\operatorname{GL} n` dominance partial-sum
  order ($`\mu` dominates $`\nu` when {name}`TauCeti.Dominates` holds of the underlying sequences
  of $`\nu` and $`\mu`, i.e., they have the same total degree and every leading partial sum of
  $`\nu` is at most that of $`\mu`).
* {forward}`TauCeti.DominantWeight.detShift`: the last entry $`\lambda_n`, the determinant-twist
  exponent.
* {forward}`TauCeti.DominantWeight.IsPolynomial`: having nonnegative entries.
* {forward}`TauCeti.IsEvenOrthogonalDominant`: the dominance condition
  $`\lambda_1 \ge \cdots \ge \lambda_{n-1} \ge |\lambda_n|` for weights of
  $`\operatorname{SO}_{2n}`, satisfied by every polynomial dominant weight
  ({forward}`TauCeti.DominantWeight.isEvenOrthogonalDominant_of_isPolynomial`).
* {forward}`TauCeti.DominantWeight.shape` and {forward}`TauCeti.weightOfShape`: the two directions
  of the dictionary between weights and Young diagrams.
* {forward}`TauCeti.DominantWeight.detShiftShape`: the Young diagram of the polynomial part
  $`\lambda - \lambda_n`.
* {forward}`TauCeti.dominantSort` and {forward}`TauCeti.dominantWeightOf`: the permutation sorting
  an arbitrary weight into weakly decreasing order, and the dominant weight it produces.

## Main results

* {forward}`TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift`: a weight is polynomial as
  soon as its last entry is nonnegative.
* {forward}`TauCeti.shapeEquivPolynomialWeight`: the Young diagrams with at most $`n` rows are the
  polynomial dominant weights of $`\operatorname{GL} n`.
* {forward}`TauCeti.DominantWeight.shift_weightOfShape_detShiftShape`: the determinant twist
  $`\lambda = \mu + \lambda_n\cdot(1, \ldots, 1)` with
  $`\mu = \operatorname{detShiftShape}(\lambda)`, together with
  {forward}`TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred`, which bounds $`\mu` by
  $`n - 1` rows.
* {forward}`TauCeti.DominantWeight.eq_detShift_and_eq_detShiftShape`: that decomposition is the only
  one whose diagram has at most $`n - 1` rows.
* {forward}`TauCeti.DominantWeight.detShiftShape_eq_detShiftShape_iff`: the polynomial part is a
  complete invariant of a weight modulo the constant weights, and
  {forward}`TauCeti.DominantWeight.detShiftShape_weightOfShape` shows every diagram with at most
  $`n - 1` rows occurs as one.
* {forward}`TauCeti.DominantWeight.antitone_add_iff_of_zero_le_le_one`: adding a $`0`/$`1` vector to
  a dominant weight gives a dominant weight exactly when the vector decreases weakly along each
  block of equal coordinates.
* {forward}`TauCeti.existsUnique_dominantWeight`: each orbit of the symmetric group permuting the
  coordinates of $`\mathbb{Z}^n` contains exactly one dominant weight.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

namespace TauCeti

/-- A *dominant weight* for $`\operatorname{GL} n`: a weakly decreasing sequence
$`\lambda_1 \ge \cdots \ge \lambda_n` of integers. These index the irreducible rational
representations of $`\operatorname{GL} n`; the ones with nonnegative entries
({forward}`TauCeti.DominantWeight.IsPolynomial`) index the polynomial ones.
-/
abbrev DominantWeight (n : ℕ) : Type := {l : Fin n → ℤ // Antitone l}

namespace DominantWeight

variable {n : ℕ}

theorem antitone (l : DominantWeight n) : Antitone l.val := l.property

/-- *Dominance criterion for vertical strips*: adding a $`0`/$`1` vector {lean}`ε` to a dominant
weight $`\lambda` gives a dominant weight exactly when {lean}`ε` decreases weakly along each block
of equal coordinates of $`\lambda`. -/
theorem antitone_add_iff_of_zero_le_le_one (lam : DominantWeight n) {ε : Fin n → ℤ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) :
    Antitone (lam.val + ε) ↔ ∀ ⦃i j : Fin n⦄, i ≤ j → lam.val i = lam.val j → ε j ≤ ε i := by
  refine ⟨fun h i j hij heq => ?_, fun h i j hij => ?_⟩
  · have := h hij
    simp only [Pi.add_apply] at this
    omega
  · have := lam.antitone hij
    have := hε i
    have := hε j
    simp only [Pi.add_apply]
    by_cases heq : lam.val j = lam.val i
    · have := h hij heq.symm
      omega
    · omega

/-- Translating a dominant weight by $`m\cdot(1, \ldots, 1)`. On representations this is tensoring
with the {lean}`m`-th power of the determinant. -/
@[expose]
def shift (l : DominantWeight n) (m : ℤ) : DominantWeight n :=
  ⟨fun i => l.val i + m, fun _ _ h => by simpa using l.antitone h⟩

@[simp]
theorem shift_apply (l : DominantWeight n) (m : ℤ) (i : Fin n) : (l.shift m).val i = l.val i + m :=
  rfl

@[simp]
theorem shift_zero (l : DominantWeight n) : l.shift 0 = l := by
  ext i; simp

@[simp]
theorem shift_shift (l : DominantWeight n) (m m' : ℤ) :
    (l.shift m).shift m' = l.shift (m + m') := by
  ext i; simp [add_assoc]

/-- Prefix sums of a shifted dominant weight {lean}`l.shift a` up to length $`j \le n` shift by
$`j \cdot a`. -/
theorem prefixSum_shift (l : DominantWeight n) (a : ℤ) {j : ℕ} (hj : j ≤ n) :
    prefixSum j (l.shift a).val = prefixSum j l.val + (j : ℤ) * a := by
  rw [prefixSum_eq_sum_castLE hj, prefixSum_eq_sum_castLE hj]
  simp [Finset.sum_add_distrib]

/-- The sequence $`\lambda_i - i` attached to a dominant weight $`\lambda`. It is the classical
$`\lambda + \rho` up to the constant {lean}`n`: the traditional normalization is
$`\lambda_i + n - i` and has the same differences. -/
def rhoShift (l : DominantWeight n) (i : Fin n) : ℤ := l.val i - i

/-- The defining equation of {name}`TauCeti.DominantWeight.rhoShift`, its pointwise normal form. -/
@[simp]
theorem rhoShift_apply (l : DominantWeight n) (i : Fin n) : l.rhoShift i = l.val i - i := by
  simp only [rhoShift]

/-- Subtracting the staircase turns the weak decrease of a dominant weight into strict decrease. -/
theorem rhoShift_strictAnti (l : DominantWeight n) : StrictAnti l.rhoShift := by
  intro i j hij
  have h : l.val j ≤ l.val i := l.antitone hij.le
  have : (i : ℤ) < j := by exact_mod_cast hij
  simp only [rhoShift_apply]
  omega

/-- The differences of {name}`TauCeti.DominantWeight.rhoShift` are the factors of the Weyl dimension
formula. -/
theorem rhoShift_sub_rhoShift (l : DominantWeight n) (i j : Fin n) :
    l.rhoShift i - l.rhoShift j = l.val i - l.val j + ((j : ℤ) - i) := by
  simp only [rhoShift_apply]
  omega

/-- The determinant twist $`\lambda \mapsto \lambda + m\cdot(1, \ldots, 1)` shifts
{name}`TauCeti.DominantWeight.rhoShift` by {lean}`m`. Not a {tactic}`simp` lemma:
{name}`TauCeti.DominantWeight.rhoShift_apply` already rewrites its left-hand side. -/
theorem rhoShift_shift_apply (l : DominantWeight n) (m : ℤ) (i : Fin n) :
    (l.shift m).rhoShift i = l.rhoShift i + m := by
  simp only [rhoShift_apply, shift_apply]
  omega

/-- Recover a dominant weight from its strictly decreasing rho-shifted row. -/
def ofRhoShift (l : Fin n → ℤ) (hl : StrictAnti l) : DominantWeight n where
  val i := l i + i
  property := by
    cases n with
    | zero => exact fun i ↦ i.elim0
    | succ n =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have h := hl (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
      omega

/-- The recovered dominant weight adds the index to each entry. -/
@[simp] theorem ofRhoShift_val (l : Fin n → ℤ) (hl : StrictAnti l) (i : Fin n) :
    (ofRhoShift l hl).val i = l i + i := (rfl)

/-- The recovered dominant weight has the prescribed shifted coordinates. -/
@[simp] theorem rhoShift_ofRhoShift (l : Fin n → ℤ) (hl : StrictAnti l) :
    (ofRhoShift l hl).rhoShift = l := by
  funext i
  simp

/-- Recovering a dominant weight from its shifted coordinates returns that weight. -/
@[simp] theorem ofRhoShift_rhoShift (l : DominantWeight n) :
    ofRhoShift l.rhoShift l.rhoShift_strictAnti = l := by
  ext i
  simp

/-- The *contragredient* (or *dual*) dominant weight $`\lambda^*_i = -\lambda_{n-1-i}`: negating and
reversing an antitone integer sequence keeps it antitone. On representations this is passing to the
dual module. -/
def dual (l : DominantWeight n) : DominantWeight n :=
  ⟨fun i => -l.val i.rev, fun _ _ h => Int.neg_le_neg (l.antitone (Fin.rev_le_rev.mpr h))⟩

@[simp] theorem dual_apply (l : DominantWeight n) (i : Fin n) : l.dual.val i = -l.val i.rev := (rfl)

/-- Contragredient duality is an involution on dominant weights. -/
@[simp] theorem dual_dual (l : DominantWeight n) : l.dual.dual = l := by ext i; simp

theorem dual_involutive : Function.Involutive (dual (n := n)) := dual_dual
theorem dual_injective : Function.Injective (dual (n := n)) := dual_involutive.injective

@[simp] theorem dual_shift (l : DominantWeight n) (m : ℤ) :
    (l.shift m).dual = l.dual.shift (-m) := by ext i; simp [neg_add_rev, add_comm]

/-- The entries of $`\lambda^*` sum to the negative of the entries of $`\lambda`. -/
theorem sum_dual (l : DominantWeight n) : (∑ i, l.dual.val i) = -∑ i, l.val i := by
  rw [← Finset.sum_neg_distrib]; exact Equiv.sum_comp Fin.revPerm fun i => -l.val i

instance : Zero (DominantWeight n) := ⟨⟨0, fun _ _ _ => le_rfl⟩⟩
instance : Add (DominantWeight n) :=
  ⟨fun l₁ l₂ => ⟨l₁.val + l₂.val, fun _ _ h => Int.add_le_add (l₁.antitone h) (l₂.antitone h)⟩⟩
instance : SMul ℕ (DominantWeight n) :=
  ⟨fun k l => ⟨k • l.val, fun _ _ h => nsmul_le_nsmul_right (l.antitone h) k⟩⟩
@[simp] theorem coe_zero : ((0 : DominantWeight n) : Fin n → ℤ) = 0 := (rfl)
@[simp] theorem coe_add (l₁ l₂ : DominantWeight n) :
    ((l₁ + l₂ : DominantWeight n) : Fin n → ℤ) = l₁.val + l₂.val := (rfl)
@[simp] theorem coe_nsmul (k : ℕ) (l : DominantWeight n) :
    ((k • l : DominantWeight n) : Fin n → ℤ) = k • l.val := (rfl)

instance : AddCommMonoid (DominantWeight n) :=
  Subtype.coe_injective.addCommMonoid Subtype.val coe_zero coe_add fun _ _ => coe_nsmul _ _

theorem zero_apply (i : Fin n) : (0 : DominantWeight n).val i = 0 := (rfl)
theorem add_apply (l₁ l₂ : DominantWeight n) (i : Fin n) :
    (l₁ + l₂).val i = l₁.val i + l₂.val i := (rfl)
theorem nsmul_apply (k : ℕ) (l : DominantWeight n) (i : Fin n) :
    (k • l).val i = k • l.val i := (rfl)
@[simp] theorem dual_zero : (0 : DominantWeight n).dual = 0 := by ext i; simp
@[simp] theorem dual_add (l₁ l₂ : DominantWeight n) : (l₁ + l₂).dual = l₁.dual + l₂.dual := by
  ext i; simp [neg_add_rev, add_comm]

/-- A dominant weight {lean}`μ` *dominates* {lean}`ν` ($`\nu \le \mu` in the $`\operatorname{GL} n`
dominance order) when {lean}`μ` and {lean}`ν` have the same total sum and every leading partial sum
of {lean}`ν` is at most that of {lean}`μ`. Since dominant weights are antitone while
{name}`TauCeti.Dominates` is oriented so the dominated vector has larger leading partial sums, this
is {lean}`TauCeti.Dominates ν.1 μ.1`. -/
def Dominates (μ ν : DominantWeight n) : Prop :=
  TauCeti.Dominates ν.val μ.val

/-- Unfold {name}`DominantWeight.Dominates` to {name}`TauCeti.Dominates` on the underlying sequences
(with arguments reversed). -/
theorem dominates_def {μ ν : DominantWeight n} :
    μ.Dominates ν ↔ TauCeti.Dominates ν.val μ.val := Iff.rfl

/-- Leading partial sums stabilize at index {lean}`n`, so {name}`Dominates` only needs to test
$`k` in {lean}`Fin (n + 1)` and is decidable. -/
theorem dominates_iff_forall_fin {μ ν : DominantWeight n} :
    μ.Dominates ν ↔ (∑ i, ν.val i) = (∑ i, μ.val i) ∧ ∀ k : Fin (n + 1),
      (∑ i : Fin n with i.val < k.val, ν.val i) ≤ ∑ i : Fin n with i.val < k.val, μ.val i := by
  rw [dominates_def, TauCeti.dominates_def, eq_comm]
  refine Iff.and Iff.rfl ⟨fun h k => ?_, fun h k hk => ?_⟩
  · simpa only [← prefixSum_eq_sum_castLE (Nat.lt_succ_iff.mp k.isLt), prefixSum_def] using
      h k.val (Nat.lt_succ_iff.mp k.isLt)
  · simpa only [← prefixSum_eq_sum_castLE hk, prefixSum_def] using h ⟨k, Nat.lt_succ_of_le hk⟩

/-- Partial-sum characterization of {name}`Dominates` over all filtered prefixes
{forward_lean}`{i : Fin n | i.val < k}`. -/
theorem dominates_iff {μ ν : DominantWeight n} :
    μ.Dominates ν ↔ (∑ i, ν.val i) = (∑ i, μ.val i) ∧
      ∀ k : ℕ, (∑ i : Fin n with i.val < k, ν.val i) ≤ ∑ i : Fin n with i.val < k, μ.val i := by
  simp only [dominates_def, TauCeti.dominates_iff_forall_prefixSum_le, prefixSum_def, eq_comm]

instance (μ ν : DominantWeight n) : Decidable (μ.Dominates ν) :=
  decidable_of_iff _ dominates_iff_forall_fin.symm

/-- Every dominant weight dominates itself. -/
@[simp, refl] theorem dominates_refl (μ : DominantWeight n) : μ.Dominates μ :=
  TauCeti.Dominates.refl μ.val

/-- Dominance on dominant weights is transitive. -/
@[trans] theorem Dominates.trans {μ ν ξ : DominantWeight n}
    (hμν : μ.Dominates ν) (hνξ : ν.Dominates ξ) : μ.Dominates ξ :=
  TauCeti.Dominates.trans hνξ hμν

/-- Dominance on dominant weights is antisymmetric. -/
theorem Dominates.antisymm {μ ν : DominantWeight n} (hμν : μ.Dominates ν) (hνμ : ν.Dominates μ) :
    μ = ν :=
  Subtype.ext (TauCeti.Dominates.antisymm hνμ hμν)

/-- The *determinant-twist exponent* of a dominant weight: its last entry $`\lambda_n`, and $`0` for
the empty weight. -/
@[expose]
def detShift : {n : ℕ} → DominantWeight n → ℤ
  | 0, _ => 0
  | _ + 1, l => l.val (Fin.last _)

@[simp]
theorem detShift_eq_zero_of_isEmpty (l : DominantWeight 0) : l.detShift = 0 := rfl

@[simp]
theorem detShift_succ (l : DominantWeight (n + 1)) : l.detShift = l.val (Fin.last n) := rfl

/-- The determinant-twist exponent of the zero dominant weight is $`0`. -/
@[simp]
theorem detShift_zero : (0 : DominantWeight n).detShift = 0 := by cases n <;> rfl

/-- The determinant-twist exponent is the smallest entry of a dominant weight. -/
theorem detShift_le (l : DominantWeight n) (i : Fin n) : l.detShift ≤ l.val i := by
  match n, l, i with
  | 0, _, i => exact i.elim0
  | _ + 1, l, i => exact l.antitone (Fin.le_last i)

/-- Shifting a nonempty dominant weight shifts its last entry.  The hypothesis is not decoration:
for $`n = 0` the accessor is $`0` by convention and the identity fails. -/
@[simp]
theorem detShift_shift (l : DominantWeight (n + 1)) (m : ℤ) :
    (l.shift m).detShift = l.detShift + m := by
  simp

/-- A dominant weight is *polynomial* when all its entries are nonnegative.  These are the
weights of the representations occurring in tensor powers of the standard representation, as
opposed to the general rational ones, which need a negative power of the determinant. -/
def IsPolynomial (l : DominantWeight n) : Prop := ∀ i, 0 ≤ l.val i

/-- Unfold {name}`IsPolynomial` to its entrywise nonnegativity condition. -/
theorem isPolynomial_def (l : DominantWeight n) : l.IsPolynomial ↔ ∀ i, 0 ≤ l.val i := Iff.rfl

/-- The zero dominant weight is polynomial. -/
@[simp]
theorem isPolynomial_zero : (0 : DominantWeight n).IsPolynomial := fun _ => le_rfl

/-- Since a dominant weight decreases, only its last entry has to be tested for polynomiality. This
is not a {tactic}`simp` lemma: rewriting {name}`IsPolynomial` away would put the {tactic}`simp`
lemmas whose statement or hypothesis mentions it — {forward}`TauCeti.isPolynomial_weightOfShape` and
{forward}`TauCeti.weightOfShape_shape` — out of {tactic}`simp` normal form. -/
theorem isPolynomial_iff_zero_le_detShift (l : DominantWeight n) :
    l.IsPolynomial ↔ 0 ≤ l.detShift := by
  refine ⟨fun h => ?_, fun h i => h.trans (l.detShift_le i)⟩
  match n, l, h with
  | 0, _, _ => simp
  | _ + 1, _, h => exact h _

/-- Shifting a dominant weight down by at most its last entry keeps it polynomial. -/
theorem isPolynomial_shift_neg_of_le_detShift {l : DominantWeight n} {c : ℤ}
    (hc : c ≤ l.detShift) : (l.shift (-c)).IsPolynomial := fun i => by
  have h := l.detShift_le i
  simp only [shift_apply]
  omega

/-- Shifting a nonempty dominant weight down by {lean}`c` yields a polynomial weight exactly when
{lean}`c ≤ l.detShift`. The hypothesis $`n + 1` is not decoration: for $`n = 0`,
{name}`IsPolynomial` holds vacuously while {lean}`l.detShift = 0`. -/
theorem isPolynomial_shift_neg_iff_le_detShift {l : DominantWeight (n + 1)} {c : ℤ} :
    (l.shift (-c)).IsPolynomial ↔ c ≤ l.detShift := by
  rw [isPolynomial_iff_zero_le_detShift, detShift_shift]
  omega

/-- Subtracting its last entry makes any dominant weight polynomial. -/
theorem isPolynomial_shift_neg_detShift (l : DominantWeight n) :
    (l.shift (-l.detShift)).IsPolynomial :=
  isPolynomial_shift_neg_of_le_detShift le_rfl

/-- The entries of a dominant weight, truncated to $`\mathbb{N}`, are still weakly decreasing. -/
theorem toNat_antitone (l : DominantWeight n) : Antitone fun i => (l.val i).toNat :=
  fun _ _ h => Int.toNat_le_toNat (l.antitone h)

/-- The Young diagram of a dominant weight: its $`i`-th row has length $`\lambda_i`. Negative
entries are truncated to $`0`, so this reads off the intended diagram exactly on the polynomial
weights, where {forward}`TauCeti.DominantWeight.natCast_rowLen_shape` recovers the entries. -/
def shape (l : DominantWeight n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i => (l.val i).toNat) l.toNat_antitone

@[simp]
theorem rowLen_shape (l : DominantWeight n) (i : Fin n) : l.shape.rowLen i = (l.val i).toNat :=
  YoungDiagram.rowLen_ofRowLensFin _ _ i

@[simp]
theorem rowLen_shape_eq_zero_of_le (l : DominantWeight n) {i : ℕ} (hi : n ≤ i) :
    l.shape.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

@[simp]
theorem colLen_zero_shape_le (l : DominantWeight n) : l.shape.colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- On a polynomial weight the row lengths of its Young diagram are the entries themselves. -/
theorem natCast_rowLen_shape {l : DominantWeight n} (hl : l.IsPolynomial) (i : Fin n) :
    (l.shape.rowLen i : ℤ) = l.val i := by
  rw [rowLen_shape, Int.toNat_of_nonneg (hl i)]

/-- The Young diagram of a polynomial weight has $`\sum \lambda_i` cells. -/
theorem natCast_card_shape {l : DominantWeight n} (hl : l.IsPolynomial) :
    (l.shape.card : ℤ) = ∑ i, l.val i := by
  have hcard : l.shape.card = ∑ i, (l.val i).toNat := YoungDiagram.card_ofRowLensFin _ _
  rw [hcard]
  push_cast
  exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hl i)

end DominantWeight

/-! ### Dominant weights of the even special orthogonal groups -/

/-- $`\lambda` in {lean}`Fin n → ℤ` is a dominant weight of $`\operatorname{SO}_{2n}` when
$`|\lambda_j| \le \lambda_i` for $`i < j`, that is (for $`n \ge 2`)
$`\lambda_1 \ge \cdots \ge \lambda_{n-1} \ge |\lambda_n|`. -/
def IsEvenOrthogonalDominant {n : ℕ} (l : Fin n → ℤ) : Prop :=
  ∀ ⦃i j⦄, i < j → |l j| ≤ l i

/-- Unfold {name}`IsEvenOrthogonalDominant` to its defining inequalities. -/
theorem isEvenOrthogonalDominant_def {n : ℕ} (l : Fin n → ℤ) :
    IsEvenOrthogonalDominant l ↔ ∀ ⦃i j⦄, i < j → |l j| ≤ l i :=
  Iff.rfl

/-- For a dominant weight $`\lambda` of $`\operatorname{SO}_{2n}`, the absolute values
$`|\lambda_i|` decrease. -/
theorem IsEvenOrthogonalDominant.antitone_abs {n : ℕ} {l : Fin n → ℤ}
    (hl : IsEvenOrthogonalDominant l) : Antitone fun i => |l i| := fun i j hij => by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact ((isEvenOrthogonalDominant_def l).1 hl hij).trans (le_abs_self _)

/-- The entries of a polynomial dominant weight of $`\operatorname{GL}_n` decrease in absolute
value, so it is a dominant weight of $`\operatorname{SO}_{2n}`. -/
theorem DominantWeight.isEvenOrthogonalDominant_of_isPolynomial {n : ℕ} (l : DominantWeight n)
    (hl : l.IsPolynomial) : IsEvenOrthogonalDominant l.val :=
  (isEvenOrthogonalDominant_def _).2 fun i j hij => by
    rw [abs_of_nonneg (l.isPolynomial_def.1 hl j)]
    exact l.antitone hij.le

/-- The dominant weight read off the first {lean}`n` row lengths of a Young diagram. It is the
weight intended by {lean}`μ` exactly when {lean}`μ` has at most {lean}`n` rows; a taller diagram is
silently truncated. -/
@[expose]
def weightOfShape (n : ℕ) (μ : YoungDiagram) : DominantWeight n :=
  ⟨fun i => (μ.rowLen i : ℤ), fun _ _ h => Int.ofNat_le.mpr (μ.rowLen_anti _ _ h)⟩

@[simp]
theorem weightOfShape_apply (n : ℕ) (μ : YoungDiagram) (i : Fin n) :
    (weightOfShape n μ).val i = (μ.rowLen i : ℤ) :=
  rfl

/-- The dominant weight of the empty Young diagram is zero. -/
@[simp]
theorem weightOfShape_bot (n : ℕ) : weightOfShape n ⊥ = 0 := by ext i; simp

@[simp]
theorem isPolynomial_weightOfShape (n : ℕ) (μ : YoungDiagram) :
    (weightOfShape n μ).IsPolynomial := fun _ => Int.natCast_nonneg _

@[simp]
theorem shape_weightOfShape {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (weightOfShape n μ).shape = μ := by
  rw [DominantWeight.shape]
  simp only [weightOfShape_apply, Int.toNat_natCast]
  exact YoungDiagram.ofRowLensFin_rowLen μ hμ

/-- The Young diagram of the zero dominant weight is empty. -/
@[simp]
theorem DominantWeight.shape_zero {n : ℕ} : (0 : DominantWeight n).shape = ⊥ :=
  weightOfShape_bot n ▸ shape_weightOfShape (by simp)

@[simp]
theorem weightOfShape_shape {n : ℕ} {l : DominantWeight n} (hl : l.IsPolynomial) :
    weightOfShape n l.shape = l := by
  ext i
  rw [weightOfShape_apply, DominantWeight.natCast_rowLen_shape hl]

/-- *The polynomial weights are the bounded shapes*: the Young diagrams with at most {lean}`n` rows
are exactly the dominant weights of $`\operatorname{GL} n` with nonnegative entries. -/
@[expose]
def shapeEquivPolynomialWeight (n : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ n} ≃ {l : DominantWeight n // l.IsPolynomial} where
  toFun μ := ⟨weightOfShape n μ.val, isPolynomial_weightOfShape n μ.val⟩
  invFun l := ⟨l.val.shape, DominantWeight.colLen_zero_shape_le l.val⟩
  left_inv μ := Subtype.ext (shape_weightOfShape μ.property)
  right_inv l := Subtype.ext (weightOfShape_shape l.property)

@[simp]
theorem shapeEquivPolynomialWeight_apply_coe (n : ℕ) (μ : {μ : YoungDiagram // μ.colLen 0 ≤ n}) :
    (shapeEquivPolynomialWeight n μ).val = weightOfShape n μ.val :=
  rfl

@[simp]
theorem shapeEquivPolynomialWeight_symm_apply_coe (n : ℕ)
    (l : {l : DominantWeight n // l.IsPolynomial}) :
    ((shapeEquivPolynomialWeight n).symm l).val = l.val.shape :=
  rfl

namespace DominantWeight

variable {n : ℕ}

/-- The Young diagram of the *polynomial part* $`\lambda - \lambda_n` of a dominant weight: its
$`i`-th row has length $`\lambda_i - \lambda_n`. Together with
{name}`TauCeti.DominantWeight.detShift` it presents $`\lambda` as a determinant twist of a
polynomial weight. -/
def detShiftShape (l : DominantWeight n) : YoungDiagram := (l.shift (-l.detShift)).shape

/-- The polynomial part of the zero dominant weight is the empty diagram. -/
@[simp]
theorem detShiftShape_zero : (0 : DominantWeight n).detShiftShape = ⊥ := by simp [detShiftShape]

@[simp]
theorem rowLen_detShiftShape (l : DominantWeight n) (i : Fin n) :
    l.detShiftShape.rowLen i = (l.val i - l.detShift).toNat := by
  rw [detShiftShape, rowLen_shape, shift_apply, ← sub_eq_add_neg]

@[simp]
theorem rowLen_detShiftShape_eq_zero_of_le (l : DominantWeight n) {i : ℕ} (hi : n ≤ i) :
    l.detShiftShape.rowLen i = 0 :=
  rowLen_shape_eq_zero_of_le _ hi

/-- The polynomial part of a dominant weight recovers it after shifting back by $`\lambda_n`. -/
theorem natCast_rowLen_detShiftShape_add_detShift (l : DominantWeight n) (i : Fin n) :
    (l.detShiftShape.rowLen i : ℤ) + l.detShift = l.val i := by
  have h := l.detShift_le i
  rw [rowLen_detShiftShape]
  omega

/-- The weight of the polynomial part of $`\lambda` is $`\lambda` itself, shifted down by
$`\lambda_n`. -/
@[simp]
theorem weightOfShape_detShiftShape (l : DominantWeight n) :
    weightOfShape n l.detShiftShape = l.shift (-l.detShift) :=
  weightOfShape_shape (isPolynomial_shift_neg_detShift l)

/-- *The determinant twist*: every dominant weight is the weight of a Young diagram, shifted by
its last entry. -/
theorem shift_weightOfShape_detShiftShape (l : DominantWeight n) :
    (weightOfShape n l.detShiftShape).shift l.detShift = l := by
  rw [weightOfShape_detShiftShape, shift_shift, neg_add_cancel, shift_zero]

/-- The polynomial part of a dominant weight for $`\operatorname{GL} n` has at most $`n - 1` rows:
its last entry is $`\lambda_n - \lambda_n = 0` when there is one, and the empty weight has the empty
diagram. This is the row bound that makes the determinant twist unique. -/
theorem colLen_zero_detShiftShape_le_pred (l : DominantWeight n) :
    l.detShiftShape.colLen 0 ≤ n - 1 := by
  cases n with
  | zero => exact colLen_zero_shape_le _
  | succ n =>
    have hzero : l.detShiftShape.rowLen n = (l.val (Fin.last n) - l.detShift).toNat :=
      rowLen_detShiftShape l (Fin.last n)
    rw [detShift_succ, sub_self, Int.toNat_zero] at hzero
    rw [Nat.add_sub_cancel]
    exact YoungDiagram.rowLen_eq_zero_iff.mp hzero

/-- The polynomial part of a dominant weight for $`\operatorname{GL} n` has at most {lean}`n` rows,
the bound in the form consumed by the dictionary between weights and Young diagrams. -/
theorem colLen_zero_detShiftShape_le (l : DominantWeight n) : l.detShiftShape.colLen 0 ≤ n :=
  (colLen_zero_detShiftShape_le_pred l).trans (Nat.sub_le n 1)

/-- *Shifting does not move the polynomial part*: $`\lambda` and $`\lambda + m\cdot(1, \ldots, 1)`
have the same Young diagram, because the shift moves the last entry by {lean}`m` as well and is then
subtracted off again. So the polynomial part only depends on the class of $`\lambda` modulo the
constant weights. -/
@[simp]
theorem detShiftShape_shift (l : DominantWeight n) (m : ℤ) :
    (l.shift m).detShiftShape = l.detShiftShape := by
  match n, l with
  | 0, l =>
    rw [detShiftShape, detShiftShape]
    congr 1
    ext i
    exact i.elim0
  | n + 1, l =>
    have hm : m + -(l.detShift + m) = -l.detShift := by omega
    rw [detShiftShape, detShiftShape, detShift_shift, shift_shift, hm]

/-- The polynomial part of the weight of a Young diagram with at most $`n - 1` rows is that diagram
again: such a weight has vanishing last entry, so nothing is subtracted.  Together with
{name}`TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred` this makes the polynomial part a
surjection onto the Young diagrams with at most $`n - 1` rows. -/
@[simp]
theorem detShiftShape_weightOfShape {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n - 1) :
    (weightOfShape n μ).detShiftShape = μ := by
  have hdet : (weightOfShape n μ).detShift = 0 := by
    match n, hμ with
    | 0, _ => rfl
    | n + 1, hμ =>
      have hμ' : μ.colLen 0 ≤ n := by simpa using hμ
      rw [detShift_succ, weightOfShape_apply, Fin.val_last,
        YoungDiagram.rowLen_eq_zero_iff.mpr hμ', Nat.cast_zero]
  rw [detShiftShape, hdet, neg_zero, shift_zero,
    shape_weightOfShape (hμ.trans (Nat.sub_le n 1))]

/-- *The polynomial part is a complete invariant of a weight modulo the constant weights*: two
dominant weights have the same polynomial part exactly when they differ by an integer multiple of
$`(1, \ldots, 1)`. With {name}`TauCeti.DominantWeight.detShiftShape_weightOfShape` and
{name}`TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred` this identifies the dominant
weights of $`\operatorname{GL} n` taken modulo the constant weights with the Young diagrams of at
most $`n - 1` rows; those classes, not the weights themselves, are what a representation of
$`\operatorname{SL} n` can see. -/
theorem detShiftShape_eq_detShiftShape_iff (l l' : DominantWeight n) :
    l.detShiftShape = l'.detShiftShape ↔ ∃ m : ℤ, l' = l.shift m := by
  refine ⟨fun h => ⟨l'.detShift - l.detShift, ?_⟩, ?_⟩
  · have h1 : l.shift (-l.detShift) = l'.shift (-l'.detShift) := by
      rw [← weightOfShape_detShiftShape, ← weightOfShape_detShiftShape, h]
    calc l' = (l'.shift (-l'.detShift)).shift l'.detShift := by
          rw [shift_shift, neg_add_cancel, shift_zero]
      _ = (l.shift (-l.detShift)).shift l'.detShift := by rw [h1]
      _ = l.shift (l'.detShift - l.detShift) := by
          rw [shift_shift]
          congr 1
          omega
  · rintro ⟨m, rfl⟩
    rw [detShiftShape_shift]

/-- *Uniqueness of the determinant twist*: a dominant weight for $`\operatorname{GL} (n + 1)` is
$`\mu + m\cdot(1, \ldots, 1)` for exactly one integer {lean}`m` and one Young diagram {lean}`μ` with
at most {lean}`n` rows, namely $`m = \lambda_{n+1}` and {lean}`μ` its polynomial part. The row bound
is essential: dropping it lets {lean}`μ` and {lean}`m` trade a constant against each other. -/
theorem eq_detShift_and_eq_detShiftShape (l : DominantWeight (n + 1)) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {m : ℤ} (hm : ∀ i : Fin (n + 1), (μ.rowLen i : ℤ) + m = l.val i) :
    m = l.detShift ∧ μ = l.detShiftShape := by
  have hm' : m = l.detShift := by
    have h := hm (Fin.last n)
    have hlast : μ.rowLen ((Fin.last n : Fin (n + 1)) : ℕ) = 0 :=
      YoungDiagram.rowLen_eq_zero_iff.mpr hμ
    rw [hlast, Nat.cast_zero, zero_add] at h
    rw [detShift_succ, ← h]
  refine ⟨hm', YoungDiagram.rowLen_injective (funext fun i => ?_)⟩
  by_cases hi : i < n + 1
  · have h : (μ.rowLen i : ℤ) + m = l.val ⟨i, hi⟩ := hm ⟨i, hi⟩
    have h' : l.detShiftShape.rowLen i = (l.val ⟨i, hi⟩ - l.detShift).toNat :=
      rowLen_detShiftShape l ⟨i, hi⟩
    rw [hm'] at h
    omega
  · have hni : n ≤ i := Nat.le_of_succ_le (Nat.le_of_not_lt hi)
    rw [rowLen_detShiftShape_eq_zero_of_le _ (Nat.le_of_not_lt hi),
      YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans hni)]

end DominantWeight

variable {n : ℕ}

/-! ### Sorting a weight into the dominant chamber -/

/-- A permutation rearranging a weight into weakly decreasing order. It is {name}`Tuple.sort` of the
weight read in the order dual, since {name}`Tuple.sort` produces monotone rearrangements. -/
noncomputable def dominantSort (l : Fin n → ℤ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i => OrderDual.toDual (l i)

/-- Sorting makes a weight weakly decreasing. -/
theorem antitone_comp_dominantSort (l : Fin n → ℤ) : Antitone (l ∘ ⇑(dominantSort l)) :=
  fun _ _ hij => Tuple.monotone_sort (fun i => OrderDual.toDual (l i)) hij

/-- *The dominant weight in the $`S_n`-orbit of a weight*: its weakly decreasing rearrangement. -/
noncomputable def dominantWeightOf (l : Fin n → ℤ) : DominantWeight n :=
  ⟨l ∘ ⇑(dominantSort l), antitone_comp_dominantSort l⟩

@[simp]
theorem coe_dominantWeightOf (l : Fin n → ℤ) :
    (dominantWeightOf l : Fin n → ℤ) = l ∘ ⇑(dominantSort l) :=
  (rfl)

/-- Any weakly decreasing rearrangement of a weight is its dominant representative. -/
theorem coe_dominantWeightOf_eq_of_antitone {l : Fin n → ℤ} {σ : Equiv.Perm (Fin n)}
    (h : Antitone (l ∘ ⇑σ)) : (dominantWeightOf l : Fin n → ℤ) = l ∘ ⇑σ :=
  Tuple.unique_antitone (antitone_comp_dominantSort l) h

/-- A dominant weight is its own dominant representative. -/
@[simp]
theorem dominantWeightOf_coe (d : DominantWeight n) : dominantWeightOf (d : Fin n → ℤ) = d := by
  refine Subtype.ext ?_
  rw [coe_dominantWeightOf, dominantSort,
    (Tuple.sort_eq_refl_iff_monotone (f := fun i => OrderDual.toDual ((d : Fin n → ℤ) i))).2
      fun _ _ hij => d.antitone hij,
    Equiv.coe_refl, Function.comp_id]

/-- Rearranging a weight does not change its dominant representative. -/
@[simp]
theorem dominantWeightOf_comp (l : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    dominantWeightOf (l ∘ ⇑σ) = dominantWeightOf l :=
  Subtype.ext <| Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun i => OrderDual.toDual (l i))
    (σ := σ)

/-- *Each $`S_n`-orbit of weights contains exactly one dominant weight*, so the dominant weights
are a set of representatives for the action of the Weyl group on the weight lattice. -/
theorem existsUnique_dominantWeight (l : Fin n → ℤ) :
    ∃! d : DominantWeight n, ∃ σ : Equiv.Perm (Fin n), (d : Fin n → ℤ) = l ∘ ⇑σ := by
  refine ⟨dominantWeightOf l, ⟨dominantSort l, rfl⟩, ?_⟩
  rintro ⟨d, hd⟩ ⟨σ, rfl⟩
  exact (dominantWeightOf_coe ⟨_, hd⟩).symm.trans (dominantWeightOf_comp l σ)

end TauCeti
