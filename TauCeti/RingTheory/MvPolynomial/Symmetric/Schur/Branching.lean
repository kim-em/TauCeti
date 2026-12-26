/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The branching rule for Schur polynomials

A Schur polynomial in $`n + 1` variables is a polynomial in its last variable whose terms are
Schur polynomials in the first $`n`, one term for each shape that *interlaces* its own:

$`s_{\mu}(x_0, \ldots, x_n) = \sum_{\nu \prec \mu} x_n^{|\mu| - |\nu|} \cdot s_{\nu}(x_0, \ldots, x_{n-1})`.

This is {forward}`TauCeti.diagramSchurPoly_eq_sum_interlacingShapes`, an identity of _polynomials_
over an arbitrary commutative semiring. The exponent of the last variable is forced: the cells of
$`\mu` not in $`\nu` are exactly the cells carrying the top letter, so a shape $`\nu` contributes in
degree $`|\mu| - |\nu|` and in no other — the coefficient of $`x_n^k` is thus the sum of the
$`s_{\nu}` over the interlacing shapes $`\nu` of cardinality $`|\mu| - k`, of which there may be
several. Specializing the last variable recovers the identities of values that this grading refines:
{forward}`TauCeti.eval_snoc_diagramSchurPoly` at an arbitrary value, and at $`1` the
multiplicity-free form

$`s_{\mu}(x_0, \ldots, x_{n-1}, 1) = \sum_{\nu \prec \mu} s_{\nu}(x_0, \ldots, x_{n-1})`,

both as an identity of polynomials ({forward}`TauCeti.aeval_snoc_one_diagramSchurPoly`) and, at a
family of values, as {forward}`TauCeti.eval_diagramSchurPoly_of_apply_last_eq_one`. At $`0` instead
every term of positive degree dies, leaving the single degree-zero term, the one for $`\nu = \mu`,
and one reads off the *stability* of Schur polynomials
({forward}`TauCeti.aeval_snoc_zero_diagramSchurPoly`): a shape has the same Schur polynomial in $`n`
and in $`n + 1` variables, once the extra variable is set to zero — both being zero when the shape
has more than $`n` rows, so that no term at all survives.

Over $`\mathbb{C}`, and for a shape $`\mu` of at most $`n + 1` rows — so that $`\mu` is the highest
weight of a polynomial irreducible of $`\operatorname{GL}_{n+1}` and $`s_{\mu}` its character — the
specialization at $`1` reads as the multiplicity-free branching rule for the restriction
$`\operatorname{GL}_{n+1} \downarrow \operatorname{GL}_n`: that irreducible restricts to the direct
sum, each with multiplicity one, of the irreducibles whose highest weights interlace $`\mu`. That
reading is not proved here, and it does not transfer to positive characteristic: there the identity
of characters no longer forces a direct-sum decomposition, because the representations of
$`\operatorname{GL}_{n+1}` are not semisimple in general. The graded identity is the sharper
statement the Gelfand-Tsetlin theory iterates, since it records not only which shapes occur but the
weight of each occurrence.

Nothing analytic happens here. {name}`TauCeti.diagramSchurPoly` is by construction the generating
function of the bounded semistandard tableaux of its shape, so the identity is the sum-over-a-
partition form of the bijection {name}`TauCeti.BoundedSSYT.fiberEquiv` of
{module}`TauCeti.Combinatorics.Young.Interlacing`: a tableau in the $`n + 1` letters
$`\{0, \ldots, n\}` is a tableau in the $`n` letters $`\{0, \ldots, n - 1\}` on an interlacing
sub-shape, together with the cells carrying the top letter $`n`. Those cells are what the last
variable counts.

## Main results

* {forward}`TauCeti.BoundedSSYT.weight_restrict`: the weight form of
  {name}`TauCeti.BoundedSSYT.content_restrict`, that erasing the top letter of a tableau does not
  change how often any of the remaining letters occurs, and
  {forward}`TauCeti.BoundedSSYT.card_add_weight_last`: the erased letter accounts for exactly the
  cells the sub-shape drops.
* {forward}`TauCeti.BoundedSSYT.weight_eq_mapDomain_add_single`: the resulting splitting of the
  weight of a tableau into the weight of its restriction and the multiplicity of the top letter.
* {forward}`TauCeti.BoundedSSYT.card_weight_eq_sum_interlacingShapes`: the counting form of that
  splitting, the branching rule for the number of tableaux of a given weight.
* {forward}`TauCeti.diagramSchurPoly_eq_sum_interlacingShapes`: *the branching rule*, as an identity
  of polynomials graded by the last variable.
* {forward}`TauCeti.aeval_snoc_diagramSchurPoly`: the substitution of an arbitrary value for the
  last variable, in an arbitrary algebra, from which {forward}`TauCeti.eval_snoc_diagramSchurPoly`,
  {forward}`TauCeti.aeval_snoc_one_diagramSchurPoly`,
  {forward}`TauCeti.eval_snoc_one_diagramSchurPoly` and
  {forward}`TauCeti.eval_diagramSchurPoly_of_apply_last_eq_one` — the specializations at an
  arbitrary value and at $`1` — are read off.
* {forward}`TauCeti.aeval_snoc_zero_diagramSchurPoly`: *stability*, the specialization at $`0`.

## References

* {cite "fulton1997"}[W. Fulton, _Young Tableaux_], Section 2.2.
* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Example 3.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommSemiring R]

namespace BoundedSSYT

variable {n : ℕ} {μ ν : _root_.YoungDiagram}

/-- *Erasing the top letter changes no other multiplicity*, read on weights: the combinatorial
statement is {name}`TauCeti.BoundedSSYT.content_restrict`, and the weight of a bounded tableau is
its content restricted to the alphabet.

Not a {tactic}`simp` lemma: {tactic}`simp` already reduces the left-hand side by unfolding
{name}`weight` and applying the {tactic}`simp` lemma {name}`TauCeti.BoundedSSYT.content_restrict` it
transports, so tagging it would only duplicate that route. -/
theorem weight_restrict (T : BoundedSSYT (n + 1) μ) (hν : restrictShape T = ν) (i : Fin n) :
    weight (restrict T ν hν) i = weight T i.castSucc := by
  rw [weight_apply, weight_apply, Fin.val_castSucc, content_restrict T hν i.isLt]

/-- *The top letter fills exactly the cells the sub-shape drops.* Every cell of {lean}`μ` carries a
letter, and the letters below the top one occupy precisely the cells of the sub-shape $`\nu`, so the
multiplicity of the top letter makes up the difference $`|\mu| - |\nu|`. Stated as an addition,
which is the form the exponent bookkeeping of the branching rule needs. -/
theorem card_add_weight_last (T : BoundedSSYT (n + 1) μ) :
    (restrictShape T).card + weight T (Fin.last n) = μ.card := by
  have hsum : ∑ i, weight T i = μ.card := sum_weight T
  rw [Fin.sum_univ_castSucc] at hsum
  rw [← hsum, ← sum_weight (restrict T _ rfl)]
  exact congrArg (· + weight T (Fin.last n))
    (Finset.sum_congr rfl fun i _ => weight_restrict T rfl i)

/-- *The weight of a tableau splits along the top letter*: it is the weight of the restriction,
transported into the first {lean}`n` letters, together with the multiplicity of the top letter. This
is the exponent-vector form of the branching bijection, and is what turns the sum over tableaux
defining a Schur polynomial into a sum of monomials in the last variable. -/
theorem weight_eq_mapDomain_add_single (T : BoundedSSYT (n + 1) μ) (hν : restrictShape T = ν) :
    weight T = Finsupp.mapDomain Fin.castSucc (weight (restrict T ν hν))
      + Finsupp.single (Fin.last n) (weight T (Fin.last n)) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _
        (by rintro ⟨j, hj⟩; exact absurd hj (Fin.castSucc_lt_last j).ne),
      zero_add]
  | cast j =>
    have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    rw [add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
      Finsupp.single_eq_of_ne hne, add_zero, weight_restrict T hν j]

/-- *The weight-refined branching rule for tableaux.* The tableaux of shape {lean}`μ` in the letters
$`\{0, \ldots, n\}` with weight {lean}`c` are counted by the tableaux of weight {lean}`c` restricted
to the letters $`\{0, \ldots, n - 1\}`, on the shapes $`\nu` interlacing {lean}`μ` with at most
{lean}`n` rows whose size $`|\nu|` falls short of $`|\mu|` by the multiplicity
{lean}`c (Fin.last n)` of the top letter. Summing over all weights recovers the unrefined count
{name}`TauCeti.BoundedSSYT.card_eq_sum_interlacingShapes`. -/
theorem card_weight_eq_sum_interlacingShapes (μ : YoungDiagram) (c : Fin (n + 1) → ℕ) :
    Nat.card {T : BoundedSSYT (n + 1) μ // ⇑(weight T) = c} =
      ∑ ν ∈ YoungDiagram.interlacingShapes n μ with ν.card + c (Fin.last n) = μ.card,
        Nat.card {T : BoundedSSYT n ν // ⇑(weight T) = fun i => c i.castSucc} := by
  classical
  have key (T : BoundedSSYT (n + 1) μ) : ⇑(weight T) = c ↔
      (⇑(weight (restrict T (restrictShape T) rfl)) = fun i => c i.castSucc) ∧
        (restrictShape T).card + c (Fin.last n) = μ.card := by
    have hlast := card_add_weight_last T
    simp only [funext_iff, Fin.forall_fin_succ', weight_restrict]
    exact and_congr_right fun _ => by omega
  calc Nat.card {T : BoundedSSYT (n + 1) μ // ⇑(weight T) = c}
      = ∑ T : BoundedSSYT (n + 1) μ,
          if (⇑(weight (restrict T (restrictShape T) rfl)) = fun i => c i.castSucc) ∧
            (restrictShape T).card + c (Fin.last n) = μ.card then 1 else 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        exact Finset.sum_congr rfl fun T _ => if_congr (key T) rfl rfl
    _ = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, ∑ T : BoundedSSYT n ν,
          if (⇑(weight T) = fun i => c i.castSucc) ∧ ν.card + c (Fin.last n) = μ.card
          then 1 else 0 :=
        sum_eq_sum_interlacingShapes n μ fun ν T =>
          if (⇑(weight T) = fun i => c i.castSucc) ∧ ν.card + c (Fin.last n) = μ.card then 1 else 0
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ν _ => ?_
        by_cases h : ν.card + c (Fin.last n) = μ.card
        · simp only [h, and_true, ↓reduceIte]
          rw [← Finset.card_filter, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
        · simp [h]

end BoundedSSYT

/-- *The branching rule for Schur polynomials*, as an identity of polynomials over an arbitrary
commutative semiring: $`s_{\mu}` in $`n + 1` variables is the sum, over the shapes $`\nu`
interlacing {lean}`μ` with at most {lean}`n` rows, of $`s_{\nu}` in the first {lean}`n` variables
times the last variable raised to $`|\mu| - |\nu|`.

Each interlacing shape occurs exactly once, in exactly one degree in the last variable. Over
$`\mathbb{C}`, and for a shape {lean}`μ` of at most $`n + 1` rows, setting the last variable to $`1`
is the character form of the multiplicity-free
$`\operatorname{GL}_{n+1} \downarrow \operatorname{GL}_n` branching rule. -/
theorem diagramSchurPoly_eq_sum_interlacingShapes (n : ℕ) (μ : _root_.YoungDiagram) :
    diagramSchurPoly (n + 1) R μ
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
          X (Fin.last n) ^ (μ.card - ν.card) * rename Fin.castSucc (diagramSchurPoly n R ν) := by
  have key : ∀ T : BoundedSSYT (n + 1) μ,
      (monomial (BoundedSSYT.weight T) (1 : R))
        = X (Fin.last n) ^ (μ.card - (BoundedSSYT.restrictShape T).card) *
            rename Fin.castSucc
              (monomial (BoundedSSYT.weight (BoundedSSYT.restrict T _ rfl)) (1 : R)) := by
    intro T
    have hcard := BoundedSSYT.card_add_weight_last T
    have hexp : μ.card - (BoundedSSYT.restrictShape T).card
        = BoundedSSYT.weight T (Fin.last n) := by omega
    have hw : BoundedSSYT.weight T
        = Finsupp.single (Fin.last n) (BoundedSSYT.weight T (Fin.last n))
          + Finsupp.mapDomain Fin.castSucc
              (BoundedSSYT.weight (BoundedSSYT.restrict T _ rfl)) :=
      (BoundedSSYT.weight_eq_mapDomain_add_single T rfl).trans (add_comm _ _)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, hexp]
    exact congrArg (monomial · (1 : R)) hw
  rw [diagramSchurPoly_eq_sum, Finset.sum_congr rfl fun T _ => key T,
    BoundedSSYT.sum_eq_sum_interlacingShapes n μ fun ν S =>
      X (Fin.last n) ^ (μ.card - ν.card) * rename Fin.castSucc (monomial (BoundedSSYT.weight S) 1)]
  exact Finset.sum_congr rfl fun ν _ => by
    rw [← Finset.mul_sum, ← map_sum, diagramSchurPoly_eq_sum]

/-- *The branching rule, with the last variable substituted.* Substituting a family of values in an
{lean}`R`-algebra for the first {lean}`n` variables of $`s_{\mu}` and {lean}`t` for the last gives
the sum of $`t^{|\mu| - |\nu|} \cdot s_{\nu}` over the shapes $`\nu` interlacing {lean}`μ`. The
specializations below are the cases of an evaluation in {lean}`R` itself, and of the variables
themselves for the first {lean}`n`. -/
theorem aeval_snoc_diagramSchurPoly {A : Type*} [CommSemiring A] [Algebra R A] (n : ℕ)
    (μ : _root_.YoungDiagram) (x : Fin n → A) (t : A) :
    aeval (Fin.snoc x t) (diagramSchurPoly (n + 1) R μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
          t ^ (μ.card - ν.card) * aeval x (diagramSchurPoly n R ν) := by
  rw [diagramSchurPoly_eq_sum_interlacingShapes, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, map_pow, aeval_X, Fin.snoc_last, aeval_rename, Fin.snoc_comp_castSucc]

/-- *The branching rule, evaluated at an arbitrary last value.* Substituting {lean}`t` for the last
variable of $`s_{\mu}` gives the sum of $`t^{|\mu| - |\nu|} \cdot s_{\nu}` over the shapes $`\nu`
interlacing {lean}`μ`. -/
theorem eval_snoc_diagramSchurPoly (n : ℕ) (μ : _root_.YoungDiagram) (x : Fin n → R) (t : R) :
    eval (Fin.snoc x t) (diagramSchurPoly (n + 1) R μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
          t ^ (μ.card - ν.card) * eval x (diagramSchurPoly n R ν) := by
  simpa only [aeval_eq_eval] using aeval_snoc_diagramSchurPoly (R := R) n μ x t

/-- *The branching rule with the last variable set to $`1`, as an identity of polynomials.* This is
stronger than the identity of values {forward}`TauCeti.eval_diagramSchurPoly_of_apply_last_eq_one`
below: over a general commutative semiring an identity holding at every family of values need not
hold between the polynomials themselves. -/
theorem aeval_snoc_one_diagramSchurPoly (n : ℕ) (μ : _root_.YoungDiagram) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 1) (diagramSchurPoly (n + 1) R μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, diagramSchurPoly n R ν := by
  rw [aeval_snoc_diagramSchurPoly]
  exact Finset.sum_congr rfl fun ν _ => by rw [one_pow, one_mul, aeval_X_left_apply]

/-- *Stability of Schur polynomials.* A shape has the same Schur polynomial in {lean}`n` and in
$`n + 1` variables, once the extra variable is set to $`0`: only the shape itself survives the
specialization, every other interlacing shape being smaller and so carrying a positive power of the
vanishing variable. A shape of more than {lean}`n` rows interlaces no shape of at most {lean}`n`
rows that is as large, so there both sides vanish.

Not a {tactic}`simp` lemma: substituting polynomials for the variables, {tactic}`simp` rewrites
{name}`aeval` to {name (scope := "Mathlib.Algebra.MvPolynomial.Monad")}`MvPolynomial.bind₁` by
{name (scope := "Mathlib.Algebra.MvPolynomial.Monad")}`MvPolynomial.aeval_eq_bind₁`, so this
left-hand side is not in {tactic}`simp`-normal form. -/
theorem aeval_snoc_zero_diagramSchurPoly (n : ℕ) (μ : _root_.YoungDiagram) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) (diagramSchurPoly (n + 1) R μ)
      = diagramSchurPoly n R μ := by
  have hvanish : ∀ ν ∈ YoungDiagram.interlacingShapes n μ, ν ≠ μ →
      (0 : MvPolynomial (Fin n) R) ^ (μ.card - ν.card) * aeval X (diagramSchurPoly n R ν) = 0 := by
    intro ν hν hne
    have hsub : ν.cells ⊆ μ.cells :=
      YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_interlacingShapes.mp hν).1.le
    have hlt : ν.card < μ.card :=
      Finset.card_lt_card (lt_of_le_of_ne hsub fun h => hne (YoungDiagram.ext h))
    rw [zero_pow (by omega), zero_mul]
  rw [aeval_snoc_diagramSchurPoly]
  rcases le_or_gt (μ.colLen 0) n with hμ | hμ
  · have hself : μ ∈ YoungDiagram.interlacingShapes n μ :=
      YoungDiagram.mem_interlacingShapes.mpr
        ⟨YoungDiagram.interlacedBy_iff.mpr
          fun i => ⟨μ.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩, hμ⟩
    rw [Finset.sum_eq_single_of_mem μ hself hvanish, Nat.sub_self, pow_zero, one_mul,
      aeval_X_left_apply]
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen hμ]
    refine Finset.sum_eq_zero fun ν hν => hvanish ν hν ?_
    rintro rfl
    have := (YoungDiagram.mem_interlacingShapes.mp hν).2
    omega

/-- *The branching rule for Schur polynomials*, evaluated at a family of values with a $`1`
appended. -/
theorem eval_snoc_one_diagramSchurPoly (n : ℕ) (μ : _root_.YoungDiagram) (x : Fin n → R) :
    eval (Fin.snoc x 1) (diagramSchurPoly (n + 1) R μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, eval x (diagramSchurPoly n R ν) := by
  rw [eval_snoc_diagramSchurPoly]
  exact Finset.sum_congr rfl fun ν _ => by rw [one_pow, one_mul]

/-- *The branching rule for Schur polynomials*, at any evaluation sending the last variable to $`1`:
the value of $`s_{\mu}` in $`n + 1` variables is the sum of the values of the $`s_{\nu}` in the
first {lean}`n`, over the shapes $`\nu` interlacing {lean}`μ` with at most {lean}`n` rows, each
occurring once. -/
theorem eval_diagramSchurPoly_of_apply_last_eq_one (n : ℕ) (μ : _root_.YoungDiagram)
    (x : Fin (n + 1) → R) (hx : x (Fin.last n) = 1) :
    eval x (diagramSchurPoly (n + 1) R μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
          eval (fun i : Fin n => x i.castSucc) (diagramSchurPoly n R ν) := by
  conv_lhs => rw [← Fin.snoc_init_self x, hx]
  rw [eval_snoc_one_diagramSchurPoly, Fin.init_def]

end TauCeti
