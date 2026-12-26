/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Littlewood's identities for sums of Schur functions

In $`d` variables, the sum of all Schur polynomials, the sum over the diagrams with all columns of
even length and the sum over the diagrams with all rows of even length have product formulas,
Littlewood's identities:

* $`\sum_{\lambda} s_{\lambda} = \prod_i (1 - x_i)^{-1} \prod_{i<j} (1 - x_i x_j)^{-1}`;
* $`\sum_{\mu,\ \text{columns even}} s_{\mu} = \prod_{i<j} (1 - x_i x_j)^{-1}`;
* $`\sum_{\mu,\ \text{rows even}} s_{\mu} = \prod_{i\le j} (1 - x_i x_j)^{-1}`.

They are proved here over every commutative ring, first as identities of power series in a variable
$`t` recording the degree, for the values at any finite family of elements of a commutative algebra,
and then as identities for the specializations to $`d` variables of the three sums in the completion
$`\hat{\Lambda}_R`.

## The argument

_The last two from the first._ Every Young diagram $`\lambda` contains exactly one diagram $`\mu`
with all columns of even length such that $`\lambda / \mu` is a horizontal strip
({name}`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`). By the Pieri rule
$`h_r s_{\mu} = \sum s_{\lambda}`, the sum over the $`\lambda` with $`\lambda / \mu` a horizontal
strip of $`r` cells, multiplying the sum of the Schur functions with columns of even length by
$`\Omega = \Sigma_n h_n` therefore produces every Schur function exactly once:

$`\sum_{\lambda} s_{\lambda} = \Omega \cdot \sum_{\mu,\ \text{columns even}} s_{\mu}`

in the completion $`\hat{\Lambda}_R`, over every commutative semiring $`R`. In degree $`n` this is
the identity
$`\sum_{\lambda \vdash n} s_{\lambda} = \sum_{r + m = n} h_r \cdot \sum_{\mu \vdash m,\ \text{columns even}} s_{\mu}`
in $`\Lambda_R`. In the same way, by the dual Pieri rule and the unique diagram with all rows of
even length below a vertical strip
({name}`YoungDiagram.existsUnique_isVerticalStrip_forall_even_rowLen`),

$`\sum_{\lambda} s_{\lambda} = (\sum_n e_n) \cdot \sum_{\mu,\ \text{rows even}} s_{\mu}`.

In $`d` variables $`\Omega` and $`\Sigma_n e_n` become $`\prod_i (1 - x_i)^{-1}` and
$`\prod_i (1 + x_i)`.

_The first identity_ is proved by induction on the number of variables. Let $`A(x)` be the sum of
all Schur polynomials in $`x_1, \ldots, x_d`, and adjoin a variable $`y`. By the branching rule,
$`A(x, y)` is the sum of $`y^{|\lambda/\nu|} s_{\nu}(x)` over the pairs with $`\lambda / \nu` a
horizontal strip. The horizontal strips of $`k` cells that can be added to $`\nu` are as many as
those of at most $`k` cells that can be removed from it
({name}`YoungDiagram.natCard_interlacedBy_card_eq_add`), and by the Pieri rule the sum of
$`y^{|\nu/\rho|} s_{\nu}(x)` over the pairs with $`\nu / \rho` a horizontal strip is
$`(\sum_n h_n(x) y^n) A(x) = \prod_i (1 - x_i y)^{-1} A(x)`. Hence

$`A(x, y) = (1 - y)^{-1} \prod_i (1 - x_i y)^{-1} A(x)`,

which contributes the factors of the product that involve $`y`.

## Main results

* {forward}`TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen`,
  {forward}`TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen`:
  in degree $`n`,
  $`\sum_{\lambda \vdash n} s_{\lambda} = \sum_{r + m = n} h_r \cdot \sum_{\mu \vdash m,\ \text{columns even}} s_{\mu}`
  and
  $`\sum_{\lambda \vdash n} s_{\lambda} = \sum_{r + m = n} e_r \cdot \sum_{\mu \vdash m,\ \text{rows even}} s_{\mu}`.
* {forward}`TauCeti.mk_sum_aeval_schurPoly_mul_prod_one_sub`,
  {forward}`TauCeti.mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub`,
  {forward}`TauCeti.mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub`:
  *Littlewood's identities* for the values at a finite family, the degree recorded by $`t`.
* {forward}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen`,
  {forward}`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen`:
  in the completion,
  $`\sum_{\lambda} s_{\lambda} = \Omega \cdot \sum_{\mu,\ \text{columns even}} s_{\mu}` and
  $`\sum_{\lambda} s_{\lambda} = (\sum_n e_n) \cdot \sum_{\mu,\ \text{rows even}} s_{\mu}`.
* {forward}`TauCeti.CompletedSymmetricFunction.specialization_mk_sum_stableSchur_mul_prod_one_sub`,
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_mk_sum_forall_even_colLen_mul_prod_one_sub`,
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub`:
  *Littlewood's identities in $`d` variables*, as power series in $`x_0, \ldots, x_{d-1}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Examples 4 and 5(a)–(b): the identities of Littlewood, Example 5 deriving the
  last two from the first by the Pieri rule.
-/

public section

namespace TauCeti

open Finset _root_.DirectSum YoungDiagram

namespace SymmetricFunction

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- *Summing a Pieri-type rule.* Suppose that multiplying $`s_{\nu}` by $`g_r` gives the sum of the
$`s_{\mu}` over the diagrams $`\mu` with $`\operatorname{rel}(\mu, \nu)`. Then, for $`r + m = n`,
the product of $`g_r` and the sum of the $`s_{\nu}` over the $`\nu \vdash m` with $`P \nu` contains
every $`s_{\mu}`, $`\mu \vdash n`, as many times as there are $`\nu \vdash m` with
$`\operatorname{rel}(\mu, \nu)` and $`P \nu`. -/
private theorem mul_sum_of_stableSchur (rel : YoungDiagram → YoungDiagram → Prop)
    (P : YoungDiagram → Prop) (g : ∀ r, stableSymmetricSubmodule R r)
    (hg : ∀ {m : ℕ} (ν : m.Partition) (r : ℕ),
      (of _ r (g r) * of _ m (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : (m + r).Partition with rel (ofPartition μ) (ofPartition ν),
          of _ (m + r) (stableSchur R μ)) {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    (of _ p.1 (g p.1) * ∑ ν : p.2.Partition with P (ofPartition ν),
      of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
      ∑ μ : n.Partition, #{ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
        P (ofPartition ν)} • of _ n (stableSchur R μ) := by
  -- Each product is a sum of Schur functions of degree `n`.
  have hg' (ν : p.2.Partition) :
      (of _ p.1 (g p.1) * of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : n.Partition with rel (ofPartition μ) (ofPartition ν), of _ n (stableSchur R μ) := by
    obtain ⟨r, m⟩ := p
    obtain rfl : n = m + r := by rw [mem_antidiagonal] at hp; omega
    exact hg ν r
  rw [mul_sum, sum_congr rfl fun ν _ => hg' ν]
  rw [sum_comm' (t' := univ)
    (s' := fun μ => {ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
      P (ofPartition ν)}) (fun ν μ => by simp [and_comm])]
  exact sum_congr rfl fun μ _ => sum_const _

open scoped Classical in
/-- *A Pieri-type rule with unique witnesses splits off the sum of all Schur functions.* Suppose
that multiplying $`s_{\nu}` by $`g_r` gives the sum of the $`s_{\mu}` over the diagrams $`\mu` with
$`\operatorname{rel}(\mu, \nu)`, each such $`\nu` lying inside $`\mu`, and that every diagram $`\mu`
has exactly one $`\nu` with $`\operatorname{rel}(\mu, \nu)` and $`P \nu`. Then
$`\sum_{\mu \vdash n} s_{\mu} = \sum_{r + m = n} g_r \cdot \sum_{\nu \vdash m,\ P \nu} s_{\nu}`. -/
private theorem sum_of_stableSchur_eq_sum_mul_of_existsUnique
    (rel : YoungDiagram → YoungDiagram → Prop) (P : YoungDiagram → Prop)
    (g : ∀ r, stableSymmetricSubmodule R r)
    (hg : ∀ {m : ℕ} (ν : m.Partition) (r : ℕ),
      (of _ r (g r) * of _ m (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : (m + r).Partition with rel (ofPartition μ) (ofPartition ν),
          of _ (m + r) (stableSchur R μ))
    (hle : ∀ μ ν, rel μ ν → ν ≤ μ) (hu : ∀ μ, ∃! ν, rel μ ν ∧ P ν) (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (g p.1) *
        ∑ ν : p.2.Partition with P (ofPartition ν), of _ p.2 (stableSchur R ν) := by
  -- Exchanging the sums, `s_μ` occurs once for each `ν` with `rel μ ν` and `P ν`.
  rw [sum_congr rfl fun p hp => mul_sum_of_stableSchur rel P g hg hp, sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← sum_smul, sum_antidiagonal_card_filter_eq_one _ (hu _) fun ν hν => ?_, one_smul]
  rw [← card_ofPartition μ]
  exact card_le_card (cells_subset_iff.mpr (hle _ _ hν.1))

open scoped Classical in
/-- *Adding a horizontal strip to every diagram of size {lean}`m`*: summing the Schur functions
$`s_{\nu}`, $`\nu \vdash m`, each multiplied by the number of $`\mu \vdash m + k` with $`\mu / \nu`
a horizontal strip, gives $`\sum_{i + j = m,\ i \le k} h_i \cdot \sum_{\rho \vdash j} s_{\rho}`. -/
private theorem sum_card_interlacedBy_smul_of_stableSchur (m k : ℕ) :
    ∑ ν : m.Partition, #{μ : (m + k).Partition | InterlacedBy (ofPartition μ) (ofPartition ν)} •
        (of _ m (stableSchur R ν) : SymmetricFunction R) =
      ∑ q ∈ antidiagonal m with q.1 ≤ k,
        of _ q.1 (stableHsymm R q.1) * ∑ ρ : q.2.Partition, of _ q.2 (stableSchur R ρ) := by
  have hq (q : ℕ × ℕ) (hq : q ∈ {q ∈ antidiagonal m | q.1 ≤ k}) :
      (of _ q.1 (stableHsymm R q.1) * ∑ ρ : q.2.Partition, of _ q.2 (stableSchur R ρ) :
        SymmetricFunction R) = ∑ ν : m.Partition,
          #{ρ : q.2.Partition | InterlacedBy (ofPartition ν) (ofPartition ρ)} •
            of _ m (stableSchur R ν) := by
    simpa using mul_sum_of_stableSchur InterlacedBy (fun _ => True) (stableHsymm R)
      of_stableHsymm_mul_of_stableSchur (mem_filter.mp hq).1
  rw [sum_congr rfl hq, sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  rw [← sum_smul, ν.card_filter_interlacedBy_ofPartition_eq_sum]

open scoped Classical in
/-- *The sum of the Schur functions of degree {lean}`n` over the sums with even columns*:
$`\sum_{\lambda \vdash n} s_{\lambda} = \sum_{r + m = n} h_r \cdot \sum_{\mu \vdash m} s_{\mu}`, the
inner sum running over the partitions $`\mu` of $`m` whose diagram has all its columns of even
length. This is the degree-{lean}`n` part of
$`\sum_{\lambda} s_{\lambda} = \Omega \cdot \sum_{\mu,\ \text{columns even}} s_{\mu}`. -/
theorem sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (stableHsymm R p.1) *
        ∑ ν : p.2.Partition with ∀ j, Even ((ofPartition ν).colLen j),
          of _ p.2 (stableSchur R ν) :=
  sum_of_stableSchur_eq_sum_mul_of_existsUnique InterlacedBy _ (stableHsymm R)
    of_stableHsymm_mul_of_stableSchur (fun _ _ h => h.le)
    existsUnique_interlacedBy_forall_even_colLen n

open scoped Classical in
/-- *The sum of the Schur functions of degree {lean}`n` over the sums with even rows*:
$`\sum_{\lambda \vdash n} s_{\lambda} = \sum_{r + m = n} e_r \cdot \sum_{\mu \vdash m} s_{\mu}`, the
inner sum running over the partitions $`\mu` of $`m` whose diagram has all its rows of even length,
that is, whose parts are all even. This is the degree-{lean}`n` part of
$`\sum_{\lambda} s_{\lambda} = (\sum_n e_n) \cdot \sum_{\mu,\ \text{rows even}} s_{\mu}`. -/
theorem sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (stableEsymm R p.1) *
        ∑ ν : p.2.Partition with ∀ i, Even ((ofPartition ν).rowLen i),
          of _ p.2 (stableSchur R ν) :=
  sum_of_stableSchur_eq_sum_mul_of_existsUnique IsVerticalStrip _ (stableEsymm R)
    of_stableEsymm_mul_of_stableSchur (fun _ _ h => h.le)
    existsUnique_isVerticalStrip_forall_even_rowLen n

end SymmetricFunction

/-! ### Littlewood's identities in a finite alphabet -/

section Finite

open MvPolynomial PowerSeries

variable {σ R S : Type*} [CommSemiring R]

/-- Adjoining a value {lean}`y` to the family {lean}`x`: the branching rule, the count of the
horizontal strips that can be added, and the Pieri rule give the sum of the Schur polynomials of
degree {lean}`n` at $`(x, y)` in terms of the same sums at {lean}`x`. -/
private theorem sum_aeval_snoc_schurPoly [CommSemiring S] [Algebra R S] {d : ℕ} (x : Fin d → S)
    (y : S) (n : ℕ) :
    ∑ μ : n.Partition, aeval (Fin.snoc x y : Fin (d + 1) → S) (schurPoly (Fin (d + 1)) R μ) =
      ∑ p ∈ antidiagonal n, y ^ p.1 * ∑ q ∈ antidiagonal p.2 with q.1 ≤ p.1,
        aeval x (hsymm (Fin d) R q.1) *
          ∑ ρ : q.2.Partition, aeval x (schurPoly (Fin d) R ρ) := by
  classical
  have hfin (N : ℕ) {m : ℕ} (μ : m.Partition) :
      schurPoly (Fin N) R μ = diagramSchurPoly N R (ofPartition μ) := by
    simpa using schurPoly_fin_toPartition (R := R) N (card_ofPartition μ)
  -- The branching rule, with the interlacing shapes sorted by their size.
  have hbranch (μ : n.Partition) :
      aeval (Fin.snoc x y : Fin (d + 1) → S) (schurPoly (Fin (d + 1)) R μ) =
        ∑ p ∈ antidiagonal n, y ^ p.1 * ∑ ν : p.2.Partition with
          InterlacedBy (ofPartition μ) (ofPartition ν), aeval x (schurPoly (Fin d) R ν) := by
    rw [hfin, aeval_snoc_diagramSchurPoly, card_ofPartition,
      ← sum_antidiagonal_sum_filter_ofPartition_mem (n := n) fun ν hν => by
        rw [← card_ofPartition μ]
        exact card_le_card (cells_subset_iff.mpr (mem_interlacingShapes.mp hν).1.le)]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun ν _ => ?_
    have hp' : n - p.2 = p.1 := by rw [mem_antidiagonal] at hp; omega
    by_cases hν : (ofPartition ν).colLen 0 ≤ d
    · simp only [mem_interlacingShapes, hν, and_true, card_ofPartition, hp', hfin]
    · simp only [hfin, diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hν), map_zero, mul_zero,
        ite_self]
  rw [sum_congr rfl fun μ _ => hbranch μ, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨k, m⟩ := p
  obtain rfl : n = m + k := by rw [mem_antidiagonal] at hp; omega
  have key := congrArg (SymmetricFunction.eval R x)
    (SymmetricFunction.sum_card_interlacedBy_smul_of_stableSchur (R := R) m k)
  simp only [map_sum, map_mul, map_nsmul, SymmetricFunction.eval_of,
    coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableHsymm] at key
  rw [← key, ← mul_sum, sum_comm' (t' := univ)
    (s' := fun ν => {μ : (m + k).Partition | InterlacedBy (ofPartition μ) (ofPartition ν)})
    (fun μ ν => by simp)]
  simp only [sum_const]

/-- *Littlewood's identity for the sum of all Schur polynomials*, in the alphabet {lean}`Fin d`, by
induction on {lean}`d`. -/
private theorem mk_sum_aeval_schurPoly_fin_mul_prod [CommRing S] [Algebra R S] {d : ℕ}
    (f : Fin d → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly (Fin d) R μ)) *
      ((∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ p : Fin d × Fin d with p.1 < p.2,
          (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2)) = 1 := by
  induction f using Fin.snocInduction with
  | elim0 =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      -- A partition of `n + 1` has a part, so its Schur polynomial in no variables vanishes.
      have h0 (μ : (n + 1).Partition) : schurPoly (Fin 0) R μ = 0 :=
        schurPoly_eq_zero_of_card_lt _ <| by
          rw [Fintype.card_fin, Multiset.card_pos]
          exact μ.parts_ne_zero n.succ_ne_zero
      simp [h0]
  | @snoc d x y ih =>
    -- The pairs `i < j` in `Fin (d + 1)` are those in `Fin d` and those with `j` the last element.
    have hpairs (g : S → S → S⟦X⟧) :
        ∏ p : Fin (d + 1) × Fin (d + 1) with p.1 < p.2,
            g ((Fin.snoc x y : Fin (d + 1) → S) p.1) ((Fin.snoc x y : Fin (d + 1) → S) p.2) =
          (∏ p : Fin d × Fin d with p.1 < p.2, g (x p.1) (x p.2)) * ∏ i : Fin d, g (x i) y := by
      rw [← univ_product_univ, ← univ_product_univ,
        prod_filter_product _ _ (· < ·) fun i j => g ((Fin.snoc x y : Fin (d + 1) → S) i)
          ((Fin.snoc x y : Fin (d + 1) → S) j),
        prod_filter_product _ _ (· < ·) fun i j => g (x i) (x j)]
      simp only [filter_lt_eq_Ioi, prod_prod_Ioi_snoc]
    simp only [sum_aeval_snoc_schurPoly]
    rw [PowerSeries.mk_sum_antidiagonal_pow_mul_sum_filter_le y (fun n => aeval x (hsymm _ R n))
      (fun n => ∑ ρ : n.Partition, aeval x (schurPoly _ R ρ)),
      hpairs fun a b => 1 - PowerSeries.C (a * b) * PowerSeries.X ^ 2, Fin.prod_univ_castSucc]
    -- The factors with the new variable `y` cancel the geometric series in `y` and the `hₙ`.
    have hy := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one y
    have hxy := congrArg (fun F => PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale y F))
      (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) x)
    simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.expand_X, PowerSeries.expand_C,
      PowerSeries.rescale_X, PowerSeries.rescale_C] at hxy
    simp only [Fin.snoc_castSucc, Fin.snoc_last, map_mul, mul_assoc] at hxy ih ⊢
    calc
      _ = _ := by ring
      _ = 1 := congr($hy * $hxy * $ih).trans (by simp only [mul_one])

variable [Fintype σ] [LinearOrder σ] [CommRing S] [Algebra R S]

/-- *Littlewood's identity for the sum of all Schur polynomials*: for a family {lean}`f` indexed by
a finite linear order {lean}`σ`, with values in a commutative {lean}`R`-algebra,

$`\sum_{\lambda} s_{\lambda}(f) t^{|\lambda|} = \prod_i (1 - f_i t)^{-1} \prod_{i<j} (1 - f_i f_j t^2)^{-1}`,

the coefficient of $`t^n` on the left summing over the partitions $`\lambda` of $`n`. -/
theorem mk_sum_aeval_schurPoly_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) *
      ((∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ p : σ × σ with p.1 < p.2,
          (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2)) = 1 := by
  -- Number the letters in increasing order.
  let e : Fin (Fintype.card σ) ≃o σ := Fintype.orderIsoFinOfCardEq σ rfl
  have h := mk_sum_aeval_schurPoly_fin_mul_prod (R := R) (f ∘ e.toEquiv)
  simp only [← aeval_rename, rename_schurPoly] at h
  rw [← Equiv.prod_comp e.toEquiv, prod_filter,
    ← Equiv.prod_comp (e.toEquiv.prodCongr e.toEquiv)]
  simpa [prod_filter] using h

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even columns*: for a family {lean}`f` indexed by a
finite linear order {lean}`σ`, with values in a commutative {lean}`R`-algebra,

$`\sum_{\lambda} s_{\lambda}(f) t^{|\lambda|} = \prod_{i<j} (1 - f_i f_j t^2)^{-1}`,

the sum running over the partitions $`\lambda` whose diagram has all its columns of even length. -/
theorem mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j),
        aeval f (schurPoly σ R μ)) *
      ∏ p : σ × σ with p.1 < p.2,
        (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) = 1 := by
  let e := (Fintype.equivFin σ).symm
  -- The sum of all Schur polynomials is the sum over even columns times the series of the `hₙ`.
  have hmul : PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) =
      PowerSeries.mk (fun n => aeval f (hsymm σ R n)) *
        PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j),
          aeval f (schurPoly σ R μ)) := by
    ext n
    simpa only [map_sum, map_mul, SymmetricFunction.eval_of, coe_stableSymmetricProj_stableSchur,
      coe_stableSymmetricProj_stableHsymm, ← aeval_rename, rename_schurPoly, rename_hsymm,
      PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
      congrArg (SymmetricFunction.eval R (f ∘ e))
        (SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen n)
  have h := mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R) f
  rwa [hmul, mul_mul_mul_comm, mk_aeval_hsymm_mul_prod_one_sub_C_mul_X, one_mul] at h

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even rows*: for a family {lean}`f` indexed by a
finite linear order {lean}`σ`, with values in a commutative {lean}`R`-algebra,

$`\sum_{\lambda} s_{\lambda}(f) t^{|\lambda|} = \prod_{i\le j} (1 - f_i f_j t^2)^{-1}`,

the sum running over the partitions $`\lambda` whose diagram has all its rows of even length, that
is, whose parts are all even. -/
theorem mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        aeval f (schurPoly σ R μ)) *
      ∏ p : σ × σ with p.1 ≤ p.2,
        (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) = 1 := by
  let e := (Fintype.equivFin σ).symm
  -- The sum of all Schur polynomials is the sum over even rows times `∏ᵢ (1 + fᵢ t)`.
  have hmul : PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) =
      (∏ i, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
          aeval f (schurPoly σ R μ)) := by
    rw [← mk_multiset_esymm_eq_prod_one_add_X]
    simp only [← aeval_esymm_eq_multiset_esymm σ R]
    ext n
    simpa only [map_sum, map_mul, SymmetricFunction.eval_of, coe_stableSymmetricProj_stableSchur,
      coe_stableSymmetricProj_stableEsymm, ← aeval_rename, rename_schurPoly, rename_esymm,
      PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
      congrArg (SymmetricFunction.eval R (f ∘ e))
        (SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen n)
  have hsq : ∏ i, (1 - PowerSeries.C (f i * f i) * PowerSeries.X ^ 2) =
      (∏ i, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [map_mul]; ring
  -- The pairs `i ≤ j` are the pairs `i = j` and the pairs `i < j`.
  let : LocallyFiniteOrderTop σ := .ofIci' σ (fun i => {j | i ≤ j}) (by simp)
  have hpairs (g : σ → σ → S⟦X⟧) :
      ∏ p : σ × σ with p.1 ≤ p.2, g p.1 p.2 =
        (∏ p : σ × σ with p.1 < p.2, g p.1 p.2) * ∏ i, g i i := by
    rw [← univ_product_univ, prod_filter_product _ _ (· ≤ ·), prod_filter_product _ _ (· < ·)]
    simp only [filter_lt_eq_Ioi, filter_le_eq_Ici, prod_prod_Ici_eq_prod_prod_Ioi_mul_prod_diag]
  have h := mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R) f
  rw [hmul] at h
  rw [hpairs fun i j => 1 - PowerSeries.C (f i * f j) * PowerSeries.X ^ 2, hsq]
  linear_combination h

end Finite

namespace CompletedSymmetricFunction

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- *The sum of all Schur functions is $`\Omega` times the sum over the diagrams with even columns*:
$`\sum_{\lambda} s_{\lambda} = \Omega \cdot \sum_{\mu} s_{\mu}` in the completion, with
$`\Omega = \Sigma_n h_n` and the second sum running over the partitions $`\mu` whose diagram has all
its columns of even length. -/
theorem mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen :
    mk (fun n => ∑ μ : n.Partition, stableSchur R μ) =
      hsymmSum R * mk (fun n =>
        ∑ ν : n.Partition with ∀ j, Even ((ofPartition ν).colLen j), stableSchur R ν) := by
  rw [hsymmSum_def]
  refine mk_eq_mk_mul_mk fun n => ?_
  simpa only [map_sum] using
    SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen n

open scoped Classical in
/-- *The sum of all Schur functions is $`\Sigma_n e_n` times the sum over the diagrams with even
rows*: $`\sum_{\lambda} s_{\lambda} = (\sum_n e_n) \cdot \sum_{\mu} s_{\mu}` in the completion, the
second sum running over the partitions $`\mu` whose diagram has all its rows of even length, that
is, whose parts are all even. -/
theorem mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen :
    mk (fun n => ∑ μ : n.Partition, stableSchur R μ) =
      esymmSum R * mk (fun n =>
        ∑ ν : n.Partition with ∀ i, Even ((ofPartition ν).rowLen i), stableSchur R ν) := by
  rw [esymmSum_def]
  refine mk_eq_mk_mul_mk fun n => ?_
  simpa only [map_sum] using
    SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen n

/-! ### Littlewood's identities in $`d` variables, for the completion -/

section Specialization

variable {R : Type*} [CommRing R]

/-- A sum of Schur functions of degree {lean}`n`, in {lean}`d` variables and read as a power series,
is the sum of the values of the Schur polynomials at the variables of $`R[[x_0, \ldots, x_{d-1}]]`.
-/
private theorem coe_stableSymmetricProj_sum_stableSchur {n : ℕ} (d : ℕ) (s : Finset n.Partition) :
    ((stableSymmetricProj R n d (∑ μ ∈ s, stableSchur R μ) : MvPolynomial (Fin d) R) :
        MvPowerSeries (Fin d) R) =
      ∑ μ ∈ s, MvPolynomial.aeval (R := R) (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)
        (schurPoly (Fin d) R μ) := by
  have hX : MvPolynomial.aeval (R := R) (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R) =
      MvPolynomial.coeToMvPowerSeries.algHom R :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [map_sum, Submodule.coe_sum, hX, ← map_sum, MvPolynomial.coeToMvPowerSeries.algHom_apply,
    Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply]
  simp only [coe_stableSymmetricProj_stableSchur]

/-- Recording the degree by $`t`, the polynomial $`1 - x_i x_j` becomes $`1 - x_i x_j t^2`. -/
private theorem homogeneousComponentSeries_one_sub_X_mul_X {d : ℕ} (i j : Fin d) :
    MvPowerSeries.homogeneousComponentSeries (Fin d) R
        (1 - MvPowerSeries.X i * MvPowerSeries.X j) =
      1 - PowerSeries.C (MvPowerSeries.X i * MvPowerSeries.X j) * PowerSeries.X ^ 2 := by
  simp only [map_sub, map_one, map_mul, MvPowerSeries.homogeneousComponentSeries_X]
  ring

/-- *Littlewood's identity for the sum of all Schur functions*: in {lean}`d` variables,
$`\sum_{\lambda} s_{\lambda}` is the inverse of $`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)`. -/
theorem specialization_mk_sum_stableSchur_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n => ∑ μ : n.Partition, stableSchur R μ) *
      ((∏ i : Fin d, (1 - MvPowerSeries.X i)) *
        ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)) =
      1 := by
  have hX (i : Fin d) : MvPowerSeries.homogeneousComponentSeries (Fin d) R (1 - MvPowerSeries.X i) =
      1 - PowerSeries.C (MvPowerSeries.X i) * PowerSeries.X := by
    rw [map_sub, map_one, MvPowerSeries.homogeneousComponentSeries_X]
  refine specialization_mk_mul_eq_iff.mpr ?_
  rw [map_one, map_mul, map_prod, map_prod]
  simp only [coe_stableSymmetricProj_sum_stableSchur, hX,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R)
    (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even columns*: in {lean}`d` variables, the sum
$`\sum_{\lambda} s_{\lambda}` over the partitions $`\lambda` whose diagram has all its columns of
even length is the inverse of $`\prod_{i<j} (1 - x_i x_j)`. -/
theorem specialization_mk_sum_forall_even_colLen_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n =>
        ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j), stableSchur R μ) *
      ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  refine specialization_mk_mul_eq_iff.mpr ?_
  rw [map_one, map_prod]
  simp only [coe_stableSymmetricProj_sum_stableSchur,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (R := R)
    (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

open scoped Classical in
/-- *Littlewood's identity for the diagrams with even rows*: in {lean}`d` variables, the sum
$`\sum_{\lambda} s_{\lambda}` over the partitions $`\lambda` whose diagram has all its rows of even
length, that is, whose parts are all even, is the inverse of $`\prod_{i\le j} (1 - x_i x_j)`. -/
theorem specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n =>
        ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i), stableSchur R μ) *
      ∏ p : Fin d × Fin d with p.1 ≤ p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  refine specialization_mk_mul_eq_iff.mpr ?_
  rw [map_one, map_prod]
  simp only [coe_stableSymmetricProj_sum_stableSchur,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (R := R)
    (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

end Specialization

end CompletedSymmetricFunction

end TauCeti
