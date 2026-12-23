/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monomial
public import TauCeti.Algebra.Homology.SpectralObject.Finrank
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Homological
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.SerreClass
public import TauCeti.AlgebraicTopology.Singular.Triple.Finrank
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.Algebra.Homology.EulerCharacteristic.MorseInequalities
import scripts.DocRoles

set_option doc.verso true

/-!
# Milnor's inequalities along a filtration of a space

Let $`X : \mathbb{Z} \to \operatorname{Set}(Y)` be an increasing family of subsets of a topological
space $`Y`, and let $`V` be a module over a noetherian ring $`k` with the rank–nullity property
({name}`HasRankNullity`), such as a division ring or $`\mathbb{Z}`; ranks are
{name}`Module.finrank`. For $`a \le b`, compare the relative singular homology of the pair
$`(X(b), X(a))` with that of the steps $`(X(q + 1), X(q))`, $`a \le q < b`. Write
$`b_i = \operatorname{rank} H_i(X(b), X(a); V)` and
$`c_i = \sum_{a \le q < b} \operatorname{rank} H_i(X(q + 1), X(q); V)`. Then:

* *weak inequalities*: if the homology of the steps is finitely generated in degree $`n`, so is
  $`H_n(X b, X a)`, and $`b_n \le c_n`
  ({forward}`Monotone.finite_singularHomology_ofInclusion_of_forall_mem_Ico` and
  {forward}`Monotone.finrank_singularHomology_ofInclusion_le_sum`);
* *strong inequalities*: if the homology of the steps is finitely generated in degrees $`\le n`,
  then $`b_n - b_{n-1} + \cdots \pm b_0 \le c_n - c_{n-1} + \cdots \pm c_0`
  ({forward}`Monotone.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le`);
* *Euler's equality*: if moreover $`H_{n+1}` of every step vanishes, then
  $`\sum_{i=0}^n (-1)^i b_i = \sum_{i=0}^n (-1)^i c_i`
  ({forward}`Monotone.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq`);
* *the polynomial identity*: under the same hypotheses,
  $`\sum_{i=0}^n c_i t^i = \sum_{i=0}^n b_i t^i + (1 + t) Q(t)` for a polynomial $`Q` with natural
  number coefficients, the coefficient of $`t^i` being the gap in the $`i`-th strong inequality for
  $`i < n` and zero for $`i \ge n`
  ({forward}`Monotone.exists_sum_range_monomial_sum_finrank_singularHomology_ofInclusion_eq_add_mul`);
* *the lacunary principle*: if the homology of the steps is finitely generated in every degree
  and no two consecutive $`c_i` are both nonzero, then $`b_i = c_i` for every $`i`
  ({forward}`Monotone.finrank_singularHomology_ofInclusion_eq_sum_of_eq_zero_or`).

The proof is Milnor's. The long exact sequence of the triple $`(X(q + 1), X(q), X(a))` makes
ranks and alternating sums subadditive
({name}`TauCeti.TopTriple.finrank_singularHomology_totalPair_le` and
{name}`TauCeti.TopTriple.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le`), and the
signed sums additive in degree $`n` when $`H_{n+1}(X (q + 1), X q)` vanishes; induction on $`b` adds
one step at a time. The polynomial identity and the lacunary principle are the numerical
consequences {name}`TauCeti.exists_sum_range_monomial_eq_add_mul` and
{name}`TauCeti.eq_of_forall_sum_range_neg_one_pow_mul_le` of these.

For a filtration $`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` indexed by $`\mathbb{N}`,
write
$`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`.
When the steps have finitely generated relative homology in degrees $`\le n`, the defect
$`\sum_j S_n(A(j + 1), A(j)) - S_n(A(N + 1), A(0))` of subadditivity is the sum of the ranks of the
connecting maps $`H_{n+1}(A (j + 2), A (j + 1)) \longrightarrow H_n(A (j + 1), A 0)` of the triples
$`(A(j + 2), A(j + 1), A(0))` ({forward}`Monotone.sum_range_finrank_range_singularHomologyδ_eq`).
When a compact band of a Morse function is cut at regular values into pieces containing at most one
critical value each, every piece satisfies the Morse inequalities with equality, so each coefficient
of the polynomial measuring the failure of the Morse inequalities to be equalities is a sum of ranks
of connecting maps along the resulting filtration by sublevels. A coarser filtration can hide
cancellations within a piece, and then these ranks need not recover the coefficients.

Over any abelian coefficient category, membership in a Serre class $`Q` passes along an
$`\mathbb{N}`-indexed filtration: if every step $`H_i(A (j + 1), A j)` lies in $`Q`, so does
$`H_i(A (N + 1), A 0)` ({name}`TauCeti.prop_singularHomology_ofInclusion_of_monotone`). For $`Q` the
zero objects this is the vanishing case of the weak inequalities.

The $`\mathbb{N}`-indexed filtrations also have the statements above, with the steps finitely
generated in every degree: finiteness
({forward}`TauCeti.finite_singularHomology_ofInclusion_of_monotone`), the weak and strong
inequalities ({forward}`TauCeti.finrank_singularHomology_ofInclusion_le_sum_of_monotone` and
{forward}`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le_of_monotone`),
Euler's equality
({forward}`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq_of_monotone`),
the polynomial identity, whose coefficients are there the sums of ranks of connecting maps above
({forward}`TauCeti.exists_sum_range_monomial_singularHomology_ofInclusion_eq_add_mul_of_monotone`),
and the lacunary principle
({forward}`TauCeti.finrank_singularHomology_ofInclusion_eq_sum_of_monotone`). The sublevel
filtrations of {module -checked}`TauCeti.AlgebraicTopology.Singular.Sublevel` use these.

Applied to the sublevels $`X(q) = \{f \le a(q)\}` of a function $`f` cut at an increasing sequence
of values $`a(q)`, these are the Morse inequalities, with $`c_i` collecting the contributions of the
bands $`f^{-1}[a q, a (q + 1)]`. For a Morse function a band containing one critical value has the
relative homology of one $`i`-cell for each critical point of index $`i` in it. For a Morse–Bott
function it has that of the negative disc bundles of its critical submanifolds, by Bott's theorem;
with these contributions the statements above are the Morse–Bott inequalities.

When the filtration is finite, $`X a = \emptyset` and $`X(b) = Y`, the spectral sequence of the
filtration ({name}`TauCeti.filteredSpaceSpectralSequence`) converges to the homology of $`Y`, and
the dimensions add up: if $`H_n(Y; V)` is finite-dimensional, then on every page $`r \ge 2` with
$`r \ge b - a + 1` its dimension is the sum of the dimensions of the objects of total degree $`-n`
({forward}`Monotone.finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X`).
These objects are the graded pieces of the filtration of $`H_n(Y; V)` by the images of the
$`H_n(X(q); V)`. In the homological indexing
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), on every page $`r \ge 1` with
$`r \ge b - a` the dimension of $`H_n(Y; V)` is the sum of the dimensions of the objects
$`E^r_{p, n - p}` over the steps $`a < p \le b`, by
{forward}`Monotone.finrank_singularHomology_eq_sum_finrank_filteredSpaceHomologicalSpectralSequence_page_X`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Section 2.2, the convergence of the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits Module
open Polynomial (monomial)
open scoped Polynomial

universe w

section Int

variable {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X) {k : Type*} [Ring k]
  [IsNoetherianRing k] (V : ModuleCat.{w} k)

namespace TauCeti

/-- The triple {lean}`(X (b + 1), X b, X a)` of a filtration, for $`a \le b`. Its inner, outer and
total pairs are, by definition of {name}`TopTriple.ofInclusions`, the pairs
{name}`TopPair.ofInclusion` of {lean}`X a ⊆ X b`, {lean}`X b ⊆ X (b + 1)` and
{lean}`X a ⊆ X (b + 1)`; the proofs below pass finiteness and ranks between the two descriptions. -/
private abbrev stepTriple {a b : ℤ} (hab : a ≤ b) : TopTriple.{w} :=
  TopTriple.ofInclusions (hX hab) (hX (lt_add_one b).le)

end TauCeti

namespace Monotone

open TauCeti

/-- *Finiteness along a filtration.* If the steps $`(X(q + 1), X(q))`, $`a \le q < b`, have
finitely generated relative homology in degree {lean}`n`, so does {lean}`(X b, X a)`. -/
theorem finite_singularHomology_ofInclusion_of_forall_mem_Ico {a b : ℤ} (hab : a ≤ b) (n : ℕ)
    (h : ∀ q ∈ Finset.Ico a b, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n : ModuleCat k)) :
    Module.Finite k ((TopPair.ofInclusion (hX hab)).singularHomology V n : ModuleCat k) := by
  induction b, hab using Int.leInduction with
  | base =>
    have := ModuleCat.isZero_iff_subsingleton.1
      (TopPair.isZero_singularHomology_ofInclusion_self V (X a) n)
    infer_instance
  | succ b hab ih =>
    have : Module.Finite k ((TopTriple.innerPair.obj (stepTriple hX hab)).singularHomology V n :
        ModuleCat k) := ih fun q hq ↦ h q (Finset.Ico_subset_Ico_right (lt_add_one b).le hq)
    have : Module.Finite k ((TopTriple.outerPair.obj (stepTriple hX hab)).singularHomology V n :
        ModuleCat k) := h b (Finset.mem_Ico.2 ⟨hab, lt_add_one b⟩)
    exact (stepTriple hX hab).finite_singularHomology_totalPair V n

variable [HasRankNullity.{w} k]

/-- *The weak inequalities along a filtration.* If the steps $`(X(q + 1), X(q))`, $`a \le q < b`,
have finitely generated relative homology in degree {lean}`n`, the rank of $`H_n(X b, X a)` is at
most the sum of the ranks of the $`H_n(X (q + 1), X q)`. -/
theorem finrank_singularHomology_ofInclusion_le_sum {a b : ℤ} (hab : a ≤ b) (n : ℕ)
    (h : ∀ q ∈ Finset.Ico a b, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n : ModuleCat k)) :
    finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V n : ModuleCat k) ≤
      ∑ q ∈ Finset.Ico a b,
        finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n :
          ModuleCat k) := by
  induction b, hab using Int.leInduction with
  | base =>
    have := ModuleCat.isZero_iff_subsingleton.1
      (TopPair.isZero_singularHomology_ofInclusion_self V (X a) n)
    simp [finrank_zero_of_subsingleton]
  | succ b hab ih =>
    have h' : ∀ q ∈ Finset.Ico a b, Module.Finite k
        ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n : ModuleCat k) :=
      fun q hq ↦ h q (Finset.Ico_subset_Ico_right (lt_add_one b).le hq)
    have : Module.Finite k ((TopTriple.innerPair.obj (stepTriple hX hab)).singularHomology V n :
        ModuleCat k) := hX.finite_singularHomology_ofInclusion_of_forall_mem_Ico V hab n h'
    have : Module.Finite k ((TopTriple.outerPair.obj (stepTriple hX hab)).singularHomology V n :
        ModuleCat k) := h b (Finset.mem_Ico.2 ⟨hab, lt_add_one b⟩)
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hab]
    exact ((stepTriple hX hab).finrank_singularHomology_totalPair_le V n).trans
      (Nat.add_le_add_right (ih h') _)

/-- *The strong inequalities along a filtration.* If the steps $`(X(q + 1), X(q))`, $`a \le q < b`,
have finitely generated relative homology in degrees $`\le n`, then the alternating sum
$`\operatorname{rank} H_n(X b, X a) - \operatorname{rank} H_{n-1}(X b, X a) + \cdots \pm \operatorname{rank} H_0(X b, X a)`
is at most the corresponding alternating sum of the summed ranks
$`\sum_q \operatorname{rank} H_i(X (q + 1), X q)`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le {a b : ℤ}
    (hab : a ≤ b) (n : ℕ) (h : ∀ q ∈ Finset.Ico a b, ∀ i ≤ n, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i : ModuleCat k)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V i : ModuleCat k) ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * ∑ q ∈ Finset.Ico a b,
        (finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
          ModuleCat k) : ℤ) := by
  induction b, hab using Int.leInduction with
  | base =>
    have (i : ℕ) := ModuleCat.isZero_iff_subsingleton.1
      (TopPair.isZero_singularHomology_ofInclusion_self V (X a) i)
    simp [finrank_zero_of_subsingleton]
  | succ b hab ih =>
    have h' : ∀ q ∈ Finset.Ico a b, ∀ i ≤ n, Module.Finite k
        ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i : ModuleCat k) :=
      fun q hq ↦ h q (Finset.Ico_subset_Ico_right (lt_add_one b).le hq)
    refine ((stepTriple hX hab).sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le
      V n (fun i hi ↦ hX.finite_singularHomology_ofInclusion_of_forall_mem_Ico V hab i
        fun q hq ↦ h' q hq i hi) (h b (Finset.mem_Ico.2 ⟨hab, lt_add_one b⟩))).trans ?_
    simp only [← Finset.sum_Ico_add_eq_sum_Ico_add_one hab, mul_add, Finset.sum_add_distrib]
    exact add_le_add_left (ih h') _

/-- *Euler's equality along a filtration.* If the steps $`(X(q + 1), X(q))`, $`a \le q < b`, have
finitely generated relative homology in degrees $`\le n` and vanishing homology in degree $`n + 1`,
then
$`\sum_{i=0}^n (-1)^i \operatorname{rank} H_i(X(b), X(a)) = \sum_{i=0}^n (-1)^i \sum_q \operatorname{rank} H_i(X(q + 1), X(q))`.
-/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq {a b : ℤ}
    (hab : a ≤ b) {n : ℕ} (h : ∀ q ∈ Finset.Ico a b, ∀ i ≤ n, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i : ModuleCat k))
    (hn : ∀ q ∈ Finset.Ico a b,
      IsZero ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V i : ModuleCat k) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ∑ q ∈ Finset.Ico a b,
        (finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
          ModuleCat k) : ℤ) := by
  induction b, hab using Int.leInduction with
  | base =>
    have (i : ℕ) := ModuleCat.isZero_iff_subsingleton.1
      (TopPair.isZero_singularHomology_ofInclusion_self V (X a) i)
    simp [finrank_zero_of_subsingleton]
  | succ b hab ih =>
    have hsub : Finset.Ico a b ⊆ Finset.Ico a (b + 1) :=
      Finset.Ico_subset_Ico_right (lt_add_one b).le
    have hb : b ∈ Finset.Ico a (b + 1) := Finset.mem_Ico.2 ⟨hab, lt_add_one b⟩
    refine ((stepTriple hX hab).sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq V
      n (fun i hi ↦ hX.finite_singularHomology_ofInclusion_of_forall_mem_Ico V hab i
        fun q hq ↦ h q (hsub hq) i hi) (h b hb) (hn b hb)).trans ?_
    simp only [← Finset.sum_Ico_add_eq_sum_Ico_add_one hab, mul_add, Finset.sum_add_distrib]
    exact congrArg (· + _) (ih (fun q hq ↦ h q (hsub hq)) fun q hq ↦ hn q (hsub hq))

/-- *The Morse polynomial identity along a filtration.* Let the steps $`(X(q + 1), X(q))`,
$`a \le q < b`, have finitely generated relative homology in degrees $`\le n` and vanishing homology
in degree $`n + 1`. Write $`b_i = \operatorname{rank} H_i(X b, X a)` and
$`c_i = \sum_q \operatorname{rank} H_i(X (q + 1), X q)`. Then
$`\sum_{i=0}^n c_i t^i = \sum_{i=0}^n b_i t^i + (1 + t) Q(t)` for a polynomial $`Q` with natural
number coefficients whose coefficient of $`t^i` is, for $`i < n`, the gap
$`(c_i - c_{i-1} + \cdots \pm c_0) - (b_i - b_{i-1} + \cdots \pm b_0)` in the $`i`-th strong
inequality, and is zero for $`i \ge n`. -/
theorem exists_sum_range_monomial_sum_finrank_singularHomology_ofInclusion_eq_add_mul {a b : ℤ}
    (hab : a ≤ b) {n : ℕ} (h : ∀ q ∈ Finset.Ico a b, ∀ i ≤ n, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i : ModuleCat k))
    (hn : ∀ q ∈ Finset.Ico a b,
      IsZero ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V (n + 1))) :
    ∃ Q : ℕ[X], ∑ i ∈ Finset.range (n + 1), monomial i (∑ q ∈ Finset.Ico a b,
        finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
          ModuleCat k)) =
        ∑ i ∈ Finset.range (n + 1),
          monomial i (finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V i :
            ModuleCat k)) + (1 + Polynomial.X) * Q ∧
      (∀ i < n, (Q.coeff i : ℤ) =
        ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * ∑ q ∈ Finset.Ico a b,
          (finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V j :
            ModuleCat k) : ℤ) -
        ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) *
          finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V j : ModuleCat k)) ∧
      ∀ i, n ≤ i → Q.coeff i = 0 := by
  obtain ⟨Q, hQ, hcoeff, hzero⟩ := TauCeti.exists_sum_range_monomial_eq_add_mul
    (b := fun i ↦ finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V i : ModuleCat k))
    (c := fun i ↦ ∑ q ∈ Finset.Ico a b,
      finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
        ModuleCat k)) (n := n)
    (fun m hm ↦ by
      simpa only [Nat.cast_sum] using
        hX.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le V hab m
          fun q hq i hi ↦ h q hq i (hi.trans hm.le))
    (by
      simpa only [Nat.cast_sum] using
        hX.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq V hab h hn)
  refine ⟨Q, hQ, fun i hi ↦ ?_, hzero⟩
  simpa only [Nat.cast_sum] using hcoeff i hi

/-- *The lacunary principle along a filtration.* Let the steps $`(X(q + 1), X(q))`, $`a \le q < b`,
have finitely generated relative homology in every degree, and write
$`c_i = \sum_q \operatorname{rank} H_i(X (q + 1), X q)`. If no two consecutive $`c_i` are both
nonzero, then $`\operatorname{rank} H_n(X b, X a) = c_n` for every {lean}`n`. -/
theorem finrank_singularHomology_ofInclusion_eq_sum_of_eq_zero_or {a b : ℤ} (hab : a ≤ b)
    (h : ∀ q ∈ Finset.Ico a b, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i : ModuleCat k))
    (hc : ∀ i, ∑ q ∈ Finset.Ico a b,
        finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
          ModuleCat k) = 0 ∨
      ∑ q ∈ Finset.Ico a b,
        finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V (i + 1) :
          ModuleCat k) = 0) (n : ℕ) :
    finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V n : ModuleCat k) =
      ∑ q ∈ Finset.Ico a b,
        finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n :
          ModuleCat k) :=
  congrFun (TauCeti.eq_of_forall_sum_range_neg_one_pow_mul_le
    (b := fun i ↦ finrank k ((TopPair.ofInclusion (hX hab)).singularHomology V i : ModuleCat k))
    (c := fun i ↦ ∑ q ∈ Finset.Ico a b,
      finrank k ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V i :
        ModuleCat k))
    (fun m ↦ by
      simpa only [Nat.cast_sum] using
        hX.sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le V hab m
          fun q hq i _ ↦ h q hq i) hc) n

end Monotone

end Int

section Int

variable {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X) {k : Type*} [Ring k]
  [IsNoetherianRing k] [StrongRankCondition k] [HasRankNullity.{w} k] (V : ModuleCat.{w} k)

namespace Monotone

open TauCeti

/-- *The dimension of the homology of a finitely filtered space.* Let {lean}`X : ℤ → Set Y` be an
increasing family of subsets of {lean}`Y` with {lean}`X a = ∅` and $`X(b) = Y`, and let $`H_n(Y; V)`
be finite-dimensional. On every page $`r \ge 2` with $`b - a + 1 \le r` of the spectral sequence of
the filtration, the dimension of $`H_n(Y; V)` is the sum, over $`a \le q < b`, of the dimensions of
the objects at $`(-n - q, q)`, the positions of total degree $`-n`. These pages are the limit page,
so this is the numerical form of the strong convergence
{name}`TauCeti.filteredSpaceSpectralSequencePageXIsoGradedOfFinite`. -/
theorem finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X {a b : ℤ}
    (hab : a ≤ b) (ha : X a = ∅) (hb : X b = Set.univ) (n : ℕ)
    [Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj V).obj
      Y)]
    {r : ℤ} (hr : 2 ≤ r) (hrab : b - a + 1 ≤ r) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj V).obj Y) =
      ∑ q ∈ Finset.Ico a b,
        finrank k (((filteredSpaceSpectralSequence V hX).page r).X (-n - q, q) : ModuleCat k) := by
  -- The abutment in degree `-n` is `Hₙ(Y; V)`, filtered with `F_a = 0` and `F_b` everything.
  let e : (filteredSpaceSpectralObject V hX).abutment (-n) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj V).obj Y :=
    chainFiltrationAbutmentIso
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{w} k)).obj V) hX n
  have : Module.Finite k ((filteredSpaceSpectralObject V hX).abutment (-n)) :=
    Module.Finite.equiv e.symm.toLinearEquiv
  rw [← e.toLinearEquiv.finrank_eq, (filteredSpaceSpectralObject V hX).finrank_abutment_eq_sum hab
    (CochainComplex.isZero_filtrationAbutmentFiltration _ _ (singularChainFiltration_eq_bot V ha) _)
    (CochainComplex.isIso_filtrationAbutmentFiltrationι _ _ (chainFiltration_eq_top _ hb) _)]
  -- On the page `r` each object of total degree `-n` is the corresponding graded piece.
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ico.1 hq
  rw [(filteredSpaceSpectralSequencePageXIsoGradedOfFinite V hX ha hb r hr (-n - q, q) (by lia)
    (by lia)).toLinearEquiv.finrank_eq, sub_add_cancel]

/-- *The dimension of the homology of a finitely filtered space, in the homological indexing.* Let
{lean}`X : ℤ → Set Y` be an increasing family of subsets of {lean}`Y` with {lean}`X a = ∅` and
$`X(b) = Y`, and let $`H_n(Y; V)` be finite-dimensional. On every page $`r \ge 1` with
$`b - a \le r` of the homological spectral sequence of the filtration
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), the dimension of $`H_n(Y; V)` is the
sum, over $`a < p \le b`, of the dimensions of the objects $`E^r_{p, n - p}` of total degree
{lean}`n`. These pages are the limit page, so this is the numerical form of the strong convergence
{name}`TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite`. If $`b < a`, then
$`Y = X b \subseteq X a` is empty, and both sides vanish. -/
theorem finrank_singularHomology_eq_sum_finrank_filteredSpaceHomologicalSpectralSequence_page_X
    {a b : ℤ} (ha : X a = ∅) (hb : X b = Set.univ) (n : ℕ)
    [Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj V).obj
      Y)]
    {r : ℤ} (hr : 1 ≤ r) (hrab : b - a ≤ r) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj V).obj Y) =
      ∑ p ∈ Finset.Ioc a b,
        finrank k (((filteredSpaceHomologicalSpectralSequence V hX).page r).X (p, n - p) :
          ModuleCat k) := by
  by_cases hab : a ≤ b
  · rw [hX.finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X V hab ha hb
      n (r := r + 1) (by lia) (by lia)]
    -- The step `q` sits at `(-n - q, q)` on page `r + 1` of the cohomological indexing, and at
    -- `(q + 1, n - (q + 1))` on page `r` of the homological one.
    refine Finset.sum_nbij' (· + 1) (· - 1) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) fun q _ ↦ ?_
    · simp only [Finset.mem_Ico, Finset.mem_Ioc] at hq ⊢
      lia
    · simp only [Finset.mem_Ico, Finset.mem_Ioc] at hp ⊢
      lia
    · exact (CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl
        (q + 1) (n - (q + 1)) (-n - q) q (by lia) (by lia)).toLinearEquiv.finrank_eq.symm
  · -- Otherwise `X a` contains `X b = Y`, so it is all of `Y` as well as empty.
    have ha' : X a = Set.univ := Set.eq_univ_of_univ_subset (hb ▸ hX (not_le.1 hab).le)
    rw [Finset.Ioc_eq_empty_of_le (not_le.1 hab).le, Finset.sum_empty,
      hX.finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X V le_rfl ha
        ha' n le_rfl (by lia), Finset.Ico_self, Finset.sum_empty]

end Monotone

end Int

/-! ### Finite filtrations indexed by $`\mathbb{N}` -/

section Nat

variable {Y : TopCat.{w}} {A : ℕ → Set Y} (hA : Monotone A) {k : Type*} [Ring k]
  [IsNoetherianRing k] (V : ModuleCat.{w} k)

namespace TauCeti

/-- *Finiteness along a filtration.* If $`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)`
and every step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated, then so is
$`H_i(A (N + 1), A 0)`. -/
theorem finite_singularHomology_ofInclusion_of_monotone {N : ℕ} (i : ℕ)
    (hfin : ∀ j ≤ N, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) :
    Module.Finite k
      ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i : ModuleCat k) := by
  induction N with
  | zero => exact hfin 0 le_rfl
  | succ N ih =>
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have : Module.Finite k ((TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k) :=
      ih fun j hj ↦ hfin j (hj.trans N.le_succ)
    have : Module.Finite k ((TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k) :=
      hfin (N + 1) le_rfl
    exact T.finite_singularHomology_totalPair V i

end TauCeti

variable [HasRankNullity.{w} k]

namespace Monotone

open TauCeti

/-- *The rank count along a filtration.* Let
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` be subspaces of a space such that every
step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated in degrees $`i \le n`, and write
$`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`.
Then the defect of subadditivity of $`S_n` along the filtration,
$`S_n(A 1, A 0) + \cdots + S_n(A (N + 1), A N) - S_n(A (N + 1), A 0)`, is the sum over $`j < N` of
the ranks of the connecting maps
$`H_{n+1}(A (j + 2), A (j + 1)) \longrightarrow H_n(A (j + 1), A 0)` of the triples
$`(A(j + 2), A(j + 1), A(0))`. -/
theorem sum_range_finrank_range_singularHomologyδ_eq {N : ℕ} (n : ℕ)
    (hfin : ∀ j ≤ N, ∀ i ≤ n, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) :
    (∑ j ∈ Finset.range N, finrank k (LinearMap.range
        ((TopTriple.ofInclusions (hA (Nat.zero_le (j + 1))) (hA (j + 1).le_succ)
          ).singularHomologyδ V (n + 1) n rfl).hom) : ℤ) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) -
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
            ModuleCat k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- Add the triple `(A (N + 2), A (N + 1), A 0)` to the filtration of `A (N + 1)`.
    have hfin' (j : ℕ) (hj : j ≤ N) := hfin j (hj.trans N.le_succ)
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have hinner (i : ℕ) (hi : i ≤ n) : Module.Finite k
        ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i : ModuleCat k) :=
      finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦ hfin' j hj i hi
    -- The pairs of `T` are the inclusions of `A 0 ⊆ A (N + 1) ⊆ A (N + 2)`, by
    -- `TopTriple.innerPair_obj_ofInclusions` and its siblings, which hold by `rfl`.
    have h : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        ((finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
            ModuleCat k) : ℤ) -
          finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1 + 1)))).singularHomology V i :
            ModuleCat k) +
          finrank k ((TopPair.ofInclusion (hA (N + 1).le_succ)).singularHomology V i :
            ModuleCat k)) =
        finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) :=
      T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V n hinner (hfin (N + 1) le_rfl)
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    rw [Finset.sum_range_succ, ih hfin', Finset.sum_range_succ _ (N + 1)]
    linarith

end Monotone

namespace TauCeti

/-- *The weak Morse inequalities of a filtration.* If
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` and every step $`H_i(A (j + 1), A j)`,
$`j \le N`, is finitely generated, then $`\operatorname{rank} H_i(A (N + 1), A 0)` is at most the
sum of the ranks of the steps. -/
theorem finrank_singularHomology_ofInclusion_le_sum_of_monotone {N : ℕ} (i : ℕ)
    (hfin : ∀ j ≤ N, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) :
    finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
        ModuleCat k) ≤
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) := by
  induction N with
  | zero => rw [Finset.sum_range_one]
  | succ N ih =>
    -- Add the triple `(A (N + 2), A (N + 1), A 0)` to the filtration of `A (N + 1)`.
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have : Module.Finite k ((TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k) :=
      finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦ hfin j (hj.trans N.le_succ)
    have : Module.Finite k ((TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k) :=
      hfin (N + 1) le_rfl
    rw [Finset.sum_range_succ]
    exact (T.finrank_singularHomology_totalPair_le V i).trans
      (Nat.add_le_add_right (ih fun j hj ↦ hfin j (hj.trans N.le_succ)) _)

/-- *The strong Morse inequalities of a filtration.* Let
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` be subspaces of a space such that every
step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated in every degree, and write
$`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`.
Then $`S_n(A (N + 1), A 0) \le S_n(A 1, A 0) + \cdots + S_n(A (N + 1), A N)`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le_of_monotone {N : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
          ModuleCat k) ≤
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) := by
  -- The difference is a sum of ranks of connecting maps.
  rw [← sub_nonneg,
    ← hA.sum_range_finrank_range_singularHomologyδ_eq V n fun j hj i _ ↦ hfin j hj i]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- *Euler's equality for a filtration.* Let
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` be subspaces of a space such that every
step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated in every degree. If no step has
homology in degree $`n + 1`, then
$`\sum_{i=0}^n (-1)^i \operatorname{rank} H_i(A(N + 1), A(0)) = \sum_j \sum_{i=0}^n (-1)^i \operatorname{rank} H_i(A(j + 1), A(j))`.
-/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq_of_monotone {N : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) {n : ℕ}
    (hzero : ∀ j ≤ N, Limits.IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V
      (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
          ModuleCat k) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) := by
  induction N with
  | zero => rw [Finset.sum_range_one]
  | succ N ih =>
    -- Add the triple `(A (N + 2), A (N + 1), A 0)`, whose outer pair has no homology in degree
    -- `n + 1`, to the filtration of `A (N + 1)`.
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have hinner (i : ℕ) :
        Module.Finite k ((TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k) :=
      finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦
        hfin j (hj.trans N.le_succ) i
    rw [Finset.sum_range_succ _ (N + 1), ← ih (fun j hj ↦ hfin j (hj.trans N.le_succ))
      fun j hj ↦ hzero j (hj.trans N.le_succ)]
    exact T.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq V n
      (fun i _ ↦ hinner i) (fun i _ ↦ hfin (N + 1) le_rfl i) (hzero (N + 1) le_rfl)

omit [IsNoetherianRing k] [HasRankNullity.{w} k] in
/-- The sum over the steps of the alternating sums of their ranks is the alternating sum of
the total ranks of the steps. -/
private lemma sum_range_sum_range_mul_finrank_eq {N : ℕ} (s : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), s i *
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) =
      ∑ i ∈ Finset.range (n + 1), s i * ((∑ j ∈ Finset.range (N + 1),
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) :
          ℕ) : ℤ) := by
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum, Finset.mul_sum]

/-- *The Morse polynomial identity of a filtration.* Let
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` be subspaces of a space such that every
step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated in every degree and no step has
homology in degree $`n + 1`. Write $`b_i = \operatorname{rank} H_i(A (N + 1), A 0)` and
$`c_i = \sum_j \operatorname{rank} H_i(A(j + 1), A(j))`. Then
$`\sum_{i=0}^n c_i t^i = \sum_{i=0}^n b_i t^i + (1 + t) Q(t)` for a polynomial $`Q` with natural
number coefficients. For $`i < n` the coefficient of $`t^i` in $`Q` is the sum over $`j < N` of the
ranks of the connecting maps $`H_{i+1}(A (j + 2), A (j + 1)) \longrightarrow H_i(A (j + 1), A 0)` of
the triples $`(A(j + 2), A(j + 1), A(0))`, and for $`i \ge n` it is zero. -/
theorem exists_sum_range_monomial_singularHomology_ofInclusion_eq_add_mul_of_monotone {N : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) {n : ℕ}
    (hzero : ∀ j ≤ N, Limits.IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V
      (n + 1))) :
    ∃ Q : ℕ[X], ∑ i ∈ Finset.range (n + 1), monomial i (∑ j ∈ Finset.range (N + 1),
          finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) =
        ∑ i ∈ Finset.range (n + 1), monomial i
          (finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
            ModuleCat k)) + (1 + Polynomial.X) * Q ∧
      (∀ i < n, Q.coeff i = ∑ j ∈ Finset.range N, finrank k (LinearMap.range
        ((TopTriple.ofInclusions (hA (Nat.zero_le (j + 1))) (hA (j + 1).le_succ)
          ).singularHomologyδ V (i + 1) i rfl).hom)) ∧
      ∀ i, n ≤ i → Q.coeff i = 0 := by
  obtain ⟨Q, hQ, hcoeff, hzero'⟩ := TauCeti.exists_sum_range_monomial_eq_add_mul
    (b := fun i ↦ finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
      ModuleCat k))
    (c := fun i ↦ ∑ j ∈ Finset.range (N + 1),
      finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k))
    (n := n)
    (fun m _ ↦ (sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le_of_monotone
      hA V hfin m).trans_eq (sum_range_sum_range_mul_finrank_eq hA V _ m))
    ((sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq_of_monotone hA V hfin
      hzero).trans (sum_range_sum_range_mul_finrank_eq hA V _ n))
  refine ⟨Q, hQ, fun i hi ↦ ?_, hzero'⟩
  -- Both the coefficient and the sum of ranks are the gap in the `i`-th strong inequality.
  have h := hA.sum_range_finrank_range_singularHomologyδ_eq V i fun j hj l _ ↦ hfin j hj l
  rw [sum_range_sum_range_mul_finrank_eq hA V _ i, ← hcoeff i hi] at h
  exact_mod_cast h.symm

/-- *The lacunary principle for a filtration.* Let
$`A 0 \subseteq A 1 \subseteq \cdots \subseteq A (N + 1)` be subspaces of a space such that every
step $`H_i(A (j + 1), A j)`, $`j \le N`, is finitely generated in every degree, and write
$`c_i = \sum_j \operatorname{rank} H_i(A(j + 1), A(j))`. If of any two consecutive $`c_i` one
vanishes, then $`\operatorname{rank} H_n(A (N + 1), A 0) = c_n` for every {lean}`n`. -/
theorem finrank_singularHomology_ofInclusion_eq_sum_of_monotone {N : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k))
    (hc : ∀ i, ∑ j ∈ Finset.range (N + 1),
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) = 0 ∨
      ∑ j ∈ Finset.range (N + 1), finrank k
        ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (i + 1) : ModuleCat k) = 0)
    (n : ℕ) :
    finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V n :
        ModuleCat k) =
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V n : ModuleCat k) :=
  congrFun (eq_of_forall_sum_range_neg_one_pow_mul_le
    (b := fun i ↦ finrank k ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
      ModuleCat k))
    (c := fun i ↦ ∑ j ∈ Finset.range (N + 1),
      finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k))
    (fun m ↦ (sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_le_of_monotone
      hA V hfin m).trans_eq (sum_range_sum_range_mul_finrank_eq hA V _ m)) hc) n

end TauCeti

end Nat
