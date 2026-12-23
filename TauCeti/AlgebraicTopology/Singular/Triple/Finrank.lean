/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.LinearAlgebra.Exact
import TauCeti.Algebra.BigOperators.AlternatingSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Ranks of relative homology along the long exact sequence of a triple

Let $`B \subseteq A \subseteq X` be a triple of spaces and $`V` a module over a ring $`k`, and write
$`H_i(-)` for relative singular homology with coefficients in $`V`. The long exact sequence of the
triple

$`\cdots \longrightarrow H_{n+1}(X, A) \longrightarrow H_n(A, B) \longrightarrow H_n(X, B) \longrightarrow H_n(X, A) \longrightarrow \cdots \longrightarrow H_0(X, A) \longrightarrow 0`

controls the homology of $`(X, B)` by that of $`(A, B)` and $`(X, A)`. Over a noetherian ring,
$`H_n(X, B)` is finitely generated when $`H_n(A, B)` and $`H_n(X, A)` are
({forward}`TauCeti.TopTriple.finite_singularHomology_totalPair`). Over a ring with the rank–nullity
property ({name}`HasRankNullity`), such as a division ring or a commutative domain like
$`\mathbb{Z}`, the ranks satisfy:

* $`\operatorname{rank} H_n(X, B) \le \operatorname{rank} H_n(A, B) + \operatorname{rank} H_n(X, A)`
  when $`H_n(A, B)` and $`H_n(X, A)` are finitely generated
  ({forward}`TauCeti.TopTriple.finrank_singularHomology_totalPair_le`);
* when the homology of $`(A, B)` and $`(X, A)` is finitely generated through degree $`n`, the
  alternating sums
  $`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`
  satisfy
  $`S_n(A, B) - S_n(X, B) + S_n(X, A) = \operatorname{rank} im (H_{n+1}(X, A) \longrightarrow H_n(A, B))`
  ({forward}`TauCeti.TopTriple.sum_range_neg_one_pow_mul_finrank_singularHomology_eq`). Hence $`S_n`
  is subadditive, $`S_n(X, B) \le S_n(A, B) + S_n(X, A)`
  ({forward}`TauCeti.TopTriple.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le`),
  and when moreover $`H_{n+1}(X, A)` vanishes, the alternating sums with signs $`(-1)^i` are
  additive
  ({forward}`TauCeti.TopTriple.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq`).

Milnor derives the Morse inequalities from these two subadditivity properties, applied to the
triples of sublevels of a Morse function; the filtration consequences are in
{module -checked}`TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

public section

noncomputable section

open CategoryTheory Module

universe w

namespace TauCeti.TopTriple

variable (T : TopTriple.{w})

variable {k : Type*} [Ring k] (V : ModuleCat.{w} k)

/-- Exactness of $`H_n(A, B) \longrightarrow H_n(X, B) \longrightarrow H_n(X, A)` as linear maps. -/
private lemma exact_total (n : ℕ) :
    Function.Exact (TopPair.singularHomologyMap (innerToTotal.app T) V n).hom
      (TopPair.singularHomologyMap (totalToOuter.app T) V n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (T.singularHomology_exact_total V n)

/-- *Finiteness along a triple.* Over a noetherian ring, if $`H_n(A, B)` and $`H_n(X, A)` are
finitely generated, so is $`H_n(X, B)`. -/
theorem finite_singularHomology_totalPair [IsNoetherianRing k] (n : ℕ)
    [Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat k)]
    [Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat k)] :
    Module.Finite k ((totalPair.obj T).singularHomology V n : ModuleCat k) :=
  (T.exact_total V n).moduleFinite

variable [StrongRankCondition k] [HasRankNullity.{w} k]

/-- *Subadditivity of rank along a triple.* If $`H_n(A, B)` and $`H_n(X, A)` are finitely generated,
then
$`\operatorname{rank} H_n(X, B) \le \operatorname{rank} H_n(A, B) + \operatorname{rank} H_n(X, A)`.
-/
theorem finrank_singularHomology_totalPair_le (n : ℕ)
    [Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat k)]
    [Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat k)] :
    finrank k ((totalPair.obj T).singularHomology V n : ModuleCat k) ≤
      finrank k ((innerPair.obj T).singularHomology V n : ModuleCat k) +
        finrank k ((outerPair.obj T).singularHomology V n : ModuleCat k) := by
  set f := (TopPair.singularHomologyMap (innerToTotal.app T) V n).hom
  set g := (TopPair.singularHomologyMap (totalToOuter.app T) V n).hom
  -- `rank Hₙ(X, B) = rank im f + rank im g` by exactness.
  rw [(T.exact_total V n).finrank_eq_finrank_range_add_finrank_range]
  exact add_le_add (LinearMap.finrank_range_le f) (Submodule.finrank_le (LinearMap.range g))

/-- The rank count along the long exact sequence of a triple, with the signs $`(-1)^i` of
{name}`TauCeti.sum_range_neg_one_pow_finrank_eq_of_exact`. -/
private lemma sum_range_neg_one_pow_mul_finrank_eq (n : ℕ)
    (hinner : ∀ i ≤ n, Module.Finite k ((innerPair.obj T).singularHomology V i : ModuleCat k))
    (houter : ∀ i ≤ n, Module.Finite k ((outerPair.obj T).singularHomology V i : ModuleCat k)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        ((finrank k ((innerPair.obj T).singularHomology V i : ModuleCat k) : ℤ) -
          finrank k ((totalPair.obj T).singularHomology V i : ModuleCat k) +
          finrank k ((outerPair.obj T).singularHomology V i : ModuleCat k)) =
      (-1) ^ n * finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) := by
  have hgδ (i : ℕ) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (T.singularHomology_exact_outer V (i + 1) i rfl)
  have hδf (i : ℕ) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (T.singularHomology_exact_inner V (i + 1) i rfl)
  have hg := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (TopPair.singularHomologyMap (totalToOuter.app T) V 0))
  exact sum_range_neg_one_pow_finrank_eq_of_exact
    (A := fun i ↦ ((innerPair.obj T).singularHomology V i : ModuleCat k))
    (B := fun i ↦ ((totalPair.obj T).singularHomology V i : ModuleCat k))
    (C := fun i ↦ ((outerPair.obj T).singularHomology V i : ModuleCat k))
    (f := fun i ↦ (TopPair.singularHomologyMap (innerToTotal.app T) V i).hom)
    (g := fun i ↦ (TopPair.singularHomologyMap (totalToOuter.app T) V i).hom)
    (δ := fun i ↦ (T.singularHomologyδ V (i + 1) i rfl).hom) (T.exact_total V) hgδ hδf hg n
    hinner houter

/-- *The rank count along the long exact sequence of a triple.* If the relative homology of
$`(A, B)` and of $`(X, A)` is finitely generated through degree {lean}`n`, then the alternating sums
through degree {lean}`n` satisfy
$`S_n(A, B) - S_n(X, B) + S_n(X, A) = \operatorname{rank} im (H_{n+1}(X, A) \longrightarrow H_n(A, B))`,
where
$`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`.
-/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_eq (n : ℕ)
    (hinner : ∀ i ≤ n, Module.Finite k ((innerPair.obj T).singularHomology V i : ModuleCat k))
    (houter : ∀ i ≤ n, Module.Finite k ((outerPair.obj T).singularHomology V i : ModuleCat k)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        ((finrank k ((innerPair.obj T).singularHomology V i : ModuleCat k) : ℤ) -
          finrank k ((totalPair.obj T).singularHomology V i : ModuleCat k) +
          finrank k ((outerPair.obj T).singularHomology V i : ModuleCat k)) =
      finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) := by
  -- Pull the sign `(-1) ^ n` out of the sum, reducing to the identity with signs `(-1) ^ i`.
  -- The sign `(-1) ^ n` then appears squared.
  rw [TauCeti.sum_range_neg_one_pow_sub_mul,
    T.sum_range_neg_one_pow_mul_finrank_eq V n hinner houter, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- *Subadditivity of the alternating sums along a triple.* If the relative homology of $`(A, B)`
and of $`(X, A)` is finitely generated through degree {lean}`n`, then
$`S_n(X, B) \le S_n(A, B) + S_n(X, A)`, where
$`S_n(P) = \operatorname{rank} H_n(P) - \operatorname{rank} H_{n-1}(P) + \cdots \pm \operatorname{rank} H_0(P)`.
-/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le (n : ℕ)
    (hinner : ∀ i ≤ n, Module.Finite k ((innerPair.obj T).singularHomology V i : ModuleCat k))
    (houter : ∀ i ≤ n, Module.Finite k ((outerPair.obj T).singularHomology V i : ModuleCat k)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k ((totalPair.obj T).singularHomology V i : ModuleCat k) ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((innerPair.obj T).singularHomology V i : ModuleCat k) +
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((outerPair.obj T).singularHomology V i : ModuleCat k) := by
  have h := (Nat.cast_nonneg _).trans
    (T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V n hinner houter).ge
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  linarith

/-- *Additivity of the alternating sums along a triple.* If the relative homology of $`(A, B)` and
of $`(X, A)` is finitely generated through degree {lean}`n` and $`H_{n+1}(X, A)` vanishes, then
$`\sum_{i=0}^{n} (-1)^i \operatorname{rank} H_i(X, B) = \sum_{i=0}^{n} (-1)^i \operatorname{rank} H_i(A, B) + \sum_{i=0}^{n} (-1)^i \operatorname{rank} H_i(X, A)`.
-/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq (n : ℕ)
    (hinner : ∀ i ≤ n, Module.Finite k ((innerPair.obj T).singularHomology V i : ModuleCat k))
    (houter : ∀ i ≤ n, Module.Finite k ((outerPair.obj T).singularHomology V i : ModuleCat k))
    (hn : Limits.IsZero ((outerPair.obj T).singularHomology V (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k ((totalPair.obj T).singularHomology V i : ModuleCat k) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
          finrank k ((innerPair.obj T).singularHomology V i : ModuleCat k) +
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
          finrank k ((outerPair.obj T).singularHomology V i : ModuleCat k) := by
  have h := T.sum_range_neg_one_pow_mul_finrank_eq V n hinner houter
  rw [hn.eq_of_src (T.singularHomologyδ V (n + 1) n rfl) 0, ModuleCat.hom_zero,
    LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero] at h
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  linarith

end TauCeti.TopTriple
