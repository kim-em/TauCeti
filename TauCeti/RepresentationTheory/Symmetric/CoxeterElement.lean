/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RepresentationTheory.OfMulAction.Charpoly
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Standard
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of the Coxeter elements of the symmetric group

A Coxeter element of $`S_n`, viewed as the Coxeter group of type $`A_{n-1}` through
{forward_lean}`TauCeti.permCoxeterSystem n`, is a product of all the adjacent transpositions, each
taken once in any order. For $`n \ne 0` it has a single orbit
({name}`TauCeti.sameCycle_wordProd_permCoxeterSystem`), so its order, the Coxeter number of type
$`A_{n-1}`, is $`h = n`. This file computes its eigenvalues.

* For $`n \ne 0`, over any commutative ring $`R`, its characteristic polynomial on the permutation
  representation $`R[\operatorname{Fin}(n)]` is $`X^n - 1`, read off the cycle type.
* On the standard representation $`V_0 \subseteq R[\operatorname{Fin}(n)]` of vectors whose
  coefficients sum to zero, it is $`1 + X + \cdots + X^{n - 1}`. The quotient is the trivial
  representation on $`R`, so we cancel the monic factor $`X - 1`
  ({name}`TauCeti.charpoly_augmentationSubrepresentation_mul_X_sub_one`), even when $`n` is not a
  unit in $`R`.
* Over a field $`K` containing a primitive $`n`-th root of unity $`\zeta`, the eigenvalues on $`V_0`
  are the $`\zeta^e` for the exponents $`e = 1, \ldots, n - 1`, each once; over $`\mathbb{C}` these
  are the $`\exp(2\pi i e / n)`.
* The basic invariants of $`V_0` have degrees $`2, \ldots, n`
  ({name}`TauCeti.map_univ_eq_of_bijective_aeval_standardRepresentation_dual`), so these exponents
  are the degrees lowered by one: for every system of basic invariants with degrees $`d_i`, the
  eigenvalues are the $`\exp(2\pi i (d_i - 1) / h)`. This is the type $`A` case of the relation
  between invariant degrees and Coxeter eigenvalues for a Weyl group.

The value of $`1 + X + \cdots + X^{n - 1}` at $`1` is $`n`. So, over a field $`K` and for
$`n \ge 2`, $`1` is an eigenvalue on $`V_0` exactly when the characteristic of $`K` divides $`n`;
then the constant vectors form a fixed line inside $`V_0`. Over $`\mathbb{C}` it is not an
eigenvalue.

## Main results

* {forward}`TauCeti.charpoly_ofMulAction_wordProd_permCoxeterSystem`: on the permutation
  representation, the characteristic polynomial of a Coxeter element is $`X^n - 1`.
* {forward}`TauCeti.charpoly_standardRepresentation_wordProd_permCoxeterSystem`: on the reflection
  representation it is $`\sum_{i < n} X^i`.
* {forward}`TauCeti.roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem_of_isPrimitiveRoot`:
  its eigenvalues on the reflection representation are the $`\zeta^e`, $`e = 1, \ldots, n - 1`, for
  a primitive $`n`-th root of unity $`\zeta`.
* {forward}`TauCeti.roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem`: over
  $`\mathbb{C}`, they are the $`\exp(2\pi i e / n)`, $`e = 1, \ldots, n - 1`.
* {forward}`TauCeti.roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem_eq_map_degrees`:
  these are the $`\exp(2\pi i (d_i - 1) / n)` over the degrees $`d_i` of any system of basic
  invariants.

## References

* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  §§ 3.16–3.19.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. V, §6, and Plate I.
-/

public section

open Polynomial

namespace TauCeti

variable {n : ℕ} {ω : List (Fin (n - 1))}

/-- *A Coxeter element of $`S_n` on the permutation representation.* A product of all the adjacent
transpositions, each taken once in any order, acts on $`R[\operatorname{Fin}(n)]` with
characteristic polynomial $`X^n - 1`. -/
theorem charpoly_ofMulAction_wordProd_permCoxeterSystem (R : Type*) [CommRing R]
    (hω : ω.Perm (List.finRange (n - 1))) (hn : n ≠ 0) :
    (Representation.ofMulAction R (Equiv.Perm (Fin n)) (Fin n)
      ((permCoxeterSystem n).wordProd ω)).charpoly = X ^ n - 1 := by
  have hperm : (MulAction.toPerm ((permCoxeterSystem n).wordProd ω) : Equiv.Perm (Fin n)) =
      (permCoxeterSystem n).wordProd ω :=
    Equiv.ext fun _ ↦ rfl
  rw [Representation.charpoly_ofMulAction, hperm,
    (Equiv.Perm.fullCycleType_eq_singleton_iff _).mpr
      ⟨⟨_, sameCycle_wordProd_permCoxeterSystem hω ⟨0, Nat.pos_of_ne_zero hn⟩⟩, Fintype.card_fin n⟩,
    Multiset.map_singleton, Multiset.prod_singleton]

/-- *A Coxeter element of $`S_n` on the reflection representation.* For $`n \ne 0` and any
commutative ring {lean}`R`, a product of all the adjacent transpositions, each taken once in any
order, acts on the trace-zero submodule of $`R[\operatorname{Fin}(n)]` with characteristic
polynomial $`1 + X + \cdots + X^{n - 1}`. -/
theorem charpoly_standardRepresentation_wordProd_permCoxeterSystem (R : Type*) [CommRing R]
    (hω : ω.Perm (List.finRange (n - 1))) (hn : n ≠ 0) :
    (standardRepresentation R (Fin n) ((permCoxeterSystem n).wordProd ω)).charpoly =
      ∑ i ∈ Finset.range n, X ^ i := by
  have : NeZero n := ⟨hn⟩
  apply (monic_X_sub_C (1 : R)).isRegular.right
  dsimp only
  rw [C_1, ← toRepresentation_augmentationSubrepresentation,
    charpoly_augmentationSubrepresentation_mul_X_sub_one,
    charpoly_ofMulAction_wordProd_permCoxeterSystem R hω hn, geom_sum_mul]

/-- The reflection representation of $`S_0` is zero, so its characteristic polynomials have no
roots. -/
private theorem roots_charpoly_standardRepresentation_fin_zero {K : Type*} [Field K]
    (g : Equiv.Perm (Fin 0)) : (standardRepresentation K (Fin 0) g).charpoly.roots = 0 := by
  rw [eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    (by rw [LinearMap.charpoly_natDegree]; simp), roots_one, Multiset.empty_eq_zero]

/-- *The eigenvalues of a Coxeter element of $`S_n` on its reflection representation.* Over a field
containing a primitive {lean}`n`-th root of unity {lean}`ζ`, they are the $`\zeta^e` for the
exponents $`e = 1, \ldots, n - 1`, each with multiplicity one. For $`n = 0` the reflection
representation is zero and there are no eigenvalues. -/
theorem roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem_of_isPrimitiveRoot
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hω : ω.Perm (List.finRange (n - 1))) :
    (standardRepresentation K (Fin n) ((permCoxeterSystem n).wordProd ω)).charpoly.roots =
      (Multiset.range (n - 1)).map fun e ↦ ζ ^ (e + 1) := by
  rcases n with _ | m
  · simp [roots_charpoly_standardRepresentation_fin_zero]
  · rw [charpoly_standardRepresentation_wordProd_permCoxeterSystem K hω (Nat.succ_ne_zero m),
      Polynomial.roots_sum_range_X_pow hζ, Nat.add_sub_cancel, ← Multiset.coe_range,
      Multiset.map_coe]

/-- *The eigenvalues of a Coxeter element of $`S_n` on its complex reflection representation* are
the $`\exp(2\pi i e / n)` for the exponents $`e = 1, \ldots, n - 1`, each with multiplicity one. -/
theorem roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem
    (hω : ω.Perm (List.finRange (n - 1))) :
    (standardRepresentation ℂ (Fin n) ((permCoxeterSystem n).wordProd ω)).charpoly.roots =
      (Multiset.range (n - 1)).map
        fun e : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (e + 1 : ℕ) / n) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [roots_charpoly_standardRepresentation_fin_zero]
  rw [roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem_of_isPrimitiveRoot
    (Complex.isPrimitiveRoot_exp n hn) hω]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  rw [exp_two_pi_I_div_pow, ← mul_div_assoc]

/-- *The eigenvalues of a Coxeter element of $`S_n` from the invariant degrees.* Let $`d_i` be the
degrees of any system of basic invariants of the reflection representation $`V_0` of $`S_n` over
$`\mathbb{C}`, that is, of homogeneous invariant polynomial functions on $`V_0` on which the
invariant algebra is a polynomial algebra. Then the eigenvalues of every Coxeter element on $`V_0`,
with multiplicity, are the $`\exp(2\pi i (d_i - 1) / h)`, where $`h = n` is the Coxeter number, the
order of a Coxeter element ({name}`TauCeti.orderOf_wordProd_permCoxeterSystem`). The exponents of
type $`A_{n-1}` are the degrees lowered by one. -/
theorem roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem_eq_map_degrees
    (hω : ω.Perm (List.finRange (n - 1))) (hn : n ≠ 0) {ι : Type*} [Fintype ι]
    {f : ι → (standardRepresentation ℂ (Fin n)).dual.symmetricAlgebraInvariants} {d : ι → ℕ}
    (hf : ∀ i, (f i : SymmetricAlgebra ℂ (Module.Dual ℂ
        (augmentationSubrepresentation ℂ (Equiv.Perm (Fin n)) (Fin n)).toSubmodule)) ∈
      SymmetricAlgebra.homogeneousSubmodule ℂ _ (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := ℂ) f)) :
    (standardRepresentation ℂ (Fin n) ((permCoxeterSystem n).wordProd ω)).charpoly.roots =
      (Finset.univ.val.map d).map
        fun d : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (d - 1 : ℕ) / n) := by
  rw [map_univ_eq_of_bijective_aeval_standardRepresentation_dual ℂ (n := n - 1)
      (by simpa using hn) (by rw [Fintype.card_fin]; omega) hf hbij,
    Multiset.map_map, roots_charpoly_standardRepresentation_wordProd_permCoxeterSystem hω]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  simp

end TauCeti
