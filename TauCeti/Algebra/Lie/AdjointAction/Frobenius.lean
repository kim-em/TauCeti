/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.CharP.Lemmas
-- Non-public: `Module.End.instExpChar` gives `Module.End R A` the exponential characteristic
-- of `A`.
import TauCeti.Algebra.CharP.LinearMaps
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint action of an associative algebra and the Frobenius

Let $`A` be an associative $`R`-algebra, bracketed by its ring commutator, and let
$`\operatorname{ad}(R, A, a) \in \operatorname{End}_R(A)` ({name}`LieAlgebra.ad`) be the inner
derivation $`b \mapsto [a, b]`.  Two powers are in play and they must not be confused: $`a^n` is
a power in the ring $`A`, while $`ad R A a^n` is a power in the endomorphism ring
$`\operatorname{End}_R(A)` ({name}`Module.End`), that is, the $`n`-fold iterated commutator with
$`a`.

The main theorem of this file is that the two agree along the Frobenius: in exponential
characteristic $`p`,

$`ad R A (a^{p^n}) = ad R A a^{p^n}`.

The reason is that $`\operatorname{ad}(R, A, a)` is the difference of the commuting endomorphisms
{name}`LinearMap.mulLeft` $`R\ a` and {forward_lean}`LinearMap.mulRight R a`, so the Frobenius
of $`\operatorname{End}_R(A)` is additive on it, and each of the two factors is a multiplication
operator by a power of $`a`. The identity is characteristic-free in the exponential sense: for
$`p = 1` it is a tautology, and its content is the prime case.

The characteristic-free iterated-commutator expansion that this identity collapses,
{name (full := TauCeti.LieAlgebra.ad_pow_apply)}`ad_pow_apply`, is in
{module}`TauCeti.Algebra.Lie.AdjointAction.Basic`. One step earlier it collapses too: in exponential
characteristic $`p`, the $`(p - 1)`-fold commutator with $`a` is the sum of all products
$`a^m \cdot b \cdot a^{p - 1 - m}`
({forward (full := TauCeti.LieAlgebra.ad_pow_sub_one_apply)}`ad_pow_sub_one_apply`), trivially for
$`p = 1` and for a prime $`p` because $`\binom{p - 1}{m} = (-1)^m` in characteristic $`p`. This is
the form in which the $`(p - 1)`-fold commutator enters Jacobson's formula for $`(a + b)^p`.

## Main statements

* {forward}`TauCeti.LieAlgebra.ad_pow_expChar_pow`: the Frobenius commutator identity.
* {forward}`TauCeti.LieAlgebra.ad_pow_sub_one_apply`: in exponential characteristic $`p`, the
  $`(p - 1)`-fold commutator with $`a` is $`b \mapsto \sum_{m < p} a^m \cdot b \cdot a^{p - 1 - m}`.
* {forward}`TauCeti.LieAlgebra.ad_pow_expChar_pow_eq_zero_iff`: the $`p^n`-th power of
  $`\operatorname{ad}(R, A, a)` vanishes exactly when $`a^{p^n}` is central.
* {forward}`TauCeti.LieAlgebra.isNilpotent_ad_iff_exists_pow_expChar_pow_mem_center`: in
  characteristic $`p`, adjoint nilpotence is centrality of a Frobenius power.

## References

The formal source is {module -checked}`Mathlib.FieldTheory.JacobsonNoether`, whose
{name (scope := "Mathlib.FieldTheory.JacobsonNoether")}`JacobsonNoether.exist_pow_eq_zero_of_le`
carries out this Frobenius calculation inline, for a division algebra purely inseparable over its
centre and phrased with {name}`Nat.iterate`, from the same four ingredients used here:
{name}`sub_pow_expChar_pow_of_commute`, {name}`LinearMap.commute_mulLeft_right`,
{name}`LinearMap.pow_mulLeft` and {name}`LinearMap.pow_mulRight`. This file generalizes that
calculation to an arbitrary associative algebra and states it as a theorem about powers in
$`\operatorname{End}_R(A)`.

* G. Hochschild, _An Addition to Ado's Theorem_, Proc. Amer. Math. Soc. *17* (1966), 531--533.
* N. Jacobson, _Lie Algebras_, Interscience (1962), Chapter V.
-/

public section

namespace TauCeti.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- *The Frobenius commutator identity.*  In exponential characteristic {lean}`p`, taking the
$`p^n`-th power in the algebra {lean}`A` and iterating the commutator $`p^n` times in
{lean}`Module.End R A` give the same endomorphism. -/
@[simp]
theorem ad_pow_expChar_pow (p : ℕ) [ExpChar A p] (a : A) (n : ℕ) :
    LieAlgebra.ad R A (a ^ p ^ n) = LieAlgebra.ad R A a ^ p ^ n := by
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply, Pi.sub_apply,
    sub_pow_expChar_pow_of_commute p n (LinearMap.commute_mulLeft_right a a),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]

/-- Iterating the commutator with {lean}`a` exactly $`p^n` times collapses to a single commutator
with $`a^{p^n}`. This is the concrete reading of {name}`ad_pow_expChar_pow`, and the reason the
expansion {name}`ad_pow_apply` degenerates in characteristic {lean}`p`. -/
@[simp]
theorem ad_pow_expChar_pow_apply (p : ℕ) [ExpChar A p] (a b : A) (n : ℕ) :
    (LieAlgebra.ad R A a ^ p ^ n) b = a ^ p ^ n * b - b * a ^ p ^ n := by
  rw [← ad_pow_expChar_pow p a n, LieAlgebra.ad_apply, Ring.lie_def]

/-- *The quantitative form of the Frobenius commutator identity.*  The $`p^n`-fold commutator
with {lean}`a` vanishes exactly when the Frobenius power $`a^{p^n}` is central.  Both nilpotence
statements below are this equivalence with the exponent quantified. -/
@[simp]
theorem ad_pow_expChar_pow_eq_zero_iff (p : ℕ) [ExpChar A p] (a : A) (n : ℕ) :
    LieAlgebra.ad R A a ^ p ^ n = 0 ↔ a ^ p ^ n ∈ Subalgebra.center R A := by
  rw [← ad_pow_expChar_pow p a n, ad_eq_zero_iff_mem_center]

/-- If some Frobenius power $`a^{p^n}` is central, then $`\operatorname{ad}(R, A, a)` is nilpotent.
-/
theorem isNilpotent_ad_of_pow_expChar_pow_mem_center (p : ℕ) [ExpChar A p] {a : A} {n : ℕ}
    (h : a ^ p ^ n ∈ Subalgebra.center R A) : IsNilpotent (LieAlgebra.ad R A a) :=
  ⟨p ^ n, (ad_pow_expChar_pow_eq_zero_iff p a n).mpr h⟩

/-- If $`\operatorname{ad}(R, A, a)` is nilpotent and {lean}`p` is a genuine prime characteristic,
then some Frobenius power $`a^{p^n}` is central. -/
theorem exists_pow_expChar_pow_mem_center_of_isNilpotent_ad (p : ℕ) [ExpChar A p] (hp : p ≠ 1)
    {a : A} (h : IsNilpotent (LieAlgebra.ad R A a)) :
    ∃ n : ℕ, a ^ p ^ n ∈ Subalgebra.center R A := by
  obtain ⟨k, hk⟩ := h
  have hpos := expChar_pos A p
  have hp1 : 1 < p := by omega
  refine ⟨k, (ad_pow_expChar_pow_eq_zero_iff p a k).mp ?_⟩
  rw [← Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_pow_self hp1)), pow_add, hk, mul_zero]

/-- *Adjoint nilpotence is centrality of a Frobenius power.* Over an algebra of prime characteristic
{lean}`p`, the inner derivation attached to {lean}`a` is nilpotent exactly when one of the elements
$`a^{p^n}` is central. The forward direction is the step that, inside a universal enveloping
algebra, produces the central {lean}`p`-polynomial attached to an
{name (full := LieAlgebra.ad)}`ad`-nilpotent element. -/
theorem isNilpotent_ad_iff_exists_pow_expChar_pow_mem_center (p : ℕ) [ExpChar A p] (hp : p ≠ 1)
    (a : A) :
    IsNilpotent (LieAlgebra.ad R A a) ↔ ∃ n : ℕ, a ^ p ^ n ∈ Subalgebra.center R A :=
  ⟨exists_pow_expChar_pow_mem_center_of_isNilpotent_ad p hp,
    fun ⟨_, h⟩ ↦ isNilpotent_ad_of_pow_expChar_pow_mem_center p h⟩

/-- In exponential characteristic {lean}`p`, the $`(p - 1)`-fold commutator of {lean}`a` with
{lean}`b` is the sum of the {lean}`p` products $`a^m \cdot b \cdot a^{p - 1 - m}`, all with
coefficient $`1`. -/
theorem ad_pow_sub_one_apply (p : ℕ) [hp : ExpChar A p] (a b : A) :
    (LieAlgebra.ad R A a ^ (p - 1)) b = ∑ m ∈ Finset.range p, a ^ m * b * a ^ (p - 1 - m) := by
  obtain _ | ⟨hp'⟩ := hp
  · simp
  · have : Fact p.Prime := ⟨hp'⟩
    rw [ad_pow_apply, Nat.sub_add_cancel hp'.one_le]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm : m ≤ p - 1 := by grind
    rw [← Nat.choose_symm hm, ← Nat.cast_smul_eq_nsmul A,
      TauCeti.natCast_choose_sub_one_eq_neg_one_pow p (Nat.sub_le _ _), neg_pow a]
    rcases neg_one_pow_eq_or A (p - 1 - m) with h | h <;> simp [h]

end TauCeti.LieAlgebra
