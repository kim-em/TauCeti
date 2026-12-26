/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Star.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# The monic polynomial with prescribed lower coefficients

A monic polynomial of degree $`n` is exactly its $`n` lower coefficients: the leading term is forced
to be $`X^n`. This file names the resulting polynomial {forward}`TauCeti.Polynomial.monicOfCoeff` of
$`c` for a tuple $`c : \operatorname{Fin}(n) \to R`, and records that reading the coefficients back
off is inverse to it.

The point of naming it is that it is the object against which analytic dependence on the
coefficients is stated: {module -checked}`TauCeti.Analysis.Polynomial.SimpleRoots.Basic`
differentiates $`(c, z) \mapsto \operatorname{eval}(z, \operatorname{monicOfCoeff}(c))` in $`c` and
$`z` jointly, so the lower coefficients must appear as a _free_ tuple rather than as the data of a
polynomial subtype.

## Main declarations

* {forward}`TauCeti.Polynomial.monicOfCoeff`: the monic polynomial $`X^n + \sum_i c_i X^i` of
  degree $`n` whose $`n` lower coefficients are $`c`.
* {forward}`TauCeti.Polynomial.monic_monicOfCoeff`,
  {forward}`TauCeti.Polynomial.natDegree_monicOfCoeff`,
  {forward}`TauCeti.Polynomial.natDegree_eq_of_map_eq_monicOfCoeff`,
  {forward}`TauCeti.Polynomial.eval_monicOfCoeff`: its monicity, its degree and its values.
* {forward}`TauCeti.Polynomial.star_eval_monicOfCoeff`: over a commutative star ring, conjugating
  its value conjugates the coefficients and the argument.
* {forward}`TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add`: it is $`X^n` plus the polynomial of
  degree $`< n` with coefficients $`c` under {name}`Polynomial.degreeLTEquiv`.
* {forward}`TauCeti.Polynomial.coeff_monicOfCoeff` and
  {forward}`TauCeti.Polynomial.monicOfCoeff_coeff`: the coefficients are read back off, and every
  monic polynomial of degree $`n` arises this way, so the two constructions are mutually inverse.
* {forward}`TauCeti.Polynomial.monicOfCoeff_degreeLTEquiv_monicEquivDegreeLT`: over a nontrivial
  semiring, it inverts Mathlib's bundled correspondence {name}`Polynomial.monicEquivDegreeLT`
  followed by {name}`Polynomial.degreeLTEquiv`.
* {forward}`TauCeti.Polynomial.ncard_setOf_monic_natDegree_eq_and`: counting monic polynomials of
  degree $`n` with a property is counting the coefficient tuples whose polynomial has it.
* {forward}`TauCeti.Polynomial.monicsOfDegree`, {forward}`TauCeti.Polynomial.mem_monicsOfDegree`,
  {forward}`TauCeti.Polynomial.card_monicsOfDegree`: the monic polynomials of degree $`n` over a
  finite semiring as a finset, with its membership and its cardinality $`\#R^n`.
* {forward}`TauCeti.Polynomial.sum_monicsOfDegree`: over a finite nontrivial semiring, a sum over
  the monic polynomials of degree $`n` is a sum over their lower coefficients.
* {forward}`TauCeti.Polynomial.monicOfCoeff_add_single_zero`: moving the constant coefficient by
  $`t` adds the constant $`t`.
* {forward}`TauCeti.Polynomial.translateCoeff` of $`a` and $`c`: the lower coefficients of
  $`P_c(\cdot + a) = \operatorname{taylor}(a, P_c)`, where $`P_c = \operatorname{monicOfCoeff}(c)`
  ({forward}`TauCeti.Polynomial.monicOfCoeff_translateCoeff`). These translations compose
  ({forward}`TauCeti.Polynomial.translateCoeff_zero`,
  {forward}`TauCeti.Polynomial.translateCoeff_add`).
* {forward}`TauCeti.Polynomial.translateCoeffLinearEquiv` at $`a`: the linear part of
  {forward}`TauCeti.Polynomial.translateCoeff` at $`a`
  ({forward}`TauCeti.Polynomial.translateCoeff_add_right`), sending $`v` to the coefficients of the
  translated polynomial $`R_v(\cdot + a)` of degree less than $`n`
  ({forward}`TauCeti.Polynomial.coe_degreeLTEquiv_symm_translateCoeffLinearEquiv`).

Mathlib writes the same polynomial in the same shape one universe up:
{name (scope := "Mathlib.RingTheory.Polynomial.UniversalFactorizationRing")}`Polynomial.freeMonic`
(at $`R` and $`n`), in {module -checked}`Mathlib.RingTheory.Polynomial.UniversalFactorizationRing`,
is $`X^n + \sum_i \operatorname{monomial}(i, X_i)` over
$`\operatorname{MvPolynomial}(\operatorname{Fin}(n), R)`, of which
{forward (full := TauCeti.Polynomial.monicOfCoeff)}`monicOfCoeff` at $`c` is the specialization at
$`c`. Mathlib also has the same correspondence in bundled form, as the composite of
{name}`Polynomial.monicEquivDegreeLT` with {name}`Polynomial.degreeLTEquiv`;
{forward (full := TauCeti.Polynomial.monicOfCoeff)}`monicOfCoeff` at $`c` is by definition the image
of $`c` under the inverse of that composite, with the degree-$`< n` and monic subtypes unbundled
away and without the {forward_lean}`Nontrivial R` that
{name (full := Polynomial.monicEquivDegreeLT)}`monicEquivDegreeLT` carries.
{name (scope := "TauCeti.RingTheory.Polynomial.SymmetricPower")}`TauCeti.Sym.coeffEquiv` is built
from the bundled form, and
{name (scope := "TauCeti.RingTheory.Polynomial.SymmetricPower")}`TauCeti.Sym.toMonic_coeffEquiv_symm`
identifies its inverse with {forward (full := TauCeti.Polynomial.monicOfCoeff)}`monicOfCoeff`.
-/

public section

namespace TauCeti

open Polynomial

namespace Polynomial

section MonicsOfDegree

variable (R : Type*) [Semiring R]

/-- The finset of the monic polynomials of degree {lean}`d` over a finite semiring. -/
noncomputable def monicsOfDegree [Finite R] (d : ℕ) : Finset R[X] :=
  (finite_setOf_monic_natDegree_eq R d).toFinset

variable {R} in
@[simp]
theorem mem_monicsOfDegree [Finite R] {d : ℕ} {g : R[X]} :
    g ∈ monicsOfDegree R d ↔ g.Monic ∧ g.natDegree = d := by
  simp [monicsOfDegree]

/-- Over a finite nontrivial semiring {lean}`R` there are $`\#R^d` monic polynomials of degree
{lean}`d`. -/
theorem card_monicsOfDegree [Finite R] [Nontrivial R] (d : ℕ) :
    (monicsOfDegree R d).card = Nat.card R ^ d := by
  rw [monicsOfDegree, ← Set.ncard_eq_toFinset_card _ (finite_setOf_monic_natDegree_eq R d),
    ncard_setOf_monic_natDegree_eq]

end MonicsOfDegree

section OfCoeff

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The monic polynomial of degree {lean}`n` whose {lean}`n` lower coefficients are {lean}`c`, that
is, the specialization of Mathlib's
{name (scope := "Mathlib.RingTheory.Polynomial.UniversalFactorizationRing")}`Polynomial.freeMonic`
at the coefficient tuple {lean}`c`. It is the inverse of the coefficient-reading half of
{name (scope := "TauCeti.RingTheory.Polynomial.SymmetricPower")}`TauCeti.Sym.coeffEquiv`, and is the
natural object to state analytic dependence on the coefficients against:
{name (scope := "TauCeti.RingTheory.Polynomial.SymmetricPower")}`TauCeti.Sym.coeffEquiv_symm_apply`
describes the inverse chart as its root multiset. -/
noncomputable def monicOfCoeff (c : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)

/-- {lean}`TauCeti.Polynomial.monicOfCoeff c` is $`X^n` plus the polynomial of degree $`< n` whose
coefficients are {lean}`c` under Mathlib's {name}`Polynomial.degreeLTEquiv`. -/
theorem monicOfCoeff_eq_X_pow_add (c : Fin n → R) :
    monicOfCoeff c = X ^ n + ((degreeLTEquiv R n).symm c : R[X]) := by
  rw [coe_degreeLTEquiv_symm_apply, monicOfCoeff]

/-- The lower part of {name}`TauCeti.Polynomial.monicOfCoeff` has degree less than {lean}`n`, which
is where its monicity and its degree come from. -/
private theorem degree_sum_monomial_lt (c : Fin n → R) :
    degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < n := by
  simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt c

/-- The polynomial attached to a coefficient tuple is monic: its lower part has degree $`< n`, so
the term $`X^n` leads. -/
@[simp]
theorem monic_monicOfCoeff (c : Fin n → R) : (monicOfCoeff c).Monic :=
  monic_X_pow_add (degree_sum_monomial_lt c)

/-- The prescribed coefficients are read back off: this is the defining property of
{name}`TauCeti.Polynomial.monicOfCoeff`. -/
@[simp]
theorem coeff_monicOfCoeff (c : Fin n → R) (i : Fin n) : (monicOfCoeff c).coeff (i : ℕ) = c i := by
  have hne : (i : ℕ) ≠ n := i.isLt.ne
  simp [monicOfCoeff, coeff_X_pow, Finsupp.single_apply, hne, Fin.val_eq_val]

/-- The monic polynomial of degree $`0` is $`1`. -/
@[simp]
theorem monicOfCoeff_fin_zero (c : Fin 0 → R) : monicOfCoeff c = 1 := by
  simp [monicOfCoeff]

/-- The coefficient of $`X^n` in {lean}`TauCeti.Polynomial.monicOfCoeff c` is its leading
coefficient $`1`. -/
@[simp]
theorem coeff_monicOfCoeff_self (c : Fin n → R) : (monicOfCoeff c).coeff n = 1 := by
  simp [monicOfCoeff, coeff_monomial, fun i : Fin n ↦ i.isLt.ne]

/-- Monic polynomials with prescribed lower coefficients agree exactly when their
coefficient tuples agree. -/
@[simp]
theorem monicOfCoeff_inj (c d : Fin n → R) : monicOfCoeff c = monicOfCoeff d ↔ c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact funext fun i ↦ by
    simpa only [coeff_monicOfCoeff] using congrArg (fun p : R[X] ↦ p.coeff i) h

/-- Evaluating the monic polynomial attached to a coefficient tuple: the leading power plus the
prescribed lower part. -/
theorem eval_monicOfCoeff (c : Fin n → R) (z : R) :
    (monicOfCoeff c).eval z = z ^ n + ∑ i : Fin n, c i * z ^ (i : ℕ) := by
  simp [monicOfCoeff, eval_finsetSum]

/-- Mapping coefficients commutes with forming the monic polynomial with prescribed lower
coefficients. -/
@[simp]
theorem map_monicOfCoeff {S : Type*} [CommSemiring S] (φ : R →+* S) (c : Fin n → R) :
    (monicOfCoeff c).map φ = monicOfCoeff (fun i ↦ φ (c i)) := by
  simp [monicOfCoeff, Polynomial.map_sum]

/-- Conjugating the value of the monic polynomial with prescribed lower coefficients conjugates
its coefficients and its argument. -/
theorem star_eval_monicOfCoeff [StarRing R] (c : Fin n → R) (z : R) :
    star ((monicOfCoeff c).eval z) = (monicOfCoeff fun i ↦ star (c i)).eval (star z) := by
  simp [eval_monicOfCoeff, star_sum, star_pow]

/-- Adding {lean}`t` to the constant coefficient of the tuple adds the constant polynomial
{lean}`t`. -/
@[simp]
theorem monicOfCoeff_add_single_zero (c : Fin (n + 1) → R) (t : R) :
    monicOfCoeff (c + Pi.single 0 t) = monicOfCoeff c + C t := by
  have h : ∑ i : Fin (n + 1), monomial (i : ℕ) ((Pi.single 0 t : Fin (n + 1) → R) i) = C t := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp
  simp only [monicOfCoeff, Pi.add_apply, map_add, Finset.sum_add_distrib, h, add_assoc]

variable [Nontrivial R]

/-- The polynomial attached to a tuple of {lean}`n` coefficients has degree exactly {lean}`n`, the
degree of its leading term $`X^n`. -/
@[simp]
theorem natDegree_monicOfCoeff (c : Fin n → R) : (monicOfCoeff c).natDegree = n := by
  have hlt : degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < degree (X ^ n : R[X]) := by
    rw [degree_X_pow]
    exact degree_sum_monomial_lt c
  rw [monicOfCoeff, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

omit [Nontrivial R] in
/-- Any polynomial mapped onto {lean}`monicOfCoeff c` with nonzero leading-coefficient image has
degree {lean}`n`. The nonzero image already forces {lean}`R` to be nontrivial. -/
theorem natDegree_eq_of_map_eq_monicOfCoeff {S : Type*} [Semiring S] {φ : S →+* R}
    {f : S[X]} (hφ : φ f.leadingCoeff ≠ 0) {c : Fin n → R} (hf : f.map φ = monicOfCoeff c) :
    f.natDegree = n := by
  have : Nontrivial R := nontrivial_of_ne _ _ hφ
  rw [← (natDegree_map_eq_iff (f := φ) (p := f)).mpr (.inl hφ), hf, natDegree_monicOfCoeff]

omit [Nontrivial R] in
/-- Every monic polynomial of degree {lean}`n` is the monic polynomial attached to its own lower
coefficients: together with {name}`TauCeti.Polynomial.coeff_monicOfCoeff` this identifies the monic
polynomials of degree {lean}`n` with the coefficient tuples. -/
theorem monicOfCoeff_coeff {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    monicOfCoeff (fun i : Fin n => p.coeff (i : ℕ)) = p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  ext k
  rcases lt_trichotomy k n with hk | hk | hk
  · exact coeff_monicOfCoeff _ ⟨k, hk⟩
  · rw [hk, coeff_monicOfCoeff_self, ← hdeg, hp.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicOfCoeff]),
      coeff_eq_zero_of_natDegree_lt (by rwa [hdeg])]

/-- Every monic polynomial {lean}`p` of degree {lean}`n` is {name}`TauCeti.Polynomial.monicOfCoeff`
of its image under Mathlib's bundled correspondence {name}`Polynomial.monicEquivDegreeLT` followed
by {name}`Polynomial.degreeLTEquiv`. -/
theorem monicOfCoeff_degreeLTEquiv_monicEquivDegreeLT
    (p : {p : R[X] // p.Monic ∧ p.natDegree = n}) :
    monicOfCoeff (degreeLTEquiv R n (monicEquivDegreeLT n p)) = p := by
  rw [monicOfCoeff_eq_X_pow_add, LinearEquiv.symm_apply_apply, ← coe_monicEquivDegreeLT_symm_apply,
    Equiv.symm_apply_apply]

/-- Counting the monic polynomials of degree {lean}`n` with a property {lean}`P` is counting the
coefficient tuples whose attached monic polynomial has {lean}`P`. -/
theorem ncard_setOf_monic_natDegree_eq_and (P : R[X] → Prop) :
    {f : R[X] | f.Monic ∧ f.natDegree = n ∧ P f}.ncard =
      Nat.card {c : Fin n → R // P (monicOfCoeff c)} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun f := ⟨fun i ↦ f.val.coeff i, by
        obtain ⟨hm, hd, hP⟩ := f.property
        rwa [monicOfCoeff_coeff hm hd]⟩
      invFun c := ⟨monicOfCoeff c.val, monic_monicOfCoeff c.val, natDegree_monicOfCoeff c.val,
        c.property⟩
      left_inv f := Subtype.ext (monicOfCoeff_coeff f.property.1 f.property.2.1)
      right_inv c := Subtype.ext (funext (coeff_monicOfCoeff c.val)) }

/-- A sum over the monic polynomials of degree {lean}`n` over a finite nontrivial semiring is a sum
over their lower coefficients. -/
theorem sum_monicsOfDegree {M : Type*} [AddCommMonoid M] [Fintype R]
    (f : R[X] → M) (n : ℕ) :
    ∑ g ∈ monicsOfDegree R n, f g = ∑ c : Fin n → R, f (monicOfCoeff c) := by
  classical
  rw [← Finset.sum_image fun c _ d _ h ↦ (monicOfCoeff_inj c d).1 h]
  congr 1
  ext g
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_monicsOfDegree]
  refine ⟨fun ⟨hg, hd⟩ ↦ ⟨_, monicOfCoeff_coeff hg hd⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨monic_monicOfCoeff c, natDegree_monicOfCoeff c⟩

end OfCoeff

section Translate

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- *The translated coefficients*: the lower coefficients of the monic polynomial
$`P_c(\cdot + a) = \operatorname{taylor}(a, P_c)`, where $`P_c` =
{lean}`TauCeti.Polynomial.monicOfCoeff c`
({forward}`TauCeti.Polynomial.monicOfCoeff_translateCoeff`). -/
noncomputable def translateCoeff (a : R) (c : Fin n → R) (i : Fin n) : R :=
  (taylor a (monicOfCoeff c)).coeff i

/-- The {lean}`i`-th translated coefficient is the {lean}`i`-th coefficient of
$`\operatorname{taylor}(a, P_c)`. -/
theorem translateCoeff_apply (a : R) (c : Fin n → R) (i : Fin n) :
    translateCoeff a c i = (taylor a (monicOfCoeff c)).coeff i :=
  (rfl)

/-- The polynomial with translated coefficients is the translated polynomial
$`\operatorname{taylor}(a, P_c) = P_c(\cdot + a)`. -/
theorem monicOfCoeff_translateCoeff (a : R) (c : Fin n → R) :
    monicOfCoeff (translateCoeff a c) = taylor a (monicOfCoeff c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  exact monicOfCoeff_coeff (by rw [Monic, leadingCoeff_taylor, monic_monicOfCoeff])
    (by rw [natDegree_taylor, natDegree_monicOfCoeff])

/-- The polynomial with translated coefficients at {lean}`z` is $`P_c(z + a)`. -/
@[simp]
theorem eval_monicOfCoeff_translateCoeff (a : R) (c : Fin n → R) (z : R) :
    (monicOfCoeff (translateCoeff a c)).eval z = (monicOfCoeff c).eval (z + a) := by
  rw [monicOfCoeff_translateCoeff, taylor_eval]

/-- The zero translation fixes the coefficients. -/
@[simp]
theorem translateCoeff_zero (c : Fin n → R) : translateCoeff 0 c = c := by
  rw [← monicOfCoeff_inj, monicOfCoeff_translateCoeff, taylor_zero]

/-- Translating by $`a + b` is translating by {lean}`a` and then by {lean}`b`. -/
theorem translateCoeff_add (a b : R) (c : Fin n → R) :
    translateCoeff (a + b) c = translateCoeff b (translateCoeff a c) := by
  rw [← monicOfCoeff_inj, monicOfCoeff_translateCoeff, monicOfCoeff_translateCoeff,
    monicOfCoeff_translateCoeff, taylor_taylor, add_comm]

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *The linear part of the translated coefficients*: $`v` is sent to the coefficients
$`\Lambda_a v` of the translated polynomial $`R_v(\cdot + a) = \operatorname{taylor}(a, R_v)`, where
$`R_v` is the polynomial of degree less than {lean}`n` with coefficients $`v`. It is Mathlib's
Taylor automorphism {lean}`Polynomial.taylorLinearEquiv a n` read in the coefficients
{lean}`Polynomial.degreeLTEquiv R n`, and the linear part of the affine map {lean}`translateCoeff a`
({forward}`TauCeti.Polynomial.translateCoeff_add_right`). -/
noncomputable def translateCoeffLinearEquiv (a : R) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  ((degreeLTEquiv R n).symm.trans (taylorLinearEquiv a n)).trans (degreeLTEquiv R n)

/-- {lean}`translateCoeffLinearEquiv a` reads off the coefficients of the Taylor shift by {lean}`a`
of the polynomial with coefficients {lean}`v`. This is a rewrite lemma rather than a simp lemma, so
that {tactic}`simp` keeps the name {lean}`translateCoeffLinearEquiv a`. -/
theorem translateCoeffLinearEquiv_apply (a : R) (v : Fin n → R) :
    translateCoeffLinearEquiv a v =
      degreeLTEquiv R n (taylorLinearEquiv a n ((degreeLTEquiv R n).symm v)) :=
  (rfl)

/-- The inverse of {lean}`translateCoeffLinearEquiv a` is the translation by $`-a`. -/
@[simp]
theorem translateCoeffLinearEquiv_symm (a : R) :
    (translateCoeffLinearEquiv a).symm = translateCoeffLinearEquiv (n := n) (-a) :=
  LinearEquiv.ext fun _ ↦ (rfl)

/-- The polynomial of degree less than {lean}`n` with coefficients
{lean}`translateCoeffLinearEquiv a v` is the translated polynomial
$`R_v(\cdot + a) = \operatorname{taylor}(a, R_v)`. -/
theorem coe_degreeLTEquiv_symm_translateCoeffLinearEquiv (a : R) (v : Fin n → R) :
    ((degreeLTEquiv R n).symm (translateCoeffLinearEquiv a v) : R[X]) =
      taylor a ((degreeLTEquiv R n).symm v : R[X]) := by
  rw [translateCoeffLinearEquiv_apply, LinearEquiv.symm_apply_apply, coe_taylorLinearEquiv_apply]

/-- {lean}`translateCoeffLinearEquiv a` is the linear part of the affine map
{lean}`translateCoeff a`: translating the coefficients $`c + v` translates {lean}`c` and moves
{lean}`v` by {lean}`translateCoeffLinearEquiv a`. -/
theorem translateCoeff_add_right (a : R) (c v : Fin n → R) :
    translateCoeff a (c + v) = translateCoeff a c + translateCoeffLinearEquiv a v := by
  funext i
  rw [Pi.add_apply, translateCoeff_apply, translateCoeff_apply, translateCoeffLinearEquiv_apply,
    degreeLTEquiv_apply, coe_taylorLinearEquiv_apply, monicOfCoeff_eq_X_pow_add,
    monicOfCoeff_eq_X_pow_add]
  simp only [map_add, Submodule.coe_add, coeff_add, add_assoc]

end CommRing

end Translate

end Polynomial

end TauCeti
