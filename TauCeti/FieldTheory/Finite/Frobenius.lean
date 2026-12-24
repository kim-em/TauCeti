/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius over a finite base field

Let $`K` be a finite field with $`q` elements. Over any $`K`-algebra $`A` the $`q`-power map is the
algebra endomorphism {name}`FiniteField.frobeniusAlgHom` of $`K` and $`A`; its iterates raise every
element to a $`q^n`-th power, and the elements they fix form a $`K`-subalgebra. Both statements hold
for every $`K`-algebra, with no characteristic hypothesis on $`A`:
{name}`TauCeti.frobeniusFixedSubring` is the same subset when $`A` has exponential characteristic
$`p` and $`q` is a power of $`p`, but that hypothesis fails for the zero ring, which a subgroup
scheme still has to be evaluated at.

For a field extension $`L` of $`K` the range of the $`q`-power map is a subfield over which $`L` is
purely inseparable: every $`x : L` has $`x^q` in that image, and $`q` is a power of the exponential
characteristic.

On a field of exponential characteristic $`p` and order $`p^2` the Frobenius automorphism
$`\operatorname{frobeniusEquiv}(K, p)`, sending $`x` to $`x^p`, is an involution. This is the field
automorphism behind Hermitian duality of codes over the field of four elements. More generally, on a
field of order $`q^2` any zero-preserving map acting as $`x \mapsto x^q` is an involution
({forward (full := TauCeti.FiniteField.involutive_of_natCard_eq_sq_of_eq_pow)}`involutive_of_natCard_eq_sq_of_eq_pow`),
specializing on a field of exponential characteristic $`p` and order $`p^{2 n}` to the iterated
Frobenius $`x \mapsto x^{p^n}`, the conjugation of the field with $`q^2` elements over the field
with $`q = p^n` elements behind the finite unitary groups. When $`3 \le q`, this quadratic Frobenius
map also admits a nonzero skew-trace element $`d + \sigma d = 0` and a nonzero element $`a` with
$`a^2 \ne \sigma a`.

## Main definitions

* {forward}`TauCeti.FiniteField.frobeniusFixedSubalgebra`: the subalgebra fixed by an iterate of the
  Frobenius.

## Main results

* {forward}`TauCeti.FiniteField.frobeniusAlgHom_pow_apply`: the $`n`-th iterate is the $`q^n`-power
  map.
* {forward}`TauCeti.FiniteField.sub_pow_natCard`: the $`q`-power map is additive,
  $`(x - y)^q = x^q - y^q`.
* {forward}`TauCeti.FiniteField.neg_pow_natCard`: the $`q`-power map commutes with negation.
* {forward}`TauCeti.FiniteField.add_mul_pow_natCard`: the $`q`-power map fixes coefficients from
  $`K`, $`(m + n \cdot e)^q = m + n \cdot e^q` for $`m, n \in K`.
* {forward}`TauCeti.FiniteField.mem_frobeniusFixedSubalgebra`: membership in the fixed subalgebra is
  the equation $`a^{q^n} = a`.
* {forward}`TauCeti.FiniteField.finite_frobeniusFixedSubalgebra`: in a domain, a positive iterate
  fixes only finitely many elements.
* {forward}`TauCeti.FiniteField.isPurelyInseparable_fieldRange_frobeniusAlgHom`: $`L` is purely
  inseparable over the field range of the Frobenius $`K`-algebra endomorphism
  {name}`FiniteField.frobeniusAlgHom` of $`L`.
* {forward}`TauCeti.FiniteField.involutive_of_natCard_eq_sq_of_eq_pow`: on a field of order $`q^2`,
  any zero-preserving map acting as $`x \mapsto x^q` is an involution.
* {forward}`TauCeti.FiniteField.exists_ne_zero_add_eq_zero_of_natCard_eq_sq_of_eq_pow`: on a field
  of order $`q^2`, any map $`\sigma` acting as $`x \mapsto x^q` admits a nonzero $`d` with
  $`d + \sigma d = 0`.
* {forward}`TauCeti.FiniteField.exists_ne_zero_sq_ne_of_natCard_eq_sq_of_eq_pow`: on a field of
  order $`q^2` with $`3 \le q`, any map $`\sigma` acting as $`x \mapsto x^q` admits a nonzero $`a`
  with $`a^2 \ne \sigma a`.
* {forward}`TauCeti.FiniteField.iterateFrobenius_involutive`: on a field of exponential
  characteristic $`p` with {forward_lean}`Nat.card K = p ^ (n * 2)`, the iterated Frobenius
  $`x \mapsto x^{p^n}` is an involution.
* {forward}`TauCeti.FiniteField.frobeniusEquiv_involutive`: on a field of exponential characteristic
  $`p` with {forward_lean}`Nat.card K = p ^ 2` and $`K` a perfect ring of exponential characteristic
  $`p` (automatic once $`K` is finite), the Frobenius automorphism $`x \mapsto x^p` is an
  involution.
* {forward}`TauCeti.FiniteField.iterateFrobeniusEquiv_symm_mul_apply`: on a field with $`p^f`
  elements, the inverse of the $`(n \cdot f)`-th Frobenius iterate is the identity.
* {forward}`TauCeti.FiniteField.exists_iterateFrobenius_ne_of_card_eq_sq`: on a field of exponential
  characteristic $`p` with {forward_lean}`Nat.card K = (p ^ n) ^ 2`, the iterated Frobenius
  $`x \mapsto x^{p^n}` is not the identity.
* {forward}`RingHom.exists_eq_iterateFrobenius`: every ring endomorphism of a finite field of
  exponential characteristic $`p` is an iterated Frobenius $`x \mapsto x^{p^n}`.

The results from
{forward (full := TauCeti.FiniteField.involutive_of_natCard_eq_sq_of_eq_pow)}`involutive_of_natCard_eq_sq_of_eq_pow`
to
{forward (full := TauCeti.FiniteField.exists_iterateFrobenius_ne_of_card_eq_sq)}`exists_iterateFrobenius_ne_of_card_eq_sq`
do not assume {forward_lean}`[Finite K]`: by {name}`TauCeti.finite_of_natCard_eq_pow`, their
{name}`Nat.card` equation implies it when $`q \ne 0`, and $`p^n \ne 0` always holds.

## Mathematical context

This is the field-theoretic input to proving that the Frobenius isogeny $`\pi_q` is purely
inseparable of degree $`q`. Stating it before specializing to a curve keeps the argument independent
of the particular function field, just as the degree computation first identifies the field range of
the same $`q`-power map.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.
-/

public section

namespace TauCeti.FiniteField

/-- *Raising to the order of a finite base field is additive*: in a {lean}`K`-algebra,
$`(x - y)^q = x^q - y^q` for $`q` the number of elements of {lean}`K`. -/
-- Not `@[simp]`: whenever a `Fintype K` instance is available, `Nat.card_eq_fintype_card` rewrites
-- the left-hand side to `(x - y) ^ Fintype.card K`, so the simpNF linter rejects the attribute.
theorem sub_pow_natCard (K A : Type*) [Field K] [Finite K] [CommRing A] [Algebra K A] (x y : A) :
    (x - y) ^ Nat.card K = x ^ Nat.card K - y ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [_root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_sub (_root_.FiniteField.frobeniusAlgHom K A) x y

/-- *Raising to the order of a finite base field commutes with negation*: in a {lean}`K`-algebra,
$`(-x)^q = -x^q` for $`q` the number of elements of {lean}`K`. -/
-- Not `@[simp]`, for the same reason as `sub_pow_natCard`.
theorem neg_pow_natCard (K A : Type*) [Field K] [Finite K] [CommRing A] [Algebra K A] (x : A) :
    (-x) ^ Nat.card K = -x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [_root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_neg (_root_.FiniteField.frobeniusAlgHom K A) x

/-- In a commutative algebra {lean}`L` over a finite field {lean}`K` of cardinality $`q`, raising
{lean}`algebraMap K L m + algebraMap K L n * e` to the $`q`-th power fixes {lean}`m` and {lean}`n`.
-/
theorem add_mul_pow_natCard {K L : Type*} [Field K] [Finite K] [CommRing L] [Algebra K L]
    (m n : K) (e : L) :
    (algebraMap K L m + algebraMap K L n * e) ^ Nat.card K =
      algebraMap K L m + algebraMap K L n * e ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [map_mul, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card,
    AlgHom.commutes] using
    map_add (_root_.FiniteField.frobeniusAlgHom K L) (algebraMap K L m) (algebraMap K L n * e)

variable (K A : Type*) [Field K] [Fintype K] [CommRing A] [Algebra K A]

/-- The {lean}`n`-th iterate of the Frobenius over a finite base field raises every element to the
{lean}`(Nat.card K) ^ n`-th power. -/
theorem frobeniusAlgHom_pow_apply (n : ℕ) (x : A) :
    ((FiniteField.frobeniusAlgHom K A) ^ n) x = x ^ (Nat.card K) ^ n := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
    Nat.card_eq_fintype_card]

/-- *The subalgebra fixed by an iterate of the Frobenius over a finite base field*, the equalizer of
that iterate with the identity, that is, the solutions of
{lean}`fun a : A => a ^ (Nat.card K) ^ n = a`.

For $`K = \mathbb{F}_q`, {lean}`A` an algebraic closure of {lean}`K` and $`0 < n` this is the
subfield of $`q^n` elements, but nothing of the sort is asserted here. Unlike
{name}`TauCeti.frobeniusFixedSubring`, which reads the same subset off {name}`iterateFrobenius`,
this needs no exponential characteristic on {lean}`A`. -/
def frobeniusFixedSubalgebra (n : ℕ) : Subalgebra K A :=
  AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A)

/-- The Frobenius-fixed subalgebra is the equalizer of the {lean}`n`-th Frobenius iterate with the
identity. -/
theorem frobeniusFixedSubalgebra_def (n : ℕ) :
    frobeniusFixedSubalgebra K A n =
      AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A) := by
  rw [frobeniusFixedSubalgebra]

variable {K A}

/-- Membership in the Frobenius-fixed subalgebra is the equation {lean}`a ^ (Nat.card K) ^ n = a`.
-/
@[simp]
theorem mem_frobeniusFixedSubalgebra {n : ℕ} {a : A} :
    a ∈ frobeniusFixedSubalgebra K A n ↔ a ^ (Nat.card K) ^ n = a := by
  rw [frobeniusFixedSubalgebra, AlgHom.mem_equalizer, frobeniusAlgHom_pow_apply, AlgHom.coe_id,
    id_eq]

/-- *In a domain, a positive iterate of the Frobenius fixes only finitely many elements*: they are
roots of the nonzero polynomial
{lean}`(Polynomial.X ^ (Nat.card K) ^ n - Polynomial.X : Polynomial A)`, so for $`K = \mathbb{F}_q`
there are at most $`q^n` of them. -/
theorem finite_frobeniusFixedSubalgebra [IsDomain A] {n : ℕ} (hn : n ≠ 0) :
    Finite (frobeniusFixedSubalgebra K A n) := by
  have hq : 1 < Nat.card K ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := A) hq)).subset fun a ha => ?_)
  rw [SetLike.mem_coe, mem_frobeniusFixedSubalgebra] at ha
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, ha, sub_self]

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

/-- *A field is purely inseparable over the image of its finite-base-field Frobenius*
(the field-theoretic statement in Silverman II.2.11(b)). Every element has its $`q`-th power in
the image, where {forward_lean}`q = Nat.card K` is a power of the exponential characteristic. -/
theorem isPurelyInseparable_fieldRange_frobeniusAlgHom :
    IsPurelyInseparable (FiniteField.frobeniusAlgHom K L).fieldRange L := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : ExpChar K p := .prime hp
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro x
  use n
  refine ⟨⟨x ^ p ^ (n : ℕ), ?_⟩, IntermediateField.algebraMap_apply _ _⟩
  rw [AlgHom.mem_fieldRange]
  use x
  rw [FiniteField.coe_frobeniusAlgHom, hcard]

/-! ### The Frobenius of a field of order $`q^2`, $`p^2`, or $`p^{2 n}` -/

/-- In a field of order $`q^2`, any zero-preserving map acting as $`a \mapsto a^q` is an
involution. -/
theorem involutive_of_natCard_eq_sq_of_eq_pow {K F : Type*} [Field K] [FunLike F K K]
    [ZeroHomClass F K K] {σ : F} {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    Function.Involutive σ := fun a ↦ by
  have hq : q ≠ 0 := fun h ↦ by simpa [h] using hσ 0
  have := finite_of_natCard_eq_pow hq hK
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK, pow_natCard]

/-- In a field of order $`q^2`, any map {lean}`σ` acting as $`a \mapsto a^q` admits a nonzero
element $`d` with $`d + \sigma d = 0`. -/
theorem exists_ne_zero_add_eq_zero_of_natCard_eq_sq_of_eq_pow {K : Type*} [Field K] {σ : K → K}
    {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    ∃ d : K, d ≠ 0 ∧ d + σ d = 0 := by
  simpa only [pow_zero, one_mul, hσ] using
    exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero hK 0

/-- In a field of order $`q^2` with $`3 \le q`, any map {lean}`σ` acting as $`a \mapsto a^q` admits
a nonzero element $`a` with $`a^2 \ne \sigma a`. -/
theorem exists_ne_zero_sq_ne_of_natCard_eq_sq_of_eq_pow {K : Type*} [Field K] {σ : K → K} {q : ℕ}
    (hq : 3 ≤ q) (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ σ a := by
  have hq2 : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
  simpa only [hσ] using exists_ne_zero_pow_ne_pow
    (F := K) (m := 2) (n := q) (by omega) (by rw [hK]; omega)

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- On a field of exponential characteristic {lean}`p` with {lean}`Nat.card K = p ^ (n * 2)`, the
iterated Frobenius $`x \mapsto x^{p^n}` is an involution. For the field with $`q^2` elements,
$`q = p^n`, this is the involution $`x \mapsto x^q`. -/
theorem iterateFrobenius_involutive {n : ℕ} (hK : Nat.card K = p ^ (n * 2)) :
    Function.Involutive (iterateFrobenius K p n) :=
  involutive_of_natCard_eq_sq_of_eq_pow (q := p ^ n) (by rw [hK, pow_mul]) fun _ ↦
    iterateFrobenius_def ..

/-- On a field of exponential characteristic {lean}`p` with {lean}`Nat.card K = p ^ 2`, the
Frobenius automorphism $`x \mapsto x^p` is an involution: the case $`n = 1` of
{name}`iterateFrobenius_involutive`. The instance {lean}`[PerfectRing K p]` is needed to state
{lean}`frobeniusEquiv K p`. Every finite field is perfect, so a caller with only the
{name}`Nat.card` equation obtains it after deriving {lean}`Finite K` by
{name}`TauCeti.finite_of_natCard_eq_pow`. -/
theorem frobeniusEquiv_involutive [PerfectRing K p] (hK : Nat.card K = p ^ 2) :
    Function.Involutive (frobeniusEquiv K p) := by
  have h := iterateFrobenius_involutive (K := K) (p := p) (n := 1) (by rwa [one_mul])
  rwa [iterateFrobenius_one, ← coe_frobeniusEquiv] at h

/-- On a field of exponential characteristic {lean}`p` with $`p^f` elements, the inverse Frobenius
iterates at multiples of {lean}`f` are trivial, since {lean}`∀ x : K, x ^ (p ^ f) ^ n = x`
({name}`TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd`). -/
theorem iterateFrobeniusEquiv_symm_mul_apply [PerfectRing K p] {f : ℕ} (hK : Nat.card K = p ^ f)
    (n : ℕ) (a : K) : (iterateFrobeniusEquiv K p (n * f)).symm a = a := by
  have := finite_of_natCard_eq_pow (expChar_pos K p).ne' hK
  have hp : 1 < p :=
    lt_of_pow_lt_pow_left₀ f p.zero_le (by rw [one_pow, ← hK]; exact Finite.one_lt_card)
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  exact ((forall_pow_pow_eq_self_iff_dvd hp hK).2 (dvd_mul_left f n) a).symm

/-- On a field of exponential characteristic {lean}`p` with {lean}`Nat.card K = (p ^ n) ^ 2`, the
iterated Frobenius $`x \mapsto x^{p^n}` is not the identity. -/
theorem exists_iterateFrobenius_ne_of_card_eq_sq {n : ℕ}
    (hK : Nat.card K = (p ^ n) ^ 2) : ∃ s : K, iterateFrobenius K p n s ≠ s := by
  have := finite_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hK
  have hq := one_lt_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hK
  refine exists_iterateFrobenius_ne hq ?_
  rw [← Nat.cast_card, hK]
  exact_mod_cast lt_self_pow₀ hq one_lt_two

end TauCeti.FiniteField

section

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- *Every ring endomorphism of a finite field is an iterated Frobenius*: on a finite field of
exponential characteristic {lean}`p` it is $`x \mapsto x^{p^n}` for some $`n`. Such an endomorphism
is linear over the prime field {lean}`ZMod p`, and the Frobenius generates these. -/
theorem RingHom.exists_eq_iterateFrobenius [_root_.Finite K] (f : K →+* K) :
    ∃ n : ℕ, f = iterateFrobenius K p n := by
  obtain _ | ⟨hp⟩ := ‹ExpChar K p›
  · exact absurd ‹_root_.Finite K›
      (not_finite_iff_infinite.2 (.of_injective _ Nat.cast_injective))
  have := Fact.mk hp
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let g : K →ₐ[ZMod p] K :=
    { f with commutes' := fun r ↦ DFunLike.congr_fun (Subsingleton.elim
        (f.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) r }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).2 g
  refine ⟨n, RingHom.ext fun x ↦ ?_⟩
  have hx := congr($hn x)
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at hx
  rw [iterateFrobenius_def]
  exact hx.symm

end

end
