/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.Frobenius
public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Lie.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Central $`p`-polynomials in a universal enveloping algebra

Let $`R` be a commutative ring of exponential characteristic $`p` and $`L` a Lie $`R`-algebra.  A
_linearized polynomial_, or $`p`-polynomial, in an element $`u` of an $`R`-algebra is an $`R`-linear
combination of the Frobenius powers $`u^{p^i}`; it is _monic of degree $`p^e`_ when the
coefficient of $`u^{p^e}` is $`1` and no higher power occurs, and it has _zero constant term_
when the exponent $`p^0 = 1` is the smallest one allowed, so that the polynomial is divisible
by $`u`.

The theorem of this file is that, as soon as $`\operatorname{End}_R(L)` is a Noetherian
$`R`-module — over a field, as soon as $`L` is finite-dimensional — every $`x : L` admits such a
polynomial in $`\iota x` that is central in $`U(L)`, and that, for positive characteristic, it
automatically lies in the augmentation ideal $`U^+(L)`. These elements are Hochschild's central
$`p`-polynomials: the commutative subalgebra they generate makes $`U(L)` a finite module over a
Noetherian commutative ring, and the two-sided ideal they generate is what the Krull intersection
theorem is eventually applied to.

Two ingredients drive the proof, and neither needs the Poincaré-Birkhoff-Witt theorem.

* {name}`LieAlgebra.ad` applied to $`R`, $`L`, $`x` lives in $`\operatorname{End}_R(L)`, and as soon
  as that module is Noetherian the chain of submodules spanned by the initial segments of the
  sequence $`(\operatorname{ad}(x)^{p^i})_{i \ge 0}` cannot grow forever. The first repetition is a
  monic linearized relation. Over a field this Noetherian hypothesis is finite-dimensionality of
  $`L`, which is the form the theory is used in.
* For a linearized polynomial $`P`, the bracket of $`P(\iota x)` with a generator $`\iota y` is
  $`\iota (P(ad x) y)`. This follows from the Frobenius commutator identity
  {name}`TauCeti.LieAlgebra.ad_pow_expChar_pow` and the compatibility of $`\iota` with iterated
  adjoint actions ({name}`LieHom.map_ad_pow`). Thus $`P(\operatorname{ad}(x)) = 0` implies
  centrality of $`P(\iota x)`.

⚠ Centrality is _not_ natural for an arbitrary Lie $`R`-algebra homomorphism $`f : L \to L'`. For
the abelian $`L = R x` one may take the polynomial $`\iota x` itself, since
$`\operatorname{ad}(x) = 0`; its image in $`U(L')` for $`L' = \langle x, y\rangle` with
$`[x, y] = y` is $`\iota x`, which is not central there. What does survive is naturality along
_surjections_, where the image of $`\iota (L)` still generates, and that is
{forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_map_mem_center_of_surjective` below. It
also survives extension of scalars $`L \mapsto A \otimes_{R} L`, where the elements
$`\iota (1 \otimes y)` span the generators of the target over $`A`: that is
{forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_baseChange_mem_center`.

## Main statements

* {forward}`TauCeti.UniversalEnvelopingAlgebra.mem_center_of_ad_pPolynomial_eq_zero`: a monic
  linearized relation satisfied by {name}`LieAlgebra.ad` applied to $`R`, $`L`, $`x` makes the
  corresponding polynomial in $`\iota x` central.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.exists_pCentralPolynomial_of_isNoetherian`: over a
  commutative ring, every element has such a polynomial as soon as $`\operatorname{End}_R(L)` is
  Noetherian.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.exists_pCentralPolynomial`: the specialization to a
  finite-dimensional Lie algebra over a field of positive characteristic $`p`. For $`p = 0` the
  statement is also accepted, but only as the trivial fallback $`1`, which is central and carries no
  zero-constant-term or augmentation-ideal guarantee.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_ι_mem_augmentation_toIdeal`: having zero
  constant term, it lies in the augmentation ideal.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.exists_pow_ι_mem_center_of_isNilpotent_ad`: if
  {name}`LieAlgebra.ad` applied to $`R`, $`L`, $`x` is nilpotent the polynomial may be taken to be a
  single Frobenius power $`\iota x^{p^e}`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.isNilpotent_ad_ι_of_isNilpotent_ad`: in that
  situation $`\operatorname{ad}_{U(L)}(\iota x)` is itself nilpotent.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_map_mem_center_of_surjective`: centrality
  is natural along surjective Lie homomorphisms.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_baseChange_mem_center`: centrality is
  natural under extension of scalars, with the same exponent and coefficients.

## References

* G. Hochschild, _An Addition to Ado's Theorem_, Proc. Amer. Math. Soc. *17* (1966), 531--533.
* N. Jacobson, _Lie Algebras_, Interscience (1962), Chapter V and pp. 202--203.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

-- Mathlib does not register the Lie ring of an associative ring as a global instance; the
-- commutator of two elements of an enveloping algebra is written with it below.
attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- *A monic linearized relation on $`\operatorname{ad}(x)` produces a central element of $`U(L)`.*
If the Frobenius powers of {lean}`LieAlgebra.ad R L x` satisfy the monic relation with coefficients
{lean}`a`, then the same linearized polynomial evaluated at the canonical Lie generator $`\iota x`
is central in $`U(L)`. -/
theorem mem_center_of_ad_pPolynomial_eq_zero (p : ℕ) [ExpChar R p] {e : ℕ} {a : Fin e → R} {x : L}
    (h : LieAlgebra.ad R L x ^ p ^ e +
        ∑ i : Fin e, a i • LieAlgebra.ad R L x ^ p ^ (i : ℕ) = 0) :
    _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ (i : ℕ) ∈
      Subalgebra.center R U := by
  have : ExpChar U p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) U) p
  rw [mem_center_iff_forall_lie_ι R L]
  intro y
  -- Apply the relation to `y` and transport it along `ι` to compute the bracket with `ι y`.
  rw [← LieAlgebra.ad_apply R U]
  simpa only [map_add, map_sum, map_smul, LieAlgebra.ad_pow_expChar_pow, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LieHom.map_ad_pow, LinearMap.zero_apply, map_zero]
    using congrArg (_root_.UniversalEnvelopingAlgebra.ι R) (LinearMap.congr_fun h y)

variable (R L)

/-- *Every element has a central {lean}`p`-polynomial as soon as {lean}`Module.End R L` is
Noetherian.* For $`x : L` there are an exponent $`e` and coefficients $`a` making the monic
linearized polynomial $`(\iota x)^{p^e} + \sum_i a_i \cdot (\iota x)^{p^i}` central in $`U(L)`. The
displayed indexing gives the leading exponent $`p^e` and lower exponents $`p^i` for
{lean}`fun (e : ℕ) (i : Fin e) => i`; it does not assert that $`e` is minimal. Every exponent is at
least $`p^0 = 1`, so the element also lies in the augmentation ideal
({forward}`TauCeti.UniversalEnvelopingAlgebra.pPolynomial_ι_mem_augmentation_toIdeal`).

Noetherianity enters only through {lean}`Module.End R L`, where the Frobenius powers of
{lean}`LieAlgebra.ad R L x` cannot stay linearly independent.  Over a field this is
{forward}`TauCeti.UniversalEnvelopingAlgebra.exists_pCentralPolynomial`. -/
theorem exists_pCentralPolynomial_of_isNoetherian (p : ℕ) [ExpChar R p]
    [IsNoetherian R (Module.End R L)] (x : L) :
    ∃ (e : ℕ) (a : Fin e → R),
      _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e +
          ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ (i : ℕ) ∈
        Subalgebra.center R U := by
  obtain ⟨e, c, hc⟩ :=
    exists_sum_smul_eq_of_isNoetherian R fun i : ℕ => LieAlgebra.ad R L x ^ p ^ i
  refine ⟨e, fun i => -c i, mem_center_of_ad_pPolynomial_eq_zero p ?_⟩
  have hneg : ∑ i : Fin e, (-c i) • LieAlgebra.ad R L x ^ p ^ (i : ℕ) =
      -∑ i : Fin e, c i • LieAlgebra.ad R L x ^ p ^ (i : ℕ) := by
    simp [neg_smul]
  rw [hneg, hc, add_neg_cancel]

/-- *A {lean}`p`-polynomial with zero constant term lies in the augmentation ideal.*  Every exponent
$`p^i` occurring is at least $`p^0 = 1`, so each summand is a positive power of a canonical Lie
generator.  Together with
{name}`TauCeti.UniversalEnvelopingAlgebra.exists_pCentralPolynomial_of_isNoetherian` this places the
central {lean}`p`-polynomial of an element in $`Z(U(L)) \cap U^+(L)`. -/
theorem pPolynomial_ι_mem_augmentation_toIdeal {p : ℕ} (hp : p ≠ 0) (e : ℕ) (a : Fin e → R)
    (x : L) :
    _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ (i : ℕ) ∈
      (HopfIdeal.augmentation R U).toIdeal := by
  refine Ideal.add_mem _ (pow_ι_mem_augmentation_toIdeal R L x (pow_ne_zero e hp))
    (Submodule.sum_mem _ fun i _ => ?_)
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (pow_ι_mem_augmentation_toIdeal R L x (pow_ne_zero _ hp))

variable {R L}

/-- *The adjoint-nilpotent specialization.*  When {lean}`LieAlgebra.ad R L x` is nilpotent the
linearized relation may be taken to be $`T^{p^e} = 0`, so a single Frobenius power of the
canonical Lie generator is already central.  This is the step that, in the positive-characteristic
half of Ado--Iwasawa, forces an adjoint-nilpotent element to act nilpotently on the finite
quotient. -/
theorem exists_pow_ι_mem_center_of_isNilpotent_ad (p : ℕ) [ExpChar R p] (hp : p ≠ 1) {x : L}
    (h : IsNilpotent (LieAlgebra.ad R L x)) :
    ∃ e : ℕ, _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e ∈ Subalgebra.center R U := by
  obtain ⟨k, hk⟩ := h
  have hp1 : 1 < p := by have := expChar_pos R p; omega
  have hzero : LieAlgebra.ad R L x ^ p ^ k = 0 := by
    rw [← Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_pow_self hp1)), pow_add, hk, mul_zero]
  refine ⟨k, ?_⟩
  simpa using
    mem_center_of_ad_pPolynomial_eq_zero (a := (0 : Fin k → R)) p (by simp [hzero])

/-- *Adjoint nilpotence passes to the enveloping algebra.* In characteristic {lean}`p`, if
{lean}`LieAlgebra.ad R L x` is nilpotent on {lean}`L` then the inner derivation of $`U(L)` attached
to $`\iota x` is nilpotent on all of $`U(L)` — not merely locally nilpotent, as the
characteristic-zero iterated-commutator expansion would give. -/
theorem isNilpotent_ad_ι_of_isNilpotent_ad (p : ℕ) [ExpChar R p] (hp : p ≠ 1) {x : L}
    (h : IsNilpotent (LieAlgebra.ad R L x)) :
    IsNilpotent (LieAlgebra.ad R U (_root_.UniversalEnvelopingAlgebra.ι R x)) := by
  have : ExpChar U p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) U) p
  obtain ⟨e, he⟩ := exists_pow_ι_mem_center_of_isNilpotent_ad p hp h
  exact LieAlgebra.isNilpotent_ad_of_pow_expChar_pow_mem_center p he

/-- *Centrality of a {lean}`p`-polynomial is natural along surjections.* If {lean}`f : L →ₗ⁅R⁆ L'`
is surjective then the image of $`\iota (L)` still generates $`U(L')`, so the image of a central
{lean}`p`-polynomial of {lean}`x` is a central {lean}`p`-polynomial of {lean}`f x`, with the same
exponent and coefficients. Naturality fails for a general Lie homomorphism; see the note in the
module docstring. -/
theorem pPolynomial_map_mem_center_of_surjective {L' : Type w} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) {p e : ℕ} {a : Fin e → R} {x : L}
    (h : _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ (i : ℕ) ∈
      Subalgebra.center R U) :
    _root_.UniversalEnvelopingAlgebra.ι R (f x) ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R (f x) ^ p ^ (i : ℕ) ∈
      Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L') := by
  have himg := Subalgebra.map_center_le_center (f := map R f) (map_surjective_of_surjective R f hf)
  refine himg (Subalgebra.mem_map.mpr ⟨_, h, ?_⟩)
  have hpow : ∀ n : ℕ, map R f (_root_.UniversalEnvelopingAlgebra.ι R x ^ n) =
      _root_.UniversalEnvelopingAlgebra.ι R (f x) ^ n := fun n => by rw [map_pow, map_ι]
  rw [map_add, map_sum, hpow]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hpow])

open TensorProduct in
/-- *Centrality of a {lean}`p`-polynomial is natural under extension of scalars.* For a commutative
{lean}`R`-algebra {lean}`A` (for instance a field extension of a field {lean}`R`), a central
{lean}`p`-polynomial of {lean}`x` in $`U_R(L)` gives the central {lean}`p`-polynomial of
$`1 \otimes x` in $`U_A(A \otimes_{R} L)` with the same exponent and the same coefficients, read in
{lean}`A`. -/
theorem pPolynomial_baseChange_mem_center (A : Type w) [CommRing A] [Algebra R A] {p e : ℕ}
    {a : Fin e → R} {x : L}
    (h : _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι R x ^ p ^ (i : ℕ) ∈
      Subalgebra.center R U) :
    _root_.UniversalEnvelopingAlgebra.ι A ((1 : A) ⊗ₜ[R] x) ^ p ^ e +
        ∑ i : Fin e, algebraMap R A (a i) •
          _root_.UniversalEnvelopingAlgebra.ι A ((1 : A) ⊗ₜ[R] x) ^ p ^ (i : ℕ) ∈
      Subalgebra.center A (_root_.UniversalEnvelopingAlgebra A (A ⊗[R] L)) := by
  simpa only [map_add, map_sum, _root_.UniversalEnvelopingAlgebra.baseChangeRingHom_smul, map_pow,
    _root_.UniversalEnvelopingAlgebra.baseChangeRingHom_ι] using
    _root_.UniversalEnvelopingAlgebra.baseChangeRingHom_mem_center (A := A) h

end CommRing

section Field

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]

/-- *Every element of a finite-dimensional Lie algebra over a field has a central
{lean}`p`-polynomial.* This is the finite-dimensional specialization of
{name}`TauCeti.UniversalEnvelopingAlgebra.exists_pCentralPolynomial_of_isNoetherian`: over a field
of positive characteristic {lean}`p`, finite-dimensionality of {lean}`L` makes
{lean}`Module.End K L` Noetherian. For $`p = 0` the statement is read with the fallback $`e = 1`,
$`a = 0`, whose polynomial is the central element $`1`; that case carries no zero-constant-term or
augmentation-ideal guarantee. -/
theorem exists_pCentralPolynomial (p : ℕ) [CharP K p] [FiniteDimensional K L]
    (x : L) :
    ∃ (e : ℕ) (a : Fin e → K),
      _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ e +
          ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ (i : ℕ) ∈
        Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L) := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have := Fact.mk hp
    exact exists_pCentralPolynomial_of_isNoetherian K L p x
  · exact ⟨1, 0, by simp⟩

end Field

end TauCeti.UniversalEnvelopingAlgebra
