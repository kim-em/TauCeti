/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.FieldTheory.Finite.ProdXSubC
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed points of the $`q`-power map over a finite field

For a finite field $`K` with $`q` elements and any commutative $`K`-algebra $`L` with connected
prime spectrum, for example a domain, an element of $`L` is fixed by the $`q`-power map exactly when
it comes from $`K`:

$`a^q = a \iff a \in \operatorname{range}(\operatorname{algebraMap}(K, L))`.

So an element outside $`K` is moved by the map. In a reduced $`K`-algebra, also a noncommutative
one, the $`q`-th power of an element outside $`K` is outside $`K`. For higher powers, an element of
a reduced $`K`-algebra is fixed by the $`q^n`-power map exactly when the irreducible factors of its
minimal polynomial have degrees dividing $`n`. So in a quadratic extension, and more generally in
any reduced $`K`-algebra of dimension at most two, the $`q`-power map is an involution, and in a
quadratic extension it therefore exchanges the two roots of the minimal polynomial of an element
outside $`K`. Those statements are what the elliptic conjugacy classes of
$`\operatorname{GL}_2(\mathbb{F}_q)` are read off from.

## Main results

* {forward}`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`: the criterion above,
  with {forward}`TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap` its
  {name}`Nat.card` spelling.
* {forward}`TauCeti.FiniteField.pow_mem_range_algebraMap_of_orderOf_dvd`: $`a^m` comes from the base
  field when the order of $`a` divides $`m \cdot (q - 1)`.
* {forward}`TauCeti.FiniteField.splits_of_forall_aeval_eq_zero_pow_natCard_eq` and
  {forward}`TauCeti.FiniteField.splits_iff_forall_aeval_eq_zero_pow_natCard_eq`: a nonzero
  polynomial over $`K` splitting over a domain $`L` splits over $`K` if and only if every root in
  $`L` is fixed by the $`q`-power map (with the backward direction holding for all polynomials over
  $`K`).
* {forward}`TauCeti.algebraMap_bijective_of_pow_card_eq_self`: its immediate global consequence,
  that a domain over $`K` _all_ of whose elements are fixed by the $`q`-power map is $`K` itself.
* {forward}`TauCeti.FiniteField.exists_natCast_eq_of_pow_eq_self`: its case $`K = \mathbb{F}_p` in a
  domain of characteristic $`p \ne 0`: a fixed point of the $`p`-power map is the cast of a natural
  number $`m < p`.
* {forward}`Ideal.exists_natCast_sub_mem_of_pow_sub_self_mem`: the same case read modulo a prime
  ideal $`I` with $`R / I` of characteristic $`p`: if $`x^p - x \in I`, then $`x` is congruent
  modulo $`I` to a natural number.
* {forward}`RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_eq_self`: the same case read along a
  ring homomorphism $`\varphi : R \to L` from a star ring: a fixed point $`z` of the $`p`-power map
  lifts to $`a \in R` with $`\varphi a = z` and $`\varphi(\operatorname{star}(a)) = z^p`.
* {forward}`TauCeti.FiniteField.pow_natCard_pow_eq_self_iff_natDegree_dvd`: an element of a reduced
  $`K`-algebra is fixed by the $`q^n`-power map exactly when every irreducible factor of its
  minimal polynomial has degree dividing $`n`.
* {forward}`TauCeti.FiniteField.pow_natCard_pow_eq_self_of_forall_dvd` and
  {forward}`TauCeti.FiniteField.pow_natCard_pow_factorial_eq_self`: its consequence for a root of a
  nonzero polynomial of degree at most $`r`, which is fixed by the $`q^n`-power map whenever every
  $`d \in [1, r]` divides $`n`, in particular for $`n = r!`; and
  {forward}`TauCeti.FiniteField.pow_natCard_pow_factorial_sub_one_eq_one`: if moreover the constant
  coefficient is nonzero, the root is a $`(q^r! - 1)`-th root of unity. So the roots of such a
  polynomial in an algebraic closure of $`K` lie in the field with $`q^r!` elements, and those of a
  polynomial with nonzero constant term in its multiplicative group.
* {forward}`TauCeti.FiniteField.exists_ne_zero_forall_pow_natCard_pow_eq_self`: finitely many
  algebraic elements of a reduced $`K`-algebra are all fixed by one positive iterate of the
  $`q`-power map.
* {forward}`TauCeti.FiniteField.pow_natCard_pow_natCard`: its case $`n = 2`, that in a reduced
  $`K`-algebra of dimension at most two, such as a quadratic extension, the $`q`-power map is an
  involution.
* {forward}`TauCeti.FiniteField.pow_natCard_ne`: if the spectrum of $`L` is connected, the
  $`q`-power map moves each element outside $`K`. This fails for $`K \times K`, where $`(1, 0)` is
  fixed.
* {forward}`TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap`: in a reduced $`K`-algebra,
  which may be noncommutative, the $`q`-power of an element outside $`K` is outside $`K`.
* {forward}`TauCeti.FiniteField.pow_card_eq_neg_sub_of_notMem_range_algebraMap`: the $`q`-power map
  sends a root outside $`K` of a monic quadratic over $`K` to the other root, and
  {forward}`TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root` its form for a monic
  quadratic over $`K` that has no root in $`K`.
* {forward}`TauCeti.FiniteField.units_map_algebraMap_pow_natCard` and
  {forward}`TauCeti.FiniteField.units_pow_natCard_pow_natCard`: the fixed-point and involution
  statements as equalities of units, the form in which a character of $`L^x` consumes them, with
  {forward}`TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom` the involution as an equality
  of monoid homomorphisms.

Mathlib has the easy direction ({name}`FiniteField.pow_card`) but not the equivalence.
{name}`IsGalois.mem_range_algebraMap_iff_fixed` characterises the base field of a Galois extension
by being fixed, but it needs a {name}`FiniteDimensional` hypothesis on $`E` over $`F` and quantifies
over the whole Galois group rather than the single $`q`-power map.

$`L` need not be a field or a domain. For the criterion itself it is enough that
$`\operatorname{Spec} L` is connected: for an element $`a` with $`a^q = a`, each $`a - c` with $`c`
in $`K` is zero or a unit, and the product of all $`a - c` is $`a^q - a = 0`. In this form the
criterion is the input to Drinfeld's lemma for the partial Frobenius (V. Lafforgue, *Chtoucas pour
les groupes réductifs et paramétrisation de Langlands globale*, J. Amer. Math. Soc. 31 (2018),
Section 8). The case of a domain covers polynomial rings over $`K`, and the coordinate ring of an
integral affine curve such as a Weierstrass curve, as well as field extensions. Nor need $`L` be
algebraically closed, which is the only case the source states.

This is the elementary field-theoretic input to the Silverman V.1 route to the Hasse bound: it says
that the $`K`-rational coordinates are exactly the Frobenius-fixed ones.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0,
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/Curves/FrobeniusFixedLocus.lean][FrobeniusFixedLocus], declaration
the source's theorem that the Frobenius-fixed points are exactly the base field.

Changes from the source. It is stated there only for $`L = \operatorname{AlgebraicClosure}(K)`; here
$`L` is an arbitrary commutative $`K`-algebra with connected spectrum: each $`a - c` is zero or a
unit ({name}`TauCeti.eq_zero_or_isUnit_of_pow_eq_self`), and the product of these elements is
$`a^q - a`. The source builds the root-set transport by hand, through a separability argument and a
finset count; here it is the factorization of $`X^q - X` into the linear factors $`X - c`
({name}`TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X`). And the source's other public
theorem is stated in terms of its own private finsets, so it cannot be applied from outside; it is
not reproduced. Nine declarations become one.

{forward (full := TauCeti.FiniteField.splits_of_forall_aeval_eq_zero_pow_natCard_eq)}`splits_of_forall_aeval_eq_zero_pow_natCard_eq`
and
{forward (full := TauCeti.FiniteField.splits_iff_forall_aeval_eq_zero_pow_natCard_eq)}`splits_iff_forall_aeval_eq_zero_pow_natCard_eq`
are adapted from [src/Lib/LocalGL/Green/LabelCharacters.lean][LabelCharacters] in grh-lean
([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026 Anthropic PBC), the
source's splitting criterion for polynomials whose roots are fixed by the $`q`-power map,
generalized from an algebraically closed field to an arbitrary commutative domain $`L` over which
$`c` splits.

{forward (full := TauCeti.FiniteField.pow_natCard_pow_eq_self_of_forall_dvd)}`pow_natCard_pow_eq_self_of_forall_dvd`,
{forward (full := TauCeti.FiniteField.pow_natCard_pow_factorial_eq_self)}`pow_natCard_pow_factorial_eq_self`
and
{forward (full := TauCeti.FiniteField.pow_natCard_pow_factorial_sub_one_eq_one)}`pow_natCard_pow_factorial_sub_one_eq_one`
are adapted from TauCeti PR #52339 by @weiwensangsang
(https://github.com/TauCetiProject/TauCeti/pull/52339), which adapted and generalized the source's
lemma that the roots of a label are roots of unity in
[grh/src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean][LabelCompatibility] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC): there $`p` is a monic squarefree label and $`a` lies in a field; here $`p` is any nonzero
polynomial of degree at most $`r` and $`a` lies in any reduced algebra.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[FrobeniusFixedLocus]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Curves/FrobeniusFixedLocus.lean
[LabelCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Green/LabelCharacters.lean
[grhlean]: https://github.com/lsernau/grh-lean
[LabelCompatibility]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial

namespace TauCeti

namespace FiniteField

/-- *An element of an algebra with connected prime spectrum over a finite field is fixed by the
$`q`-power map exactly when it comes from the base field*, where $`q` is the cardinality of the
base. The algebra can have zero divisors; a domain has connected spectrum. -/
@[simp]
theorem pow_card_eq_self_iff_mem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [PreconnectedSpace (PrimeSpectrum L)] [Algebra K L] (a : L) :
    a ^ Fintype.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases subsingleton_or_nontrivial L
    · exact ⟨0, Subsingleton.elim _ _⟩
    by_contra hne
    -- If `a` is not in `K`, each `a - c` is a unit, because `(a - c) ^ q = a - c` and `a ≠ c`.
    have hu (c : K) : IsUnit (a - algebraMap K L c) := by
      refine (eq_zero_or_isUnit_of_pow_eq_self (Fintype.one_lt_card (α := K)) ?_).resolve_left
        fun h0 ↦ hne ⟨c, (sub_eq_zero.mp h0).symm⟩
      have h1 := map_sub (_root_.FiniteField.frobeniusAlgHom K L) a (algebraMap K L c)
      simpa only [AlgHom.commutes, _root_.FiniteField.coe_frobeniusAlgHom, h] using h1
    -- The product of these units is `a ^ q - a = 0`.
    have hprod : ∏ c : K, (a - algebraMap K L c) = 0 := by
      have h1 := congrArg (aeval a) (prod_X_sub_C_eq_X_pow_card_sub_X K)
      simpa [map_prod, h] using h1
    have hunit := IsUnit.prod_univ_iff.mpr hu
    rw [hprod] at hunit
    exact not_isUnit_zero hunit
  · rintro ⟨c, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]

section Finite

variable {K L : Type*} [Field K] [Finite K] [CommRing L] [Algebra K L]

/-- *The {name}`Nat.card` spelling of
{name}`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`*, for a base field given as
{name}`Finite` rather than as a {name}`Fintype`.

This is deliberately not a simp lemma: after synthesizing a {lean}`Fintype K` instance, simp
rewrites {lean}`Nat.card K` to {name}`Fintype.card` {lean}`K` and applies the preceding criterion,
making this rule redundant. -/
theorem pow_natCard_eq_self_iff_mem_range_algebraMap [PreconnectedSpace (PrimeSpectrum L)]
    (a : L) :
    a ^ Nat.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_self_iff_mem_range_algebraMap a

/-- Over a field of size $`q`, the power $`a^m` belongs to the image of the base field if the
multiplicative order of {lean}`a` divides $`m \cdot (q - 1)`. -/
theorem pow_mem_range_algebraMap_of_orderOf_dvd [PreconnectedSpace (PrimeSpectrum L)]
    {a : L} {m : ℕ}
    (h : orderOf a ∣ m * (Nat.card K - 1)) : a ^ m ∈ Set.range (algebraMap K L) := by
  have hone : (a ^ m) ^ (Nat.card K - 1) = 1 := by
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  apply (pow_natCard_eq_self_iff_mem_range_algebraMap (a ^ m)).mp
  rw [← pow_sub_one_mul (Nat.card_pos (α := K)).ne']
  simp [hone]

section Connected

variable [PreconnectedSpace (PrimeSpectrum L)]

omit [Finite K] in
/-- *An element outside the base field is not fixed by the $`q`-power map.* (For an infinite base
field {lean}`Nat.card K = 0`, and $`a^0 = 1` lies in the base field.) -/
theorem pow_natCard_ne {a : L} (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ≠ a := by
  by_cases hK : Finite K
  · exact fun h => ha ((pow_natCard_eq_self_iff_mem_range_algebraMap a).mp h)
  · rw [not_finite_iff_infinite] at hK
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact fun h => ha ⟨1, by rw [map_one, h]⟩

end Connected

variable [IsDomain L]

/-- *A polynomial over a finite field {lean}`K` that splits over a domain {lean}`L` splits over
{lean}`K` if every root in {lean}`L` is fixed by the $`q`-power map.* -/
theorem splits_of_forall_aeval_eq_zero_pow_natCard_eq {c : K[X]}
    (hcL : (c.map (algebraMap K L)).Splits)
    (hroots : ∀ x : L, aeval x c = 0 → x ^ Nat.card K = x) : c.Splits :=
  Splits.of_splits_map_of_injective (algebraMap K L).injective hcL fun x hx ↦
    (pow_natCard_eq_self_iff_mem_range_algebraMap (K := K) x).mp
      (hroots x (mem_aroots.mp hx).right)

/-- *A nonzero polynomial over a finite field {lean}`K` that splits over a domain {lean}`L` splits
over {lean}`K` if and only if every root in {lean}`L` is fixed by the $`q`-power map.* -/
theorem splits_iff_forall_aeval_eq_zero_pow_natCard_eq {c : K[X]} (hc : c ≠ 0)
    (hcL : (c.map (algebraMap K L)).Splits) :
    c.Splits ↔ ∀ x : L, aeval x c = 0 → x ^ Nat.card K = x := by
  refine ⟨fun hsplits x hx ↦ ?_, splits_of_forall_aeval_eq_zero_pow_natCard_eq hcL⟩
  have hmem : x ∈ Set.range (algebraMap K L) :=
    hsplits.mem_range_of_isRoot hc (by simpa [IsRoot, eval_map, aeval_def] using hx)
  exact (pow_natCard_eq_self_iff_mem_range_algebraMap (K := K) x).mpr hmem

end Finite

/-- *A unit of the base field is fixed by the $`q`-power map*, as an equality in $`L^x`. The base
need only be a finite semifield and {lean}`L` any semiring over it. -/
theorem units_map_algebraMap_pow_natCard {K L : Type*} [Semifield K] [Finite K] [Semiring L]
    [Algebra K L] (a : Kˣ) :
    Units.map (algebraMap K L : K →* L) a ^ Nat.card K = Units.map (algebraMap K L : K →* L) a := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, ← map_pow, TauCeti.pow_natCard]

/-! ### Reduced algebras -/

section Reduced

variable {K L : Type*} [Field K] [Finite K]

section Ring

variable [Ring L] [IsReduced L] [Algebra K L]

/-- *The $`q`-th power of an element outside the base field is again outside it*, for any reduced
algebra {lean}`L` over a finite field {lean}`K` with $`q` elements. The algebra can be
noncommutative, no quadratic hypothesis on {lean}`L` is needed, and the spectrum need not be
connected. A reduced {lean}`L` is necessary: in the dual numbers $`K[\varepsilon]` the element
$`\varepsilon` is not in {lean}`K`, but $`\varepsilon^q = 0` is. -/
theorem pow_natCard_notMem_range_algebraMap {a : L}
    (ha : a ∉ Set.range (algebraMap K L)) : a ^ Nat.card K ∉ Set.range (algebraMap K L) := by
  -- If `a ^ q = c` with `c` in `K`, then `c ^ q = c`, so `c - a` has the `q`-th power zero.
  rintro ⟨c, hc⟩
  cases subsingleton_or_nontrivial L
  · exact ha ⟨0, Subsingleton.elim _ _⟩
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, _, n, hp, hn⟩ := _root_.FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap' K p
  have hcard : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  have hca : algebraMap K L c ^ Nat.card K = a ^ Nat.card K := by
    rw [← hc, ← map_pow, Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]
  have h0 : (algebraMap K L c - a) ^ Nat.card K = 0 := by
    rw [hcard, sub_pow_expChar_pow_of_commute _ _ (Algebra.commutes c a), ← hcard, hca, sub_self]
  exact ha ⟨c, sub_eq_zero.1 (IsReduced.eq_zero _ ⟨_, h0⟩)⟩

/-- *An element of a reduced algebra over a field with $`q` elements is fixed by the $`q^n`-power
map exactly when every irreducible factor of its minimal polynomial has degree dividing {lean}`n`.*
For $`n \ne 0` this forces the element to be integral; a non-integral element has minimal polynomial
$`0`, divisible by irreducible polynomials of every degree.

This is deliberately not a simp lemma: in a context with a {lean}`Fintype K` instance,
{lean}`Nat.card K` is not in simp normal form. -/
theorem pow_natCard_pow_eq_self_iff_natDegree_dvd (a : L) (n : ℕ) :
    a ^ Nat.card K ^ n = a ↔
      ∀ f : K[X], Irreducible f → f ∣ minpoly K a → f.natDegree ∣ n := by
  refine ⟨fun h f hf hdvd ↦ hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr <|
    hdvd.trans <| minpoly.dvd K a (by simp [h]), fun H ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, pow_one]
  -- Every irreducible factor of the minimal polynomial divides `g = X ^ (q ^ n) - X`.
  have hq : 1 < Nat.card K ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  have hg : (X ^ Nat.card K ^ n - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hfac : ∀ f : K[X], Irreducible f → f ∣ minpoly K a → f ∣ X ^ Nat.card K ^ n - X :=
    fun f hf hdvd ↦ hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (H f hf hdvd)
  have hdvd : minpoly K a ∣ X ^ Nat.card K ^ n - X := by
    by_cases h0 : minpoly K a = 0
    · -- Then every irreducible polynomial divides `g`, in particular an irreducible factor of
      -- `g + 1`, which therefore divides `1`.
      have hpos : 0 < (X ^ Nat.card K ^ n - X + C 1 : K[X]).natDegree := by
        rw [natDegree_add_C, natDegree_X_pow_sub_X hq]
        omega
      obtain ⟨f, hf, hfg⟩ := exists_irreducible_of_natDegree_pos hpos
      have := (dvd_add_right (hfac f hf (h0 ▸ dvd_zero f))).mp hfg
      exact (hf.not_isUnit (isUnit_of_dvd_one (by simpa using this))).elim
    -- The minimal polynomial is radical because `L` is reduced (`minpoly.isRadical`), so it
    -- divides `g` once each of its prime factors does.
    classical
    obtain ⟨m, hm⟩ := (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd h0).mpr <|
      (UniqueFactorizationMonoid.radical_dvd_iff_primeFactors_subset hg).mpr fun f hf ↦ by
        rw [UniqueFactorizationMonoid.mem_primeFactors,
          UniqueFactorizationMonoid.mem_normalizedFactors_iff' h0] at hf
        rw [UniqueFactorizationMonoid.mem_primeFactors,
          UniqueFactorizationMonoid.mem_normalizedFactors_iff' hg]
        exact ⟨hf.1, hf.2.1, hfac f hf.1 hf.2.2⟩
    exact minpoly.isRadical K a m _ hm
  have := (minpoly.dvd_iff (A := K) (x := a)).mp hdvd
  rwa [map_sub, map_pow, aeval_X, sub_eq_zero] at this

/-- *A root {lean}`a` in a reduced algebra over a field with $`q` elements of a nonzero polynomial
of degree at most {lean}`r` is fixed by the $`q^n`-power map whenever every $`d \in [1, r]` divides
{lean}`n`.*
-/
theorem pow_natCard_pow_eq_self_of_forall_dvd {p : K[X]} (hp : p ≠ 0) {a : L}
    (ha : aeval a p = 0) {r n : ℕ} (hr : p.natDegree ≤ r) (hn : ∀ d ∈ Set.Icc 1 r, d ∣ n) :
    a ^ Nat.card K ^ n = a :=
  (pow_natCard_pow_eq_self_iff_natDegree_dvd a n).mpr fun _ hf hdvd ↦
    hn _ ⟨hf.natDegree_pos, (natDegree_le_of_dvd (hdvd.trans (minpoly.dvd K a ha)) hp).trans hr⟩

/-- *A root {lean}`a` in a reduced algebra over a field with $`q` elements of a nonzero polynomial
of degree at most {lean}`r` satisfies $`a^{q^r}! = a`.* -/
theorem pow_natCard_pow_factorial_eq_self {p : K[X]} (hp : p ≠ 0) {a : L} (ha : aeval a p = 0)
    {r : ℕ} (hr : p.natDegree ≤ r) : a ^ Nat.card K ^ r.factorial = a :=
  pow_natCard_pow_eq_self_of_forall_dvd hp ha hr fun _ ⟨h1, h2⟩ ↦ Nat.dvd_factorial h1 h2

/-- *A root {lean}`a` in a reduced algebra over a field with $`q` elements of a polynomial {lean}`p`
of degree at most {lean}`r` with $`p(0) \ne 0` satisfies $`a^{q^r! - 1} = 1`*: such a root is a unit
of {lean}`L`, and a $`(q^r! - 1)`-th root of unity. -/
theorem pow_natCard_pow_factorial_sub_one_eq_one {p : K[X]} (hp0 : p.coeff 0 ≠ 0) {a : L}
    (ha : aeval a p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    a ^ (Nat.card K ^ r.factorial - 1) = 1 := by
  have hu : IsUnit a := by
    simpa only [aeval_X] using isUnit_aeval_of_isCoprime ha
      (irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hp0)).symm
  have hp : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  refine hu.mul_right_cancel ?_
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.card_pos)]
  exact pow_natCard_pow_factorial_eq_self hp ha hr

/-- *Finitely many algebraic elements of a reduced algebra over a field with $`q` elements are
all fixed by one positive iterate of the $`q`-power map*: for some $`n \ne 0` each of them satisfies
$`a^{q^n} = a`. So a finite subset of an algebraic closure of {lean}`K` lies in one of its finite
subfields. -/
theorem exists_ne_zero_forall_pow_natCard_pow_eq_self {s : Finset L}
    (hs : ∀ a ∈ s, IsAlgebraic K a) : ∃ n ≠ 0, ∀ a ∈ s, a ^ Nat.card K ^ n = a := by
  choose! p hp0 hp using hs
  exact ⟨(s.sup fun a ↦ (p a).natDegree).factorial, Nat.factorial_ne_zero _, fun a ha ↦
    pow_natCard_pow_factorial_eq_self (hp0 a ha) (hp a ha)
      (Finset.le_sup (f := fun a ↦ (p a).natDegree) ha)⟩

end Ring

section Semiring

variable [Semiring L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- *In a reduced algebra of dimension at most two over a field with $`q` elements the $`q`-power
map is an involution*: $`a^{q^2} = a`. This covers a quadratic extension, which has $`q^2`
elements, and also the split algebra $`K \times K`. It is the case $`n = 2` of
{name}`TauCeti.FiniteField.pow_natCard_pow_eq_self_iff_natDegree_dvd`.

This is deliberately not a simp lemma: in a context with a {lean}`Fintype K` instance,
{lean}`Nat.card K` is not in simp normal form. -/
theorem pow_natCard_pow_natCard (h : Module.finrank K L ≤ 2) (a : L) :
    (a ^ Nat.card K) ^ Nat.card K = a := by
  -- A semiring algebra over a field is a ring, which `minpoly` needs.
  let := Algebra.semiringToRing K (A := L)
  rw [← pow_mul, ← pow_two]
  -- Each irreducible factor of the minimal polynomial has degree one or two, since the minimal
  -- polynomial has degree at most `finrank K L ≤ 2`.
  refine (pow_natCard_pow_eq_self_iff_natDegree_dvd a 2).mpr fun f hf hdvd ↦ ?_
  have hint := IsIntegral.of_finite K a
  have hle : f.natDegree ≤ 2 := (natDegree_le_of_dvd hdvd (minpoly.ne_zero hint)).trans <|
    (minpoly.natDegree_le a).trans h
  have := hf.natDegree_pos
  interval_cases f.natDegree <;> norm_num

/-- *In a reduced algebra of dimension at most two the $`q`-power map is an involution on units*,
the units-level form of {name}`TauCeti.FiniteField.pow_natCard_pow_natCard`. -/
theorem units_pow_natCard_pow_natCard (h : Module.finrank K L ≤ 2) (a : Lˣ) :
    (a ^ Nat.card K) ^ Nat.card K = a :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_natCard_pow_natCard h (a : L))

end Semiring

variable [CommSemiring L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- *In a reduced commutative algebra of dimension at most two the $`q`-power map on units is an
involution*, as an equality of monoid homomorphisms {lean}`Lˣ →* Lˣ`. This is
{name}`TauCeti.FiniteField.units_pow_natCard_pow_natCard` read at the level of the maps themselves,
the form in which it cancels against a character of {lean}`Lˣ` with values in a monoid $`M`
precomposed with the $`q`-power map.

As for its pointwise forms, this is deliberately not a simp lemma: in a context with a
{lean}`Fintype K` instance, {lean}`Nat.card K` is not in simp normal form, so the exponent on the
left-hand side here never survives simp normalization. -/
theorem units_powMonoidHom_comp_powMonoidHom (h : Module.finrank K L ≤ 2) :
    (powMonoidHom (Nat.card K) : Lˣ →* Lˣ).comp (powMonoidHom (Nat.card K)) = MonoidHom.id Lˣ :=
  MonoidHom.ext fun a => units_pow_natCard_pow_natCard h a

end Reduced

/-- *A {lean}`K`-algebra homomorphism commutes with the finite-base-field Frobenius.* Applying the
homomorphism and raising to the $`\#K`-th power can be done in either order, a ring homomorphism
carrying $`q`-th powers to $`q`-th powers. -/
@[simp]
theorem _root_.AlgHom.frobeniusAlgHom_comm {K L Ω : Type*} [Field K] [Fintype K] [CommRing L]
    [Algebra K L] [CommRing Ω] [Algebra K Ω] (σ : L →ₐ[K] Ω) :
    σ.comp (_root_.FiniteField.frobeniusAlgHom K L) =
      (_root_.FiniteField.frobeniusAlgHom K Ω).comp σ := by
  ext x
  simp [_root_.FiniteField.coe_frobeniusAlgHom]

/-- *The $`q`-power map sends a root outside {lean}`K` of a monic quadratic over {lean}`K` to the
other root.* If {lean}`α` is a root of $`t^2 + b \cdot t + c` in a domain {lean}`L` over the field
{lean}`K` with $`q` elements and {lean}`α` does not come from {lean}`K`, then
$`\alpha^q = -b - \alpha`. -/
theorem pow_card_eq_neg_sub_of_notMem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] {b c : K} {α : L}
    (hαK : α ∉ Set.range (algebraMap K L))
    (hα : α ^ 2 + algebraMap K L b * α + algebraMap K L c = 0) :
    α ^ Fintype.card K = -algebraMap K L b - α := by
  -- `α ^ q` is again a root, being the image of `α` under the `q`-power `K`-algebra
  -- endomorphism, which fixes the coefficients (`AlgHom.commutes`)
  have hroot : (α ^ Fintype.card K) ^ 2 + algebraMap K L b * α ^ Fintype.card K +
      algebraMap K L c = 0 := by
    have := congrArg (_root_.FiniteField.frobeniusAlgHom K L) hα
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, AlgHom.commutes,
      _root_.map_zero] at this
    simpa only [_root_.FiniteField.frobeniusAlgHom_apply] using this
  -- and it is not `α`, which does not come from `K`
  have hne : α ^ Fintype.card K - α ≠ 0 := sub_ne_zero.2 fun h' ↦
    hαK ((pow_card_eq_self_iff_mem_range_algebraMap α).1 h')
  have : (α ^ Fintype.card K - α) * (α ^ Fintype.card K - (-algebraMap K L b - α)) = 0 := by
    linear_combination hroot - hα
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)

/-- *The $`q`-power map exchanges the two roots of a monic quadratic over {lean}`K` without a root
in {lean}`K`.* If $`t^2 + b \cdot t + c` has no root in the field {lean}`K` with $`q` elements, then
every root {lean}`α` of it in an extension {lean}`L` of {lean}`K` satisfies
$`\alpha^q = -b - \alpha`, the other root. -/
theorem pow_card_eq_neg_sub_of_not_exists_root {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] {b c : K}
    (hno : ¬ ∃ t : K, t ^ 2 + b * t + c = 0) {α : L}
    (hα : α ^ 2 + algebraMap K L b * α + algebraMap K L c = 0) :
    α ^ Fintype.card K = -algebraMap K L b - α := by
  -- `α` does not come from `K`, since the quadratic has no root there
  refine pow_card_eq_neg_sub_of_notMem_range_algebraMap ?_ hα
  rintro ⟨t, rfl⟩
  refine hno ⟨t, (algebraMap K L).injective ?_⟩
  simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_zero]
  exact hα

/-- If a root of $`X^2 - t X + 1` lies outside the finite base field, Frobenius sends it
to its inverse and the discriminant is nonzero. -/
theorem frobeniusAlgHom_eq_inv_and_sq_ne_four_of_notMem_range_algebraMap
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] {t : K} {μ : L}
    (hμ : μ ^ 2 - algebraMap K L t * μ + 1 = 0)
    (hns : μ ∉ Set.range (algebraMap K L)) :
    _root_.FiniteField.frobeniusAlgHom K L μ = μ⁻¹ ∧ t ^ 2 ≠ 4 := by
  have hf : _root_.FiniteField.frobeniusAlgHom K L μ = μ⁻¹ := by
    rw [_root_.FiniteField.frobeniusAlgHom_apply,
      pow_card_eq_neg_sub_of_notMem_range_algebraMap
        (b := -t) (c := 1) hns (by simpa [sub_eq_add_neg] using hμ),
      _root_.map_neg, neg_neg, (sq_sub_mul_add_one_eq_zero_iff.mp hμ).2, add_sub_cancel_left]
  refine ⟨hf, fun h ↦ ?_⟩
  have he := sq_sub_four_eq_sub_inv_sq hμ
  rw [← _root_.map_pow, h, map_ofNat, sub_self, eq_comm, sq_eq_zero_iff, sub_eq_zero] at he
  exact hns ((pow_card_eq_self_iff_mem_range_algebraMap μ).mp (hf.trans he.symm))

end FiniteField

/-- *A domain over {lean}`K` all of whose elements satisfy $`x^{|K|} = x` is {lean}`K` itself.*
Every element is then in the range of the algebra map by
{name}`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`, which is injective. -/
theorem algebraMap_bijective_of_pow_card_eq_self {K L : Type*} [Field K] [Fintype K] [CommRing L]
    [IsDomain L] [Algebra K L] (h : ∀ x : L, x ^ Fintype.card K = x) :
    Function.Bijective (algebraMap K L) :=
  ⟨(algebraMap K L).injective,
    fun x => (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x).mp (h x)⟩

/-- *The fixed points of the {lean}`p`-power map in a domain of characteristic $`p \ne 0` are the
naturals below {lean}`p`*: every {lean}`z` with $`z^p = z` is the cast of some $`m < p`, by
{name}`TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap` over {lean}`ZMod p`. -/
theorem FiniteField.exists_natCast_eq_of_pow_eq_self {L : Type*} [CommRing L] [IsDomain L] {p : ℕ}
    [CharP L p] (hp : p ≠ 0) {z : L} (hz : z ^ p = z) : ∃ m : ℕ, m < p ∧ (m : L) = z := by
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right hp⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  obtain ⟨m, hm⟩ :=
    (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := ZMod p) z).mp
      (by rwa [Nat.card_zmod])
  refine ⟨m.val, m.val_lt, ?_⟩
  rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val, hm]

/-- In a field of prime order, every element can be cancelled by adding fewer than
the field order many copies of any chosen nonzero element. -/
theorem FiniteField.exists_lt_add_mul_eq_zero {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (x : F)
    {a : F} (ha : a ≠ 0) : ∃ m < Fintype.card F, x + (m : F) * a = 0 := by
  let : Fact (Fintype.card F).Prime := ⟨hp⟩
  let : CharP F (Fintype.card F) := charP_of_card_eq_prime rfl
  obtain ⟨m, hlt, hm⟩ := FiniteField.exists_natCast_eq_of_pow_eq_self hp.ne_zero
    (_root_.FiniteField.pow_card (-x / a))
  exact ⟨m, hlt, by rw [hm, div_mul_cancel₀ _ ha, add_neg_cancel]⟩

/-- *The roots of $`X^p - X` modulo a prime ideal are the integers.* If {lean}`I` is a prime ideal
of {lean}`R` such that $`R / I` has characteristic {lean}`p` and $`x^p - x \in I`, then {lean}`x` is
congruent modulo {lean}`I` to a natural number: for $`p \ne 0` this is
{name}`TauCeti.FiniteField.exists_natCast_eq_of_pow_eq_self` in the domain $`R / I`, and for
$`p = 0` the hypothesis says $`x \equiv 1`. -/
theorem _root_.Ideal.exists_natCast_sub_mem_of_pow_sub_self_mem {R : Type*} [CommRing R]
    {p : ℕ} {I : Ideal R} [I.IsPrime] [CharP (R ⧸ I) p] {x : R}
    (hx : x ^ p - x ∈ I) : ∃ d : ℕ, x - d ∈ I := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, by simpa only [Nat.cast_one, pow_zero, neg_sub] using I.neg_mem hx⟩
  obtain ⟨d, -, hd⟩ := FiniteField.exists_natCast_eq_of_pow_eq_self hp
    (z := Ideal.Quotient.mk I x) (by rwa [← map_pow, Ideal.Quotient.eq])
  exact ⟨d, Ideal.Quotient.eq.mp (by rw [map_natCast, hd])⟩

/-- Lifting a {lean}`p`-Frobenius fixed point {lean}`z` along a ring homomorphism
{lean}`φ : R →+* L` from a {name}`StarRing` {lean}`R`: every $`z \in L` with $`z^p = z` lifts to
$`a \in R` with $`\varphi a = z` and $`\varphi(\operatorname{star}(a)) = z^p`. -/
theorem _root_.RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_eq_self {R L : Type*} [Semiring R]
    [StarRing R] [CommRing L] [IsDomain L] {p : ℕ} [CharP L p] (φ : R →+* L) {z : L}
    (hz : z ^ p = z) :
    ∃ a : R, φ a = z ∧ φ (star a) = z ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, by simpa only [pow_zero, map_one] using hz, by simp⟩
  obtain ⟨m, -, hm⟩ := FiniteField.exists_natCast_eq_of_pow_eq_self hp hz
  exact ⟨(m : R), by simp [hm], by simp [star_natCast, hm, hz]⟩

end TauCeti
