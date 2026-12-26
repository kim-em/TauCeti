/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The height one spectrum of a ring of $`S`-integers

Let $`R` be a Dedekind domain with fraction field $`K` and $`S` a set of height-one primes of $`R`.
{module}`TauCeti.RingTheory.DedekindDomain.SInteger.Basic` shows that the ring of $`S`-integers is
again a Dedekind domain, so it has a height one spectrum of its own. This file identifies that
spectrum: the height-one primes of $`\mathcal{O}_S` are exactly the height-one primes of $`R` *not*
in $`S`, via $`v \mapsto v \cdot \mathcal{O}_S`
({forward (full := IsDedekindDomain.integerHeightOneSpectrumEquiv)}`integerHeightOneSpectrumEquiv`),
and the correspondence carries the valuations across unchanged
({forward (full := IsDedekindDomain.valuation_integerHeightOneSpectrumEquiv)}`valuation_integerHeightOneSpectrumEquiv`).

Two companion facts record what extension does to prime _powers_ for $`v \notin S`:
{forward (full := IsDedekindDomain.integer_comap_map_pow)}`integer_comap_map_pow`, that contracting
the extension of $`v^n` returns $`v^n`, and
{forward (full := IsDedekindDomain.integer_map_le_map_pow_iff)}`integer_map_le_map_pow_iff`, that
containment in a prime power transfers along the extension in both directions. Multiplicities are
turned into such containments by
{name (scope := "TauCeti.RingTheory.DedekindDomain.Factorization")}`le_count_associates_iff_le_pow`
in {module -checked}`TauCeti.RingTheory.DedekindDomain.Factorization`;
{forward (full := IsDedekindDomain.integer_map_le_map_pow_iff)}`integer_map_le_map_pow_iff` is what
then carries them across the extension.

The two directions are
{forward (full := IsDedekindDomain.integerPrimeOverOfNotMem)}`integerPrimeOverOfNotMem`, extending
$`v \notin S` to $`\mathcal{O}_S`, and
{forward (full := IsDedekindDomain.integerPrimeUnder)}`integerPrimeUnder`, contracting a prime of
$`\mathcal{O}_S` back to $`R`. That they are mutually inverse is Mathlib's
{name}`Ideal.comap_map_eq_self_of_isMaximal` in one direction — the extension of a maximal
$`v \notin S` stays proper, so contracting it returns $`v` — and
{name (full := IsDedekindDomain.integer_map_comap_eq)}`integer_map_comap_eq` — every ideal of
$`\mathcal{O}_S` is extended — in the other.

The valuations transfer through Mathlib's
{name (full := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver)}`HeightOneSpectrum.valuation_liesOver`,
which relates the valuation at a prime to the valuation at the prime below it by the ramification
index. Here that index is $`1`, the extended ideal _being_ the prime above: Mathlib's
{name}`Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count`
reads the index off the factorisation of the extended ideal, which is that single prime.
Both readings of the transfer are supplied —
{forward (full := IsDedekindDomain.valuation_integerPrimeOverOfNotMem)}`valuation_integerPrimeOverOfNotMem`
for a prime of $`R` avoiding $`S`, and
{forward (full := IsDedekindDomain.valuation_integerPrimeUnder)}`valuation_integerPrimeUnder` for an
arbitrary prime of $`\mathcal{O}_S`.

Inverting $`S` therefore removes exactly the primes of $`S` from the spectrum and changes nothing
else, which is why the Selmer group of $`\mathcal{O}_S` relative to $`\emptyset` is the Selmer group
of $`R` relative to $`S`. In the weak Mordell–Weil theorem, this is what makes the finiteness of
$`A(S, 2)` the finiteness of a Selmer group over $`\mathcal{O}_S`.

Adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SIntegers.lean][SIntegers] at commit [66889eada51a][EllipticCurves-66889ea],
Apache 2.0, by Michael Stoll). Following this repository's convention for adapted material, the
upstream authorship is credited here rather than in the copyright header. This is the
height-one-spectrum half of that file; the Dedekind property came first, and the class-group
computation
$`\operatorname{Cl}(\mathcal{O}_S) \simeq_{*} \operatorname{Cl}(R) / \langle [v] : v \in S \rangle`
is
{name (scope := "TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup")}`IsDedekindDomain.integerClassGroupEquiv`
in {module -checked}`TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup`, which consumes this
file.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SIntegers]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SIntegers.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

open IsDedekindDomain

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- For $`v \notin S`, the extension of {lean}`v` to $`\mathcal{O}_S` is a proper ideal. -/
lemma integer_map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  -- Since `v ∉ S`, the `S`-integers lie in the valuation ring of `v`; the extension of `v` lands
  -- in the pullback of that local ring's maximal ideal, which is proper because `1` does not.
  set f := algebraMap R (S.integer K)
  have hsub : (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
    fun x hx ↦ (Set.mem_integer_iff K S).mp hx v hv
  let 𝔪 : Ideal (S.integer K) :=
    (IsLocalRing.maximalIdeal (v.valuation K).valuationSubring).comap (Subring.inclusion hsub)
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦
      (_root_.Valuation.mem_maximalIdeal_iff K (v.valuation K)).mpr <| by
        change v.valuation K (algebraMap R K a) < 1
        exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  -- if the extension were `⊤` then `1` would lie in `𝔪`, i.e. would have `v`-valuation `< 1`
  have hmem : (1 : S.integer K) ∈ 𝔪 := le_trans htop.ge hle Submodule.mem_top
  have h1 : v.valuation K 1 < 1 :=
    (_root_.Valuation.mem_maximalIdeal_iff K (v.valuation K)).mp hmem
  simp at h1

/-- For $`v \notin S`, the extension of {lean}`v` to $`\mathcal{O}_S` is maximal. -/
lemma isMaximal_integer_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K)
  have := v.isMaximal
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (integer_map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f :=
    (Ideal.comap_map_eq_self_of_isMaximal f (integer_map_asIdeal_ne_top K S hv)).ge.trans
      (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← integer_map_comap_eq K S M, hceq] at hM

/-- The prime of $`\mathcal{O}_S` above a prime $`v \notin S` of {lean}`R`: the extension of
{lean}`v`. -/
noncomputable def integerPrimeOverOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_integer_map_asIdeal K S hv).isPrime
  ne_bot := Ideal.map_ne_bot_of_ne_bot v.ne_bot

@[simp] lemma integerPrimeOverOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (integerPrimeOverOfNotMem K S hv).asIdeal
      = Ideal.map (algebraMap R (S.integer K)) v.asIdeal := by
  simp only [integerPrimeOverOfNotMem]

/-- For $`v \notin S`, the contraction of the extension of $`v^n` is $`v^n` again. Mathlib's
{name}`Ideal.comap_map_eq_self_of_isMaximal` gives this only for $`n = 1`. -/
@[simp] lemma integer_comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K)
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := Ideal.map_ne_bot_of_ne_bot v.ne_bot
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ integer_map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := integer_map_comap_eq K S _
  rw [hassoc] at hmapQ
  simp only [Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

/-- For $`v \notin S`, an ideal {lean}`J` of {lean}`R` is contained in $`v^k` exactly when its
extension to $`\mathcal{O}_S` is contained in the {lean}`k`-th power of the prime above {lean}`v`.
-/
lemma integer_map_le_map_pow_iff {v : HeightOneSpectrum R} (hv : v ∉ S) (J : Ideal R) (k : ℕ) :
    Ideal.map (algebraMap R (S.integer K)) J ≤ (integerPrimeOverOfNotMem K S hv).asIdeal ^ k ↔
      J ≤ v.asIdeal ^ k := by
  rw [integerPrimeOverOfNotMem_asIdeal, ← Ideal.map_pow]
  exact ⟨fun h ↦ Ideal.le_comap_map.trans
    ((Ideal.comap_mono h).trans (integer_comap_map_pow K S hv k).le), Ideal.map_mono⟩

/-- The prime of {lean}`R` below a prime {lean}`P` of $`\mathcal{O}_S`: its contraction. -/
noncomputable def integerPrimeUnder (P : HeightOneSpectrum (S.integer K)) :
    HeightOneSpectrum R :=
  HeightOneSpectrum.comapOfNeBot (algebraMap R (S.integer K)) P (integer_comap_ne_bot K S P.ne_bot)

@[simp] lemma integerPrimeUnder_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (integerPrimeUnder K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  HeightOneSpectrum.comapOfNeBot_asIdeal _ _ _

/-- A prime under a prime of $`\mathcal{O}_S` never lies in {lean}`S`. -/
lemma integerPrimeUnder_notMem (P : HeightOneSpectrum (S.integer K)) :
    integerPrimeUnder K S P ∉ S := by
  -- The primes of `S` become the unit ideal in `𝒪_S`, and a prime is not the unit ideal.
  intro hv
  have h1 := integer_map_asIdeal_eq_top K S hv
  rw [integerPrimeUnder_asIdeal, integer_map_comap_eq] at h1
  exact P.isPrime.ne_top h1

/-- Extending $`v \notin S` to $`\mathcal{O}_S` and contracting back returns {lean}`v`. -/
@[simp] lemma integerPrimeUnder_integerPrimeOverOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    integerPrimeUnder K S (integerPrimeOverOfNotMem K S hv) = v :=
  have := v.isMaximal
  HeightOneSpectrum.ext <| by
    rw [integerPrimeUnder_asIdeal, integerPrimeOverOfNotMem_asIdeal]
    exact Ideal.comap_map_eq_self_of_isMaximal _ (integer_map_asIdeal_ne_top K S hv)

/-- Contracting a prime of $`\mathcal{O}_S` and extending back returns it. -/
@[simp] lemma integerPrimeOverOfNotMem_integerPrimeUnder (P : HeightOneSpectrum (S.integer K)) :
    integerPrimeOverOfNotMem K S (integerPrimeUnder_notMem K S P) = P :=
  HeightOneSpectrum.ext <| by
    rw [integerPrimeOverOfNotMem_asIdeal, integerPrimeUnder_asIdeal]
    exact integer_map_comap_eq K S P.asIdeal

/-- *The height-one primes of $`\mathcal{O}_S` are exactly the height-one primes of {lean}`R` not in
{lean}`S`.* -/
noncomputable def integerHeightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := integerPrimeOverOfNotMem K S v.property
  invFun P := ⟨integerPrimeUnder K S P, integerPrimeUnder_notMem K S P⟩
  left_inv v := Subtype.ext <| integerPrimeUnder_integerPrimeOverOfNotMem K S v.property
  right_inv P := integerPrimeOverOfNotMem_integerPrimeUnder K S P

@[simp] lemma integerHeightOneSpectrumEquiv_apply (v : {v : HeightOneSpectrum R // v ∉ S}) :
    integerHeightOneSpectrumEquiv K S v = integerPrimeOverOfNotMem K S v.property := by
  simp only [integerHeightOneSpectrumEquiv, Equiv.coe_fn_mk]

@[simp] lemma integerHeightOneSpectrumEquiv_symm_apply_coe (P : HeightOneSpectrum (S.integer K)) :
    ((integerHeightOneSpectrumEquiv K S).symm P : HeightOneSpectrum R)
      = integerPrimeUnder K S P := by
  simp only [integerHeightOneSpectrumEquiv, Equiv.coe_fn_symm_mk]

/-- For $`v \notin S`, the prime of $`\mathcal{O}_S` above {lean}`v` lies over {lean}`v`. -/
instance liesOver_integerPrimeOverOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (integerPrimeOverOfNotMem K S hv).asIdeal.LiesOver v.asIdeal where
  over := by
    have := v.isMaximal
    rw [Ideal.under, integerPrimeOverOfNotMem_asIdeal,
      Ideal.comap_map_eq_self_of_isMaximal _ (integer_map_asIdeal_ne_top K S hv)]

/-- *The correspondence preserves valuations*: the valuation of $`\mathcal{O}_S` at the prime above
{lean}`v` is the valuation of {lean}`R` at {lean}`v`. Mathlib's
{name (full := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver)}`valuation_liesOver` relates
the two by the ramification index, which is $`1` here. -/
@[simp]
lemma valuation_integerPrimeOverOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) (x : K) :
    (integerPrimeOverOfNotMem K S hv).valuation K x = v.valuation K x := by
  have h := HeightOneSpectrum.valuation_liesOver (A := R) (B := S.integer K) K v
    (integerPrimeOverOfNotMem K S hv) x
  -- the extended ideal *is* the prime above, so Mathlib's `ramificationIdx'_map_self_eq_one` gives
  -- the index directly
  have hone : (integerPrimeOverOfNotMem K S hv).asIdeal.ramificationIdx R = 1 := by
    have hmap : v.asIdeal.map (algebraMap R (S.integer K)) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot v.ne_bot
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v.asIdeal _ hmap,
      ← integerPrimeOverOfNotMem_asIdeal K S hv,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime (integerPrimeOverOfNotMem K S hv).ne_bot
          (integerPrimeOverOfNotMem K S hv).isPrime).irreducible]
    simp
  rwa [hone, pow_one, Algebra.algebraMap_self, RingHom.id_apply, eq_comm] at h

/-- The correspondence preserves valuations, phrased through the equivalence. Not a {tactic}`simp`
lemma: {name}`integerHeightOneSpectrumEquiv_apply` rewrites the left-hand side to
{name}`integerPrimeOverOfNotMem` first, so this form is never in normal form — the {tactic}`simp`
lemma is {name}`valuation_integerPrimeOverOfNotMem` above. -/
lemma valuation_integerHeightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (integerHeightOneSpectrumEquiv K S v).valuation K x
      = (v : HeightOneSpectrum R).valuation K x := by
  rw [integerHeightOneSpectrumEquiv_apply, valuation_integerPrimeOverOfNotMem]

/-- *The correspondence preserves the integer-valued valuation*: the {lean}`Multiplicative ℤ`-valued
valuation of the {lean}`S`-integers at the prime above {lean}`v` is the one of {lean}`R` at
{lean}`v`. This is the $`K^x` companion of {name}`valuation_integerPrimeOverOfNotMem`. -/
@[simp]
lemma valuationOfNeZero_integerPrimeOverOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) (u : Kˣ) :
    (integerPrimeOverOfNotMem K S hv).valuationOfNeZero u = v.valuationOfNeZero u := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq,
    valuation_integerPrimeOverOfNotMem K S hv (u : K)]

/-- Transport of the integer-valued valuation, phrased through the equivalence. Not a {tactic}`simp`
lemma: {name}`integerHeightOneSpectrumEquiv_apply` rewrites the left-hand side to
{name}`integerPrimeOverOfNotMem` first, so this form is never in normal form — the {tactic}`simp`
lemma is {name}`valuationOfNeZero_integerPrimeOverOfNotMem` above. -/
lemma valuationOfNeZero_integerHeightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (integerHeightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [integerHeightOneSpectrumEquiv_apply, valuationOfNeZero_integerPrimeOverOfNotMem]

/-- *The correspondence preserves valuations, read downwards*: the valuation of $`\mathcal{O}_S` at
an arbitrary prime {lean}`P` is the valuation of {lean}`R` at the prime under {lean}`P`. This is the
form a consumer holding a prime of $`\mathcal{O}_S` — rather than one of {lean}`R` avoiding
{lean}`S` — can apply directly.

Not a {tactic}`simp` lemma: its left-hand side is an unrestricted {lean}`P.valuation K x`, so
tagging it would rewrite every valuation on $`\mathcal{O}_S`, including the one
{name}`valuation_integerPrimeOverOfNotMem` is the normal form for. -/
lemma valuation_integerPrimeUnder (P : HeightOneSpectrum (S.integer K)) (x : K) :
    P.valuation K x = (integerPrimeUnder K S P).valuation K x :=
  calc P.valuation K x
      = (integerPrimeOverOfNotMem K S (integerPrimeUnder_notMem K S P)).valuation K x := by
        rw [integerPrimeOverOfNotMem_integerPrimeUnder]
    _ = (integerPrimeUnder K S P).valuation K x := valuation_integerPrimeOverOfNotMem K S _ x

end IsDedekindDomain

end
