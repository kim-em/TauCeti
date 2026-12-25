/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.GroupTheory.Abelianization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The global Artin symbol of a prime idele is arithmetic Frobenius

Let $`L/K` be a finite Galois extension of number fields and $`v` a finite place of $`K`. The *prime
idele class* $`\operatorname{primeIdeleClass}(K, v) \in C_K` is the class of the idele with a chosen
uniformizer of $`K_v` at $`v` and $`1` at every other place. It is the idelic counterpart of the
prime ideal $`v`.

If $`v` is unramified in $`L` and $`\sigma \in \operatorname{Gal}(L/K)` is an arithmetic Frobenius
at a prime $`Q` of $`L` above $`v`, then the global Artin symbol of the class of the idele
concentrated at $`v` with component $`x \in K_v^x` is the class of $`\sigma` raised to the
normalized valuation of $`x`
({forward (full := TauCeti.ClassFieldTheory.globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt)}`globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`).
This combines the local–global compatibility
{name (full := TauCeti.ClassFieldTheory.globalArtinMap_local)}`globalArtinMap_local` with the
unramified local computation
{name (full := TauCeti.ClassFieldTheory.localArtinAt_eq_of_isArithFrobAt)}`localArtinAt_eq_of_isArithFrobAt`.
In particular the Artin symbol of the prime idele class is the class of Frobenius
({forward (full := TauCeti.ClassFieldTheory.globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt)}`globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`).
Taking $`x` to be any uniformizer of $`K_v` in the formula above gives the same symbol, so the
symbol does not depend on the choice of uniformizer (even though the idele class itself does).

For $`L/K` abelian, $`\operatorname{Gal}(L/K)` is its own abelianization, so this pins the Artin
symbol down as an automorphism: an automorphism whose class is the Artin symbol of the class of the
idele with any uniformizer of $`K_v` at $`v` and $`1` at every other place is an arithmetic
Frobenius at every prime of $`L` above $`v`
({forward (full := TauCeti.ClassFieldTheory.isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq)}`isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq`),
in particular for the prime idele class
({forward (full := TauCeti.ClassFieldTheory.globalArtinMap_isArithFrobAt)}`globalArtinMap_isArithFrobAt`).
This is the arithmetic, rather than geometric, normalization of the global Artin map. Since a
Frobenius at an unramified prime has order the residue degree, so does the Artin symbol of the prime
idele class
({forward (full := TauCeti.ClassFieldTheory.addOrderOf_globalArtinMap_primeIdeleClass)}`addOrderOf_globalArtinMap_primeIdeleClass`);
in particular the symbol is trivial exactly when $`v` splits completely. In a quadratic extension
the symbol is the nontrivial automorphism exactly when $`v` is inert
({forward (full := TauCeti.ClassFieldTheory.globalArtinMap_quadratic_prime)}`globalArtinMap_quadratic_prime`).

Consequently the global Artin map agrees with the ideal-theoretic Artin map
{name}`TauCeti.NumberFieldArithmetic.artinHomAway` on the primes outside a finite set $`S`
containing the ramified ones: for an abelian $`L/K` and $`v \notin S`, the Artin symbol of the prime
idele class at $`v` is the class of the value of
{name (full := TauCeti.NumberFieldArithmetic.artinHomAway)}`artinHomAway` at the prime $`v`
({forward (full := TauCeti.ClassFieldTheory.globalArtinMap_ideal)}`globalArtinMap_ideal`). Since a
homomorphism on the ideals prime to $`S` is determined by its values on primes, every such
homomorphism whose prime values are the global Artin symbols of the prime idele classes is
{name (full := TauCeti.NumberFieldArithmetic.artinHomAway)}`artinHomAway` itself
({forward (full := TauCeti.ClassFieldTheory.eq_artinHomAway_of_globalArtinMap)}`eq_artinHomAway_of_globalArtinMap`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.primeIdeleClass` $`K` $`v`: the idele class of a chosen
  uniformizer at $`v`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`: at an
  unramified place, the global Artin symbol of $`x \in K_v^x` is Frobenius to the power $`v(x)`.
* {forward}`TauCeti.ClassFieldTheory.globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`: the global
  Artin symbol of the prime idele class at an unramified place is the class of Frobenius.
* {forward}`TauCeti.ClassFieldTheory.isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq`: for
  $`L/K` abelian, an automorphism representing the Artin symbol of the class of the idele with any
  uniformizer at an unramified $`v` and $`1` elsewhere is an arithmetic Frobenius at every prime of
  $`L` above $`v`.
* {forward}`TauCeti.ClassFieldTheory.globalArtinMap_isArithFrobAt` and
  {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt`: the same for the prime idele
  class and for {forward_lean (ns := TauCeti.ClassFieldTheory)}`ideleClassArtinMap`.
* {forward}`TauCeti.ClassFieldTheory.addOrderOf_globalArtinMap_primeIdeleClass` and
  {forward (full := TauCeti.ClassFieldTheory.globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one)}`globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one`:
  for $`L/K` abelian and $`v` unramified, the Artin symbol of the prime idele class has order the
  residue degree, and is trivial exactly when the residue degree is $`1`.
* {forward}`TauCeti.ClassFieldTheory.globalArtinMap_quadratic_prime`: in a quadratic extension, the
  Artin symbol of an unramified prime is the nontrivial automorphism exactly when the prime is
  inert.
* {forward}`TauCeti.ClassFieldTheory.globalArtinMap_ideal`: for $`L/K` abelian, the global Artin
  symbol of the prime idele class at $`v \notin S` is the class of the ideal-theoretic Artin symbol
  of $`v`.
* {forward}`TauCeti.ClassFieldTheory.eq_artinHomAway_of_globalArtinMap`: a homomorphism on the
  ideals prime to $`S` taking the global Artin symbols of the prime idele classes at the primes
  outside $`S` is the ideal-theoretic Artin map.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §5 and §7 (the idelic and the
  ideal-theoretic Artin symbols).
* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §3 and §5 (Proposition 5.2,
  Theorem 5.3) and Chapter VII.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- *The prime idele class at a finite place* {lean}`v` of a number field {lean}`K`: the class in
the idele class group of the idele whose component at {lean}`v` is a chosen uniformizer of $`K_v`
and whose other components are $`1`. At a place unramified in a finite Galois extension its global
Artin symbol is the class of Frobenius
({forward}`globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt`), and the same holds for the class of
any uniformizer at {lean}`v` ({forward}`globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt`), so
the symbol does not depend on the choice. -/
def primeIdeleClass (v : HeightOneSpectrum (𝓞 K)) : IdeleClassGroup (𝓞 K) K :=
  IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (exists_isUniformizer (v.adicCompletion K)).choose

/-- The prime idele class at {lean}`v` is the class of the idele concentrated at {lean}`v` with a
uniformizer of $`K_v` as component. -/
theorem exists_isUniformizer_primeIdeleClass_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : (v.adicCompletion K)ˣ, IsUniformizer (v.adicCompletion K) π ∧
      primeIdeleClass K v = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π :=
  ⟨_, (exists_isUniformizer (v.adicCompletion K)).choose_spec, rfl⟩

variable {K} (L : Type) [Field L] [NumberField L] [Algebra K L]

section Unramified

variable [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (v : HeightOneSpectrum (𝓞 K))
  (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) Q]

/-- *The global Artin symbol at an unramified place.* If {lean}`v` is unramified at a prime
{lean}`Q` of {lean}`L` above it and $`\sigma \in \operatorname{Gal}(L/K)` is an arithmetic Frobenius
at {lean}`Q`, then the global Artin symbol of the class of the idele concentrated at {lean}`v` with
component $`x \in K_v^x` is the class of {lean}`σ` raised to the normalized valuation of {lean}`x`.
-/
theorem globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (x : (v.adicCompletion K)ˣ) :
    globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x)) =
      .ofMul (Group.Abelianization.of σ ^ (normalizedValuation (v.adicCompletion K) x).toAdd) := by
  -- The prime `Q` is a finite place of `L` above `v`.
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local,
    localArtinAt_eq_of_isArithFrobAt v w hσ]

/-- *The global Artin symbol of a prime idele class is Frobenius.* If {lean}`v` is unramified at a
prime {lean}`Q` of {lean}`L` above it and $`\sigma \in \operatorname{Gal}(L/K)` is an arithmetic
Frobenius at {lean}`Q`, then the global Artin symbol of the prime idele class at {lean}`v` is the
class of {lean}`σ` in $`\operatorname{Gal}(L/K)^{ab}`. -/
theorem globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of σ) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι v Q hσ, (isUniformizer_def π).1 hπ,
    toAdd_ofAdd, zpow_one]

/-- *Arithmetic Frobenius normalization of the global Artin map.* For a finite abelian extension
$`L/K` of number fields and a finite place {lean}`v` of {lean}`K` unramified at a prime {lean}`Q` of
{lean}`L` above it, an automorphism $`\sigma \in \operatorname{Gal}(L/K)` whose class is the global
Artin symbol of the class of the idele with a uniformizer {lean}`π` of $`K_v` at {lean}`v` and $`1`
at every other place is an arithmetic Frobenius at {lean}`Q`. -/
theorem isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq [IsMulCommutative Gal(L/K)]
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) {σ : Gal(L/K)}
    (hσ : globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) =
      .ofMul (Group.Abelianization.of σ)) :
    IsArithFrobAt (𝓞 K) σ Q := by
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι v Q hτ, (isUniformizer_def π).1 hπ,
    toAdd_ofAdd, zpow_one] at hσ
  -- `Gal(L/K)` is commutative, so `Group.Abelianization.of` is injective on it.
  rwa [← Group.Abelianization.of_injective (Additive.ofMul.injective hσ)]

/-- *Arithmetic Frobenius normalization at the prime idele class.* For a finite abelian extension
$`L/K` of number fields and a finite place {lean}`v` of {lean}`K` unramified at a prime {lean}`Q` of
{lean}`L` above it, an automorphism $`\sigma \in \operatorname{Gal}(L/K)` whose class is the global
Artin symbol of the prime idele class at {lean}`v` is an arithmetic Frobenius at {lean}`Q`. -/
theorem globalArtinMap_isArithFrobAt [IsMulCommutative Gal(L/K)] {σ : Gal(L/K)}
    (hσ : globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of
        σ)) :
    IsArithFrobAt (𝓞 K) σ Q := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  exact isArithFrobAt_of_globalArtinMap_ofAdicCompletion_eq L ι v Q hπ (h ▸ hσ)

omit [IsGalois K L] in
/-- *Arithmetic Frobenius normalization of {name}`ideleClassArtinMap` at a prime.* For a finite
abelian extension $`L/K` of number fields and a finite place {lean}`v` of {lean}`K` unramified at a
prime {lean}`Q` of {lean}`L` above it, {lean}`ideleClassArtinMap K L (primeIdeleClass K v)` is an
arithmetic Frobenius at {lean}`Q`. -/
theorem ideleClassArtinMap_isArithFrobAt [IsAbelianGalois K L] :
    IsArithFrobAt (𝓞 K) (ideleClassArtinMap K L (primeIdeleClass K v)) Q :=
  globalArtinMap_isArithFrobAt L IsSepClosed.lift v Q
    (globalArtinMap_eq_ofMul_ideleClassArtinMap K L IsSepClosed.lift (primeIdeleClass K v))

/-- *The order of the Artin symbol of a prime is its residue degree.* For a finite abelian extension
$`L/K` of number fields and a finite place {lean}`v` of {lean}`K` unramified at a prime {lean}`Q` of
{lean}`L` above it, the global Artin symbol of the prime idele class at {lean}`v` has order the
residue degree $`f(Q \mid v)`. -/
theorem addOrderOf_globalArtinMap_primeIdeleClass [IsMulCommutative Gal(L/K)] :
    addOrderOf (globalArtinMap K L ι (.ofMul (primeIdeleClass K v))) = Q.inertiaDeg (𝓞 K) := by
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt L ι v Q hσ, addOrderOf_ofMul_eq_orderOf,
    orderOf_injective _ Group.Abelianization.of_injective,
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]

/-- *Splitting criterion through the Artin symbol.* For a finite abelian extension $`L/K` of number
fields and a finite place {lean}`v` of {lean}`K` unramified at a prime {lean}`Q` of {lean}`L` above
it, the global Artin symbol of the prime idele class at {lean}`v` is trivial exactly when {lean}`Q`
has residue degree $`1`, that is, when {lean}`v` splits completely in {lean}`L`. -/
theorem globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one [IsMulCommutative Gal(L/K)] :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = 0 ↔ Q.inertiaDeg (𝓞 K) = 1 := by
  rw [← addOrderOf_globalArtinMap_primeIdeleClass L ι v Q,
    AddMonoid.addOrderOf_eq_one_iff]

/-- *Artin symbols in a quadratic extension.* Let $`L/K` be a quadratic extension of number fields
with nontrivial automorphism {lean}`τ`, and let {lean}`v` be a finite place of {lean}`K` unramified
at a prime {lean}`Q` of {lean}`L` above it. The global Artin symbol of the prime idele class at
{lean}`v` is the class of {lean}`τ` exactly when {lean}`Q` has residue degree $`2`, that is, when
{lean}`v` is inert in {lean}`L`. Otherwise it is trivial
({name}`globalArtinMap_primeIdeleClass_eq_zero_iff_inertiaDeg_eq_one`). -/
theorem globalArtinMap_quadratic_prime (hL : Module.finrank K L = 2) {τ : Gal(L/K)} (hτ : τ ≠ 1) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of τ) ↔
      Q.inertiaDeg (𝓞 K) = 2 := by
  have hcard : Nat.card Gal(L/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hL]
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hcard ▸ Nat.prime_two⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card rfl
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt L ι v Q hσ,
    Additive.ofMul.injective.eq_iff, Group.Abelianization.of_injective.eq_iff,
    ← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]
  -- In a group of order two, the nontrivial element is the unique element of order two.
  obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L/K))).mp hcard
  refine ⟨fun h ↦ h ▸ orderOf_eq_prime (hcard ▸ pow_card_eq_one') hτ, fun h ↦ ?_⟩
  have hσ1 : σ ≠ 1 := fun h1 ↦ by simp [h1] at h
  exact (hu σ hσ1).trans (hu τ hτ).symm

end Unramified

section Ideal

variable [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

/-- *Comparison with the ideal-theoretic Artin map.* For a finite abelian extension $`L/K` of number
fields, unramified outside a finite set {lean}`S` of finite places of {lean}`K`, and a finite place
{lean}`v` whose prime ideal {lean}`I` is prime to {lean}`S` (so $`v \notin S`), the global Artin
symbol of the prime idele class at {lean}`v` is the class of the value of
{name}`NumberFieldArithmetic.artinHomAway` at {lean}`I`, that is, of the arithmetic Frobenius at
{lean}`v`. -/
theorem globalArtinMap_ideal (v : HeightOneSpectrum (𝓞 K))
    (I : NumberFieldArithmetic.idealsAway K S)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) =
      .ofMul (Group.Abelianization.of
        (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur I)) := by
  -- `I` is prime to `S` and has multiplicity one at `v`, so `v ∉ S`.
  have hv : v ∉ S := NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have := hur v hv Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt L ι v Q hσ,
    NumberFieldArithmetic.artinHomAway_apply_prime _ S hur I v hI Q σ hσ]

/-- *The global Artin symbols of the prime idele classes determine the ideal-theoretic Artin map.*
For a finite abelian extension $`L/K` of number fields, unramified outside a finite set {lean}`S` of
finite places of {lean}`K`, a homomorphism {lean}`φ` on the ideals prime to {lean}`S` whose value at
each prime $`v \notin S` represents the global Artin symbol of the prime idele class at $`v` is
{name}`NumberFieldArithmetic.artinHomAway`. -/
theorem eq_artinHomAway_of_globalArtinMap
    (φ : NumberFieldArithmetic.idealsAway K S →* (L ≃ₐ[K] L))
    (hφ : ∀ (I : NumberFieldArithmetic.idealsAway K S) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      globalArtinMap K L ι (.ofMul (primeIdeleClass K v)) = .ofMul (Group.Abelianization.of (φ
          I))) :
    φ = NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur := by
  refine NumberFieldArithmetic.artinHomAway_eq_of_apply_prime _ S hur φ ?_
  intro I v hv hI Q _ _ σ hσ
  have := hur v hv Q
  exact isArithFrobAt_eq_of_isUnramifiedAt
    (globalArtinMap_isArithFrobAt L ι v Q (hφ I v hv hI)) hσ

end Ideal

end TauCeti.ClassFieldTheory
