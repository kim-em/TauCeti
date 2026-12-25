/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal weight of a Galois character

For a finite Galois extension $`L / K` of number fields and a character
$`\chi \colon \operatorname{Gal}(L/K) \to \mathbb{C}^\times`, this file builds the _canonical ideal
weight_ {forward (full := MonoidHom.galoisCharacterWeight)}`galoisCharacterWeight` of $`\chi`: the
completely multiplicative function on the ideals of $`\mathcal{O} K` whose value at a height-one
prime $`\mathfrak{p}` is $`\chi(\operatorname{Frob}(\mathfrak{p}))` when $`\mathfrak{p}` is
unramified in $`L`, and $`0` when $`\mathfrak{p}` ramifies. Since $`\operatorname{Gal}(L/K)` is
finite those unramified values are roots of unity, so the same weight is packaged a second time as
a {name}`TauCeti.UnitaryIdealWeight` over $`K`.

Nothing here assumes that $`L / K` is cyclotomic: the construction needs only {name}`IsGalois` for
$`L / K`, and the character is an arbitrary degree-one complex character of the Galois group. The
Dirichlet weight is the specialisation $`L / K = \mathbb{Q}(\zeta_m) / \mathbb{Q}`, where the
cyclotomic character identifies $`\operatorname{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q})` with
{forward_lean}`(ZMod m)ˣ` and $`\chi` is a Dirichlet character mod $`m`. Over a general base $`K`
that character is still injective but need not be surjective: restriction identifies
$`\operatorname{Gal}(K(\zeta_m)/K)` with the subgroup of {forward_lean}`(ZMod m)ˣ` fixing
$`K \cap \mathbb{Q}(\zeta_m)`, and that subgroup is all of {forward_lean}`(ZMod m)ˣ` exactly when
$`K \cap \mathbb{Q}(\zeta_m) = \mathbb{Q}`. The declarations are named for the generality they
actually have.

The weight is *total*, and that is a design constraint rather than a convenience: a weight
specified only away from ramification leaves its values at the bad primes unconstrained, so the
Euler product and the orthogonality identities would not pin it down. Vanishing at the ramified
primes is what makes the ramified Euler factors drop out as $`(1 - 0)^{-1} = 1`.

## Main definitions

* {forward}`MonoidHom.galoisCharacterWeight`: the weight of $`\chi`, packaged as a
  {name}`TauCeti.MultiplicativeIdealWeight` over $`K`.
* {forward}`MonoidHom.galoisCharacterUnitaryWeight`: the same weight packaged as a
  {name}`TauCeti.UnitaryIdealWeight` over $`K`, its values having modulus $`1` away from the
  ramified primes.

## Main results

* {forward}`MonoidHom.galoisCharacterWeight_apply_of_unramified`: at an unramified height-one prime
  the weight is $`\chi` of the Artin symbol.
* {forward}`MonoidHom.galoisCharacterWeight_apply_eq_zero_iff`: the weight vanishes at a height-one
  prime exactly when that prime ramifies in $`L`.
* {forward}`MonoidHom.badPrimes_galoisCharacterWeight`: the bad primes of the weight are exactly the
  ramified primes.
* {forward}`MonoidHom.galoisCharacterWeight_one`: the weight of the trivial character is the
  indicator of the ideals prime to the ramified primes, so its $`L`-series is the Dedekind zeta
  function with the ramified Euler factors deleted.
* {forward}`MonoidHom.galoisCharacterWeight_mul`: the weight of a product of characters is the
  product of their weights.
* {forward}`MonoidHom.val_galoisCharacterUnitaryWeight`: the unitary packaging has the same
  underlying weight.
* {forward}`MonoidHom.norm_galoisCharacterWeight_le_one`: the weight of a Galois character is
  bounded by $`1`.
* {forward}`MonoidHom.summable_idealTerm_galoisCharacterWeight`: the ideal series of a Galois
  character converges absolutely on $`\operatorname{Re} s > 1`.

## Implementation notes

The weight is packaged as a {name}`TauCeti.MultiplicativeIdealWeight` over $`K` rather than as a
bare function $`\operatorname{Ideal}(\mathcal{O} K) \to \mathbb{C}`, so that the totality above is
expressed in the carrier's own
{name (full := TauCeti.MultiplicativeIdealWeight.badPrimes)}`badPrimes` API: the bad primes of the
weight {forward (full := MonoidHom.galoisCharacterWeight)}`galoisCharacterWeight` of $`\chi` are
exactly $`\operatorname{ramifiedPrimes}(K, L)`.

{name}`TauCeti.UnitaryIdealWeight` over $`K` is the subtype of those multiplicative weights whose
values have modulus $`1` away from the bad primes, so the unitary packaging records strictly more
than the multiplicative one and is not a replacement for it:
{forward (full := MonoidHom.galoisCharacterWeight)}`galoisCharacterWeight` remains the definition
everything else is stated about, and
{forward (full := MonoidHom.val_galoisCharacterUnitaryWeight)}`val_galoisCharacterUnitaryWeight` is
the bridge. Unitarity is a property of the weight rather than of $`\chi`, so no hypothesis
constrains $`\chi` itself to the unit circle.

## References

Adapted from the source's definition of a Galois character on ideals, its multiplicativity lemma and
its lemma bounding the norm of that character by one in
[CebotarevDensity/ZetaProduct.lean][ZetaProduct] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d],
following Sharifi, _Algebraic Number Theory_, Notation 7.1.17. The factorization-product definition
and the {name}`Multiset.map_add`/{name}`Multiset.prod_add` multiplicativity argument are the
source's; the {name (full := TauCeti.MultiplicativeIdealWeight)}`MultiplicativeIdealWeight`
packaging and the {name (full := NumberField.artinSymbol)}`artinSymbol` totalization are not the
source's and are new here. The source likewise names the construction for a general Galois
character.

[ZetaProduct]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/ZetaProduct.lean
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

open UniqueFactorizationMonoid
open TauCeti

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
/-- The value of {forward_lean}`χ.galoisCharacterWeight` at a single prime:
$`\chi(\operatorname{Frob}(\mathfrak{p}))` at an unramified maximal {lean}`𝔭`, and $`0` otherwise.
-/
private noncomputable def galoisCharacterPrimeValue (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔭 : Ideal (𝓞 K)) :
    ℂ :=
  -- The unramifiedness clause is spelled out rather than named because it is, character for
  -- character, `artinSymbol`'s `hur` hypothesis: `h.2` is handed to it directly below.
  if h : 𝔭.IsMaximal ∧ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q then
    have : 𝔭.IsMaximal := h.1
    (χ (artinSymbol (L := L) 𝔭 h.2).out : ℂ)
  else 0

open scoped Classical in
/-- The prime value extended to all ideals completely multiplicatively through the prime
factorization, with the zero ideal sent to $`0`. -/
private noncomputable def galoisCharacterWeightFun (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 : Ideal (𝓞 K)) :
    ℂ :=
  if 𝔞 = ⊥ then 0
  else ((normalizedFactors 𝔞).map (galoisCharacterPrimeValue (L := L) χ)).prod

/-- The zero ideal has weight $`0`. -/
private theorem galoisCharacterWeightFun_bot (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeightFun (L := L) χ ⊥ = 0 := by
  simp [galoisCharacterWeightFun]

/-- Away from the zero ideal the weight is the factorization product. -/
private theorem galoisCharacterWeightFun_of_ne_bot (χ : (L ≃ₐ[K] L) →* ℂˣ) {𝔞 : Ideal (𝓞 K)}
    (h𝔞 : 𝔞 ≠ ⊥) :
    galoisCharacterWeightFun (L := L) χ 𝔞 =
      ((normalizedFactors 𝔞).map (galoisCharacterPrimeValue (L := L) χ)).prod := by
  simp [galoisCharacterWeightFun, h𝔞]

/-- The unit ideal has weight $`1`. -/
private theorem galoisCharacterWeightFun_top (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeightFun (L := L) χ ⊤ = 1 := by
  rw [galoisCharacterWeightFun_of_ne_bot χ top_ne_bot, ← Ideal.one_eq_top,
    normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]

/-- *Complete multiplicativity.* The weight of a product of ideals is the product of the
weights. -/
private theorem galoisCharacterWeightFun_mul (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 𝔟 : Ideal (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ (𝔞 * 𝔟) =
      galoisCharacterWeightFun (L := L) χ 𝔞 * galoisCharacterWeightFun (L := L) χ 𝔟 := by
  -- Both degenerate cases collapse: `⊥ * 𝔟 = ⊥` and `𝔞 * ⊥ = ⊥`, so each side is `0`.
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · simp [galoisCharacterWeightFun_bot]
  rcases eq_or_ne 𝔟 ⊥ with rfl | h𝔟
  · simp [galoisCharacterWeightFun_bot]
  -- `Ideal.mul_eq_bot`, not `mul_ne_zero`: the latter produces `𝔞 * 𝔟 ≠ 0`, and although `0` and
  -- `⊥` are definitionally equal for ideals they are not syntactically equal, so `rw` cannot
  -- match it against the `⊥` in the definition.
  have hab : 𝔞 * 𝔟 ≠ ⊥ := fun h ↦ (Ideal.mul_eq_bot.mp h).elim h𝔞 h𝔟
  rw [galoisCharacterWeightFun_of_ne_bot χ hab, galoisCharacterWeightFun_of_ne_bot χ h𝔞,
    galoisCharacterWeightFun_of_ne_bot χ h𝔟, normalizedFactors_mul h𝔞 h𝔟,
    Multiset.map_add, Multiset.prod_add]

/-- On a height-one prime the weight is just the single prime value. -/
private theorem galoisCharacterWeightFun_heightOne (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ 𝔭.asIdeal =
      galoisCharacterPrimeValue (L := L) χ 𝔭.asIdeal := by
  -- The factorization of a prime ideal is the one-element multiset.
  simp only [galoisCharacterWeightFun_of_ne_bot χ 𝔭.ne_bot,
    normalizedFactors_irreducible 𝔭.irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The weight vanishes at a height-one prime exactly when that prime ramifies in {lean}`L`. -/
private theorem galoisCharacterWeightFun_heightOne_eq_zero_iff (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ 𝔭.asIdeal = 0 ↔ 𝔭 ∈ ramifiedPrimes K L := by
  rw [galoisCharacterWeightFun_heightOne, galoisCharacterPrimeValue, mem_ramifiedPrimes_iff]
  -- A height-one prime is maximal, so the `dite` condition reduces to unramifiedness.
  split_ifs with h
  · exact iff_of_false (Units.ne_zero _) (not_not_intro h.2)
  · exact iff_of_true rfl fun hc ↦ h ⟨𝔭.isMaximal, hc⟩

end NumberField.Chebotarev

open NumberField NumberField.Chebotarev

namespace MonoidHom

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- *The ideal weight of a Galois character* {lean}`χ`, packaged as a
{name}`MultiplicativeIdealWeight`. On a height-one prime it is
$`\chi(\operatorname{Frob}(\mathfrak{p}))` at the unramified primes and $`0` at the ramified ones,
extended to all ideals completely multiplicatively through the prime factorization. -/
noncomputable def galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    TauCeti.MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun := galoisCharacterWeightFun (L := L) χ
      map_zero' := galoisCharacterWeightFun_bot χ
      map_one' := by simpa using galoisCharacterWeightFun_top (L := L) χ
      map_mul' := galoisCharacterWeightFun_mul χ }
  -- The vanishing set is exactly `ramifiedPrimes K L`, which is already a `Finset`.
  finite_setOf_apply_eq_zero := (ramifiedPrimes K L).finite_toSet.subset fun 𝔭 h𝔭 ↦
    (galoisCharacterWeightFun_heightOne_eq_zero_iff χ 𝔭).mp h𝔭

/-- Defining equation of {name}`galoisCharacterWeight`. -/
private theorem galoisCharacterWeight_apply (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterWeight (L := L) χ 𝔞 = galoisCharacterWeightFun (L := L) χ 𝔞 := (rfl)

/-- *Value at an unramified prime.* At a height-one prime unramified in {lean}`L` the weight is
{lean}`χ` of the Artin symbol; together with the vanishing at ramified primes and complete
multiplicativity this determines the weight. -/
theorem galoisCharacterWeight_apply_of_unramified (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    galoisCharacterWeight (L := L) χ 𝔭.asIdeal =
      (χ (artinSymbol (L := L) 𝔭.asIdeal hur).out : ℂ) := by
  rw [galoisCharacterWeight_apply, galoisCharacterWeightFun_heightOne, galoisCharacterPrimeValue]
  -- The `dite` condition holds: a height-one prime is maximal, and `hur` is its second half.
  -- Both branches close by proof irrelevance in the unramifiedness and maximality proofs.
  split_ifs with h
  · rfl
  · exact absurd ⟨𝔭.isMaximal, hur⟩ h

/-- The weight vanishes at a height-one prime exactly when that prime ramifies in {lean}`L`. This is
what makes the weight _total_: the bad primes are not left unconstrained, they are pinned to $`0`.
-/
@[simp]
theorem galoisCharacterWeight_apply_eq_zero_iff (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeight (L := L) χ 𝔭.asIdeal = 0 ↔ 𝔭 ∈ ramifiedPrimes K L := by
  rw [galoisCharacterWeight_apply]
  exact galoisCharacterWeightFun_heightOne_eq_zero_iff χ 𝔭

/-- The bad primes of the weight are exactly the ramified primes. -/
@[simp]
theorem badPrimes_galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    (galoisCharacterWeight (L := L) χ).badPrimes = ↑(ramifiedPrimes K L) := by
  ext 𝔭
  simpa only [TauCeti.MultiplicativeIdealWeight.mem_badPrimes, Finset.mem_coe] using
    galoisCharacterWeight_apply_eq_zero_iff χ 𝔭

/-- *The weight of the trivial character* is the indicator of the ideals prime to the ramified
primes. Its {lean}`L`-series is therefore the Dedekind zeta function of {lean}`K` with the Euler
factors at the ramified primes deleted
({name (scope := "TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict")}`TauCeti.LSeries_ofBadPrimes`).
-/
@[simp]
theorem galoisCharacterWeight_one :
    galoisCharacterWeight (L := L) (1 : (L ≃ₐ[K] L) →* ℂˣ) =
      TauCeti.MultiplicativeIdealWeight.ofBadPrimes (ramifiedPrimes K L : Set _)
        (ramifiedPrimes K L).finite_toSet := by
  classical
  refine TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, Ideal.isPrimeTo_asIdeal_iff,
    Finset.mem_coe]
  by_cases h : 𝔭 ∈ ramifiedPrimes K L
  · simp only [h, not_true_eq_false, ↓reduceIte]
    exact (galoisCharacterWeight_apply_eq_zero_iff _ 𝔭).mpr h
  · simp only [h, not_false_eq_true, ↓reduceIte]
    rw [galoisCharacterWeight_apply_of_unramified _ 𝔭
        (not_not.mp (mt (mem_ramifiedPrimes_iff 𝔭).mpr h)), MonoidHom.one_apply, Units.val_one]

/-- *The weight of a product of characters is the product of their weights.* Both sides vanish at
the ramified primes and agree with $`\chi \psi` of the Artin symbol at the others. The weight of the
trivial character is not the trivial weight ({name}`galoisCharacterWeight_one`), so this is
multiplicativity without a unit. -/
@[simp]
theorem galoisCharacterWeight_mul (χ ψ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeight (L := L) (χ * ψ) =
      galoisCharacterWeight (L := L) χ * galoisCharacterWeight (L := L) ψ := by
  refine TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [TauCeti.MultiplicativeIdealWeight.mul_apply]
  by_cases h : 𝔭 ∈ ramifiedPrimes K L
  · simp only [(galoisCharacterWeight_apply_eq_zero_iff _ 𝔭).mpr h, mul_zero]
  · have hur := not_not.mp (mt (mem_ramifiedPrimes_iff 𝔭).mpr h)
    rw [galoisCharacterWeight_apply_of_unramified _ 𝔭 hur,
      galoisCharacterWeight_apply_of_unramified _ 𝔭 hur,
      galoisCharacterWeight_apply_of_unramified _ 𝔭 hur, MonoidHom.mul_apply, Units.val_mul]

/-- *The weight of a Galois character is unitary.* Its values have modulus $`1` at every unramified
prime, and $`0` at the ramified ones — which is exactly the {name}`UnitaryIdealWeight` contract,
{name (full := TauCeti.MultiplicativeIdealWeight.badPrimes)}`badPrimes` being the ramified set by
{name}`badPrimes_galoisCharacterWeight`.

The underlying weight is {lean}`galoisCharacterWeight χ` itself, by
{forward}`val_galoisCharacterUnitaryWeight`. No hypothesis beyond multiplicativity is placed on
{lean}`χ`; in particular it is not assumed to take values in the unit circle. -/
noncomputable def galoisCharacterUnitaryWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    TauCeti.UnitaryIdealWeight K :=
  TauCeti.UnitaryIdealWeight.ofPowEqOne (galoisCharacterWeight (L := L) χ)
    (n := Nat.card (L ≃ₐ[K] L)) Nat.card_pos.ne' (fun 𝔭 h𝔭 ↦ by
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q := by
        by_contra h
        exact h𝔭 (by simpa [badPrimes_galoisCharacterWeight] using
          (NumberField.Chebotarev.mem_ramifiedPrimes_iff (L := L) 𝔭).mpr h)
      rw [galoisCharacterWeight_apply_of_unramified χ 𝔭 hur, ← Units.val_pow_eq_pow_val,
        ← map_pow, pow_card_eq_one', map_one, Units.val_one])

/-- The unitary packaging has the same underlying weight. -/
@[simp]
theorem val_galoisCharacterUnitaryWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    (galoisCharacterUnitaryWeight (L := L) χ).val = galoisCharacterWeight (L := L) χ := by
  simp [galoisCharacterUnitaryWeight]

/-- The weight of a Galois character is bounded by $`1`. -/
theorem norm_galoisCharacterWeight_le_one (χ : (L ≃ₐ[K] L) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖galoisCharacterWeight (L := L) χ I‖ ≤ 1 := by
  simpa using χ.galoisCharacterUnitaryWeight.norm_le_one I

/-- The ideal series of a Galois character weight converges absolutely on
$`\operatorname{Re} s > 1`. -/
theorem summable_idealTerm_galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) {s : ℂ}
    (hs : 1 < s.re) :
    Summable (idealTerm K χ.galoisCharacterWeight.toIdealArithmeticFunction s) :=
  by simpa only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      val_galoisCharacterUnitaryWeight] using
    summable_idealTerm_of_unitary_of_one_lt_re χ.galoisCharacterUnitaryWeight hs

end MonoidHom
