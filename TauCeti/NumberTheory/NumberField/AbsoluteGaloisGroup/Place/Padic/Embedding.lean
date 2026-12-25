/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Places of the algebraic closure induced by embeddings into {name}`PadicAlgCl` $`p`

The places of {name}`AlgebraicClosure` $`K`, for a number field $`K`, that arise from the ring of
integers {name}`PadicAlgCl.integerValuationSubring` $`p` of {name}`PadicAlgCl` $`p`: every place of
{forward_lean}`AlgebraicClosure K` above a finite place $`v` of $`K` is the pullback of
$`\operatorname{integerValuationSubring}(p)` along an embedding
{forward_lean}`AlgebraicClosure K →+* PadicAlgCl p`, where $`p` is the rational prime below $`v`
({forward}`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`). The pullback along
an embedding $`e` of a field $`\Omega` lies over the prime of $`K` induced by the restriction of
$`e` to $`K` ({forward}`ValuationSubring.liesOver_comap_integerValuationSubring`). The embedding is
produced from an embedding of $`K` inducing $`v`
({name}`TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`), extended to
{forward_lean}`AlgebraicClosure K` by algebraic closedness; the pullback place is then moved onto
any prescribed place above $`v` by the transitivity of the Galois action on places.

## Main results

* {forward}`ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one`: $`p` has
  valuation less than $`1` at a pullback of $`\operatorname{integerValuationSubring}(p)`.
* {forward}`ValuationSubring.liesOver_comap_integerValuationSubring`: the pullback along $`e` lies
  over the prime induced by $`e` on $`K`.
* {forward}`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`: every place of
  {forward_lean}`AlgebraicClosure K` above $`v` is such a pullback.

## Provenance

The statements are the counterparts, for a general number field $`K` and the library's
{name}`RingHom.padicPrime` in place of a custom type of finite places, of the place clauses of
[New.IsPlaceOver.exists\_isCompletionEmb][GRH-426] in grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207
(file grh/src/Lib/ClassField/Places/DecompositionCompletion.lean), Apache 2.0,
Copyright 2026 Anthropic, PBC. The proofs here are new.

The action of the decomposition group of such a place on {forward_lean}`PadicAlgCl p`, identifying
it with the Galois group of {forward_lean}`PadicAlgCl p` over the closure of the image of $`K`, is
{name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition")}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv`
in
{module -checked}`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition`.
Not in this file or there: the local field datum (uniformisers, normalised valuations, Frobenius
elements) attached to a place of {forward_lean}`AlgebraicClosure K`.

[GRH-426]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/DecompositionCompletion.lean#L426
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

section Place

namespace ValuationSubring

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}

/-- The valuation of the rational prime {lean}`p` at a place of {lean}`Ω` pulled back from
$`\operatorname{integerValuationSubring}(p)` along an embedding {lean}`e` is less than $`1`: the
image of {lean}`p` is a nonunit of $`\operatorname{integerValuationSubring}(p)`. In particular such
a place can only lie over a prime above {lean}`p`. -/
theorem valuation_comap_integerValuationSubring_natCast_lt_one {Ω : Type*} [Field Ω]
    (e : Ω →+* PadicAlgCl p) :
    ((PadicAlgCl.integerValuationSubring p).comap e).valuation (p : Ω) < 1 := by
  rw [← mem_nonunits_iff, mem_nonunits_comap,
    PadicAlgCl.mem_nonunits_integerValuationSubring, map_natCast]
  exact PadicAlgCl.norm_p_lt_one p

/-- *The pullback of $`\operatorname{integerValuationSubring}(p)` along an embedding is a place
above the induced prime.* If the restriction of {lean}`e : Ω →+* PadicAlgCl p` to {lean}`K` induces
the prime {lean}`v`, then the pullback of $`\operatorname{integerValuationSubring}(p)` along
{lean}`e` lies over {lean}`v`. -/
theorem liesOver_comap_integerValuationSubring {Ω : Type*} [Field Ω] [Algebra K Ω]
    (e : Ω →+* PadicAlgCl p)
    (h : (e.comp (algebraMap K Ω)).padicPrime p = v) :
    ((PadicAlgCl.integerValuationSubring p).comap e).LiesOver v := by
  refine (ValuationSubring.liesOver_iff _).mpr fun x ↦ ?_
  rw [mem_nonunits_comap, PadicAlgCl.mem_nonunits_integerValuationSubring,
    IsScalarTower.algebraMap_apply (𝓞 K) K Ω x,
    ← RingOfIntegers.coe_eq_algebraMap, ← RingHom.comp_apply,
    ← RingHom.mem_padicPrime_iff (p := p), h]

/-- *Every place above {lean}`v` is a pullback of $`\operatorname{integerValuationSubring}(p)`.* For
every place {lean}`A` of the algebraic closure of {lean}`K` above a finite place {lean}`v` above
{lean}`p`, there is an embedding $`e` of type {lean}`AlgebraicClosure K →+* PadicAlgCl p` with
{lean}`A` equal to the pullback of $`\operatorname{integerValuationSubring}(p)` along $`e`. -/
theorem LiesOver.exists_comap_integerValuationSubring_eq
    {A : ValuationSubring (AlgebraicClosure K)} (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (h : A.LiesOver v) :
    ∃ e : AlgebraicClosure K →+* PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).comap e = A := by
  -- Take an embedding inducing `v`, extend it to `AlgebraicClosure K`, and move the pullback place
  -- onto `A` by the transitivity of the Galois action on the places above `v`.
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hv
  -- extend `σ` to the algebraic closure, using `σ` as the `K`-algebra structure
  let : Algebra K (PadicAlgCl p) := σ.toAlgebra
  obtain ⟨e₀⟩ : Nonempty (AlgebraicClosure K →ₐ[K] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  have hcomp : e₀.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = σ := by
    rw [AlgHom.toRingHom_eq_coe]
    exact e₀.comp_algebraMap.trans (RingHom.algebraMap_toAlgebra σ)
  have hB : ((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).LiesOver v :=
    liesOver_comap_integerValuationSubring p e₀.toRingHom (by rw [hcomp]; exact hσ)
  -- both places are centred at primes of the integral closure over `v`
  have hQQ' : (((PadicAlgCl.integerValuationSubring p).comap e₀.toRingHom).valuation.centerIdeal
        (integralClosure (𝓞 K) (AlgebraicClosure K))
        (valuation_algebraMap_integralClosure_le_one _)).under (𝓞 K)
      = (A.valuation.centerIdeal (integralClosure (𝓞 K) (AlgebraicClosure K))
        A.valuation_algebraMap_integralClosure_le_one).under (𝓞 K) :=
    hB.under_centerIdeal_integralClosure.trans h.under_centerIdeal_integralClosure.symm
  obtain ⟨τ, hτ⟩ := TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt
    (isCenteredAt_centerIdeal _ (valuation_algebraMap_integralClosure_le_one _))
    (isCenteredAt_centerIdeal _ A.valuation_algebraMap_integralClosure_le_one) hQQ'
  -- the embedding is `e₀` precomposed with the inverse action of `τ`, as a ring
  -- homomorphism; the translate of a valuation subring is its pullback along that
  -- action (`ValuationSubring.pointwise_smul_eq_comap`), and pullbacks compose
  -- (`ValuationSubring.comap_comap`)
  refine ⟨e₀.toRingHom.comp
    (MulSemiringAction.toRingHom (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) τ⁻¹), ?_⟩
  rw [hτ, ValuationSubring.pointwise_smul_eq_comap, ValuationSubring.comap_comap]

end ValuationSubring

end Place
