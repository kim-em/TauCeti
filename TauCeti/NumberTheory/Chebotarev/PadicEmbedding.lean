/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.GroupTheory.Subgroup.ConjugatesOfSet
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Rationality from embeddings into almost all $`\mathbb{Q}_\ell`

A finite extension $`K` of $`\mathbb{Q}` that embeds into $`\mathbb{Q}_\ell` for every prime
$`\mathcal{l}` outside a finite set is $`\mathbb{Q}` itself. Consequently, an algebraic number that
some embedding into an algebraic closure of $`\mathbb{Q}_\ell` carries into $`\mathbb{Q}_\ell`, for
almost every $`\mathcal{l}`, is rational. So is an algebraic point of an affine $`\mathbb{Q}`-scheme
that becomes $`\mathbb{Q}_\ell`-rational for almost every $`\mathcal{l}`, under embeddings that may
vary with $`\mathcal{l}`.

Let $`L` be a Galois closure of $`K` and $`H \le \operatorname{Gal}(L/\mathbb{Q})` the subgroup
fixing $`K`. An embedding of $`K` into $`\mathbb{Q}_\ell` gives a prime of $`K` of residue degree
one above $`\mathcal{l}` ({name}`RingHom.inertiaDeg_padicPrime`), and at a prime unramified in $`L`
this says that the Frobenius class meets $`H`. By Chebotarev every conjugacy class of
$`\operatorname{Gal}(L/\mathbb{Q})` is the Frobenius class of infinitely many primes, hence of one
outside the finite exceptional set, so every class meets $`H`. Jordan's covering lemma
({name}`Subgroup.conjugatesOfSet_eq_univ_iff`) then forces $`H = \operatorname{Gal}(L/\mathbb{Q})`,
that is $`K = \mathbb{Q}`.

The hypothesis concerns almost all primes: $`\mathbb{Q}(i)` embeds into $`\mathbb{Q}_\ell` for every
$`\ell \equiv 1 \pmod 4`. It asks for a prime of residue degree one, not for complete splitting:
$`\mathbb{Q}(\sqrt[3]{2})` embeds into $`\mathbb{Q}_\ell` for every odd $`\ell \equiv 2 \pmod 3`,
although no such $`\mathcal{l}` splits completely; among the primes $`\mathcal{l} \nmid 6` it fails
to embed exactly when $`\ell \equiv 1 \pmod 3` and $`2` is not a cube modulo $`\mathcal{l}`.

For points, the hypothesis concerns one fixed algebraic point: the $`\mathbb{Q}`-scheme defined by
$`(x^2 - 2)(x^2 - 17)(x^2 - 34)` has points over every $`\mathbb{Q}_\ell` and over $`\mathbb{R}` but
no rational point, and each of its algebraic points is $`\mathbb{Q}_\ell`-rational only for a set of
primes of density one half.

## Main results

* {forward}`Subgroup.eq_top_of_forall_ringHom_padic`: for a finite Galois extension
  $`L / \mathbb{Q}`, a subgroup of $`\operatorname{Gal}(L/\mathbb{Q})` whose fixed field embeds into
  $`\mathbb{Q}_\ell` for almost every prime $`\mathcal{l}` is everything.
* {forward}`TauCeti.finrank_eq_one_of_embeddings_padic`: a finite extension of $`\mathbb{Q}`
  embedding into $`\mathbb{Q}_\ell` for almost every prime $`\mathcal{l}` has degree one.
* {forward}`IsIntegral.mem_range_algebraMap_of_padic`: an algebraic number carried into
  $`\mathbb{Q}_\ell` by an embedding into $`\overline{\mathbb{Q}_\ell}`, for almost every prime
  $`\mathcal{l}`, is rational.
* {forward}`AlgHom.exists_ofId_comp_eq_of_padic`: an algebraic point of a $`\mathbb{Q}`-algebra that
  is $`\mathbb{Q}_\ell`-rational for almost every $`\mathcal{l}` is rational.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Ann. of Math. 202 (2025); arXiv:2103.09945v2, §5.3.6, p.55.
* J.-P. Serre, _On a theorem of Jordan_, Bull. Amer. Math. Soc. 40 (2003), 429–440, §3.
-/

public section

open NumberField IsDedekindDomain IntermediateField

/-- For a finite Galois extension $`L / \mathbb{Q}` and a subgroup {lean}`H` of its Galois group, if
the fixed field of {lean}`H` embeds into $`\mathbb{Q}_\ell` for every prime $`\mathcal{l}` outside a
finite set {lean}`S`, then $`H = \operatorname{Gal}(L/\mathbb{Q})`. -/
theorem Subgroup.eq_top_of_forall_ringHom_padic {L : Type*} [Field L] [NumberField L]
    [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) {S : Finset ℕ}
    (hH : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S → Nonempty (fixedField H →+* ℚ_[ℓ])) :
    H = ⊤ := by
  rw [← Subgroup.conjugatesOfSet_eq_univ_iff]
  refine Set.eq_univ_of_forall fun σ ↦ ?_
  -- Choose a prime outside `S` whose Frobenius class is that of `σ`.
  have hfin : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S}.Finite :=
    S.finite_toSet.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
  obtain ⟨𝔭, h𝔭C, h𝔭S⟩ :=
    ((Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk σ)).sdiff hfin).nonempty
  have : Fact (Ideal.absNorm 𝔭.asIdeal).Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭⟩
  -- The prime of the embedding at that prime lies over `𝔭` and has residue degree one, so the
  -- class meets `H`.
  obtain ⟨φ⟩ := hH _ h𝔭S
  have h𝔭 : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨Ideal.absNorm 𝔭.asIdeal, Fact.out⟩ = 𝔭 :=
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective <|
      (Rat.HeightOneSpectrum.absNorm_asIdeal _).trans
        (Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨_, Fact.out⟩)
  have hunder : (φ.padicPrime _).under (𝓞 ℚ) = 𝔭 :=
    HeightOneSpectrum.under_eq_iff_liesOver.mpr (h𝔭 ▸ φ.liesOver_padicPrime _)
  obtain ⟨τ, hτC, hτ⟩ := (Chebotarev.exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet h𝔭C).mp
    ⟨φ.padicPrime _, hunder, φ.inertiaDeg_padicPrime⟩
  exact Group.mem_conjugatesOfSet_iff.mpr ⟨τ, Subgroup.relIndex_eq_one.mp hτ
    (Subgroup.mem_zpowers τ), ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hτC)⟩

namespace TauCeti

/-- *Rational descent from embeddings into almost all $`\mathbb{Q}_\ell`.* A finite extension
{lean}`K` of $`\mathbb{Q}` that embeds into $`\mathbb{Q}_\ell` for every prime $`\mathcal{l}`
outside a finite set {lean}`S` has degree one over $`\mathbb{Q}`. -/
theorem finrank_eq_one_of_embeddings_padic {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] {S : Finset ℕ}
    (hK : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S → Nonempty (K →+* ℚ_[ℓ])) :
    Module.finrank ℚ K = 1 := by
  -- Realize `K` as the fixed field of a subgroup of the Galois group of its normal closure.
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let N := normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField N := NumberField.of_module_finite ℚ N
  have : IsGalois ℚ N := ⟨⟩
  let g : K →ₐ[ℚ] N := f.codRestrict N.toSubalgebra fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩
  let e : K ≃ₐ[ℚ] fixedField g.fieldRange.fixingSubgroup :=
    (AlgEquiv.ofInjectiveField g).trans
      (equivOfEq (IsGalois.fixedField_fixingSubgroup g.fieldRange).symm)
  have hH := Subgroup.eq_top_of_forall_ringHom_padic g.fieldRange.fixingSubgroup
    fun ℓ _ hℓ ↦ (hK ℓ hℓ).map fun φ ↦ φ.comp e.symm.toRingHom
  rw [e.toLinearEquiv.finrank_eq, hH, IsGalois.fixedField_top, IntermediateField.finrank_bot]

end TauCeti

/-- *Rational descent of algebraic numbers.* Let {lean}`α` be an element of a field {lean}`Ω`,
algebraic over $`\mathbb{Q}`. Suppose that for every prime $`\mathcal{l}` outside a finite set
{lean}`S` some ring embedding $`\iota` from {lean}`Ω` to the {name}`AlgebraicClosure` of
$`\mathbb{Q}_\ell` carries {lean}`α` into $`\mathbb{Q}_\ell`; the embeddings may vary with
$`\mathcal{l}`. Then {lean}`α` is rational. Algebraicity is needed: a transcendental element of
$`\mathbb{Q}(t)` can be sent to any transcendental element of $`\mathbb{Q}_\ell`. -/
theorem IsIntegral.mem_range_algebraMap_of_padic {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {α : Ω}
    (hα : IsIntegral ℚ α) {S : Finset ℕ}
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S → ∃ ι : Ω →+* AlgebraicClosure ℚ_[ℓ],
      ι α ∈ Set.range (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) :
    α ∈ Set.range (algebraMap ℚ Ω) := by
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα
  -- `ℚ⟮α⟯` carries two `ℚ`-algebra structures, `DivisionRing.toRatAlgebra` and the restriction
  -- `algebra'` of the one on `Ω`. They are equal but not definitionally so, and only the second
  -- matches the module structure of the `FiniteDimensional` instance, so it is passed explicitly.
  have hfin := @TauCeti.finrank_eq_one_of_embeddings_padic ℚ⟮α⟯ _ (ℚ⟮α⟯).algebra' this S
    fun ℓ _ hℓ ↦ by
    obtain ⟨ι, hι⟩ := h ℓ hℓ
    -- `ι` maps `ℚ⟮α⟯` into the image of `ℚ_[ℓ]`, a subfield containing `ℚ` and `ι α`.
    have hle : (ℚ⟮α⟯).toSubfield ≤
        (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).fieldRange.comap ι := by
      refine adjoin_le_subfield _ _ ?_ (Set.singleton_subset_iff.mpr ?_)
      · rintro _ ⟨q, rfl⟩
        exact ⟨q, by simp⟩
      · exact Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr hι)
    let e := AlgEquiv.ofInjective (Algebra.ofId ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
      (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective
    exact ⟨e.symm.toRingHom.comp ((ι.comp (algebraMap ℚ⟮α⟯ Ω)).codRestrict _ fun x ↦
      (Algebra.ofId _ _).mem_range.mpr (RingHom.mem_fieldRange.mp (hle x.property)))⟩
  have hbot : ℚ⟮α⟯ = ⊥ := finrank_eq_one_iff.mp hfin
  exact IntermediateField.mem_bot.mp (hbot ▸ mem_adjoin_simple_self ℚ α)

/-- *Rational descent of algebraic points.* Let {lean}`a` be a point of a $`\mathbb{Q}`-algebra
{lean}`A` with values in an algebraic extension {lean}`Ω` of $`\mathbb{Q}`. Suppose that for every
prime $`\mathcal{l}` outside a finite set {lean}`S` some ring embedding $`\iota` from {lean}`Ω` to
the {name}`AlgebraicClosure` of $`\mathbb{Q}_\ell` carries all coordinates of {lean}`a` into
$`\mathbb{Q}_\ell`; the embeddings may vary with $`\mathcal{l}`. Then {lean}`a` is a rational point:
it factors through $`\mathbb{Q}`.
-/
theorem AlgHom.exists_ofId_comp_eq_of_padic {A : Type*} [Semiring A] [Algebra ℚ A] {Ω : Type*}
    [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω] (a : A →ₐ[ℚ] Ω) {S : Finset ℕ}
    (ha : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S → ∃ ι : Ω →+* AlgebraicClosure ℚ_[ℓ],
      ∀ x, ι (a x) ∈ Set.range (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) :
    ∃ b : A →ₐ[ℚ] ℚ, (Algebra.ofId ℚ Ω).comp b = a := by
  have hbot (x : A) : a x ∈ (⊥ : Subalgebra ℚ Ω) :=
    Algebra.mem_bot.mpr ((Algebra.IsIntegral.isIntegral (a x)).mem_range_algebraMap_of_padic
      fun ℓ _ hℓ ↦ (ha ℓ hℓ).imp fun _ hι ↦ hι x)
  refine ⟨(Algebra.botEquiv ℚ Ω).toAlgHom.comp (a.codRestrict ⊥ hbot), ?_⟩
  ext x
  have h := (Algebra.botEquiv ℚ Ω).symm_apply_apply (a.codRestrict ⊥ hbot x)
  rw [Algebra.botEquiv_symm_apply] at h
  simpa using congrArg Subtype.val h
