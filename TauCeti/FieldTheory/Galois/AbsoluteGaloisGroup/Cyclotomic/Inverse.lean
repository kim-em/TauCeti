/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse cyclotomic character on subgroups of an absolute Galois group

Restrict the inverse $`\mathcal{l}`-adic cyclotomic character of a field $`F` to a subgroup $`H` of
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(F)/F)` (in particular, the fixing subgroup
{name}`IntermediateField.fixingSubgroup` of an intermediate field $`E`), and extend its
coefficients along a ring homomorphism $`\mathbb{Q}_{\ell} \to K`. The resulting character is
invariant under the normalizer of $`H`, is continuous when the coefficient map is continuous, and
has infinite range in every nontrivial coefficient semiring whenever $`H` has infinite image under
$`\operatorname{localCyclotomicCharacter}(\mathcal{l}, F)`.

Unlike
{name (scope := "TauCeti.NumberTheory.GaloisRepresentation.TateTwist")}`TauCeti.cyclotomicPow` (a
continuous character of the full absolute Galois group with values in the units $`A^x` of a
topological $`\mathbb{Z}_{\ell}`-algebra $`A`), {forward}`TauCeti.inverseCyclotomicCharacter` is
defined on an arbitrary subgroup $`H \le \operatorname{Gal}(\operatorname{AlgebraicClosure}(F)/F)`
with arbitrary coefficients $`\mathbb{Q}_{\ell} \to K` (a ring homomorphism) so that conjugation by
normalizer elements (such as a lift of complex conjugation preserving an intermediate field) acts on
its domain.

## Main definitions

* {forward}`TauCeti.inverseCyclotomicCharacter`: the inverse $`\mathcal{l}`-adic cyclotomic
  character on a subgroup $`H \le \operatorname{Gal}(\operatorname{AlgebraicClosure}(F)/F)`, with
  coefficients mapped along $`\iota : \mathbb{Q}_{\ell} \to K` (a ring homomorphism).

## Main results

* {forward}`TauCeti.inverseCyclotomicCharacter_apply`: pointwise evaluation of the inverse
  cyclotomic character.
* {forward}`TauCeti.inverseCyclotomicCharacter_eq_comp`: factorization through $`\iota` and the
  $`\mathbb{Q}_{\ell}`-valued character.
* {forward}`TauCeti.continuous_inverseCyclotomicCharacter`: continuity for any continuous
  $`\iota : \mathbb{Q}_{\ell} \to K` (a ring homomorphism).
* {forward}`TauCeti.inverseCyclotomicCharacter_normalizerMonoidHom`: invariance under conjugation by
  elements normalizing $`H`.
* {forward}`TauCeti.infinite_range_inverseCyclotomicCharacter`: infinite image in any nontrivial
  semiring $`K` whenever $`H` has infinite image under
  $`\operatorname{localCyclotomicCharacter}(\mathcal{l}, F)`.

## References

* The folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207:
  [src/Lib/GaloisRep/Main/SelmerModules.lean][SelmerModules] (the source's inverse cyclotomic
  character) and [src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean][SelmerHypotheses]
  (the source's continuity lemma for it), generalized here to an arbitrary base field, subgroup and
  coefficient ring homomorphism.

[SelmerModules]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SelmerModules.lean
[SelmerHypotheses]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean
-/

public section

noncomputable section

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {F K : Type*} [Field F] [Semiring K]

/-- The inverse {lean}`ℓ`-adic cyclotomic character on a subgroup {lean}`H` of
{lean}`Gal(AlgebraicClosure F/F)`, with coefficients mapped from {lean}`ℚ_[ℓ]` to {lean}`K`. -/
def inverseCyclotomicCharacter
    (H : Subgroup Gal(AlgebraicClosure F/F)) (ι : ℚ_[ℓ] →+* K) :
    H →* K :=
  ι.toMonoidHom.comp ((PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom.comp
    ((Units.coeHom ℤ_[ℓ]).comp
      (((localCyclotomicCharacter ℓ F)⁻¹).comp H.subtype)))

/-- Pointwise evaluation of {name}`TauCeti.inverseCyclotomicCharacter`. -/
@[simp]
theorem inverseCyclotomicCharacter_apply
    (H : Subgroup Gal(AlgebraicClosure F/F)) (ι : ℚ_[ℓ] →+* K)
    (g : H) :
    inverseCyclotomicCharacter H ι g =
      ι ((((localCyclotomicCharacter ℓ F g.val)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) :=
  congrArg ι (PadicInt.Coe.ringHom_apply _)

/-- The inverse {lean}`ℓ`-adic cyclotomic character with coefficients in {lean}`K` factors through
{lean}`ι` and the {lean}`ℚ_[ℓ]`-valued inverse cyclotomic character. -/
theorem inverseCyclotomicCharacter_eq_comp
    (H : Subgroup Gal(AlgebraicClosure F/F)) (ι : ℚ_[ℓ] →+* K) :
    inverseCyclotomicCharacter H ι =
      (ι : ℚ_[ℓ] →* K).comp (inverseCyclotomicCharacter H (RingHom.id ℚ_[ℓ])) := by
  ext g
  simp

/-- The inverse {lean}`ℓ`-adic cyclotomic character on {lean}`H` is continuous whenever the
coefficient map {lean}`ι : ℚ_[ℓ] →+* K` is continuous. -/
theorem continuous_inverseCyclotomicCharacter [TopologicalSpace K]
    (H : Subgroup Gal(AlgebraicClosure F/F)) (ι : ℚ_[ℓ] →+* K)
    (hι : Continuous ι) :
    Continuous (inverseCyclotomicCharacter H ι) :=
  (hι.comp (PadicInt.isOpenEmbedding_coe.continuous.comp
    ((Units.continuous_coe_inv (M := ℤ_[ℓ])).comp
      ((localCyclotomicCharacter_continuous ℓ F).comp continuous_subtypeVal)))).congr fun g =>
    (inverseCyclotomicCharacter_apply H ι g).symm

/-- The inverse {lean}`ℓ`-adic cyclotomic character on {lean}`H` is invariant under conjugation by
any element of the normalizer of {lean}`H` in {lean}`Gal(AlgebraicClosure F/F)`. -/
theorem inverseCyclotomicCharacter_normalizerMonoidHom
    (H : Subgroup Gal(AlgebraicClosure F/F)) (ι : ℚ_[ℓ] →+* K)
    (c : Subgroup.normalizer (↑H : Set Gal(AlgebraicClosure F/F)))
    (g : H) :
    inverseCyclotomicCharacter H ι (H.normalizerMonoidHom c g) =
      inverseCyclotomicCharacter H ι g := by
  have hconj : localCyclotomicCharacter ℓ F ((H.normalizerMonoidHom c g).val) =
      localCyclotomicCharacter ℓ F g.val := by
    rw [H.normalizerMonoidHom_apply_apply_coe c g]
    -- A hom to the commutative group `ℤ_[ℓ]ˣ` is constant on conjugacy classes.
    exact (isConj_iff_eq.mp ((localCyclotomicCharacter ℓ F).map_isConj
      (isConj_iff.mpr ⟨c.val, rfl⟩))).symm
  rw [inverseCyclotomicCharacter_apply, inverseCyclotomicCharacter_apply, hconj]

/-- Whenever {lean}`H` has infinite image under {lean}`localCyclotomicCharacter ℓ F`, the inverse
{lean}`ℓ`-adic cyclotomic character on {lean}`H` has infinite range in any nontrivial semiring
receiving {lean}`ℚ_[ℓ]`. -/
theorem infinite_range_inverseCyclotomicCharacter [Nontrivial K]
    (H : Subgroup Gal(AlgebraicClosure F/F))
    [Infinite (H.map (localCyclotomicCharacter ℓ F))]
    (ι : ℚ_[ℓ] →+* K) : (Set.range (inverseCyclotomicCharacter H ι)).Infinite := by
  let U := H.map (localCyclotomicCharacter ℓ F)
  have hinj : Function.Injective (fun u : U ↦
      ι (((u.val⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])) :=
    ι.injective.comp (PadicInt.isOpenEmbedding_coe.injective.comp
      (Units.val_injective.comp (inv_injective.comp Subtype.val_injective)))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hu
  exact ⟨⟨g, hg⟩, inverseCyclotomicCharacter_apply H ι ⟨g, hg⟩⟩

end TauCeti
