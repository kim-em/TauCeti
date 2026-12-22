/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import Mathlib.Topology.Algebra.UniformRing
import TauCeti.RingTheory.Valuation.Continuous.Valued
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous valuations extend to the completion

Let $`A` be a commutative topological ring with a compatible uniform structure, and let
$`\iota : A \to \hat{A}` be its Hausdorff completion. Every continuous point of
$`\operatorname{Spv}(A)` is the pullback along $`\iota` of a continuous point of
$`\operatorname{Spv}(\hat{A})`, and consequently pullback along $`\iota` maps
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)` onto $`\operatorname{Spa}(A, A^+)`, where $`\hat{A}^+` is
the closure of $`\iota(A^+)`.

This is the surjectivity half of Wedhorn's Proposition 7.48, for an arbitrary subring $`A^+` of an
arbitrary commutative topological ring $`A` with a compatible uniform structure: no Huber, Hausdorff
or completeness hypothesis is needed, and $`A^+` need not be a ring of integral elements. For an
affinoid ring, $`\operatorname{closure}(\iota(A^+))` is Wedhorn's $`\hat{A}^+` (Lemma 7.47).
Together with the corresponding statement for rational subsets, this surjectivity feeds the
identification of the adic spectrum of a completed rational localisation with the rational subset it
comes from; that identification is a homeomorphism only once the map is also shown to be inducing
and injective, the latter through the T0 separation of the adic spectrum.

## Main results

* {forward}`TauCeti.ValuationSpectrum.exists_isContinuous_comap_coeRingHom_eq` : a continuous point
  of $`\operatorname{Spv}(A)` is the pullback of a continuous point of
  $`\operatorname{Spv}(\hat{A})`.
* {forward}`TauCeti.ValuationSpectrum.spaComap_coeRingHom_surjective` : pullback along
  {forward_lean}`A → Â` maps $`\operatorname{Spa}(\hat{A}, \operatorname{closure}(\iota(A^+)))` onto
  $`\operatorname{Spa}(A, A^+)`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Lemma 7.47 and
  Proposition 7.48.
* R. Huber, _Continuous valuations_, Math. Z. 212 (1993), 445–477, Proposition 3.9, which Wedhorn
  cites for Proposition 7.48.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), branch dev/adic-spaces at commit
[37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c][AINTLIB-37bbdae], file [projects/AdicSpaces/Adic
spaces/SpaRationalOpenComparison.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenComparison.lean),
was consulted: its completed-residue-field restriction homomorphism, [scResHom\_val][AINTLIB-195],
[scResHom\_continuous][AINTLIB-213], the lemma identifying the pullback of the extended valuation
and the comparison theorem for the adic spectrum of a completed rational localisation extend a
point along the completion of a rational localisation through the completed residue field. Nothing
was copied.
Here the ring is an arbitrary commutative uniform topological ring rather than a rational
localisation, continuity is the attained-value predicate of {name}`Valuation.IsContinuous`, and the
plus ring of the completion is the closure of the image of $`A^+`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-195]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenComparison.lean#L195
[AINTLIB-213]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenComparison.lean#L213
-/

public section

namespace TauCeti.ValuationSpectrum

open UniformSpace

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- *Continuous valuations extend to the completion.* Every continuous point of {lean}`Spv A` is the
pullback along {forward_lean}`A → Â` of a continuous point of $`\operatorname{Spv}(\hat{A})`, where
{forward_lean}`Â` is the Hausdorff completion {lean}`UniformSpace.Completion A`. -/
theorem exists_isContinuous_comap_coeRingHom_eq {v : Spv A} (hv : v.IsContinuous) :
    ∃ w : Spv (Completion A), w.IsContinuous ∧
      comap (Completion.coeRingHom : A →+* Completion A) w = v := by
  -- `A → κ(v)` is continuous, so it completes to `Â → κ(v)^`; the valuation of `κ(v)^` pulls back
  -- along it to a continuous point of `Spv Â` lying over `v`
  let F : Completion A →+* (residueFieldValuation v).Completion :=
    Completion.mapRingHom (algebraMap A _) (continuous_algebraMap_residueFieldValuation hv)
  refine ⟨ofValuation (Valued.v.comap F), ?_, ?_⟩
  · rw [isContinuous_ofValuation_iff]
    exact Valued.isContinuous_v.comap Completion.continuous_map
  · rw [comap_ofValuation]
    convert ofValuation_valuation v using 2
    ext a
    -- `F` sends the image of `a` in `Â` to the image of `algebraMap A κ(v) a` in `κ(v)^`
    have hF : F (a : Completion A) = residueFieldCompletionMap v a :=
      (Completion.mapRingHom_coe _ a).trans (residueFieldCompletionMap_apply v a).symm
    rw [Valuation.comap_apply, Valuation.comap_apply, Completion.coeRingHom_apply, hF,
      valued_residueFieldCompletionMap]

/-- *The surjectivity half of Wedhorn Proposition 7.48, for any subring $`A^+`.* Pullback along
{forward_lean}`A → Â` maps $`\operatorname{Spa}(\hat{A}, \hat{A}^+)` onto
$`\operatorname{Spa}(A, A^+)`, where $`\hat{A}^+` is the closure of the image of $`A^+`. This is the
adic-spectrum form of {name}`exists_isContinuous_comap_coeRingHom_eq`. -/
theorem spaComap_coeRingHom_surjective (Aplus : Subring A) : Function.Surjective
    (spaComap (Completion.coeRingHom : A →+* Completion A) Completion.continuous_coeRingHom Aplus
      (Aplus.map Completion.coeRingHom).topologicalClosure
      fun a ha ↦ Subring.le_topologicalClosure _ ⟨a, ha, rfl⟩) := by
  rintro ⟨v, hv⟩
  obtain ⟨w, hw, rfl⟩ := exists_isContinuous_comap_coeRingHom_eq ((mem_spa_iff Aplus v).mp hv).1
  refine ⟨⟨w, ?_⟩, Subtype.ext (spaComap_val ..)⟩
  -- `spa` ignores the closure, and `w` lies over the image of `A⁺` as its pullback lies over `A⁺`
  rwa [spa_topologicalClosure, mem_spa_map_iff Completion.continuous_coeRingHom Aplus hw]

end TauCeti.ValuationSpectrum
