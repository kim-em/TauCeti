/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.RingTheory.Huber.OpenIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational subsets descend along dense maps of Huber rings

*A generalization of the rational half of Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), Proposition
7.48.* Wedhorn states that for an affinoid ring $`A` the canonical map
$`\operatorname{Spa}\hat{A} \to \operatorname{Spa} A` is a homeomorphism which maps rational
subsets to rational subsets. This file proves the *preimage* direction, and the inducing property
it gives, for an arbitrary continuous ring homomorphism $`\varphi : A \to B` with dense image
between Huber rings: every rational subset of $`\operatorname{Spa}(B, B^+)` is the preimage under
$`\operatorname{spaComap}(\varphi)` of a rational subset of $`\operatorname{Spa}(A, A^+)`.
Wedhorn's image statement additionally needs $`\operatorname{spaComap}(\varphi)` to be surjective,
which is not proved here. Neither ring is assumed complete, and the plus rings $`A^+ \subseteq A`
and $`B^+ \subseteq B` are arbitrary subrings with $`\varphi(A^+) \subseteq B^+`.

For a homomorphism $`\varphi : R \to_{+*} A` from a semiring with dense range, every rational
subset of $`\operatorname{Spa}(A, A^+)` has defining functions from $`R`, with $`u^n` among the
numerators for any $`u` whose image is topologically nilpotent. When $`u` is a unit, these
numerators generate the unit ideal of $`R`. No topology on $`R` is required. This applies to
polynomial subrings of Tate algebras.

## Main results

* {forward}`TauCeti.ValuationSpectrum.exists_pow_mem_rationalSubset_image_eq_of_denseRange`:
  defining functions in an arbitrary dense ring, with a power of a prescribed topologically
  nilpotent image among the numerators. No topology on the source ring is required.

* {forward}`TauCeti.ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`:
  every member of the rational family of $`\operatorname{Spa}(B, B^+)` is the preimage under
  $`\operatorname{spaComap}(\varphi)` of a member of the rational family of
  $`\operatorname{Spa}(A, A^+)`.
* {forward}`TauCeti.ValuationSpectrum.isInducing_spaComap_of_denseRange`:
  $`\operatorname{spaComap}(\varphi)` is inducing.
* {forward}`TauCeti.Huber.Pair.Hom.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`
  and {forward}`TauCeti.Huber.Pair.Hom.isInducing_spaComap_of_denseRange`: the same two results for
  a morphism of Huber pairs whose underlying ring homomorphism has dense range.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 7.48, proved
  there by reference to R. Huber, _Continuous valuations_, Math. Z. 212 (1993), Proposition 3.9.
* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
  [dev/adic-spaces][AINTLIB-branch], commit
  [37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c][AINTLIB-37bbdae], Apache-2.0,
  [projects/AdicSpaces/Adic spaces/][AINTLIB-dir].

## Provenance

*Adapted from AINTLIB, not ported* (C. Birkbeck; [github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0, branch [dev/adic-spaces][AINTLIB-branch], commit
[37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c][AINTLIB-37bbdae],
[projects/AdicSpaces/Adic spaces/][AINTLIB-dir]).
AINTLIB proves the corresponding descent only for the canonical map from a complete Tate ring to a
completed rational localisation of it, as part of its Wedhorn 8.2(2) comparison. The correspondence
is:

* [SpaRationalSubsetCorrespondence.lean][AINTLIB-Correspondence],
  [exists\_downstairs\_rationalDatum][AINTLIB-Correspondence-185] — AINTLIB's form of
  {forward (full := TauCeti.ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange)}`exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`;
* [SpaParameterPerturbation.lean][AINTLIB-Perturbation],
  [exists\_uniform\_spanning\_bound][AINTLIB-Perturbation-134] and
  [indexedRationalSet\_perturb\_eq][AINTLIB-Perturbation-329] — its padding and perturbation
  steps, which correspond to
  {name}`TauCeti.Huber.exists_isOpen_span_forall_sub_mem_of_denseRange` and
  {name (full := TauCeti.Huber.exists_finset_subset_isOpen_span)}`exists_finset_subset_isOpen_span`
  in {module}`TauCeti.RingTheory.Huber.OpenIdeal`;
* [SpaRationalOpenHomeomorph.lean][AINTLIB-OpenHomeomorph],
  [exists\_A\_level\_open\_presentation][AINTLIB-OpenHomeomorph-430] and
  [spaPresheafValueEquivRationalOpen\_isOpenMap][AINTLIB-OpenHomeomorph-446] — its open-presentation
  and open-map steps.

What changed: the rings are Huber rather than Tate and neither is complete; the map is any
continuous ring homomorphism with dense range rather than the canonical map to a completed
rational localisation; the plus rings are arbitrary subrings where AINTLIB requires rings of
integral elements; numerator ideals are only open where AINTLIB asks for the unit ideal; the
descended numerators are enlarged by a finite set generating an open ideal of $`A` where AINTLIB
pads by a power of a topologically nilpotent unit; and the perturbation step is TauCeti's
Huber-ring form of Proposition 7.34. No code is copied.

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-branch]: https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces
[AINTLIB-dir]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces
[AINTLIB-Correspondence-185]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalSubsetCorrespondence.lean#L185
[AINTLIB-Perturbation-134]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaParameterPerturbation.lean#L134
[AINTLIB-Perturbation-329]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaParameterPerturbation.lean#L329
[AINTLIB-OpenHomeomorph-430]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenHomeomorph.lean#L430
[AINTLIB-OpenHomeomorph-446]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenHomeomorph.lean#L446
[AINTLIB-Correspondence]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalSubsetCorrespondence.lean
[AINTLIB-Perturbation]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaParameterPerturbation.lean
[AINTLIB-OpenHomeomorph]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/SpaRationalOpenHomeomorph.lean
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

section DenseRing

variable {R : Type*} [Semiring R]

open scoped Classical in
/-- A rational presentation can be chosen in a dense ring, with a power of any specified
element whose image is topologically nilpotent among the numerators. When that element
is a unit, these numerators generate the unit ideal in the source ring. -/
theorem exists_pow_mem_rationalSubset_image_eq_of_denseRange [IsHuberRing A]
    (φ : R →+* A) (hφ : DenseRange φ) {u : R}
    (hnu : IsTopologicallyNilpotent (φ u)) (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ (n : ℕ) (G : Finset R) (p : R), u ^ n ∈ G ∧
      rationalSubset Aplus (G.image φ) (φ p) = rationalSubset Aplus T s := by
  classical
  obtain ⟨V, hV, hpert⟩ :=
    exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Aplus (insert 0 T)
      (by simpa using hT) s
  obtain ⟨n, hn⟩ := hnu.exists_pow_mem_of_mem_nhds hV
  obtain ⟨G, p, hG, hTG, hGT, hs⟩ :=
    hφ.exists_finset_superset_forall_sub_mem hV (Finset.mem_insert_self 0 T)
      {u ^ n} (by simpa using hn) s
  refine ⟨n, G, p, hG (Finset.mem_singleton_self _), ?_⟩
  have heq := hpert (G.image φ) (φ p) (by simpa using hTG) (by simpa using hGT) hs
  rw [rationalSubset_insert_of_forall_vle Aplus T s 0
    (fun v _ ↦ v.toValuativeRel.zero_vle s)] at heq
  exact heq

end DenseRing

/-- *Rational subsets descend along a dense map (a generalization of the rational half of Wedhorn
Proposition 7.48).* If $`\varphi : A \to B` is a continuous homomorphism of Huber rings with dense
image, every member $`R(T/s)` of the rational family of $`\operatorname{Spa}(B, B^+)` is the
preimage under {lean}`spaComap φ` of a member $`R(T'/s')` of the rational family of
$`\operatorname{Spa}(A, A^+)`; that is, $`R(T/s) = R(\varphi(T')/\varphi(s'))` with $`T' \cdot A`
open.

As the rational family is a basis of $`\operatorname{Spa}(B, B^+)`, this makes {lean}`spaComap φ`
inducing ({forward}`isInducing_spaComap_of_denseRange`). -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange [IsHuberRing A]
    [IsHuberRing B] {φ : A →+* B} (hφc : Continuous φ) (hφ : DenseRange φ) (Aplus : Subring A)
    (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) {U : Set (spa Bplus)}
    (hU : U ∈ spaRationalFamily Bplus) :
    ∃ W ∈ spaRationalFamily Aplus, spaComap φ hφc Aplus Bplus hplus ⁻¹' W = U := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  -- padding `T` with `0` keeps `T · B` open, and `R(T/s)` is unchanged by it
  obtain ⟨V, hV, hpert⟩ :=
    exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Bplus (insert 0 T) (by simpa using hT) s
  obtain ⟨T', s', hT', hTT', hT'T, hs'⟩ :=
    exists_isOpen_span_forall_sub_mem_of_denseRange hφc hφ hV (Finset.mem_insert_self 0 T) s
  refine ⟨_, mem_spaRationalFamily_iff.mpr ⟨T', s', hT', rfl⟩, ?_⟩
  rw [spaComap_preimage_rationalSubset, hpert _ _ hTT' hT'T hs',
    rationalSubset_insert_of_forall_vle Bplus T s 0 fun v _ ↦ v.toValuativeRel.zero_vle s]

/-- *Pullback of adic spectra along a continuous homomorphism of Huber rings with dense image is
inducing.* For the completion {forward_lean}`A → Â` this is the inducing part of Wedhorn Proposition
7.48; here neither ring needs to be complete, and $`A^+`, $`B^+` are arbitrary subrings with
$`\varphi(A^+) \subseteq B^+`.

Since {lean}`spa Bplus` is T0, {name}`Topology.IsInducing.isEmbedding` upgrades this to an
embedding. Unlike {name}`isEmbedding_spaComap`, this assumes no embedding of the full valuation
spectra along {lean}`comap φ`. -/
theorem isInducing_spaComap_of_denseRange [IsHuberRing A] [IsHuberRing B] {φ : A →+* B}
    (hφc : Continuous φ) (hφ : DenseRange φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) : IsInducing (spaComap φ hφc Aplus Bplus hplus) := by
  refine ⟨le_antisymm (continuous_spaComap φ hφc Aplus Bplus hplus).le_induced ?_⟩
  -- every member of the rational basis of `Spa(B, B⁺)` is the preimage of an open of `Spa(A, A⁺)`
  rw [(isTopologicalBasis_spaRationalFamily Bplus).eq_generateFrom]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨W, hW, rfl⟩ :=
    exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange hφc hφ Aplus Bplus hplus hU
  exact isOpen_induced ((isTopologicalBasis_spaRationalFamily Aplus).isOpen hW)

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber.Pair.Hom

open Topology TauCeti.ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}

/-- *Rational subsets descend along a morphism of Huber pairs with dense image.* Every member of the
rational family of $`\operatorname{Spa}(T)` is the preimage under {lean}`f.spaComap` of a member of
the rational family of $`\operatorname{Spa}(S)`. -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange (f : Hom S T)
    (hf : DenseRange f.toRingHom) {U : Set (spa T.plus)} (hU : U ∈ spaRationalFamily T.plus) :
    ∃ W ∈ spaRationalFamily S.plus, f.spaComap ⁻¹' W = U := by
  rw [spaComap_def]
  exact ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
    f.continuous_toRingHom hf S.plus T.plus f.map_mem_plus hU

/-- *The map of adic spectra induced by a morphism of Huber pairs with dense image is inducing.*
For the completion morphism this is the inducing part of Wedhorn Proposition 7.48. -/
theorem isInducing_spaComap_of_denseRange (f : Hom S T) (hf : DenseRange f.toRingHom) :
    IsInducing f.spaComap := by
  rw [spaComap_def]
  exact ValuationSpectrum.isInducing_spaComap_of_denseRange f.continuous_toRingHom hf S.plus
    T.plus f.map_mem_plus

end TauCeti.Huber.Pair.Hom

end
