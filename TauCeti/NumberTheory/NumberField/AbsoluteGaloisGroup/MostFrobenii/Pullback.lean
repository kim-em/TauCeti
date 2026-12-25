/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.RepresentationTheory.Semisimple.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of attached Galois representations along open embeddings

Let $`E` and $`F` be fields, $`K` a topological field, and
$`\rho' : \operatorname{ContinuousRep}(G_E, K, M)` a finite-dimensional continuous representation
attached ({name}`TauCeti.ContinuousRep.IsAttached`) to a polynomial system
$`P' : \operatorname{HeightOneSpectrum}(\mathcal{O}_E) \to K[X]` along {name}`id`. Suppose $`\iota`
(a continuous homomorphism from $`H` to $`G_E`) is a continuous group homomorphism with normal
range, $`j : H \to G_F` is an open map, $`\varphi : G_E \to G_F` is an open embedding satisfying
$`\varphi(\iota(s)) = j(s)` for all $`s : H`, and
$`\pi : \operatorname{HeightOneSpectrum}(\mathcal{O}_E) \to \operatorname{HeightOneSpectrum}(\mathcal{O}_F)`
maps places of $`E` to places of $`F`.

* {forward}`TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding` transports attachment along
  $`\iota`: if for most Frobenius data $`y` over $`F` and every $`s : H` with $`j(s)` equal to the
  Frobenius element of $`y`, there is a lifted Frobenius datum $`x` over $`E` with $`\pi` mapping
  the place of $`x` to the place of $`y`, the Frobenius element of $`x` equal to $`\iota(s)`, and
  the equality of $`P'` at the place of $`x` with $`P` at the place of $`y`, then the restriction of
  $`\rho'` along $`\iota` is attached to $`P` along $`j`.
* {forward}`TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding_of_eventually` gives the variant
  where the equality of $`P'` at the place of $`x` with $`P` at the place of $`y` is deduced from an
  auxiliary predicate $`Q'` holding for most Frobenius data over $`E` (such as a base-change
  eigenform having Hecke polynomial $`P'(u)`).

## Main results

* {forward}`TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding`: restricting an attached
  representation along a continuous homomorphism with normal range factoring through an open
  embedding preserves attachment.
* {forward}`TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding_of_eventually`: variant allowing
  an auxiliary $`\operatorname{mostFrobenii}(E)`-eventually valid predicate $`Q'` to verify
  the equality of $`P'` at the place of $`x` with $`P` at the place of $`y`.

## Provenance

Adapted and generalized from the source's base-change attachment lemma for the step kernel inclusion
in [src/Lib/GaloisRep/Main/OddRank.lean][OddRank] of [grh-lean](https://github.com/lsernau/grh-lean)
(at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[OddRank]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/OddRank.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

variable {E F H K M : Type*} [Field E] [Field F] [Group H] [TopologicalSpace H]
  [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]

/-- *Pullback of an attached representation along an open embedding (with auxiliary predicate).* Let
{lean}`ρ'` on $`G_E` be attached to {lean}`P'` along {name}`id`, let $`\iota` (a continuous
homomorphism from $`H` to $`G_E`) have normal range, let $`j : H \to G_F` be an open map, and let
$`\varphi : G_E \to G_F` be an open embedding with $`\varphi(\iota(s)) = j(s)`. If a predicate
{lean}`Q'` holds for most Frobenius data over {lean}`E`, and for most Frobenius data $`y` over
{lean}`F` every $`s : H` with $`j(s)` equal to the Frobenius element of $`y` lifts to a Frobenius
datum $`x` over {lean}`E` with $`\pi` mapping the place of $`x` to the place of $`y`, the Frobenius
element of $`x` equal to $`\iota(s)`, and $`Q'(x)` implying the equality of $`P'` at the place of
$`x` with $`P` at the place of $`y`, then {lean}`ρ'.res ι` is attached to {lean}`P` along {lean}`j`.
-/
theorem res_of_isOpenEmbedding_of_eventually
    {ρ' : ContinuousRep (Field.absoluteGaloisGroup E) K M}
    {P' : HeightOneSpectrum (𝓞 E) → K[X]} {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ' : ρ'.IsAttached P' id)
    (ι : H →ₜ* Field.absoluteGaloisGroup E) [(ι : H →* Field.absoluteGaloisGroup E).range.Normal]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {φ : Field.absoluteGaloisGroup E → Field.absoluteGaloisGroup F}
    (hφ : Topology.IsOpenEmbedding φ) (hφ_comp : ∀ s : H, φ (ι s) = j s)
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    {Q' : FrobeniusDatum E → Prop} (hQ' : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, Q' x)
    (hlift : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ s : H, j s = y.frob →
      ∃ x : FrobeniusDatum E, π x.place = y.place ∧ x.frob = ι s ∧
        (Q' x → P' x.place = P y.place)) :
    (ρ'.res ι).IsAttached P j := by
  have : ρ'.toRepresentation.IsSemisimpleRepresentation := hρ'.isSemisimple
  refine ⟨?_, hj, fun U hU ↦ ?_⟩
  · rw [toRepresentation_res]
    exact Representation.isSemisimpleRepresentation_comp_of_normal_range
      ρ'.toRepresentation (ι : H →* Field.absoluteGaloisGroup E)
  · filter_upwards [hlift,
      eventually_mostFrobenii_of_isOpenEmbedding hφ π ((hρ'.eventually_coeff_mem hU).and hQ')]
      with y hy habove s hs i
    obtain ⟨x, hx_place, hx_frob, hx_P⟩ := hy s hs
    obtain ⟨hx_close, hx_Q'⟩ := habove x hx_place (by rw [hx_frob, hφ_comp, hs])
    rw [← hx_P hx_Q', res_apply, ← hx_frob]
    exact hx_close x.frob rfl i

/-- *Pullback of an attached representation along an open embedding.* Direct version of
{name}`res_of_isOpenEmbedding_of_eventually` without an auxiliary predicate $`Q'`: if for most
Frobenius data $`y` over {lean}`F` every $`s : H` with $`j(s)` equal to the Frobenius element of
$`y` lifts to a Frobenius datum $`x` over {lean}`E` with $`\pi` mapping the place of $`x` to the
place of $`y`, the Frobenius element of $`x` equal to $`\iota(s)`, and the equality of $`P'` at the
place of $`x` with $`P` at the place of $`y`, then {lean}`ρ'.res ι` is attached to {lean}`P` along
{lean}`j`. -/
theorem res_of_isOpenEmbedding
    {ρ' : ContinuousRep (Field.absoluteGaloisGroup E) K M}
    {P' : HeightOneSpectrum (𝓞 E) → K[X]} {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ' : ρ'.IsAttached P' id)
    (ι : H →ₜ* Field.absoluteGaloisGroup E) [(ι : H →* Field.absoluteGaloisGroup E).range.Normal]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {φ : Field.absoluteGaloisGroup E → Field.absoluteGaloisGroup F}
    (hφ : Topology.IsOpenEmbedding φ) (hφ_comp : ∀ s : H, φ (ι s) = j s)
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    (hlift : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ s : H, j s = y.frob →
      ∃ x : FrobeniusDatum E, π x.place = y.place ∧ x.frob = ι s ∧ P' x.place = P y.place) :
    (ρ'.res ι).IsAttached P j :=
  hρ'.res_of_isOpenEmbedding_of_eventually ι hj hφ hφ_comp π
    (Eventually.of_forall fun _ ↦ _root_.trivial)
    (hlift.mono fun _ hy s hs ↦
      let ⟨x, h₁, h₂, h₃⟩ := hy s hs
      ⟨x, h₁, h₂, fun _ ↦ h₃⟩)

end TauCeti.ContinuousRep.IsAttached
