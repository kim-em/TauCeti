/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear maps of the space of data that scale the finite translations

Let $`E` be a CM field with Weil data $`W`, self-dual character $`\psi_0` of the finite adeles
$`\mathbb{A}_f` ({name}`TauCeti.WeilData.selfDualAddChar`), and space of data $`\mathcal{S}(V)` of
signs $`s`, with finite part $`\mathcal{S}_f(V)` and Heisenberg operators
$`\varrho(\operatorname{finVec}(x))` for $`x \in \mathbb{A}_f^n`. Let $`\sigma` be a ring
endomorphism of $`\mathbb{C}`, $`b \in \mathbb{A}_f`, and $`L` a $`\sigma`-semilinear map of
$`\mathcal{S}(V)`. The map $`L` *scales the finite translations by $`b`* when

* $`\sigma(\psi_0(z)) = \psi_0(b \cdot \operatorname{star}(b) \cdot z)` for every
  $`z \in \mathbb{A}_f`;
* $`L` maps $`\mathcal{S}_f(V)` into itself;
* $`L(\varrho(\operatorname{finVec}(x)) f) = \varrho(\operatorname{finVec}(b x)) L(f)` for
  $`f \in \mathcal{S}_f(V)` and $`x \in \mathbb{A}_f^n`.

These are the hypotheses of the Galois law of the finite Weil representation. The first of them
alone forces $`b` to be a unit: since $`\sigma` is injective, the characters $`\psi_0` and
$`z \mapsto \psi_0(b \cdot \operatorname{star}(b) \cdot z)` have the same kernel. In general, if
$`z \mapsto \psi_0(c z)` has the same kernel as $`\psi_0`, the self-duality of {forward_lean}`Ô` for
$`\psi_0` gives $`c z \in \hat{O} \iff z \in \hat{O}`, and then $`c` is a unit
({name}`IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_mul_mem_integralAdeles_iff`); for
$`c = b \cdot \operatorname{star}(b)` this makes $`b` a unit
({name}`TauCeti.WeilData.isUnit_of_forall_map_selfDualAddChar_eq`).

## Main definitions

* {forward}`TauCeti.WeilData.ScalesTranslations`: the hypotheses above on $`\sigma`, $`b` and $`L`.

## Main results

* {forward}`TauCeti.WeilData.ScalesTranslations.isUnit`: a map scaling the finite translations by
  $`b` forces $`b` to be a unit.

## Attribution

Adapts the source's structure New.Space.ScalesTranslations and its lemma
New.Space.ScalesTranslations.isUnit in [grh/src/Lib/Weil/DualPair/GaloisLaw.lean][GaloisLaw] of
grh-lean (https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). The proofs here were written independently.

[GaloisLaw]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/GaloisLaw.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A {lean}`σ`-semilinear map {lean}`L` of the space of data *scales the finite translations by
{lean}`b`*: $`\sigma(\psi_0(z)) = \psi_0(b \cdot \operatorname{star}(b) \cdot z)` for every finite
adele $`z`, {lean}`L` maps the finite part $`\mathcal{S}_f(V)` into itself, and
$`L(\varrho(\operatorname{finVec}(x)) f) = \varrho(\operatorname{finVec}(b x)) L(f)` for
$`f \in \mathcal{S}_f(V)` and $`x \in \mathbb{A}_f^n`.

These are the conditions satisfied by the Galois conjugation of data, and the hypotheses of the
Galois law of the finite Weil representation. -/
structure ScalesTranslations (s : n → ℤˣ) (σ : ℂ →+* ℂ) (b : 𝔸ᶠ[E])
    (L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s) : Prop where
  /-- $`\sigma(\psi_0(z)) = \psi_0(b \cdot \operatorname{star}(b) \cdot z)`. -/
  map_selfDualAddChar (z : 𝔸ᶠ[E]) :
    σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z)
  /-- {lean}`L` maps the finite part into itself. -/
  mapsTo_finitePart : Set.MapsTo L (W.finitePart s) (W.finitePart s)
  /-- $`L(\varrho(\operatorname{finVec}(x)) f) = \varrho(\operatorname{finVec}(b x)) L(f)` on the
  finite part. -/
  map_dataHeisenbergRep_finVec {f : W.spaceOfData s} (hf : f ∈ W.finitePart s)
    (x : n → 𝔸ᶠ[E]) :
    L (W.dataHeisenbergRep s (W.finVec x) f) = W.dataHeisenbergRep s (W.finVec (b • x)) (L f)

/-- *A map scaling the finite translations by {lean}`b` forces {lean}`b` to be a unit.* Only the
scaling $`\sigma(\psi_0(z)) = \psi_0(b \cdot \operatorname{star}(b) \cdot z)` of the self-dual
character is used. -/
theorem ScalesTranslations.isUnit {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s} (hL : W.ScalesTranslations s σ b L) :
    IsUnit b :=
  W.isUnit_of_forall_map_selfDualAddChar_eq hL.map_selfDualAddChar

end TauCeti.WeilData
