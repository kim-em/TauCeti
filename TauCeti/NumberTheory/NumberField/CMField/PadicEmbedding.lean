/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-adic embeddings of a CM field and complex conjugation

Let $`E` be a CM field with complex conjugation $`\operatorname{conj}`, $`p` a prime and $`\sigma` a
ring homomorphism from $`E` to $`F` an embedding into a normed division ring over $`\mathbb{Q}_p`.
Precomposing $`\sigma` with $`\operatorname{conj}` sends the prime $`v_{\sigma}` of $`\sigma` to its
conjugate place, and precomposes the extension of $`\sigma` to the finite adeles with the
conjugation of finite adeles.

## Main results

* {forward}`RingHom.padicPrime_comp_complexConj`:
  $`v_{\sigma \circ \operatorname{conj}} = \operatorname{conj}(v_{\sigma})`.
* {forward}`RingHom.finiteAdeleRingExtension_comp_complexConj_apply`:
  $`(\sigma \circ \operatorname{conj})_{\mathbb{A}}(a) = \sigma_{\mathbb{A}}(\operatorname{conj}(a))`
  for every finite adele $`a`.

## Provenance

The statements are counterparts of [New.adeleExtension\_star][ValuationSubrings-571] and of the
conjugate-place property of [New.placeOfEmb][ValuationSubrings-405] in
[src/Lib/ClassField/Places/ValuationSubrings.lean][ValuationSubrings] of grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). The proofs here are new: both are the case $`g = \operatorname{conj}` of
{name}`RingHom.padicPrime_comp_ringEquiv` and
{name}`RingHom.finiteAdeleRingExtension_comp_ringEquiv`, which hold for any field isomorphism $`g`.

[ValuationSubrings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/ValuationSubrings.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ValuationSubrings-571]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/ValuationSubrings.lean#L571
[ValuationSubrings-405]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/ValuationSubrings.lean#L405
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {F : Type*} [NormedDivisionRing F]
  (σ : E →+* F) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- *The prime of the conjugate embedding.* For a CM field {lean}`E`, the prime of
$`\sigma \circ \operatorname{conj}` is the conjugate of the prime of {lean}`σ`:
$`v_{\sigma \circ \operatorname{conj}} = \operatorname{conj}(v_{\sigma})`. -/
@[simp]
theorem padicPrime_comp_complexConj :
    (σ.comp (complexConj E : E →+* E)).padicPrime p = (σ.padicPrime p).conjPlace := by
  rw [← AlgEquiv.toRingEquiv_toRingHom, padicPrime_comp_ringEquiv, Equiv.symm_apply_eq,
    HeightOneSpectrum.coe_equivOfRingEquiv_complexConj, conjPlace_conjPlace]

/-- *The adelic extension of the conjugate embedding.* For a CM field {lean}`E`, the extension of
$`\sigma \circ \operatorname{conj}` to the finite adeles is the extension of {lean}`σ` precomposed
with the conjugation of finite adeles:
$`(\sigma \circ \operatorname{conj})_{\mathbb{A}}(a) = \sigma_{\mathbb{A}}(\operatorname{conj}(a))`.
-/
theorem finiteAdeleRingExtension_comp_complexConj_apply (a : FiniteAdeleRing (𝓞 E) E) :
    (σ.comp (complexConj E : E →+* E)).finiteAdeleRingExtension p a =
      σ.finiteAdeleRingExtension p (star a) := by
  rw [← AlgEquiv.toRingEquiv_toRingHom, finiteAdeleRingExtension_comp_ringEquiv,
    RingHom.comp_apply, RingHom.coe_coe, ← finiteAdeleConj_def, finiteAdeleConj_apply]

end RingHom
