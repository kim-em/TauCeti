/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-adjoint scaling of finite adeles of a CM field

For a CM field $`E`, if a finite adele $`w` satisfies
$`w = \operatorname{algebraMap}_{E \to \mathbb{A}^f[E]}(x) \cdot \operatorname{star}(w)` for some
field scalar $`x : E`, then multiplying $`w` by the principal finite idele of a suitable unit
$`y : E^x` produces a self-adjoint finite adele
({forward}`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`). This reduces
scalar- twisted conjugation relations on finite adeles (as arise when applying the idele Hasse
principle to norms of finite ideles) to self-adjoint elements, via the general star-module lemma
{name}`TauCeti.exists_isSelfAdjoint_unit_smul` and nontriviality of CM-field complex conjugation
({name}`TauCeti.NumberField.IsCMField.exists_star_ne_self`).

## Main results

* {forward}`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`: if
  $`w : \mathbb{A}^f[E]` satisfies
  $`w = \operatorname{algebraMap}_{E}(x) \cdot \operatorname{star}(w)`, then $`y \cdot w` is
  self-adjoint for some $`y : E^x`.

## Provenance

* Adapted from the source's lemma on self-adjoint products with principal ideles in
  the file src/Lib/GaloisRep/BaseChange/GlobalRoot.lean of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), factored through
  the general star-module lemma {name}`TauCeti.exists_isSelfAdjoint_unit_smul`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.NumberField.IsCMField

/-- If a finite adele {lean}`w` of a CM field {lean}`E` satisfies
{lean}`w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w` for some $`x : E`, then multiplying
{lean}`w` by the principal finite idele of some $`y : E^x` yields a self-adjoint finite adele. -/
theorem exists_isSelfAdjoint_unitEmbedding_mul {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {x : E} {w : FiniteAdeleRing (𝓞 E) E}
    (hw : w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w) :
    ∃ y : Eˣ, IsSelfAdjoint ((FiniteAdeleRing.unitEmbedding (𝓞 E) E y :
      FiniteAdeleRing (𝓞 E) E) * w) := by
  have hw' : w = x • star w := by rwa [Algebra.smul_def]
  obtain ⟨y, hy⟩ := TauCeti.exists_isSelfAdjoint_unit_smul (exists_star_ne_self E) hw'
  refine ⟨y, ?_⟩
  rwa [FiniteAdeleRing.unitEmbedding_apply, ← Algebra.smul_def]

end TauCeti.NumberField.IsCMField
