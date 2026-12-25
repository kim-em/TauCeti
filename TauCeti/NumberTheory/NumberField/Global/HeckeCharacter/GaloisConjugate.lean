/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic

set_option doc.verso true

/-!
# Galois conjugates of algebraic Hecke characters

Let $`\theta` be a character of the finite ideles of a number field $`K` of infinity type $`n`:
on principal finite ideles, $`\theta(a) = \prod_\tau \tau(a)^{-n(\tau)}`. For an automorphism
$`\sigma` of $`\mathbb{C}`, the conjugate character $`\sigma \circ \theta` has infinity type
$`\tau \mapsto n(\sigma^{-1} \circ \tau)`. Its kernel is that of $`\theta`
({name}`MonoidHom.ker_comp_of_injective`), so it is open when that of $`\theta` is, and
$`\sigma \circ \theta` is again an algebraic Hecke character. The automorphism need not be
continuous.

## Main results

* {forward}`MonoidHom.coe_unitsMap_comp_apply_unitEmbedding`: the value of $`\sigma \circ \theta`
  at a principal finite idele.
* {forward}`MonoidHom.isOpen_ker_unitsMap_comp_and_coe_apply_unitEmbedding`:
  $`\sigma \circ \theta` has open kernel and the conjugated infinity type.

## Provenance

Adapted from [New.AlgHeckeChar.conjugateBy][AlgebraicValues-174] in
[grh-lean’s algebraic-value theory at commit 72fead1](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). See A. Weil, *On a certain type of characters of the
idèle-class group of an algebraic number-field* (1956).

[AlgebraicValues-174]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean#L174
-/

public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => (FiniteAdeleRing (𝓞 K) K)ˣ
local notation "ιf" => FiniteAdeleRing.unitEmbedding (𝓞 K) K

/-- *Galois conjugates of algebraic Hecke characters.* If {lean}`θ` has infinity type {lean}`n`,
that is $`\theta(a) = \prod_{\tau} \tau(a)^{-n(\tau)}` on principal finite ideles, then for every
automorphism {lean}`σ` of $`\mathbb{C}` the character $`\sigma \circ \theta` has infinity type
$`\tau \mapsto n (\sigma^{-1} \circ \tau)`. -/
theorem coe_unitsMap_comp_apply_unitEmbedding (θ : F →* ℂˣ) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ)
    (a : Kˣ) :
    ((Units.map (σ : ℂ →* ℂ)).comp θ (ιf a) : ℂ) =
      ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) := by
  have h := congrArg Units.val (DFunLike.congr_fun
    (AlgebraicInfinityType.unitsMap_comp_embeddingCharacter (-n) σ) a)
  simpa only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass,
    AlgebraicInfinityType.coe_embeddingCharacter_apply, Pi.neg_apply, ← hθ] using h

/-- *Galois conjugates of algebraic Hecke characters*, in the form used by
{name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ConjugateNorm")}`MonoidHom.norm_map_eq_ideleNorm_rpow`:
if {lean}`θ` has open kernel and infinity type {lean}`n`, then for every automorphism {lean}`σ` of
$`\mathbb{C}` the character $`\sigma \circ \theta` has open kernel and infinity type
$`\tau \mapsto n (\sigma^{-1} \circ \tau)`. -/
theorem isOpen_ker_unitsMap_comp_and_coe_apply_unitEmbedding (θ : F →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set F)) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ) :
    IsOpen (((Units.map (σ : ℂ →* ℂ)).comp θ).ker : Set F) ∧
      ∀ a : Kˣ, ((Units.map (σ : ℂ →* ℂ)).comp θ (ιf a) : ℂ) =
        ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) :=
  ⟨by rwa [MonoidHom.ker_comp_of_injective θ _ (Units.map_injective σ.injective)],
    θ.coe_unitsMap_comp_apply_unitEmbedding hθ σ⟩

end MonoidHom
