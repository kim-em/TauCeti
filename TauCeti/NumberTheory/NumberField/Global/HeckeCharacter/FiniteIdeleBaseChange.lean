/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.BaseChange

set_option doc.verso true

/-!
# Base change of algebraic Hecke characters on finite ideles

Let $`\theta` be a character of the finite ideles of a number field $`K` with open kernel and
infinity type $`n`: on principal finite ideles,
$`\theta(a) = \prod_{\tau} \tau(a)^{-n(\tau)}`. For every extension $`L / K` of number fields,
the *base change* $`\theta \circ N_{L/K}`, with $`N_{L/K}` the norm from the finite ideles of
$`L` to those of $`K`, has open kernel, since the norm is continuous, and infinity type the base
change of $`n`, whose exponent at $`\tau : L \to \mathbb{C}` is $`n(\tau|_K)`. Indeed, on a
principal finite idele the norm of finite ideles is the norm of $`L / K`, and
$`\prod_{\sigma : K \to \mathbb{C}} \sigma(N_{L/K}(a))^{m(\sigma)} = \prod_{\tau : L \to \mathbb{C}} \tau(a)^{m(\tau|_K)}`.
So $`\theta \circ N_{L/K}` is again an algebraic Hecke character, for every number field $`K`.

The hypotheses on $`\theta` have the form used in
{name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Values")}`MonoidHom.exists_pow_eq_prod_of_isOpen_ker`
and
{name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ConjugateNorm")}`MonoidHom.norm_map_eq_ideleNorm_rpow`.
For Hecke characters as characters of the idele class group, base change is
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsAlgebraic.baseChange) (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange")}`HeckeCharacter.IsAlgebraic.baseChange`

## Main results

* {forward}`MonoidHom.coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding`: the value of
  $`\theta \circ N_{L/K}` at a principal finite idele.
* {forward}`MonoidHom.isOpen_ker_comp_unitsMap_finiteAdeleNorm_and_coe_apply_unitEmbedding`:
  $`\theta \circ N_{L/K}` has open kernel and infinity type the base change of $`n`.

## Provenance

Adapted from [New.AlgHeckeChar.baseChange][grh-260] in
[grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean][grh-file] of
[grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead1][grh-commit] (Apache 2.0,
Copyright 2026 Anthropic, PBC). See J.-P. Serre, _Abelian $`\ell`-adic representations and
elliptic curves_ (1968), Chapter II.

[grh-260]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean#L260
[grh-file]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
[grh-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields

namespace MonoidHom

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- *Base change of algebraic Hecke characters.* If {lean}`θ` has infinity type {lean}`n`, that is
$`\theta(a) = \prod_{\tau} \tau(a)^{-n(\tau)}` on principal finite ideles of {lean}`K`, then
$`\theta \circ N_{L/K}` has infinity type the base change of {lean}`n`: its exponent at
$`\tau : L \to \mathbb{C}` is $`n (\tau|_K)`. -/
theorem coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (a : Lˣ) :
    (θ.comp (Units.map (finiteAdeleNorm K L)) (unitEmbedding (𝓞 L) L a) : ℂ) =
      ∏ τ : L →+* ℂ, τ (a : L) ^ (-AlgebraicInfinityType.baseChange L n τ) := by
  have h := congrArg Units.val (DFunLike.congr_fun
    (AlgebraicInfinityType.embeddingCharacter_baseChange (L := L) (-n)) a)
  rw [MonoidHom.comp_apply, unitsMap_finiteAdeleNorm_unitEmbedding, hθ]
  simpa only [MonoidHom.comp_apply, map_neg, Pi.neg_apply,
    AlgebraicInfinityType.coe_embeddingCharacter_apply, TauCeti.Algebra.coe_normUnits,
    Units.coe_map, MonoidHom.coe_ofClass] using h.symm

variable (L) in
/-- *Base change of algebraic Hecke characters*, in the form used by
{name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Values")}`MonoidHom.exists_pow_eq_prod_of_isOpen_ker`:
if {lean}`θ` has open kernel and infinity type {lean}`n`, then for every extension $`L / K` of
number fields the character $`\theta \circ N_{L/K}` of the finite ideles of {lean}`L` has open
kernel, since the norm of finite ideles is continuous, and infinity type the base change of
{lean}`n`. -/
theorem isOpen_ker_comp_unitsMap_finiteAdeleNorm_and_coe_apply_unitEmbedding
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) :
    IsOpen ((θ.comp (Units.map (finiteAdeleNorm K L))).ker : Set (FiniteAdeleRing (𝓞 L) L)ˣ) ∧
      ∀ a : Lˣ, (θ.comp (Units.map (finiteAdeleNorm K L)) (unitEmbedding (𝓞 L) L a) : ℂ) =
        ∏ τ : L →+* ℂ, τ (a : L) ^ (-AlgebraicInfinityType.baseChange L n τ) :=
  ⟨hopen.preimage (Units.continuous_map (continuous_finiteAdeleNorm K L)),
    θ.coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding hθ⟩

end MonoidHom
