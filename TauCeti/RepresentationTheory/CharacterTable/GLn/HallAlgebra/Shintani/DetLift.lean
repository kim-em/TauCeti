/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.MulChar.LiftNorm
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.SemidirectProduct.NormHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Shintani lifting of determinant characters $`\chi \circ \det`

For a field extension $`k \subseteq k'` and a $`\operatorname{Gal}(k'/k)`-invariant multiplicative
character $`\chi' : \operatorname{MulChar}(k', \mathbb{C})`, $`(g, \sigma) \mapsto \chi'(\det g)`
defines a one-dimensional character {forward}`TauCeti.HallAlgebra.detCharExtend` of
$`\operatorname{GL}_n(k') \rtimes \operatorname{Gal}(k'/k)`. Its character restricts to
$`\chi' \circ \det` on $`\operatorname{GL}_n(k')`, and when
$`\chi' = \operatorname{liftNorm}(\chi, k')`, at any $`g` in the coset of a generator $`\sigma` of
$`\operatorname{Gal}(k'/k)`, its value is $`\chi(\det \gamma)` for any
$`\gamma \in \operatorname{GL}_n(k)` with
$`g^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\operatorname{map}(\gamma, \operatorname{algebraMap}(k, k')))`.

For a finite Galois extension $`k'/k`, Galois correspondence turns fixed-field hypotheses into
{name}`Subgroup.zpowers` $`\sigma = \top`, yielding
$`\operatorname{LiftsTo}_{\mathbb{N}}(\operatorname{detChar}(\chi), \operatorname{detChar}(\operatorname{liftNorm}(\chi, k')))`
({forward}`MulChar.liftsTo_detChar_liftNorm`), and in particular when $`\chi` and $`\chi'` share the
same root name $`a \in k^x` under
{name (scope := "TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv")}`MulChar.thetaCharHom` of $`T`
({forward}`MulChar.liftsTo_detChar`).

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from the source's determinant-character lifting lemma in
  [grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean][LiftingGreenCharacters] of grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC).

[LiftingGreenCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix SemidirectProduct TauCeti
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- Given a $`\operatorname{Gal}(k'/k)`-invariant character {lean}`χ' : MulChar k' ℂ`, the
one-dimensional character $`(g, \sigma) \mapsto \chi'(\det g)` of {lean}`GalSemidirect k k' n`. -/
noncomputable def detCharExtend {χ' : MulChar k' ℂ}
    (hinv : ∀ (σ : k' ≃ₐ[k] k') (x : k'), χ' (σ x) = χ' x) :
    GalSemidirect k k' n →* ℂˣ :=
  SemidirectProduct.lift (χ'.toUnitHom.comp Matrix.GeneralLinearGroup.det) 1 fun σ ↦
    MonoidHom.ext fun g ↦ Units.ext <| by
      simp only [MonoidHom.one_apply, map_one, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
        MonoidHom.comp_apply, MulChar.coe_toUnitHom, val_det_glMapMulAut, AlgEquiv.smul_def]
      exact hinv σ g.det

/-- Evaluation of {name}`TauCeti.HallAlgebra.detCharExtend` applied to {lean}`hinv` on
$`(g, \sigma)`. -/
@[simp]
theorem detCharExtend_apply {χ' : MulChar k' ℂ}
    (hinv : ∀ (σ : k' ≃ₐ[k] k') (x : k'), χ' (σ x) = χ' x)
    (g : GalSemidirect k k' n) :
    detCharExtend hinv g = χ'.toUnitHom g.left.det := by
  simp [detCharExtend]

/-- On $`\operatorname{GL}_n(k')`, {name}`detCharExtend` restricts to $`\chi' \circ \det`. -/
theorem character_ofLinearCharacter_detCharExtend_inl {χ' : MulChar k' ℂ}
    (hinv : ∀ (σ : k' ≃ₐ[k] k') (x : k'), χ' (σ x) = χ' x) (g : GL n k') :
    (FDRep.ofLinearCharacter (detCharExtend (n := n) hinv)).character (inl g) =
      (χ'.detChar.toClassFunction n).val g := by
  simp [detCharExtend_apply]

/-- On the coset of any generator {lean}`σ` of $`\operatorname{Gal}(k'/k)`, {name}`detCharExtend`
for {lean}`χ.liftNorm k'` equals $`\chi \circ \det` at any {lean}`γ` whose scalar extension is
{lean}`g ^ orderOf σ`. -/
theorem character_ofLinearCharacter_detCharExtend_eq_detChar_of_pow_eq_inl
    [FiniteDimensional k k'] [IsGalois k k']
    (χ : MulChar k ℂ) {σ : k' ≃ₐ[k] k'}
    (hσ : Subgroup.zpowers σ = ⊤)
    {g : GalSemidirect k k' n} {γ : GL n k}
    (hg : g.right = σ) (hpow : g ^ orderOf σ = inl (GeneralLinearGroup.map (algebraMap k k') γ)) :
    (FDRep.ofLinearCharacter
      (detCharExtend (n := n) (MulChar.liftNorm_apply_algEquiv (E := k') χ))).character g =
      (χ.detChar.toClassFunction n).val γ := by
  classical
  have hdet_pow : algebraMap k k' (Algebra.norm k (g.left.det : k')) =
      algebraMap k k' (γ.det : k) := by
    have hnh := MonoidHom.normHom_eq_map_left_pow_orderOf
      (φ := glMapMulAut n k' (k' ≃ₐ[k] k')) (Matrix.GeneralLinearGroup.det (n := n) (R := k'))
      hσ hg
    rw [MonoidHom.normHom_apply, hpow, left_inl] at hnh
    have hval := congrArg Units.val hnh
    rw [Units.coe_prod, Matrix.GeneralLinearGroup.val_det_map] at hval
    rw [Algebra.norm_eq_prod_automorphisms, ← hval]
    -- `Algebra.norm_eq_prod_automorphisms` and `MonoidHom.normHom_eq_map_left_pow_orderOf` use
    -- different `Fintype (k' ≃ₐ[k] k')` instances (`Fintype.ofFinite` vs. `classical`); reconcile
    -- their `Finset.univ` sets explicitly.
    exact Finset.prod_congr (Finset.ext fun _ ↦ by simp) fun τ _ ↦ by
      rw [← AlgEquiv.smul_def, ← val_det_glMapMulAut]
  have hnorm_eq : Algebra.norm k (g.left.det : k') = (γ.det : k) :=
    (algebraMap k k').injective hdet_pow
  rw [MulChar.toClassFunction_detChar, FDRep.char_ofLinearCharacter]
  simpa [detCharExtend_apply] using congrArg χ hnorm_eq

end TauCeti.HallAlgebra

namespace MulChar

/-- For a finite Galois extension $`k'/k` and {lean}`χ : MulChar k ℂ`, {lean}`χ.detChar` lifts to
{lean}`(χ.liftNorm k').detChar` over $`\mathbb{N}`. -/
theorem liftsTo_detChar_liftNorm {k k' : Type*} [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] (χ : MulChar k ℂ) :
    TauCeti.HallAlgebra.LiftsTo ℕ χ.detChar (χ.liftNorm k').detChar := by
  rw [TauCeti.HallAlgebra.liftsTo_iff_forall]
  intro m
  let hinv := MulChar.liftNorm_apply_algEquiv (E := k') χ
  rw [TauCeti.HallAlgebra.hasCommonLift_iff]
  refine ⟨(FDRep.ofLinearCharacter
      (TauCeti.HallAlgebra.detCharExtend (n := Fin m) hinv)).character,
    Submodule.subset_span ⟨_, rfl⟩, TauCeti.HallAlgebra.descendsTo_iff_forall.mpr ?_, ?_⟩
  · intro σ hfix s γ hs hpow
    exact TauCeti.HallAlgebra.character_ofLinearCharacter_detCharExtend_eq_detChar_of_pow_eq_inl
      χ (TauCeti.zpowers_eq_top_of_range_eq_fixedPoints hfix) hs hpow
  · exact TauCeti.HallAlgebra.descendsTo_self_iff.mpr <| funext fun g ↦
      TauCeti.HallAlgebra.character_ofLinearCharacter_detCharExtend_inl hinv g

/-- *Shintani lifting of determinant characters.* If {lean}`χ` on {lean}`k` and {lean}`χ'` on
{lean}`k'` share the same root name $`a \in k^x` under
{name (scope := "TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv")}`MulChar.thetaCharHom` of $`T`,
then {lean}`χ.detChar` lifts to {lean}`χ'.detChar` over $`\mathbb{N}`. -/
theorem liftsTo_detChar {k k' K : Type*} [Field k] [Field k'] [Finite k] [Finite k']
    [Algebra k k'] [CommRing K] [Nontrivial K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    (T : MulChar K ℂ) (a : kˣ) {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (hχ : χ = T.thetaCharHom (k := k) a)
    (hχ' : χ' = T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a)) :
    TauCeti.HallAlgebra.LiftsTo ℕ χ.detChar χ'.detChar := by
  have : Module.Finite k k' := Module.Finite.of_finite
  rw [hχ, hχ', thetaCharHom_algebraMap_eq_liftNorm]
  exact (T.thetaCharHom (k := k) a).liftsTo_detChar_liftNorm

end MulChar
