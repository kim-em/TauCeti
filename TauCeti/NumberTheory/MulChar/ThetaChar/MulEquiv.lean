/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.LiftNorm
public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameterising multiplicative characters of a finite field by its units

Let $`k` be a finite field, $`K` a nontrivial commutative $`k`-algebra, and
$`T \colon \operatorname{MulChar}(K, \mathbb{C})` a multiplicative character whose restriction to
$`k^x` has trivial kernel
($`\forall a \in k^x,\ T(\operatorname{algebraMap}(a)) = 1 \Rightarrow a = 1`). Sending a unit
$`a \in k^x` to the restriction of
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(a))` to $`k` defines a group
homomorphism {forward}`MulChar.thetaCharHom` of $`T`, from $`k^x` to
$`\operatorname{MulChar}(k, \mathbb{C})`. When $`T` has trivial kernel on $`k^x`, this homomorphism
is injective ({forward}`MulChar.thetaCharHom_injective`) and hence bijective
({forward}`MulChar.thetaCharHom_bijective`) between finite groups of the same cardinality. Its
inverse is the isomorphism {forward}`MulChar.thetaCharMulEquiv` built from $`T` and $`hT`, a group
isomorphism from the multiplicative characters of $`k` with values in $`\mathbb{C}` to $`k^x`,
attaching to each multiplicative character $`\chi` of $`k` the unique unit $`x_{\chi} \in k^x` whose
{name (full := MulChar.thetaChar)}`thetaChar` restricts to $`\chi` on $`k`. Along a finite-field
extension $`k \subseteq k'`, base change of {forward (full := MulChar.thetaCharHom)}`thetaCharHom`
corresponds to lifting characters through the field norm
({forward}`MulChar.thetaCharHom_algebraMap_eq_liftNorm`).

## Main definitions

* {forward}`MulChar.thetaCharHom`: the group homomorphism from $`k^x` to the multiplicative
  characters of $`k` with values in $`\mathbb{C}` sending $`a` to
  $`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(a)) \circ \operatorname{algebraMap}`.
* {forward}`MulChar.thetaCharMulEquiv`: the group isomorphism from the multiplicative characters of
  $`k` with values in $`\mathbb{C}` to $`k^x` inverse to {forward}`MulChar.thetaCharHom` of $`T`.

## Main results

* {forward}`MulChar.eq_one_of_thetaChar_algebraMap_eq_one`: if the character
  {name}`MulChar.thetaChar` of $`T` at $`(|k| - 1, \operatorname{algebraMap}(a))` is trivial on
  $`k^x`, then $`a = 1`.
* {forward}`MulChar.eq_one_of_injOn_rootsOfUnity`: a character $`T` injective on the $`(|k| - 1)`-th
  roots of unity has trivial kernel on $`k^x`.
* {forward}`MulChar.thetaCharHom_apply`:
  $`\operatorname{thetaCharHom}(T)(a)(y) = \operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(a))(\operatorname{algebraMap}(y))`.
* {forward}`MulChar.thetaCharHom_injective`, {forward}`MulChar.thetaCharHom_bijective`: injectivity
  and bijectivity of {forward}`MulChar.thetaCharHom` of $`T` when $`T` has trivial kernel on $`k^x`.
* {forward}`MulChar.coe_thetaCharMulEquiv_symm`:
  $`\operatorname{thetaCharMulEquiv}(T, hT)^{-1} = \operatorname{thetaCharHom}(T)` as functions.
* {forward}`MulChar.thetaCharHom_thetaCharMulEquiv`:
  $`\operatorname{thetaCharHom}(T)(\operatorname{thetaCharMulEquiv}(T, hT)(\chi)) = \chi`.
* {forward}`MulChar.thetaChar_thetaCharMulEquiv`:
  $`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(\operatorname{thetaCharMulEquiv}(T, hT)(\chi)))(\operatorname{algebraMap}(y)) = \chi(y)`
  for every $`y \in k`.
* {forward}`MulChar.thetaCharHom_algebraMap_eq_liftNorm`: along a finite-field extension
  $`k \subseteq k'`, $`\operatorname{thetaCharHom}(T)` over $`k'` at the image
  $`\operatorname{algebraMap}(a) \in k'^x` equals
  $`\operatorname{liftNorm}(\operatorname{thetaCharHom}(T)(a), k')`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file
  [src/Lib/LocalGL/Green/TauFunctions.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/TauFunctions.lean)
  (the source's version of {forward}`MulChar.eq_one_of_thetaChar_algebraMap_eq_one`, the source's
  character-naming definition, the source's lemma recovering a character from the theta character of
  its name, the source's lemma on the order of the named unit), generalised from a globally faithful
  character on an algebraically closed field to a character injective on $`k^x` on a nontrivial
  commutative $`k`-algebra.
-/

public section

namespace MulChar

/-- If {lean}`T : MulChar K ℂ` has trivial kernel on $`k^x` and $`a \in k^x` satisfies
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(a))(\operatorname{algebraMap}(y)) = 1`
for all $`y \in k^x`, then $`a = 1`. -/
theorem eq_one_of_thetaChar_algebraMap_eq_one {k K : Type*} [Field k] [Finite k]
    [CommRing K] [Algebra k K] (T : MulChar K ℂ)
    (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) {a : kˣ}
    (ha : ∀ y : kˣ,
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) = 1) :
    a = 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact hT a (by rw [Subsingleton.elim (algebraMap k K a) 1, map_one])
  let S : MulChar k ℂ := T.compLocalHom (algebraMap k K)
  have hS_inj : Function.Injective S :=
    MulChar.injective_iff_injective_toUnitHom.mpr <|
      (injective_iff_map_eq_one S.toUnitHom).mpr fun x hx ↦
        hT x (by simpa [S, MulChar.coe_toUnitHom] using congrArg Units.val hx)
  have ha_pow : (a : k) ^ Nat.card kˣ = 1 :=
    (Units.coeHom k).apply_pow_eq_one_of_card_eq rfl a
  have h := S.eq_of_forall_thetaChar_apply_eq
    (Units.coeHom k) Units.val_injective hS_inj.injOn
    ha_pow (one_pow _)
    (fun y ↦ by
      simp [S, Nat.card_units, ha y, Nat.sub_ne_zero_of_lt Finite.one_lt_card])
  exact Units.val_injective h

section Nontrivial

variable {k K : Type*} [Field k] [Finite k] [CommRing K] [Nontrivial K] [Algebra k K]
  (T : MulChar K ℂ)

/-- For a character {lean}`T : MulChar K ℂ`, the group homomorphism {lean}`kˣ →* MulChar k ℂ`
sending a unit $`a \in k^x` to the restriction of
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(a))` to {lean}`k`. -/
noncomputable def thetaCharHom : kˣ →* MulChar k ℂ :=
  MonoidHom.mk'
    (fun a ↦
      (T.thetaChar (Nat.card k - 1) (algebraMap k K a)).compLocalHom (algebraMap k K))
    (fun a b ↦ MulChar.ext fun y ↦ by
      simpa [MulChar.mul_apply, map_mul] using
        T.thetaChar_mul (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
          (((algebraMap k K : k →* K).comp (Units.coeHom k)).apply_pow_eq_one_of_card_eq
            (Nat.card_units k) a)
          (((algebraMap k K : k →* K).comp (Units.coeHom k)).apply_pow_eq_one_of_card_eq
            (Nat.card_units k) b)
          (((algebraMap k K : k →* K).comp (Units.coeHom k)).apply_pow_eq_one_of_card_eq
            (Nat.card_units k) y))

/-- Evaluating {lean}`T.thetaCharHom a` at $`y \in k` gives
{lean}`T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y)`. -/
@[simp]
theorem thetaCharHom_apply (a : kˣ) (y : k) :
    T.thetaCharHom a y =
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) := by
  simp [thetaCharHom]

omit [Finite k] in
variable {T} in
/-- A character {lean}`T : MulChar K ℂ` injective on the $`(|k| - 1)`-th roots of unity has trivial
kernel on $`k^x`. -/
theorem eq_one_of_injOn_rootsOfUnity (hT : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1}) (x : kˣ)
    (hx : T (algebraMap k K x) = 1) : x = 1 := by
  let f : kˣ →* K := (algebraMap k K : k →* K).comp (Units.coeHom k)
  have hf_sub : Set.range f ⊆ {x : K | x ^ (Nat.card k - 1) = 1} :=
    Set.range_subset_iff.mpr (f.apply_pow_eq_one_of_card_eq (Nat.card_units k))
  exact (injective_iff_map_eq_one (T.toMonoidHom.comp f)).mp
    ((Set.InjOn.injective_iff _ hT hf_sub).mpr
      ((algebraMap k K).injective.comp Units.val_injective)) x hx

/-- When {lean}`T : MulChar K ℂ` has trivial kernel on $`k^x`, {lean}`T.thetaCharHom (k := k)` is
injective. -/
theorem thetaCharHom_injective (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    Function.Injective (T.thetaCharHom (k := k)) :=
  (injective_iff_map_eq_one _).mpr fun _ ha ↦
    T.eq_one_of_thetaChar_algebraMap_eq_one hT fun y ↦ by
      simpa [thetaCharHom_apply] using DFunLike.congr_fun ha (y : k)

/-- When {lean}`T : MulChar K ℂ` has trivial kernel on $`k^x`, {lean}`T.thetaCharHom (k := k)` is
bijective. -/
theorem thetaCharHom_bijective (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    Function.Bijective (T.thetaCharHom (k := k)) := by
  have : NeZero (Monoid.exponent kˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact (T.thetaCharHom_injective hT).bijective_of_nat_card_le
    (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ).le

/-- For a character {lean}`T : MulChar K ℂ` with trivial kernel on $`k^x`, the group isomorphism
{lean}`MulChar k ℂ ≃* kˣ` inverse to {forward}`MulChar.thetaCharHom` of $`T`. -/
noncomputable def thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    MulChar k ℂ ≃* kˣ :=
  (MulEquiv.ofBijective (T.thetaCharHom (k := k)) (T.thetaCharHom_bijective hT)).symm

/-- The inverse of {lean}`T.thetaCharMulEquiv hT` coerces to {lean}`T.thetaCharHom (k := k)`. -/
@[simp]
theorem coe_thetaCharMulEquiv_symm (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    ⇑(T.thetaCharMulEquiv hT).symm = ⇑(T.thetaCharHom (k := k)) := by
  ext a
  rw [thetaCharMulEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]

/-- Applying {lean}`T.thetaCharHom (k := k)` to {lean}`T.thetaCharMulEquiv hT χ` recovers {lean}`χ`.
-/
@[simp]
theorem thetaCharHom_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) :
    T.thetaCharHom (T.thetaCharMulEquiv hT χ) = χ := by
  rw [← T.coe_thetaCharMulEquiv_symm hT]
  exact (T.thetaCharMulEquiv hT).symm_apply_apply χ

/-- Every multiplicative character {lean}`χ` of {lean}`k` is the restriction of
{lean}`T.thetaChar (Nat.card k - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ))` to {lean}`k`. -/
@[simp]
theorem thetaChar_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) (y : k) :
    T.thetaChar (Nat.card k - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ)) (algebraMap k K y) =
      χ y := by
  rw [← T.thetaCharHom_apply]
  exact DFunLike.congr_fun
    (by simpa only [coe_thetaCharMulEquiv_symm] using (T.thetaCharMulEquiv hT).symm_apply_apply χ)
    y

/-- Base change of {name}`MulChar.thetaCharHom` along an extension $`k \subseteq k'` of finite
fields equals lifting the character through the field norm ({name}`MulChar.liftNorm`). -/
theorem thetaCharHom_algebraMap_eq_liftNorm {k' : Type*} [Field k'] [Finite k']
    [Algebra k k'] [Algebra k' K] [IsScalarTower k k' K] (a : kˣ) :
    T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a) =
      (T.thetaCharHom (k := k) a).liftNorm k' := by
  classical
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  ext y
  rw [MulChar.liftNorm_apply_coe, thetaCharHom_apply, thetaCharHom_apply]
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  have hr : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  have hcard : Nat.card k' = Nat.card k ^ Module.finrank k k' := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := k) (V := k')
  have ha : (algebraMap k K (a : k)) ^ (Nat.card k - 1) = 1 :=
    ((algebraMap k K : k →* K).comp (Units.coeHom k)).apply_pow_eq_one_of_card_eq
      (Nat.card_units k) a
  have hy_pow : (algebraMap k' K (y : k')) ^ (Nat.card k ^ Module.finrank k k' - 1) = 1 := by
    rw [← hcard]
    simpa using
      ((algebraMap k' K : k' →* K).comp (Units.coeHom k')).apply_pow_eq_one_of_card_eq
        (Nat.card_units k') y
  have hstep := T.thetaChar_eq_apply_norm_pow hq hr 1 ha hy_pow
  rw [pow_one, pow_one] at hstep
  have hnorm_K :
      algebraMap k K (Algebra.norm k (y : k')) =
        algebraMap k' K (y : k') ^ ∑ i ∈ Finset.range (Module.finrank k k'), Nat.card k ^ i := by
    rw [IsScalarTower.algebraMap_apply k k' K, FiniteField.algebraMap_norm_eq_pow_sum k k' (y : k'),
      map_pow]
  have ha_K : algebraMap k' K (algebraMap k k' (a : k)) = algebraMap k K (a : k) :=
    (IsScalarTower.algebraMap_apply k k' K a).symm
  have hstep' :
      T.thetaChar (Nat.card k' - 1) (algebraMap k K a) (algebraMap k' K (y : k')) =
        T.thetaChar (Nat.card k - 1) (algebraMap k K a)
          (algebraMap k K (Algebra.norm k (y : k'))) := by
    rw [hcard, hstep, ← hnorm_K]
  simpa [ha_K] using hstep'

end Nontrivial

end MulChar
