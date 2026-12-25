/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The archimedean Artin maps

Let $`w` be an infinite place of a field $`K`, with completion $`K_w`, which is $`\mathbb{R}` or
$`\mathbb{C}`. The units formation of $`K_w` carries the class formation
$`\operatorname{infiniteClassFormation}(w)`, whose invariant is the archimedean Brauer invariant
$`\operatorname{infiniteInvMap}(w)` after inflation. Its absolute Artin map, read through the
identification of the ground level with $`K_w^x` and the comparison of the separable and algebraic
closures, is the *archimedean Artin map*

```
infiniteArtinAt w : K_wˣ →* G_{K_w}^ab,
```

into the topological abelianization of Mathlib's absolute Galois group, the target of the
nonarchimedean {name (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap)}`artinMap`. It is
built from the formation machinery and the archimedean Brauer computation alone, with no reciprocity
law.

On every layer $`V \lhd G_{K_w}` it is the abstract Artin map of
$`\operatorname{infiniteClassFormation}(w)`
({forward (full := TauCeti.ClassFieldTheory.infiniteArtinAt_layer)}`infiniteArtinAt_layer`), so the
character formula of a class formation gives the archimedean character formula
$`\chi(\operatorname{Art}_w(x)) = \operatorname{inv}_w(x \cup \delta\chi)`
({forward (full := TauCeti.ClassFieldTheory.character_infiniteArtinAt)}`character_infiniteArtinAt`).
This is the form in which an archimedean Artin symbol enters a sum of local invariants.

The map is explicit. At a complex place $`G_{K_w}` is trivial, so $`\operatorname{Art}_w` is trivial
({forward (full := TauCeti.ClassFieldTheory.infiniteArtinAt_eq_one_of_isComplex)}`infiniteArtinAt_eq_one_of_isComplex`).
At a real place $`G_{K_w}` has order two, so $`\operatorname{Art}_w` kills the squares, which are
the positive elements, while the Artin map of the quadratic layer is surjective onto a group of
order two; hence the kernel of $`\operatorname{Art}_w` is exactly $`\mathbb{R}_{>0}`, the norm group
of $`\mathbb{C}/\mathbb{R}`
({forward (full := TauCeti.ClassFieldTheory.infiniteArtinAt_eq_one_iff_of_isReal)}`infiniteArtinAt_eq_one_iff_of_isReal`).
On roots of unity a lift of $`\operatorname{Art}_w(x)` therefore acts trivially for $`x > 0` and by
$`\zeta \mapsto \zeta^{-1}` for $`x < 0`, that is, through the explicit real cyclotomic symbol
{forward_lean (ns := TauCeti.ClassFieldTheory)}`realCyclotomicSymbol`
({forward (full := TauCeti.ClassFieldTheory.infiniteArtinAt_rootsOfUnity_of_isReal)}`infiniteArtinAt_rootsOfUnity_of_isReal`):
the nontrivial automorphism of $`K_w(i)/K_w` sends $`a + b i` to $`a - b i`, so
$`\zeta \sigma(\zeta) = a^2 + b^2` is a nonnegative root of unity in $`K_w \cong \mathbb{R}`. In
particular the $`p`-adic cyclotomic character of the Artin symbol of a negative element is $`-1`
({forward (full := TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_infiniteArtinAt_eq_neg_one_of_neg)}`abelianizedLocalCyclotomicCharacter_infiniteArtinAt_eq_neg_one_of_neg`).
Finally, the archimedean Artin maps are functorial for the norm of a finite extension
({forward (full := TauCeti.ClassFieldTheory.infiniteArtinAt_norm)}`infiniteArtinAt_norm`), the
archimedean analogue of
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap")}`TauCeti.ClassFieldTheory.artinMap_norm`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt`: the archimedean Artin map
  , a monoid homomorphism from $`K_w^\times` to $`G_{K_w}^{\mathrm{ab}}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_apply`: the archimedean Artin map is the
  absolute Artin map of $`\operatorname{infiniteClassFormation}(w)`.
* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_layer`: on every layer $`V \lhd G_{K_w}`, the
  archimedean Artin map is the Artin map of $`\operatorname{infiniteClassFormation}(w)`.
* {forward}`TauCeti.ClassFieldTheory.character_infiniteArtinAt`: the archimedean character formula.
* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_eq_one_of_isComplex`: at a complex place the
  Artin map is trivial.
* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_eq_one_iff_of_isReal`: at a real place the
  kernel of the Artin map is the group of positive elements.
* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_rootsOfUnity_of_isReal`: at a real place the
  Artin symbol acts on the $`m`-th roots of unity through
  {forward_lean (ns := TauCeti.ClassFieldTheory)}`realCyclotomicSymbol m`.
* {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_infiniteArtinAt_eq_neg_one_of_neg`:
  at a real place the cyclotomic character of the Artin symbol of a negative element is $`-1`.
* {forward}`TauCeti.ClassFieldTheory.infiniteArtinAt_norm`: norm functoriality of the archimedean
  Artin maps.
* {forward}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_infiniteArtinAt_norm`: the
  $`p`-adic cyclotomic character of the archimedean Artin symbol along a local norm.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §§1–4.
* J. S. Milne, _Class Field Theory_, Chapter VII, §8 (the local Artin symbol at an archimedean
  place), and Chapter VIII, §4.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace

namespace TauCeti.ClassFieldTheory

open NormalLayer

variable {K : Type} [Field K]

/-- The *archimedean Artin map* $`\operatorname{Art}_w`, a monoid homomorphism from $`K_w^\times` to
$`G_{K_w}^{\mathrm{ab}}`, at an infinite place {lean}`w`: the map
{name}`ClassFormation.fieldArtinMap` of {lean}`infiniteClassFormation w`, that is, its absolute
Artin map read on $`K_w^x` and in the topological abelianization of Mathlib's absolute Galois group
of $`K_w`, as for the nonarchimedean
{name (full := TauCeti.ClassFieldTheory.ClassFormation.artinMap)}`artinMap`. On every layer it is
the Artin map of that class formation ({forward}`infiniteArtinAt_layer`); it is trivial at a complex
place ({forward}`infiniteArtinAt_eq_one_of_isComplex`) and has kernel the positive elements at a
real place ({forward}`infiniteArtinAt_eq_one_iff_of_isReal`). -/
def infiniteArtinAt (w : InfinitePlace K) :
    w.Completionˣ →* Field.absoluteGaloisGroupAbelianization w.Completion :=
  (infiniteClassFormation w).fieldArtinMap

/-- *The archimedean Artin map is the absolute Artin map of {lean}`infiniteClassFormation w`*: the
absolute Artin symbol of $`x \in K_w^x`, regarded as an element of the ground level
$`((K_w^{s})^\times)^{G_{K_w}}`, carried from $`\operatorname{Gal}(K_w^{s}/K_w)^{\mathrm{ab}}` to
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K_w)/K_w)^{\mathrm{ab}}`. -/
theorem infiniteArtinAt_apply (w : InfinitePlace K) (x : w.Completionˣ) :
    infiniteArtinAt w x =
      (absoluteGaloisGroupRestrictEquiv w.Completion).symm.topologicalAbelianizationCongr
        ((infiniteClassFormation w).absoluteArtinMap
          (unitsLevelEquiv (Algebra.ofId w.Completion (SeparableClosure w.Completion))
            (fixedField_toSubgroup_top_eq_fieldRange w.Completion) (Additive.ofMul x))).toMul :=
  (infiniteClassFormation w).fieldArtinMap_apply x

/-- *The archimedean Artin map on a layer.* If
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K_w)/K_w)` represents
$`\operatorname{Art}_w(x)`, then for every open normal subgroup {lean}`V` of $`G_{K_w}` the Artin
map of {lean}`infiniteClassFormation w` on the layer $`V \lhd G_{K_w}` sends {lean}`x` to the class
of the restriction of {lean}`σ`. -/
theorem infiniteArtinAt_layer (w : InfinitePlace K)
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup w.Completion)) (x : w.Completionˣ)
    (σ : Field.absoluteGaloisGroup w.Completion)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x) :
    (infiniteClassFormation w).artinMap (ofOpenNormal V)
        (localGroundEquiv w.Completion V (Additive.ofMul x)) =
      Additive.ofMul (Group.Abelianization.of ((galOfOpenNormalEquiv V).symm
        (absoluteGaloisGroupRestrictEquiv w.Completion σ :
          AbsoluteGaloisGroup w.Completion ⧸ V.toSubgroup))) :=
  artinMap_localGroundEquiv_of_mk_eq_fieldArtinMap w.Completion (infiniteClassFormation w) V x σ
    hσ

/-- *The archimedean character formula*
$`\chi(\operatorname{Art}_w(x)) = \operatorname{inv}_w(x \cup \delta\chi)`. If {lean}`σ` represents
$`\operatorname{Art}_w(x)`, then for every character {lean}`χ` of the abelianized Galois group of a
layer $`V \lhd G_{K_w}`, the value of {lean}`χ` at the class of {lean}`σ` is the archimedean Brauer
invariant of the inflation of the cup product of {lean}`x` with the connecting class of {lean}`χ`.
-/
theorem character_infiniteArtinAt (w : InfinitePlace K)
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup w.Completion)) (x : w.Completionˣ)
    (σ : Field.absoluteGaloisGroup w.Completion)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x)
    (χ : Additive (Group.Abelianization (ofOpenNormal V).Gal) →+ AddCircle (1 : ℚ)) :
    χ (Additive.ofMul (Group.Abelianization.of ((galOfOpenNormalEquiv V).symm
        (absoluteGaloisGroupRestrictEquiv w.Completion σ :
          AbsoluteGaloisGroup w.Completion ⧸ V.toSubgroup)))) =
      infiniteInvMap w (brInfl V ((ofOpenNormal V).artinCharacterCup
        (unitsFormation w.Completion) (localGroundEquiv w.Completion V (Additive.ofMul x)) χ)) :=
  (congrArg χ (infiniteArtinAt_layer w V x σ hσ)).symm.trans
    (((infiniteClassFormation w).character_artinMap (ofOpenNormal V) _ χ).symm.trans
      (infiniteClassFormation_inv w V _))

/-- An element killed by the archimedean Artin map is a norm from every layer: its Artin symbol
for {lean}`infiniteClassFormation w` vanishes on every layer $`V \lhd G_{K_w}`. -/
private theorem artinMap_eq_zero_of_infiniteArtinAt_eq_one (w : InfinitePlace K)
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup w.Completion)) {x : w.Completionˣ}
    (hx : infiniteArtinAt w x = 1) :
    (infiniteClassFormation w).artinMap (ofOpenNormal V)
      (localGroundEquiv w.Completion V (Additive.ofMul x)) = 0 := by
  simp only [infiniteArtinAt_layer w V x 1 (by rw [hx, QuotientGroup.mk_one]), map_one,
    QuotientGroup.mk_one, ofMul_one]

/-- *The archimedean Artin map is trivial at a complex place*: the absolute Galois group of
$`K_w \cong \mathbb{C}` is trivial. -/
@[simp]
theorem infiniteArtinAt_eq_one_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex)
    (x : w.Completionˣ) : infiniteArtinAt w x = 1 := by
  have := subsingleton_fieldAbsoluteGaloisGroup_of_isComplex w hw
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w x)
  rw [← hσ, Subsingleton.elim σ 1, QuotientGroup.mk_one]

section Real

variable (w : InfinitePlace K) (hw : w.IsReal)
include hw

open scoped IsMulCommutative in
/-- At a real place some element has nontrivial Artin symbol: the Artin map of the quadratic layer
is surjective onto the abelianization of a group of order two. -/
private theorem exists_infiniteArtinAt_ne_one_of_isReal :
    ∃ x : w.Completionˣ, infiniteArtinAt w x ≠ 1 := by
  set V := realOpenNormalSubgroup w hw
  have hcard : Nat.card (ofOpenNormal V).Gal = 2 :=
    (ofOpenNormal V).degree_eq_natCard_gal.symm.trans (degree_realLayer w hw)
  have : Fact (Nat.card (ofOpenNormal V).Gal).Prime := ⟨hcard ▸ Nat.prime_two⟩
  have : IsCyclic (ofOpenNormal V).Gal := isCyclic_of_prime_card rfl
  have : Nontrivial (ofOpenNormal V).Gal := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (Group.Abelianization (ofOpenNormal V).Gal) :=
    Group.Abelianization.equivOfComm.injective.nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : Additive (Group.Abelianization (ofOpenNormal V).Gal))
  obtain ⟨a, ha⟩ := (infiniteClassFormation w).surjective_artinMap (ofOpenNormal V) y
  obtain ⟨x, rfl⟩ := (localGroundEquiv w.Completion V).surjective a
  exact ⟨x.toMul, fun hx ↦ hy (ha ▸ artinMap_eq_zero_of_infiniteArtinAt_eq_one w V hx)⟩

/-- *The kernel of the real Artin map is $`\mathbb{R}_{>0}`*: at a real place,
$`\operatorname{Art}_w(x)` is trivial exactly when the image of {lean}`x` in $`\mathbb{R}` is
positive, so that the kernel is the norm group of $`\mathbb{C}/\mathbb{R}`. -/
theorem infiniteArtinAt_eq_one_iff_of_isReal (x : w.Completionˣ) :
    infiniteArtinAt w x = 1 ↔ 0 < Completion.extensionEmbeddingOfIsReal hw (x : w.Completion) := by
  -- Positive elements are squares, so they are killed by `Art_w`.
  have hpos (y : w.Completionˣ) (hy : 0 < Completion.extensionEmbeddingOfIsReal hw y) :
      infiniteArtinAt w y = 1 := by
    obtain ⟨r, hr⟩ := Completion.surjective_extensionEmbeddingOfIsReal hw
      (Real.sqrt (Completion.extensionEmbeddingOfIsReal hw y))
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Real.sqrt_eq_zero hy.le] at hr
      exact hy.ne' hr
    have hsq : Units.mk0 r hr0 ^ 2 = y := Units.ext <|
      (Completion.extensionEmbeddingOfIsReal hw).injective <| by
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hr, Real.sq_sqrt hy.le]
    rw [← hsq, map_pow, sq_eq_one_fieldAbsoluteGaloisGroupAbelianization w]
  refine ⟨fun hx ↦ ?_, hpos x⟩
  by_contra hneg
  -- If a negative element were killed, so would be every element: each is either positive or
  -- that element times a positive one.
  obtain ⟨y, hy⟩ := exists_infiniteArtinAt_ne_one_of_isReal w hw
  refine hy ?_
  have hx0 : Completion.extensionEmbeddingOfIsReal hw x < 0 :=
    lt_of_le_of_ne (not_lt.mp hneg) (map_ne_zero _ |>.mpr x.ne_zero)
  rcases (map_ne_zero (Completion.extensionEmbeddingOfIsReal hw) |>.mpr y.ne_zero).lt_or_gt
    with hyneg | hypos
  · have hq : 0 < Completion.extensionEmbeddingOfIsReal hw ↑(x⁻¹ * y) := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hx0) hyneg
    rw [← mul_inv_cancel_left x y, map_mul, hx, hpos _ hq, one_mul]
  · exact hpos y hypos

/-- *The real Artin map on roots of unity.* At a real place, a lift {lean}`σ` of
$`\operatorname{Art}_w(x)` acts on the {lean}`m`-th roots of unity through
{lean}`realCyclotomicSymbol m` at the image of {lean}`x` in $`\mathbb{R}`: trivially for $`x > 0`,
and by $`\zeta \mapsto \zeta^{-1}`, complex conjugation, for $`x < 0`. -/
theorem infiniteArtinAt_rootsOfUnity_of_isReal (m : ℕ) [NeZero m] (x : w.Completionˣ)
    (σ : Field.absoluteGaloisGroup w.Completion)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x)
    {z : AlgebraicClosure w.Completion} (hz : z ^ m = 1) :
    σ.toRingEquiv z = z ^ ((realCyclotomicSymbol m
      (Units.map (Completion.extensionEmbeddingOfIsReal hw).toMonoidHom x) : ZMod m).val) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rcases (map_ne_zero (Completion.extensionEmbeddingOfIsReal hw) |>.mpr x.ne_zero).lt_or_gt
    with hneg | hpos
  · have hσ1 : σ ≠ 1 := by
      rintro rfl
      rw [QuotientGroup.mk_one, eq_comm, infiniteArtinAt_eq_one_iff_of_isReal w hw] at hσ
      exact hσ.not_gt hneg
    rw [realCyclotomicSymbol_of_neg _ _ (by simpa using hneg), Units.val_neg, Units.val_one,
      ZMod.val_neg_one]
    -- `Field.absoluteGaloisGroup w.Completion` is by definition
    -- `Gal(AlgebraicClosure w.Completion/w.Completion)`, and `σ.toRingEquiv` applies `σ`.
    exact (fieldAbsoluteGaloisGroup_apply_eq_inv w hσ1 n.succ_ne_zero hz).trans
      (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hz])).symm
  · have hσ1 : σ = 1 := eq_one_of_mk_eq_one w
      (hσ.trans ((infiniteArtinAt_eq_one_iff_of_isReal w hw x).mpr hpos))
    rw [realCyclotomicSymbol_of_pos _ _ (by simpa using hpos), Units.val_one,
      ZMod.val_one_eq_one_mod]
    -- `σ.toRingEquiv` applies `σ`, so for `σ = 1` it is the identity.
    calc σ.toRingEquiv z = z := by subst hσ1; rfl
      _ = z ^ (1 % (n + 1)) := by
        rcases n with _ | n
        · simpa using hz
        · rw [Nat.one_mod_eq_one.mpr (by omega), pow_one]

/-- *The cyclotomic character of the real Artin symbol of a negative element.* At a real place, the
{lean}`p`-adic cyclotomic character of $`\operatorname{Art}_w(x)` is $`-1` for $`x < 0`: a lift of
the symbol inverts every root of unity. -/
theorem abelianizedLocalCyclotomicCharacter_infiniteArtinAt_eq_neg_one_of_neg (p : ℕ)
    [Fact p.Prime] {x : w.Completionˣ}
    (hx : Completion.extensionEmbeddingOfIsReal hw (x : w.Completion) < 0) :
    abelianizedLocalCyclotomicCharacter p w.Completion (infiniteArtinAt w x) = -1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : CharZero w.Completion := (Completion.extensionEmbedding w).charZero
  have : NeZero (p : w.Completion) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w x)
  rw [← hσ, abelianizedLocalCyclotomicCharacter_mk, localCyclotomicCharacter_apply]
  refine cyclotomicCharacter_eq_neg_one p fun n t ht ↦ ?_
  -- `σ` raises `t` to the power `(-1 : ZMod (p ^ n)).val`, which is `-1` modulo the order of `t`.
  rw [infiniteArtinAt_rootsOfUnity_of_isReal w hw (p ^ n) x σ hσ ht,
    realCyclotomicSymbol_of_neg _ _ (by simpa using hx), Units.val_neg, Units.val_one,
    ← pow_succ]
  refine orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one ht).trans ?_)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, ZMod.natCast_zmod_val, neg_add_cancel]

end Real

section Norm

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {L : Type} [Field L] [Algebra K L]

/-- *Norm functoriality at the archimedean places*, the analogue of
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap")}`TauCeti.ClassFieldTheory.artinMap_norm`:
for a place {lean}`w` of {lean}`L` over {lean}`v`, embedded by {lean}`iota`, the image in
$`G_{K_v}^{\mathrm{ab}}` of a lift of $`\operatorname{Art}_w(x)` is
$`\operatorname{Art}_v(N_{L_w/K_v}(x))`. For $`\mathbb{R}/\mathbb{R}` the norm is the identity, and
for $`\mathbb{C}/\mathbb{R}` and $`\mathbb{C}/\mathbb{C}` both sides are trivial, $`N(x) = |x|^2`
being positive in the first case. -/
theorem infiniteArtinAt_norm (w : InfinitePlace L) (v : InfinitePlace K) [w.LiesOver v]
    [Module.Finite v.Completion w.Completion]
    (iota : w.Completion →ₐ[v.Completion] SeparableClosure v.Completion) (x : w.Completionˣ)
    (τ : Field.absoluteGaloisGroup w.Completion)
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x) :
    (absoluteGaloisGroupExtend v.Completion w.Completion iota τ :
        Field.absoluteGaloisGroupAbelianization v.Completion) =
      infiniteArtinAt v
        (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion) x) := by
  rcases v.isReal_or_isComplex with hv | hv
  · rcases w.isReal_or_isComplex with hw | hw
    · -- `ℝ/ℝ`: the norm is the identity, so both sides are trivial for the same `x`.
      have hLHS : (absoluteGaloisGroupExtend v.Completion w.Completion iota τ :
          Field.absoluteGaloisGroupAbelianization v.Completion) = 1 ↔
            infiniteArtinAt w x = 1 := by
        rw [← hτ]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [injective_absoluteGaloisGroupExtend v.Completion w.Completion iota
            ((eq_one_of_mk_eq_one v h).trans (map_one _).symm), QuotientGroup.mk_one]
        · rw [eq_one_of_mk_eq_one w h, map_one, QuotientGroup.mk_one]
      have hRHS : infiniteArtinAt v (Units.map (Algebra.norm v.Completion :
          w.Completion →* v.Completion) x) = 1 ↔ infiniteArtinAt w x = 1 := by
        rw [infiniteArtinAt_eq_one_iff_of_isReal v hv, infiniteArtinAt_eq_one_iff_of_isReal w hw,
          Units.coe_map, Completion.extensionEmbeddingOfIsReal_norm_of_isReal hv hw]
      by_cases h1 : infiniteArtinAt w x = 1
      · rw [hLHS.mpr h1, hRHS.mpr h1]
      · exact eq_of_ne_one_fieldAbsoluteGaloisGroupAbelianization v
          (fun h ↦ h1 (hLHS.mp h)) (fun h ↦ h1 (hRHS.mp h))
    · -- `ℂ/ℝ`: `G_{K_w}` is trivial, and the norm `|x|²` is positive.
      have := subsingleton_fieldAbsoluteGaloisGroup_of_isComplex w hw
      have hram : w.IsRamified K := isRamified_iff.mpr ⟨hw, (LiesOver.comap_eq w v).symm ▸ hv⟩
      rw [Subsingleton.elim τ 1, map_one, QuotientGroup.mk_one, eq_comm,
        infiniteArtinAt_eq_one_iff_of_isReal v hv, Units.coe_map,
        Completion.extensionEmbeddingOfIsReal_norm_of_isRamified hram hv]
      exact Complex.normSq_pos.mpr ((map_ne_zero _).mpr x.ne_zero)
  · -- `ℂ/ℂ`: `G_{K_v}` is trivial.
    have := subsingleton_fieldAbsoluteGaloisGroup_of_isComplex v hv
    rw [infiniteArtinAt_eq_one_of_isComplex v hv,
      Subsingleton.elim (absoluteGaloisGroupExtend v.Completion w.Completion iota τ) 1,
      QuotientGroup.mk_one]

variable (p : ℕ) [Fact p.Prime]

/-- *The cyclotomic character of archimedean Artin symbols along a local norm*, the archimedean
analogue of
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Local.Cyclotomic")}`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_norm`.
For a place {lean}`w` of {lean}`L` over the infinite place {lean}`v` of {lean}`K` and
$`x \in L_w^x`, the {lean}`p`-adic cyclotomic character of $`\operatorname{Art}_w(x)` is that of
$`\operatorname{Art}_v(N_{L_w/K_v}(x))`. -/
theorem abelianizedLocalCyclotomicCharacter_infiniteArtinAt_norm (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] (x : w.Completionˣ) :
    abelianizedLocalCyclotomicCharacter p w.Completion (infiniteArtinAt w x) =
      abelianizedLocalCyclotomicCharacter p v.Completion
        (infiniteArtinAt v (Algebra.normUnits v.Completion x)) := by
  have : CharZero v.Completion := (Completion.extensionEmbedding v).charZero
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w x)
  let iota : w.Completion →ₐ[v.Completion] SeparableClosure v.Completion := IsSepClosed.lift
  have hx : Algebra.normUnits v.Completion x =
      Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion) x :=
    Units.ext (by simp)
  rw [← hτ, abelianizedLocalCyclotomicCharacter_mk, hx, ← infiniteArtinAt_norm w v iota x τ hτ,
    abelianizedLocalCyclotomicCharacter_mk, localCyclotomicCharacter_absoluteGaloisGroupExtend]

end Norm

end TauCeti.ClassFieldTheory
