/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ReflectionBond
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

import TauCeti.LinearAlgebra.RootSystem.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Bonds of covers in the parabolic quotient $`W / W_\lambda`

Let $`\lambda` be a dominant weight for a base $`b` of a finite crystallographic reduced root
system. The orbit $`W \lambda` is the parabolic quotient $`W / W_\lambda`, modelled by the minimal
coset representatives of the standard parabolic subgroup $`W_\lambda` (see
{name}`TauCeti.existsUnique_isMinimalCosetRep_smul_eq`). This file attaches to each cover
$`y \lessdot x` of the Bruhat order of this quotient its *positive root label* and its *bond*:

* there is a unique positive root $`\beta` with $`y \lambda = s_\beta(x \lambda)`;
* the bond
  $`b_\lambda(x, y) = -\langle x \lambda, \beta^\vee \rangle = \langle y \lambda, \beta^\vee \rangle`
  is strictly positive;
* if $`\lambda` is integral, that is $`\langle \lambda, \alpha_i^\vee \rangle \in \mathbb{Z}` for
  every simple root $`\alpha_i`, the bond is a positive integer.

Existence of the label is the Coxeter-group statement that a cover in $`W / W_J` is the projection
of a Bruhat edge $`t x < x` ({name}`CoxeterSystem.MinimalCosetRepCovBy.exists_isReflection`),
together with the identification of the reflections of the Weyl group with the root reflections.
Uniqueness holds because two reflections moving a weight to the same point have proportional roots,
and the root system is reduced ({name}`TauCeti.eq_of_isPos_of_reflection_eq`). Positivity is the
reflection test on minimal coset representatives
({name}`TauCeti.bruhatLE_and_ne_iff_coroot'_neg_of_isMinimalCosetRep`).

The bond depends only on the two orbit weights, so it is the value of
{name}`RootPairing.reflectionBond` (defined in
{module}`TauCeti.LinearAlgebra.RootSystem.ReflectionBond` for any two weights $`x` and
$`y = s_{\beta} x` related by a reflection in a positive root) on $`x \lambda` and $`y \lambda`. The
bonds along a saturated chain of $`W / W_\lambda` are the integers that the description of
Lakshmibai–Seshadri paths by $`a`-chains tests for divisibility by the denominator of $`a`.

## Main results

* {forward}`TauCeti.existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy`: *a cover of
  $`W / W_\lambda` has a unique positive root label*;
  {forward}`TauCeti.smul_ne_smul_of_minimalCosetRepCovBy` says its two orbit weights are distinct.
* {forward}`TauCeti.reflectionBond_pos` and
  {forward}`TauCeti.reflectionBond_pos_of_minimalCosetRepCovBy`: *the bond of a cover is strictly
  positive*.
* {forward}`TauCeti.exists_nat_reflectionBond_eq_of_minimalCosetRepCovBy`: *the bond of a cover is a
  positive integer* when $`\lambda` is integral.
* {forward}`TauCeti.exists_mul_sub_eq_intCast_of_minimalCosetRepCovBy`: for a root datum, if $`a`
  times the bond of a cover $`y \lessdot x` is an integer, then so is
  $`a (f(x \lambda) - f(y \lambda))` for every integral linear form $`f`.
* {forward}`TauCeti.minimalCosetRepCovBy_one_simple_of_coroot'_ne_zero` and
  {forward}`TauCeti.reflectionBond_simple_smul_one_smul`: a simple reflection $`s_i` off the walls
  through $`\lambda` covers the identity, with bond $`\langle \lambda, \alpha_i^\vee \rangle`.
* {forward}`TauCeti.reflectionBond_smul_simple_mul_smul`: the bond of $`x \lambda` and
  $`s_i x \lambda` is $`-\langle x \lambda, \alpha_i^\vee \rangle`.
* {forward}`TauCeti.natAbs_reflectionBond_mul_smul_mul_smul`: left multiplication by a Weyl group
  element preserves the bond of a cover, up to sign.
* {forward}`TauCeti.reflectionBond_simple_mul_smul_smul` and
  {forward}`TauCeti.reflectionBond_simple_mul_smul_simple_mul_smul`: the bond of $`s_i u` and $`u`
  is $`\langle u \lambda, \alpha_i^\vee \rangle`, and $`s_i` preserves the bond of a cover
  $`y \lessdot x` unless $`y \lambda = (s_i x) \lambda`.
* {forward}`TauCeti.reflectionBond_smul_add`: translating $`\lambda` by a weight killed by the
  simple coroots does not change the bonds between its orbit weights.

## References

* R. Chirivì, X. Fang and P. Littelmann, _LS algebras, valuations and Schubert varieties_,
  arXiv:2203.12992, Definition 2.1.
* P. Littelmann, _Paths and root operators in representation theory_, Ann. of Math. 142 (1995),
  499--525, Section 4.
* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Section 2.5.
-/

public section

universe u v w x

namespace TauCeti

open RootPairing

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}

section

variable [CommRing R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : _root_.RootPairing ι R M N} {b : P.Base}

/-! ### Translating by a weight on every wall -/

/-- *Bonds between orbit weights do not change under translation by a weight on every wall.* If
every simple coroot kills {lean}`χ`, as for a central weight, then {lean}`χ` is fixed by the Weyl
group, so $`x (\lambda + \chi) = x \lambda + \chi`, and the bond of $`x \lambda + \chi` and
$`y \lambda + \chi` is that of $`x \lambda` and $`y \lambda`.
-/
theorem reflectionBond_smul_add [IsDomain R] [P.IsReduced]
    {χ : M} (hχ : ∀ i ∈ b.support, P.coroot' i χ = 0) (lam : M) (x y : P.weylGroup) :
    P.reflectionBond b (x • (lam + χ)) (y • (lam + χ)) =
      P.reflectionBond b (x • lam) (y • lam) := by
  rw [smul_add, smul_add, smul_eq_self_of_forall_coroot'_eq_zero b hχ,
    smul_eq_self_of_forall_coroot'_eq_zero b hχ,
    reflectionBond_add_add (coroot'_eq_zero_of_forall_mem_support P b hχ)]

/-! ### Bonds of covers -/

/-- *A cover of $`W / W_\lambda` has a positive root label* $`\beta` with
$`y \lambda = s_\beta(x \lambda)` (without assuming $`\lambda` is dominant or {lean}`R` is ordered).
-/
theorem exists_isPos_reflection_smul_eq_of_minimalCosetRepCovBy [IsDomain R] [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] {lam : M} {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    ∃ β, b.IsPos β ∧ P.reflection β (x • lam) = y • lam := by
  obtain ⟨t, ⟨w, i, rfl⟩, -, hmem⟩ := h.exists_isReflection
  have hstab := MulAction.mem_stabilizer_iff.mp
    (P.parabolic_wallIndices_le_stabilizer b lam hmem)
  rw [mul_smul, inv_smul_eq_iff, mul_smul, weylCoxeterSystem_simple,
    ← RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj,
    RootPairing.weylGroup.ofIdx_smul, Equiv.reflection_smul] at hstab
  let := P.indexNeg
  rcases Base.IsPos.or_neg b (P.weylGroupToPerm w i) with hj | hj
  · exact ⟨_, hj, hstab⟩
  · refine ⟨_, hj, ?_⟩
    rw [← hstab, reflection_indexNeg_neg]

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  {lam : M}

/-- The two orbit weights of a cover $`y \lessdot x` of $`W / W_\lambda` are distinct: distinct
minimal coset representatives move $`\lambda` to distinct points. -/
theorem smul_ne_smul_of_minimalCosetRepCovBy (hlam : lam ∈ dominantChamber P b)
    {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    y • lam ≠ x • lam := by
  have := P.flip_isReduced
  exact fun heq ↦ h.ne <|
    eq_of_isMinimalCosetRep_of_smul_eq hlam h.isMinimalCosetRep_left h.isMinimalCosetRep_right heq

/-- *A cover of $`W / W_\lambda` has a unique positive root label.* If {lean}`y` is covered by
{lean}`x` in the Bruhat order of the minimal coset representatives of the stabilizer of the dominant
weight $`\lambda`, there is exactly one positive root $`\beta` with
$`y \lambda = s_\beta(x \lambda)`. -/
theorem existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy
    (hlam : lam ∈ dominantChamber P b) {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    ∃! β, b.IsPos β ∧ P.reflection β (x • lam) = y • lam := by
  have := P.flip_isReduced
  have hne := smul_ne_smul_of_minimalCosetRepCovBy hlam h
  obtain ⟨β, hβ, hβx⟩ := exists_isPos_reflection_smul_eq_of_minimalCosetRepCovBy h
  exact ⟨β, ⟨hβ, hβx⟩, fun γ ⟨hγ, hγx⟩ ↦
    (eq_of_isPos_of_reflection_eq hβ hγ (hβx.trans hγx.symm) (by rwa [hβx])).symm⟩

/-- *The bond of two comparable cosets is strictly positive.* Let $`y < x` be minimal coset
representatives of the stabilizer of the dominant weight $`\lambda` with
$`y \lambda = s_\beta(x \lambda)` for a positive root {lean}`β`. Then
$`b_\lambda(x, y) = -\langle x \lambda, \beta^\vee \rangle > 0`. -/
theorem reflectionBond_pos (hlam : lam ∈ dominantChamber P b) {x y : P.weylGroup}
    (hx : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) x)
    (hy : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) y)
    (hyx : (weylCoxeterSystem P b).BruhatLE y x) (hne : y ≠ x) {β : ι} (hβ : b.IsPos β)
    (h : P.reflection β (x • lam) = y • lam) :
    0 < P.reflectionBond b (x • lam) (y • lam) := by
  have := P.flip_isReduced
  have hne' : y • lam ≠ x • lam := fun heq ↦ hne (eq_of_isMinimalCosetRep_of_smul_eq hlam hy hx heq)
  rw [reflectionBond_eq_neg_coroot' hβ h hne', neg_pos]
  refine (bruhatLE_and_ne_iff_coroot'_neg_of_isMinimalCosetRep hlam hx hy ?_ hβ).mp ⟨hyx, hne⟩
  rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, Equiv.reflection_smul, h]

/-- *The bond of a cover of $`W / W_\lambda` is strictly positive.* -/
theorem reflectionBond_pos_of_minimalCosetRepCovBy (hlam : lam ∈ dominantChamber P b)
    {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    0 < P.reflectionBond b (x • lam) (y • lam) := by
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam h
  exact reflectionBond_pos hlam h.isMinimalCosetRep_right h.isMinimalCosetRep_left h.bruhatLE h.ne
    hβ hβx

/-- *The bond of a cover of $`W / W_\lambda` is a positive integer* when the dominant weight
$`\lambda` is integral, that is when every simple coroot takes an integer value on $`\lambda`. -/
theorem exists_nat_reflectionBond_eq_of_minimalCosetRepCovBy (hlam : lam ∈ dominantChamber P b)
    (hint : ∀ i ∈ b.support, ∃ z : ℤ, P.coroot' i lam = z) {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    ∃ n : ℕ, 0 < n ∧ P.reflectionBond b (x • lam) (y • lam) = n := by
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam h
  have hne := smul_ne_smul_of_minimalCosetRepCovBy hlam h
  have hpos := reflectionBond_pos_of_minimalCosetRepCovBy hlam h
  -- `⟨y λ, β^∨⟩ = ⟨λ, (y⁻¹ β)^∨⟩` is an integer.
  obtain ⟨z, hz⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b hint
    (P.weylGroupToPerm y⁻¹ β)
  have hc := coroot'_weylGroupToPerm_smul P y⁻¹ β (y • lam)
  rw [inv_smul_smul] at hc
  rw [hc] at hz
  rw [reflectionBond_eq_coroot' hβ hβx hne, hz] at hpos ⊢
  have hz0 : 0 < z := Int.cast_pos.mp hpos
  exact ⟨z.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0.le]⟩

/-- *A simple reflection off the walls through $`\lambda` covers the identity in $`W / W_\lambda`*:
if $`\langle \lambda, \alpha_i^\vee \rangle \ne 0`, then {forward_lean}`1 ⋖ sᵢ`. -/
theorem minimalCosetRepCovBy_one_simple_of_coroot'_ne_zero {i : b.support}
    (hi : P.coroot' i lam ≠ 0) :
    (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) 1
      ((weylCoxeterSystem P b).simple i) := by
  refine (weylCoxeterSystem P b).minimalCosetRepCovBy_one_simple fun hmem ↦ hi ?_
  -- The walls through `λ` generate a subgroup of its stabilizer.
  have hle : (weylCoxeterSystem P b).parabolic (P.wallIndices b lam) ≤
      MulAction.stabilizer P.weylGroup lam :=
    (CoxeterSystem.parabolic_le_iff _).mpr fun j hj ↦ by
      rw [MulAction.mem_stabilizer_iff, weylCoxeterSystem_simple]
      exact ofIdx_smul_eq_self_of_coroot'_eq_zero (mem_wallIndices.mp hj)
  have hfix := MulAction.mem_stabilizer_iff.mp (hle hmem)
  rw [weylCoxeterSystem_simple, weylGroup.ofIdx_smul, Equiv.reflection_smul] at hfix
  have h := coroot'_reflection_self P i lam
  rw [hfix] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- *The bond of $`x \lambda` and $`s_i x \lambda` is $`-\langle x \lambda, \alpha_i^\vee \rangle`*,
for a simple root $`\alpha_i`. When $`s_i` is a left descent of the minimal coset representative
{lean}`x`, this is the bond of the cover $`s_i x \lessdot x` of $`W / W_\lambda`. -/
theorem reflectionBond_smul_simple_mul_smul (i : b.support) (x : P.weylGroup) :
    P.reflectionBond b (x • lam) (((weylCoxeterSystem P b).simple i * x) • lam) =
      -P.coroot' i (x • lam) := by
  rw [simple_mul_smul_eq_reflection]
  exact reflectionBond_reflection (b.isPos_of_mem_support i.property) _

/-- *The bond of $`s_i \lambda` and $`\lambda` is $`\langle \lambda, \alpha_i^\vee \rangle`*, for a
simple root $`\alpha_i`. When $`\langle \lambda, \alpha_i^\vee \rangle \ne 0` this is the bond of
the cover {forward_lean}`1 ⋖ sᵢ` of $`W / W_\lambda`; otherwise $`s_i \lambda = \lambda` and both
sides vanish. -/
theorem reflectionBond_simple_smul_one_smul (i : b.support) :
    P.reflectionBond b ((weylCoxeterSystem P b).simple i • lam) ((1 : P.weylGroup) • lam) =
      P.coroot' i lam := by
  have h := reflectionBond_smul_simple_mul_smul (lam := lam) i ((weylCoxeterSystem P b).simple i)
  rw [CoxeterSystem.simple_mul_simple_self] at h
  rw [h, weylCoxeterSystem_simple, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    coroot'_reflection_self, neg_neg]

/-- *The bond of $`(s_i u) \lambda` and $`u \lambda` is
$`\langle u \lambda, \alpha_i^\vee \rangle`*, for a simple root $`\alpha_i` and every {lean}`u` in
the Weyl group. When $`\langle u \lambda, \alpha_i^\vee \rangle > 0` this is the bond of the cover
$`u \lessdot s_i u` of $`W / W_\lambda`
({name}`TauCeti.minimalCosetRepCovBy_simple_mul_of_coroot'_pos`); when it vanishes, both sides
vanish. -/
theorem reflectionBond_simple_mul_smul_smul (i : b.support) (u : P.weylGroup) :
    P.reflectionBond b (((weylCoxeterSystem P b).simple i * u) • lam) (u • lam) =
      P.coroot' i (u • lam) := by
  simpa only [mul_smul, one_smul] using reflectionBond_simple_smul_one_smul (lam := u • lam) i

/-- *A simple reflection preserves the bond of a cover it does not reverse.* If $`y \lessdot x` in
$`W / W_\lambda` and $`y \lambda \ne (s_i x) \lambda`, then the bond of $`(s_i x) \lambda` and
$`(s_i y) \lambda` is the bond $`b_\lambda(x, y)`. -/
theorem reflectionBond_simple_mul_smul_simple_mul_smul (hlam : lam ∈ dominantChamber P b)
    {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) {i : b.support}
    (hne : y • lam ≠ ((weylCoxeterSystem P b).simple i * x) • lam) :
    P.reflectionBond b (((weylCoxeterSystem P b).simple i * x) • lam)
        (((weylCoxeterSystem P b).simple i * y) • lam) =
      P.reflectionBond b (x • lam) (y • lam) := by
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam h
  have hxy := smul_ne_smul_of_minimalCosetRepCovBy hlam h
  -- The positive root label `β` of the cover is not `αᵢ`, so `sᵢ β` is positive.
  have hβi : β ≠ i := by
    rintro rfl
    exact hne (by rw [simple_mul_smul_eq_reflection, hβx])
  -- `(sᵢ y) λ` is the reflection of `(sᵢ x) λ` in the positive root `sᵢ β`.
  have hγ : P.reflection (P.reflectionPerm i β) (P.reflection i (x • lam)) =
      P.reflection i (y • lam) := by
    rw [reflection_reflectionPerm, mul_apply_eq_comp, mul_apply_eq_comp,
      reflection_same, hβx]
  have hne' : P.reflection i (y • lam) ≠ P.reflection i (x • lam) :=
    fun h' ↦ hxy ((P.reflection i).injective h')
  rw [simple_mul_smul_eq_reflection, simple_mul_smul_eq_reflection,
    reflectionBond_eq_coroot' (hβ.reflectionPerm i.property hβi) hγ hne', ← coroot'_reflection,
    reflection_same, reflectionBond_eq_coroot' hβ hβx hxy]

end

/-! ### Covers of a root datum -/

variable [AddCommGroup M] [AddCommGroup N] {P : _root_.RootPairing ι ℤ M N} {b : P.Base}
  [Finite ι] [P.IsReduced] {lam : M} {a : ℚ}

/-- *A cover with {lean}`a`-integral bond changes integral pairings by {lean}`a`-integral amounts.*
If $`y \lessdot x` is a cover of $`W / W_\lambda` and {lean}`a` times its bond is an integer, then
$`a (f(x \lambda) - f(y \lambda))` is an integer for every integral linear form {lean}`f` on the
weight lattice. Indeed $`x \lambda - y \lambda = -b_\lambda(x, y) \beta` for the positive root label
$`\beta` of the cover. -/
theorem exists_mul_sub_eq_intCast_of_minimalCosetRepCovBy (hlam : lam ∈ dominantChamber P b)
    {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x)
    (ha : ∃ z : ℤ, a * P.reflectionBond b (x • lam) (y • lam) = z) (f : Module.Dual ℤ M) :
    ∃ z : ℤ, a * (f (x • lam) - f (y • lam) : ℤ) = z := by
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam h
  obtain ⟨z, hz⟩ := ha
  obtain ⟨k, hk⟩ := reflectionBond_dvd_sub hβ hβx f
  refine ⟨z * k, ?_⟩
  rw [hk]
  push_cast
  rw [← mul_assoc, hz]

/-- *Left multiplication preserves the bonds of covers.* If $`y \lessdot x` is a cover of
$`W / W_\lambda`, then for every element {lean}`w` of the Weyl group the bond of $`(w x) \lambda`
and $`(w y) \lambda` has the same absolute value as the bond $`b_\lambda(x, y)`. When
$`w y \lessdot w x` is again a cover, both bonds are positive and so they are equal. -/
theorem natAbs_reflectionBond_mul_smul_mul_smul (hlam : lam ∈ dominantChamber P b)
    {x y : P.weylGroup}
    (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x)
    (w : P.weylGroup) :
    (P.reflectionBond b ((w * x) • lam) ((w * y) • lam)).natAbs =
      (P.reflectionBond b (x • lam) (y • lam)).natAbs := by
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam h
  rw [mul_smul, mul_smul, ← Int.natAbs_abs, abs_reflectionBond_smul_smul hβ hβx
    (smul_ne_smul_of_minimalCosetRepCovBy hlam h) w, Int.natAbs_abs]

end TauCeti
