/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.WedgeCircles
public import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the classifying space of $`\mathbb{Z}[1/m]`

For a nonzero integer $`m`, let $`L` be a localization $`\mathbb{Z}[1/m]` of $`\mathbb{Z}` away from
$`m` ({name}`IsLocalization.Away` of $`m` and $`L`), such as
{forward_lean}`Localization.Away (m : ℤ)` or its lift to any universe. Its additive group is the
directed union of its infinite cyclic subgroups $`m^{-r} \mathbb{Z}`. Each of these is a free group,
whose group homology with trivial coefficients vanishes in degrees $`n \ge 2`
({name}`TauCeti.isZero_groupHomology_freeGroup`). Every class of a directed union of subgroups comes
from a member, so its homology vanishes if it vanishes on each member
({name}`TauCeti.groupHomology.isZero_groupHomology_of_directed`); for directed unions of infinite
cyclic subgroups this is {name}`TauCeti.isZero_groupHomology_of_directed_zpowers`. Hence

* $`H_n(\mathbb{Z}[1/m], k) = 0` for $`n \ge 2` and every commutative ring $`k`
  ({forward}`TauCeti.isZero_groupHomology_localizationAway`);
* $`H_1(\mathbb{Z}[1/m], k) = \mathbb{Z}[1/m] \otimes k` vanishes when $`m = 0` in $`k`, since
  $`\mathbb{Z}[1/m]` is $`m`-divisible
  ({forward}`TauCeti.isZero_groupHomology_one_localizationAway`, an instance of
  {name}`TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq`).

Through the identification of the singular homology of Milnor's classifying space $`BG` with the
group homology of $`G`, the classifying space $`K(\mathbb{Z}[1/m], 1)` has the homology of a point
with coefficients in any ring $`k` in which $`m = 0`
({forward}`TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`). For $`m = 2` and
$`k = \mathbb{F}_2` this is the mod-two acyclicity of $`K(\mathbb{Z}[1/2], 1)`, the basic case of
the vanishing of the reduced mod-two homology of $`K(A, 1)` for every uniquely two-divisible abelian
group $`A`.

## Main results

* {forward}`TauCeti.isZero_groupHomology_localizationAway`: $`H_n(\mathbb{Z}[1/m], k) = 0` for
  $`n \ge 2`.
* {forward}`TauCeti.isZero_groupHomology_one_localizationAway`: $`H_1(\mathbb{Z}[1/m], k) = 0` when
  $`m = 0` in $`k`.
* {forward}`TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`: the classifying
  space of $`\mathbb{Z}[1/m]` has no homology in positive degrees with coefficients in which
  $`m = 0`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Proposition 5.3.
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953).
-/

public section

open CategoryTheory Limits groupHomology

universe u

namespace TauCeti

variable (k : Type u) [CommRing k]

section LocalizationAway

open IsLocalization.Away

variable {m : ℤ} {L : Type u} [CommRing L] [Algebra ℤ L] [IsLocalization.Away m L]

variable (L m) in
/-- The generator $`m^{-r}` of the subgroup $`m^{-r} \mathbb{Z}` of $`\mathbb{Z}[1/m]`, in
multiplicative notation. -/
private noncomputable abbrev invPowGen (r : ℕ) : Multiplicative L :=
  Multiplicative.ofAdd (invSelf (S := L) m ^ r)

/-- The {lean}`a`-th power of the generator $`m^{-r}` is $`a m^{-r}`, in additive notation. -/
private theorem toAdd_invPowGen_zpow (r : ℕ) (a : ℤ) :
    (invPowGen m L r ^ a).toAdd = algebraMap ℤ L a * invSelf (S := L) m ^ r := by
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, eq_intCast]

private theorem invPowGen_mem_zpowers_succ (r : ℕ) :
    invPowGen m L r ∈ Subgroup.zpowers (invPowGen m L (r + 1)) := by
  refine Subgroup.mem_zpowers_iff.2 ⟨m, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_invPowGen_zpow, toAdd_ofAdd]
  linear_combination invSelf (S := L) m ^ r * mul_invSelf (S := L) m

private theorem directed_zpowers_invPowGen :
    Directed (· ≤ ·) fun r ↦ Subgroup.zpowers (invPowGen m L r) :=
  Monotone.directed_le <| monotone_nat_of_le_succ fun r ↦
    Subgroup.zpowers_le.2 (invPowGen_mem_zpowers_succ r)

private theorem iSup_zpowers_invPowGen : ⨆ r, Subgroup.zpowers (invPowGen m L r) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ (Subgroup.mem_iSup_of_directed directed_zpowers_invPowGen).2 ?_
  -- every element of `ℤ[1/m]` is `a / mʳ` for some integer `a` and some `r`
  obtain ⟨r, a, h⟩ := surj m y.toAdd
  refine ⟨r, Subgroup.mem_zpowers_iff.2 ⟨a, Multiplicative.toAdd.injective ?_⟩⟩
  have hr : (algebraMap ℤ L m * invSelf (S := L) m) ^ r = 1 := by
    rw [mul_invSelf, one_pow]
  rw [toAdd_invPowGen_zpow]
  linear_combination -(invSelf (S := L) m ^ r) * h + y.toAdd * hr

private theorem not_isOfFinOrder_invPowGen (hm : m ≠ 0) (r : ℕ) :
    ¬IsOfFinOrder (invPowGen m L r) := by
  intro h
  obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  replace hn1 := congrArg Multiplicative.toAdd hn1
  rw [toAdd_invPowGen_zpow, toAdd_one] at hn1
  -- clearing the denominator `mʳ`, the integer `n` vanishes in `ℤ[1/m]`
  have hr : (algebraMap ℤ L m * invSelf (S := L) m) ^ r = 1 := by
    rw [mul_invSelf, one_pow]
  have hn0 : algebraMap ℤ L n = 0 := by
    linear_combination algebraMap ℤ L m ^ r * hn1 - algebraMap ℤ L n * hr
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers m) _ n).1 hn0
  exact hn ((mul_eq_zero.1 hc).resolve_left (pow_ne_zero _ hm))

variable (L)

/-- *The homology of $`\mathbb{Z}[1/m]` in degrees at least two.* For a nonzero integer {lean}`m`,
the group homology of the additive group of a localization $`L = \mathbb{Z}[1/m]` with trivial
coefficients vanishes in degrees $`n \ge 2`. -/
theorem isZero_groupHomology_localizationAway (hm : m ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupHomology (Rep.trivial k (Multiplicative L) k) n) :=
  isZero_groupHomology_of_directed_zpowers k (not_isOfFinOrder_invPowGen hm)
    directed_zpowers_invPowGen iSup_zpowers_invPowGen hn

/-- *The first homology of $`\mathbb{Z}[1/m]`.* If $`m = 0` in {lean}`k`, the first group homology
of the additive group of a localization $`L = \mathbb{Z}[1/m]` with trivial coefficients {lean}`k`
vanishes: it is $`L \otimes k`, and {lean}`L` is divisible by {lean}`m`. -/
theorem isZero_groupHomology_one_localizationAway (hmk : (m : k) = 0) :
    IsZero (groupHomology (Rep.trivial k (Multiplicative L) k) 1) :=
  TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq _ m
    (fun g ↦ ⟨Multiplicative.ofAdd (invSelf (S := L) m * g.toAdd),
      Multiplicative.toAdd.injective <| by
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ L)]
      linear_combination g.toAdd * mul_invSelf (S := L) m⟩)
    fun c ↦ by rw [zsmul_eq_mul, hmk, zero_mul]

/-- *The classifying space of $`\mathbb{Z}[1/m]` is acyclic modulo {lean}`m`.* For a nonzero integer
{lean}`m` and a commutative ring {lean}`k` in which $`m = 0`, the singular homology of the
classifying space of the additive group of a localization $`L = \mathbb{Z}[1/m]` with coefficients
in {lean}`k` vanishes in every positive degree. For $`m = 2` and {forward_lean}`k = ZMod 2`, the
space $`K(\mathbb{Z}[1/2], 1)` has the mod-two homology of a point. -/
theorem isZero_classifyingSpace_singularHomology_localizationAway (hm : m ≠ 0)
    (hmk : (m : k) = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (((singularChains k).obj
      (TopCat.of (classifyingSpace (Multiplicative L)))).homology n) := by
  refine IsZero.of_iso ?_ (classifyingSpaceSingularHomologyIsoGroupHomology k _ n)
  obtain rfl | hn := hn.eq_or_lt
  · exact isZero_groupHomology_one_localizationAway k L hmk
  · exact isZero_groupHomology_localizationAway k L hm hn

end LocalizationAway

end TauCeti
