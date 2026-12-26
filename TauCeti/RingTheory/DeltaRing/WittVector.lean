/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
public import TauCeti.RingTheory.WittVector.Units

import TauCeti.RingTheory.WittVector.AdicLift
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\delta`-structure on $`W(k)` for a perfect ring $`k`

A Frobenius lift on a ring in which $`p` is a nonzerodivisor determines the $`\delta`-structure
({name}`TauCeti.DeltaRing.ofFrobeniusLift`). On $`W(k)`, for a perfect ring $`k` of characteristic
$`p`, the Witt vector Frobenius is a Frobenius lift ({name}`WittVector.isFrobeniusLift_frobenius`)
and $`p` is a nonzerodivisor ({name}`WittVector.isRegular_natCast`); the resulting $`\delta`-ring is
perfect, since the Witt vector Frobenius is bijective. Comparing first Witt coordinates in
$`\varphi x = x^p + p \delta x`, where $`p y = V(F(y))` and the first coordinate of $`x^p` vanishes,
gives $`(\delta x)_0 = x_1`. So an element of $`W(k)` is distinguished as an element of a
$`\delta`-ring ($`\delta x` a unit) exactly when its first Witt coordinate is a unit, the notion
{name}`WittVector.IsDistinguished` used for Fontaine's map. As the first Witt coordinate is the
$`p`-th power of the first Teichmüller coordinate, $`x` is distinguished exactly when the
coefficient $`a_1` of its Teichmüller expansion $`x = \sum_i [a_i] p^i` is a unit (Bhatt and
Scholze, Lemma 2.33).

This $`\delta`-structure is the only one. Ring homomorphisms out of $`W(k)` into a $`p`-adically
separated ring are determined modulo $`p` ({name}`TauCeti.WittVector.eq_of_mk_comp_eq`), and every
Frobenius lift agrees modulo $`p` with the Witt vector Frobenius; so every Frobenius lift of $`W(k)`
is the Witt vector Frobenius, and a $`\delta`-structure on $`W(k)`, which $`p`-torsion-freeness
makes determined by its Frobenius lift, is the one above. Likewise every ring homomorphism from
$`W(k)` to a $`p`-torsion-free, $`p`-adically separated $`\delta`-ring intertwines the Frobenius
lifts, hence is a $`\delta`-map.

## Main declarations

* {forward}`TauCeti.instDeltaRingWittVector`: the $`\delta`-structure on $`W(k)` with Frobenius lift
  the Witt vector Frobenius.
* {forward}`TauCeti.frobenius_wittVector`, {forward}`TauCeti.isPerfect_wittVector`: its Frobenius
  lift is the Witt vector Frobenius, so it is perfect.
* {forward}`TauCeti.coeff_zero_delta_wittVector`: the zeroth Witt coordinate of $`\delta x` is the
  first Witt coordinate $`x_1` of $`x`.
* {forward}`TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`: the two notions of
  distinguished Witt vectors agree.
* {forward}`TauCeti.DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one`: $`x` is
  distinguished exactly when its first Teichmüller coordinate $`a_1` is a unit.
* {forward}`TauCeti.WittVector.eq_frobenius_of_isFrobeniusLift`,
  {forward}`TauCeti.frobenius_wittVector_eq`: every Frobenius lift of $`W(k)`, in particular the
  Frobenius of every $`\delta`-structure, is the Witt vector Frobenius.
* {forward}`TauCeti.instUniqueDeltaRingWittVector`: $`W(k)` has exactly one $`\delta`-structure.
* {forward}`TauCeti.isDeltaMap_of_wittVector`, {forward}`TauCeti.isDeltaMap_wittVector`: every ring
  homomorphism from $`W(k)` to a $`p`-torsion-free, $`p`-adically separated $`\delta`-ring, for
  instance $`W(k')` with $`k'` perfect, is a $`\delta`-map.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Example 3.3, Definition 2.26, Remark 2.27, Corollary 2.31 and Lemma 2.33.
* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Remark 3.11.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The $`\delta`-structure on $`W(k)` whose Frobenius lift is the Witt vector Frobenius. -/
noncomputable instance instDeltaRingWittVector : DeltaRing p (WittVector p k) :=
  ofFrobeniusLift WittVector.isRegular_natCast _
    (WittVector.isFrobeniusLift_frobenius p k)

/-- The Frobenius lift of $`W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector : frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_ofFrobeniusLift _ _ (WittVector.isFrobeniusLift_frobenius p k)

/-- $`W(k)` is a perfect $`\delta`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

/-- *The zeroth Witt coordinate of $`\delta x` is $`x_1`* in $`W(k)`, for a perfect ring {lean}`k`
of characteristic {lean}`p`: comparing first Witt coordinates in $`\varphi x = x^p + p \delta x`
gives $`x_1^p = (\delta x)_0^p`. -/
@[simp]
theorem coeff_zero_delta_wittVector (x : WittVector p k) :
    (delta p x).coeff 0 = x.coeff 1 := by
  -- `p δ x = V (F (δ x))`, so the first coordinate of `x ^ p + p δ x` is `0 + (δ x)₀ ^ p`
  have h := congrArg (WittVector.coeff · 1) (frobenius_apply (p := p) x)
  rw [frobenius_wittVector, mul_comm, ← WittVector.verschiebung_frobenius,
    WittVector.add_verschiebung_coeff_one, WittVector.pow_p_coeff_one_charP, zero_add,
    WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP] at h
  exact ((frobeniusEquiv k p).injective h).symm

/-- *The two notions of distinguished Witt vectors agree.* For a perfect ring {lean}`k` of
characteristic {lean}`p`, $`x \in W(k)` has $`\delta x` a unit exactly when its first Witt
coordinate is a unit, since $`(\delta x)_0 = x_1` and a Witt vector is a unit exactly when its
zeroth coordinate is. -/
theorem DeltaRing.isDistinguished_iff_isDistinguished_wittVector (x : WittVector p k) :
    IsDistinguished p x ↔ x.IsDistinguished := by
  rw [isDistinguished_iff, WittVector.isUnit_iff_isUnit_coeff_zero, coeff_zero_delta_wittVector,
    WittVector.isDistinguished_iff]

/-- *Distinguished elements of $`W(k)` via the Teichmüller expansion* (Bhatt and Scholze, Lemma
2.33): for a perfect ring {lean}`k` of characteristic {lean}`p`, $`x = \sum_i [a_i] p^i` in $`W(k)`
is distinguished exactly when $`a_1` is a unit, since $`x_1 = a_1^p`. -/
theorem DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one (x : WittVector p k) :
    IsDistinguished p x ↔ IsUnit (x.teichmullerCoeff 1) := by
  rw [isDistinguished_iff_isDistinguished_wittVector, WittVector.isDistinguished_iff,
    ← WittVector.teichmullerCoeff_pow, pow_one, isUnit_pow_iff (Fact.out : p.Prime).ne_zero]

/-- *Every Frobenius lift of $`W(k)` is the Witt vector Frobenius*, for a perfect ring {lean}`k` of
characteristic {lean}`p`. -/
theorem WittVector.eq_frobenius_of_isFrobeniusLift {φ : WittVector p k →+* WittVector p k}
    (hφ : IsFrobeniusLift p φ) : φ = WittVector.frobenius :=
  WittVector.eq_of_mk_comp_eq (Ideal.mem_span_singleton_self _) <| RingHom.ext fun x ↦
    Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 <| by
      simpa using
        dvd_sub (hφ.dvd_sub_pow x) ((WittVector.isFrobeniusLift_frobenius p k).dvd_sub_pow x)

/-- The Frobenius lift of any $`\delta`-structure on $`W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector_eq (d : DeltaRing p (WittVector p k)) :
    @frobenius p _ _ _ d = WittVector.frobenius :=
  WittVector.eq_frobenius_of_isFrobeniusLift (@isFrobeniusLift_frobenius p _ _ _ d)

/-- *$`W(k)` has exactly one $`\delta`-structure* for a perfect ring {lean}`k` of characteristic
{lean}`p` (Bhatt and Scholze, Corollary 2.31). -/
instance instUniqueDeltaRingWittVector : Unique (DeltaRing p (WittVector p k)) where
  default := instDeltaRingWittVector
  uniq d := ext_of_frobenius WittVector.isRegular_natCast fun x ↦ by
    rw [frobenius_wittVector_eq d, ← frobenius_wittVector (p := p)]

/-- *Every ring homomorphism out of $`W(k)` is a $`\delta`-map*, into a $`\delta`-ring {lean}`B` in
which {lean}`p` is a nonzerodivisor and which is {lean}`p`-adically separated. -/
theorem isDeltaMap_of_wittVector {B : Type*} [CommRing B] [DeltaRing p B]
    [IsHausdorff (Ideal.span {(p : B)}) B] (hB : IsRegular (p : B))
    (f : WittVector p k →+* B) : IsDeltaMap p f := by
  refine (isDeltaMap_iff_comp_frobenius hB f).2 <|
    WittVector.eq_of_mk_comp_eq (Ideal.mem_span_singleton_self _) <| RingHom.ext fun x ↦
      Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 ?_
  -- both sides are congruent to `f x ^ p` modulo `p`
  have h₁ := map_dvd f (natCast_dvd_frobenius_sub_pow (p := p) x)
  have h₂ := natCast_dvd_frobenius_sub_pow (p := p) (f x)
  rw [map_natCast, map_sub, map_pow] at h₁
  simpa using dvd_sub h₁ h₂

/-- *Every ring homomorphism $`W(k) \to W(k')` is a $`\delta`-map*, for perfect rings {lean}`k`,
{lean}`k'` of characteristic {lean}`p`. -/
theorem isDeltaMap_wittVector {k' : Type*} [CommRing k'] [CharP k' p] [PerfectRing k' p]
    (f : WittVector p k →+* WittVector p k') : IsDeltaMap p f :=
  isDeltaMap_of_wittVector WittVector.isRegular_natCast f

end TauCeti
