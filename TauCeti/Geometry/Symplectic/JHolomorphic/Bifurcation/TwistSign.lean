/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Point
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# Bifurcations of tori in terms of their twisted determinant signs

In Taubes's count of embedded pseudoholomorphic curves, a square-zero torus $`C` with
$`\Lambda = H_1(C; \mathbb{Z})` carries a determinant sign $`t \chi` for its normal operator twisted
by each sign character $`\chi : \Lambda \to \mathbb{Z}/2`, and it is weighted by the local series
$`f_{\sigma, i}` of the label $`(\sigma, i) = (t(0), i)` with $`i` the {name}`TauCeti.twistIndex` of
$`t`: its weight in multiplicity $`n` is {name}`TauCeti.torusWeight` applied to {name}`decide`
$`(t(0) = 1)`, to {name}`TauCeti.twistLabel` of $`h` and $`t`, and to $`n`. Along a generic path of
almost complex structures, the bifurcations of tori are the changes of one of these signs. This file
states the invariance of the weighted count under such changes directly in terms of the signs, for
the count without points ({name}`TauCeti.configurationCount`) and through points
({name}`TauCeti.pointConfigurationCount`), deriving the label changes that
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Basic` and
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Point` take as hypotheses.

* *Birth and death of tori.* The untwisted sign $`t(0)` changes: two tori of the same class whose
  signs differ only at the trivial sign character have the same twist index and opposite
  untwisted signs, so they cancel in every multiplicity
  ({forward}`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`,
  {forward}`TauCeti.pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero`).
* *Period doubling.* The sign $`t \kappa` of a nonzero sign character $`\kappa` changes, while a
  torus in twice the class, near the double cover of $`C` defined by $`\kappa`, appears on one side.
  If that torus carries the signs $`\operatorname{coverTwistSign}(\ker \kappa, t)` of this double
  cover, computed from the signs $`t` of $`C` on the other side, then replacing $`C` by the torus
  with the changed sign together with the new torus does not change the count, whether $`t \kappa`
  goes from $`+` to $`-` or from $`-` to $`+`
  ({forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`,
  {forward}`TauCeti.pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`).
  The identity of local series behind this is
  {name}`TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`, which compares the labels in all
  multiplicities. Equivalently, by {name}`TauCeti.coverTwistSign_ker_update`, the new torus carries
  the signs of the double cover of the torus beside it, with the untwisted sign reversed.
* *Below the double cover.* When the area cutoff is less than the area of the double cover of $`C`,
  a change of a twisted sign $`t \kappa` does not change the count, with no torus in twice the
  class. Since $`\kappa \ne 0`, the change leaves the untwisted sign $`t(0)` unchanged
  ({name}`Function.update_of_ne`), so this is
  {name}`TauCeti.configurationCount_insert_eq_insert_of_area_lt_two_mul` and
  {name}`TauCeti.pointConfigurationCount_insert_eq_insert_of_area_lt_two_mul` applied to the labels
  $`\operatorname{twistLabel}(h, t)` and
  $`\operatorname{twistLabel}(h, \operatorname{update}(t, \kappa, a))`.

The signs, the classes and compatibility of the candidates, and the description of a bifurcation as
the replacement of one cluster of tori by another, are inputs here. That the cover signs are the
determinant signs of the twisted normal operators of the new torus is an analytic statement not
proved here. For the model operator on the double cover $`\mathbb{C} / \ker \kappa`, with
coefficients pulled back from $`C`, the signs of the twists by the restrictions $`\chi|\ker \kappa`
of sign characters $`\chi` of $`C` are the cover signs
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover")}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`),
and the signs of the twists by the characters of the double cover that are not restrictions are not
$`-1`, so they are the sign $`+` at nondegenerate data
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover")}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`).
Identifying that model operator with the twisted normal operators of the new torus is not proved
here.

## Main results

* {forward}`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`: birth and death
  of tori.
* {forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`:
  period doubling.
* {forward}`TauCeti.pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero`,
  {forward}`TauCeti.pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`:
  the same through points.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* D. McDuff, _Lectures on Gromov invariants for symplectic 4-manifolds_, arXiv:dg-ga/9606005.
-/

public section

open Module

namespace TauCeti

variable {ι H P Λ : Type*} [AddCommGroup H] [AddCommGroup Λ] [DecidableEq (Λ →+ ZMod 2)]
  {r : ι → ι → Prop} {cls : ι → H}
  {pts : ι → Finset P} {w : ι → ℕ → ℤ} {s : Set ι} {A : H} {ω : H →+ ℝ}
  {t : (Λ →+ ZMod 2) → SignType}

/-- Reversing a nonzero untwisted sign reverses the determinant sign of the label. -/
private theorem decide_update_zero_neg_eq_one (ht : t 0 ≠ 0) :
    decide (Function.update t 0 (-t 0) 0 = 1) = !decide (t 0 = 1) := by
  rw [Function.update_self]
  generalize t 0 = a at ht
  revert a
  decide

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-! ### Birth and death -/

/-- *Birth and death of tori, in terms of the signs.* Let {lean}`c` and {lean}`d` be two compatible
tori outside {lean}`s` of the same class, with the same compatibility with the candidates of
{lean}`s`, both with $`H_1` the lattice {lean}`Λ` of rank two: {lean}`c` with the signs {lean}`t`,
whose untwisted sign {lean}`t 0` is nonzero, and {lean}`d` with the same twisted signs and the
opposite untwisted sign. If the candidates have positive area {lean}`ω`, with finitely many of area
at most {lean}`ω A`, then adding {lean}`c` and {lean}`d` to {lean}`s` does not change the count in
class {lean}`A`. -/
theorem configurationCount_insert_insert_of_eq_torusWeight_update_zero (h : finrank ℤ Λ = 2)
    {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c) (hcls : cls d = cls c)
    (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : t 0 ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwd : w d = torusWeight (decide (Function.update t 0 (-t 0) 0 = 1))
      (twistLabel h (Function.update t 0 (-t 0))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c (insert d s)) A = configurationCount r cls w s A := by
  rw [twistLabel_update_zero, decide_update_zero_neg_eq_one ht] at hwd
  exact configurationCount_insert_insert_of_eq_torusWeight_not hc hd hr hcls hcomp hwc hwd hpos
    hfin

/-- *Birth and death of tori through the points, in terms of the signs.* Let {lean}`c` and {lean}`d`
be two compatible tori outside {lean}`s` of the same class, through the same points, with the same
compatibility with the candidates of {lean}`s`, both with $`H_1` the lattice {lean}`Λ` of rank two:
{lean}`c` with the signs {lean}`t`, whose untwisted sign {lean}`t 0` is nonzero, and {lean}`d` with
the same twisted signs and the opposite untwisted sign. If the candidates have positive area
{lean}`ω`, with finitely many of area at most {lean}`ω A`, then adding {lean}`c` and {lean}`d` to
{lean}`s` does not change the count through the points in class {lean}`A`. -/
theorem pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero
    (h : finrank ℤ Λ = 2) {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c)
    (hcls : cls d = cls c) (hpts : pts d = pts c)
    (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : t 0 ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwd : w d = torusWeight (decide (Function.update t 0 (-t 0) 0 = 1))
      (twistLabel h (Function.update t 0 (-t 0))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (insert c (insert d s)) A =
      pointConfigurationCount r cls pts w s A := by
  rw [twistLabel_update_zero, decide_update_zero_neg_eq_one ht] at hwd
  exact pointConfigurationCount_insert_insert_of_eq_torusWeight_not hc hd hr hcls hpts hcomp hwc
    hwd hpos hfin

/-! ### Period doubling -/

variable {κ : Λ →+ ZMod 2}

/-- *Period doubling, in terms of the signs.* Let {lean}`c` be a torus outside {lean}`s` with $`H_1`
the lattice {lean}`Λ` of rank two and nonzero signs {lean}`t`, and let {lean}`κ` be a nonzero sign
character. Let {lean}`c'` and {lean}`d` be compatible tori outside {lean}`s`, with the same
compatibility with the candidates of {lean}`s` as {lean}`c`: {lean}`c'` of the class of {lean}`c`,
with the signs {lean}`t` except that {lean}`t κ` is reversed, and {lean}`d` of twice that class,
with the signs {lean}`TauCeti.coverTwistSign κ.ker t` of the double cover of {lean}`c` defined by
{lean}`κ`. If the candidates have positive area {lean}`ω`, with finitely many of area at most
{lean}`ω A`, then replacing {lean}`c` by {lean}`c'` and {lean}`d` does not change the count in class
{lean}`A`. -/
theorem configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign
    (h : finrank ℤ Λ = 2) {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : ∀ χ, t χ ≠ 0) (hκ : κ ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ (-t κ) 0 = 1))
      (twistLabel h (Function.update t κ (-t κ))))
    (hwd : w d = torusWeight (decide (coverTwistSign κ.ker t 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex κ.ker).trans h)
        (coverTwistSign κ.ker t)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact configurationCount_insert_eq_insert_insert_of_torusWeightSeries_eq hc hc' hd hr hcls'
    hclsd hcomp' hcompd hwc hwc' hwd hpos hfin
    (torusWeightSeries_eq_mul_expand_coverTwistSign h ht hκ)

/-- *Period doubling through the points, in terms of the signs.* Let {lean}`c` be a torus outside
{lean}`s` with $`H_1` the lattice {lean}`Λ` of rank two and nonzero signs {lean}`t`, and let
{lean}`κ` be a nonzero sign character. Let {lean}`c'` and {lean}`d` be compatible tori outside
{lean}`s`, through the same points as {lean}`c` and with the same compatibility with the candidates
of {lean}`s`: {lean}`c'` of the class of {lean}`c`, with the signs {lean}`t` except that {lean}`t κ`
is reversed, and {lean}`d` of twice that class, with the signs
{lean}`TauCeti.coverTwistSign κ.ker t` of the double cover of {lean}`c` defined by {lean}`κ`. If the
candidates have positive area {lean}`ω`, with finitely many of area at most {lean}`ω A`, then
replacing {lean}`c` by {lean}`c'` and {lean}`d` does not change the count through the points in
class {lean}`A`. -/
theorem pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign
    (h : finrank ℤ Λ = 2) {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hpts' : pts c' = pts c) (hptsd : pts d = pts c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : ∀ χ, t χ ≠ 0) (hκ : κ ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ (-t κ) 0 = 1))
      (twistLabel h (Function.update t κ (-t κ))))
    (hwd : w d = torusWeight (decide (coverTwistSign κ.ker t 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex κ.ker).trans h)
        (coverTwistSign κ.ker t)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (insert c s) A =
      pointConfigurationCount r cls pts w (insert c' (insert d s)) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact pointConfigurationCount_insert_eq_insert_insert_of_torusWeightSeries_eq hc hc' hd hr
    hcls' hclsd hpts' hptsd hcomp' hcompd hwc hwc' hwd hpos hfin
    (torusWeightSeries_eq_mul_expand_coverTwistSign h ht hκ)

end TauCeti
