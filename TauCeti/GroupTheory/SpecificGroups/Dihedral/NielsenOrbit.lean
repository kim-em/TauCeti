/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.FreeGroup.Nielsen.PositiveOrbit
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.GeneratingPair
import Mathlib.Data.Nat.Totient
import TauCeti.Data.ZMod.Two
import scripts.DocRoles

set_option doc.verso true

/-!
# Coarse Nielsen orbits of odd dihedral groups

Let $`n` be odd. This file computes the coarse Nielsen orbits of pairs of elements of
{forward_lean}`DihedralGroup n` that are not both rotations, in particular of its generating pairs:
the images of the positive Nielsen orbits in the orbit space of simultaneous conjugation and of
$`\gamma_{-i} : (u, v) \mapsto (u^{-1}, v^{-1})` ({name}`TauCeti.coarseNielsenOrbit`).

Simultaneous conjugation by rotations moves a reflection $`\operatorname{sr}(b)` to every
$`\operatorname{sr}(b - 2 \cdot m)`, which for odd $`n` is every reflection. So every such pair is,
up to simultaneous conjugation, one of $`(r(c), \operatorname{sr}(0))`,
$`(\operatorname{sr}(c), \operatorname{sr}(0))` and $`(\operatorname{sr}(0), r(c))`, and replacing
$`c` by $`-c` does not change the class. The two positive Nielsen moves permute these three classes
for a fixed $`c`, and the commutator $`r(\pm 2 \cdot c)` remembers $`\pm c`. Hence:

* the coarse Nielsen orbit of such a pair consists of exactly three classes;
* two such pairs have the same coarse Nielsen orbit exactly when their commutators are conjugate;
* the generating pairs of {forward_lean}`DihedralGroup n` fall into $`\varphi(n) / 2` coarse Nielsen
  orbits for $`n \ne 1`, one for each pair $`\pm c` of units of {forward_lean}`ZMod n`.

In W. Chen's theory of nonabelian level structures on elliptic curves, the coarse Nielsen orbits of
generating pairs correspond to the components of the moduli of elliptic $`G`-level structures over
an algebraically closed field of characteristic zero, and the size of an orbit to the degree of the
coarse component over the $`j`-line. For odd $`n \ge 3` the commutator of a generating pair has
order $`n`, its ramification index over the cusp at infinity, while every orbit has size $`3`; so
the ramification index need not divide the degree. That geometric reading is not formalized here.

## Main results

* {forward}`TauCeti.coarseNielsenOrbit_dihedralR_dihedralSr_zero`: the coarse Nielsen orbit of
  $`(r(c), \operatorname{sr}(0))` is the set of classes of $`(r(c), \operatorname{sr}(0))`,
  $`(\operatorname{sr}(c), \operatorname{sr}(0))` and $`(\operatorname{sr}(0), r(c))`.
* {forward}`TauCeti.ncard_coarseNielsenOrbit_dihedralGroup`: a coarse Nielsen orbit of a pair that
  is not two rotations has three elements.
* {forward}`TauCeti.coarseNielsenOrbit_eq_iff_isConj_commutatorElement_dihedralGroup`: for such
  pairs the conjugacy class of the commutator is a complete invariant of the coarse Nielsen orbit.
* {forward}`TauCeti.ncard_setOf_coarseNielsenOrbit_of_closure_eq_top_dihedralGroup`: there are
  $`\varphi(n) / 2` coarse Nielsen orbits of generating pairs.

## References

* W. Y. Chen, _Nonabelian level structures, Nielsen equivalence, and Markoff triples_,
  Ann. of Math. (2) 199 (2024), 301–443; §4.11.
* W. Y. Chen, _Moduli interpretations for noncongruence modular curves_, Math. Ann. 371 (2018),
  41–126; Theorem 4.2.2.
-/

public section

open scoped commutatorElement

open DihedralGroup MulAction Subgroup

namespace TauCeti

variable {n : ℕ}

/-! ### Exterior classes of dihedral pairs -/

private theorem mk_dihedralR_dihedralSr (hn : Odd n) (a b : ZMod n) :
    (Quotient.mk _ (r a, sr b) : orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) =
      Quotient.mk _ (r a, sr 0) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp (Even.of_isUnit_two (ZMod.isUnit_two_iff.mpr hn) b)
  refine mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨ConjAct.toConjAct (r (-m)), Or.inl ?_⟩
  simp only [Prod.smul_def, ConjAct.toConjAct_smul, r_mul_r, inv_r, r_mul_sr, sr_mul_r,
    Prod.mk.injEq, r.injEq, sr.injEq]
  constructor <;> ring

private theorem mk_dihedralSr_dihedralSr (hn : Odd n) (a b : ZMod n) :
    (Quotient.mk _ (sr a, sr b) : orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) =
      Quotient.mk _ (sr (a - b), sr 0) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp (Even.of_isUnit_two (ZMod.isUnit_two_iff.mpr hn) b)
  refine mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨ConjAct.toConjAct (r (-m)), Or.inl ?_⟩
  simp only [Prod.smul_def, ConjAct.toConjAct_smul, inv_r, r_mul_sr, sr_mul_r,
    Prod.mk.injEq, sr.injEq]
  constructor <;> ring

private theorem mk_dihedralSr_dihedralR (hn : Odd n) (a b : ZMod n) :
    (Quotient.mk _ (sr a, r b) : orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) =
      Quotient.mk _ (sr 0, r b) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp (Even.of_isUnit_two (ZMod.isUnit_two_iff.mpr hn) a)
  refine mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨ConjAct.toConjAct (r (-m)), Or.inl ?_⟩
  simp only [Prod.smul_def, ConjAct.toConjAct_smul, r_mul_r, inv_r, r_mul_sr, sr_mul_r,
    Prod.mk.injEq, r.injEq, sr.injEq]
  constructor <;> ring

/-- The three exterior classes {lean}`(r c, sr 0)`, {lean}`(sr c, sr 0)` and {lean}`(sr 0, r c)` do
not change when {lean}`c` is replaced by $`-c`: inverting both entries, respectively conjugating by
{lean}`sr 0`. -/
private theorem dihedralClasses_neg (c : ZMod n) :
    ({Quotient.mk _ (r (-c), sr 0), Quotient.mk _ (sr (-c), sr 0), Quotient.mk _ (sr 0, r (-c))} :
        Set (orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _)) =
      {Quotient.mk _ (r c, sr 0), Quotient.mk _ (sr c, sr 0), Quotient.mk _ (sr 0, r c)} := by
  have h1 : (Quotient.mk _ (r (-c), sr 0) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) = Quotient.mk _ (r c, sr 0) :=
    mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨1, Or.inr (by simp)⟩
  have h2 : (Quotient.mk _ (sr (-c), sr 0) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) =
        Quotient.mk _ (sr c, sr 0) :=
    mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨ConjAct.toConjAct (sr 0), Or.inl (by
      simp [Prod.smul_def, ConjAct.toConjAct_smul])⟩
  have h3 : (Quotient.mk _ (sr 0, r (-c)) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) = Quotient.mk _ (sr 0, r c) :=
    mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨1, Or.inr (by simp)⟩
  rw [h1, h2, h3]

/-- Two pairs with the same exterior class have the same pattern of rotations and reflections. -/
private theorem mem_dihedralRotations_iff_of_mk_eq_mk {x y : DihedralGroup n × DihedralGroup n}
    (h : (Quotient.mk _ x : orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) =
      Quotient.mk _ y) :
    (x.1 ∈ dihedralRotations n ↔ y.1 ∈ dihedralRotations n) ∧
      (x.2 ∈ dihedralRotations n ↔ y.2 ∈ dihedralRotations n) := by
  have hconj (g a : DihedralGroup n) :
      g * a * g⁻¹ ∈ dihedralRotations n ↔ a ∈ dihedralRotations n := by
    refine ⟨fun ha => ?_, fun ha => (dihedralRotations_normal n).conj_mem _ ha g⟩
    simpa [mul_assoc] using (dihedralRotations_normal n).conj_mem _ ha g⁻¹
  obtain ⟨g, hg⟩ := mk_eq_mk_exteriorInversionGroup_iff.mp h
  obtain ⟨g, rfl⟩ := ConjAct.toConjAct.surjective g
  rcases hg with rfl | rfl <;>
    simp only [Prod.smul_def, ConjAct.toConjAct_smul, Prod.fst_inv, Prod.snd_inv] <;>
    simp [hconj]

/-- For odd {lean}`n`, a pair that is not two rotations has the exterior class of
{forward_lean}`(r c, sr 0)`, {forward_lean}`(sr c, sr 0)` or {forward_lean}`(sr 0, r c)`, for some
$`c` with commutator conjugate to {forward_lean}`r (2 * c)`. -/
private theorem exists_mk_mem_dihedralClasses (hn : Odd n) {u v : DihedralGroup n}
    (h : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n) :
    ∃ c : ZMod n, IsConj ⁅u, v⁆ (r (2 * c)) ∧
      (Quotient.mk _ (u, v) : orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) ∈
        ({Quotient.mk _ (r c, sr 0), Quotient.mk _ (sr c, sr 0), Quotient.mk _ (sr 0, r c)} :
          Set _) := by
  rcases u with a | a <;> rcases v with b | b
  · simp at h
  · refine ⟨a, ?_, Set.mem_insert_iff.mpr (Or.inl (mk_dihedralR_dihedralSr hn a b))⟩
    rw [commutatorElement_dihedralR_dihedralSr]
  · refine ⟨b, ?_, ?_⟩
    · rw [commutatorElement_dihedralSr_dihedralR]
      exact isConj_dihedralR_iff.mpr (Or.inr (neg_neg _).symm)
    · simp [mk_dihedralSr_dihedralR hn a b]
  · refine ⟨a - b, ?_, ?_⟩
    · rw [commutatorElement_dihedralSr_dihedralSr]
      exact isConj_dihedralR_iff.mpr (Or.inr (by ring))
    · simp [mk_dihedralSr_dihedralSr hn a b]

/-- For odd {lean}`n`, conjugate rotations {lean}`r (2 * c)` and {lean}`r (2 * d)` have
$`d = \pm c`. -/
private theorem eq_or_eq_neg_of_isConj (hn : Odd n) {c d : ZMod n}
    (h : IsConj (r (2 * c)) (r (2 * d))) : d = c ∨ d = -c := by
  have h2 := ZMod.isUnit_two_iff.mpr hn
  rcases isConj_dihedralR_iff.mp h with h' | h'
  · exact Or.inl (h2.mul_left_cancel h')
  · exact Or.inr (h2.mul_left_cancel (by rw [h', mul_neg]))

/-! ### Coarse Nielsen orbits -/

/-- *The coarse Nielsen orbit of {lean}`(r c, sr 0)`* for odd {lean}`n` consists of the exterior
classes of {lean}`(r c, sr 0)`, {lean}`(sr c, sr 0)` and {lean}`(sr 0, r c)`. -/
theorem coarseNielsenOrbit_dihedralR_dihedralSr_zero (hn : Odd n) (c : ZMod n) :
    coarseNielsenOrbit (r c) (sr 0) =
      {Quotient.mk _ (r c, sr 0), Quotient.mk _ (sr c, sr 0), Quotient.mk _ (sr 0, r c)} := by
  refine subset_antisymm ?_ ?_
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := mem_coarseNielsenOrbit_iff.mp hq
    -- `y` generates the same subgroup as `(r c, sr 0)`, so it is not two rotations.
    have hy' : y.1 ∉ dihedralRotations n ∨ y.2 ∉ dihedralRotations n := by
      by_contra! hrot
      have hle : closure {y.1, y.2} ≤ dihedralRotations n := by
        rw [closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact hrot
      rw [closure_eq_of_mem_orbit_positiveNielsenGroup hy] at hle
      exact sr_notMem_dihedralRotations 0 (hle (subset_closure (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨d, hd, hmem⟩ := exists_mk_mem_dihedralClasses hn hy'
    have hcd : IsConj (r (2 * c)) (r (2 * d)) := by
      simpa using (isConj_commutatorElement_of_mem_orbit_positiveNielsenGroup hy).trans hd
    rcases eq_or_eq_neg_of_isConj hn hcd with rfl | rfl
    · exact hmem
    · rwa [dihedralClasses_neg] at hmem
  · have hleft :
        (sr c, sr (0 : ZMod n)) ∈ orbit (positiveNielsenGroup (DihedralGroup n)) (r c, sr 0) :=
      mem_orbit_iff.mpr ⟨⟨nielsenLeft _, nielsenLeft_mem_positiveNielsenGroup⟩, by
        rw [Subgroup.mk_smul, Equiv.Perm.smul_def, nielsenLeft_apply, sr_mul_r, zero_add]⟩
    have hright :
        (sr c, r (-c)) ∈ orbit (positiveNielsenGroup (DihedralGroup n)) (r c, sr (0 : ZMod n)) :=
      mem_orbit_iff.mpr ⟨⟨nielsenRight _ * nielsenLeft _,
        mul_mem nielsenRight_mem_positiveNielsenGroup nielsenLeft_mem_positiveNielsenGroup⟩, by
        rw [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.Perm.mul_apply, nielsenLeft_apply,
          nielsenRight_apply, sr_mul_r, sr_mul_sr, zero_add, zero_sub]⟩
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨mk_mem_coarseNielsenOrbit _ _, mem_coarseNielsenOrbit_iff.mpr ⟨_, hleft, rfl⟩,
      mem_coarseNielsenOrbit_iff.mpr ⟨_, hright, ?_⟩⟩
    rw [mk_dihedralSr_dihedralR hn]
    exact mk_eq_mk_exteriorInversionGroup_iff.mpr ⟨1, Or.inr (by simp)⟩

/-- For odd {lean}`n`, the coarse Nielsen orbit of a pair that is not two rotations is that of
{forward_lean}`(r c, sr 0)` for some $`c` with commutator conjugate to {forward_lean}`r (2 * c)`. -/
private theorem exists_coarseNielsenOrbit_eq (hn : Odd n) {u v : DihedralGroup n}
    (h : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n) :
    ∃ c : ZMod n, IsConj ⁅u, v⁆ (r (2 * c)) ∧
      coarseNielsenOrbit u v = coarseNielsenOrbit (r c) (sr 0) := by
  obtain ⟨c, hc, hmem⟩ := exists_mk_mem_dihedralClasses hn h
  rw [← coarseNielsenOrbit_dihedralR_dihedralSr_zero hn] at hmem
  exact ⟨c, hc, coarseNielsenOrbit_eq_iff.mpr hmem⟩

/-- *For odd {lean}`n`, a coarse Nielsen orbit of {lean}`DihedralGroup n` has three elements*, for
every pair that is not two rotations, in particular for every generating pair
({name}`TauCeti.notMem_dihedralRotations_or_of_closure_eq_top`). -/
theorem ncard_coarseNielsenOrbit_dihedralGroup (hn : Odd n) {u v : DihedralGroup n}
    (h : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n) :
    (coarseNielsenOrbit u v).ncard = 3 := by
  obtain ⟨c, -, hc⟩ := exists_coarseNielsenOrbit_eq hn h
  rw [hc, coarseNielsenOrbit_dihedralR_dihedralSr_zero hn]
  have hRS : (Quotient.mk _ (r c, sr 0) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) ≠
        Quotient.mk _ (sr c, sr 0) :=
    fun h => by simpa using (mem_dihedralRotations_iff_of_mk_eq_mk h).1
  have hRS' : (Quotient.mk _ (r c, sr 0) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) ≠ Quotient.mk _ (sr 0, r c) :=
    fun h => by simpa using (mem_dihedralRotations_iff_of_mk_eq_mk h).1
  have hSS : (Quotient.mk _ (sr c, sr 0) :
      orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) ≠ Quotient.mk _ (sr 0, r c) :=
    fun h => by simpa using (mem_dihedralRotations_iff_of_mk_eq_mk h).2
  rw [Set.ncard_insert_of_notMem (by simp [hRS, hRS']), Set.ncard_pair hSS]

/-- *For odd {lean}`n`, the commutator class is a complete invariant of coarse Nielsen orbits* of
pairs in {lean}`DihedralGroup n` that are not two rotations, in particular of generating pairs. -/
theorem coarseNielsenOrbit_eq_iff_isConj_commutatorElement_dihedralGroup (hn : Odd n)
    {u v u' v' : DihedralGroup n}
    (h : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n)
    (h' : u' ∉ dihedralRotations n ∨ v' ∉ dihedralRotations n) :
    coarseNielsenOrbit u v = coarseNielsenOrbit u' v' ↔ IsConj ⁅u, v⁆ ⁅u', v'⁆ := by
  refine ⟨fun huv => isConj_commutatorElement_of_mk_mem_coarseNielsenOrbit
    (huv ▸ mk_mem_coarseNielsenOrbit u' v'), fun hconj => ?_⟩
  obtain ⟨c, hc, hcuv⟩ := exists_coarseNielsenOrbit_eq hn h
  obtain ⟨d, hd, hduv⟩ := exists_coarseNielsenOrbit_eq hn h'
  rw [hcuv, hduv, coarseNielsenOrbit_dihedralR_dihedralSr_zero hn,
    coarseNielsenOrbit_dihedralR_dihedralSr_zero hn]
  rcases eq_or_eq_neg_of_isConj hn (hc.symm.trans (hconj.trans hd)) with rfl | rfl
  · rfl
  · exact (dihedralClasses_neg c).symm

/-- For odd {lean}`n`, the pairs {lean}`(r c, sr 0)` and {lean}`(r d, sr 0)` have the same coarse
Nielsen orbit exactly when $`d = \pm c`. -/
private theorem coarseNielsenOrbit_dihedralR_dihedralSr_zero_eq_iff (hn : Odd n) {c d : ZMod n} :
    coarseNielsenOrbit (r c) (sr 0) = coarseNielsenOrbit (r d) (sr 0) ↔ d = c ∨ d = -c := by
  have hsr : r c ∉ dihedralRotations n ∨ sr (0 : ZMod n) ∉ dihedralRotations n :=
    Or.inr (sr_notMem_dihedralRotations 0)
  have hsr' : r d ∉ dihedralRotations n ∨ sr (0 : ZMod n) ∉ dihedralRotations n :=
    Or.inr (sr_notMem_dihedralRotations 0)
  rw [coarseNielsenOrbit_eq_iff_isConj_commutatorElement_dihedralGroup hn hsr hsr',
    commutatorElement_dihedralR_dihedralSr, commutatorElement_dihedralR_dihedralSr]
  refine ⟨eq_or_eq_neg_of_isConj hn, ?_⟩
  rintro (rfl | rfl)
  · exact IsConj.refl _
  · exact isConj_dihedralR_iff.mpr (Or.inr (mul_neg _ _))

/-- For odd {lean}`n`, the coarse Nielsen orbits of generating pairs of {lean}`DihedralGroup n` are
those of the pairs {forward_lean}`(r c, sr 0)` with $`c` a unit of {lean}`ZMod n`. -/
private theorem setOf_coarseNielsenOrbit_eq_range (hn : Odd n) :
    {O | ∃ u v : DihedralGroup n, closure {u, v} = ⊤ ∧ coarseNielsenOrbit u v = O} =
      Set.range fun c : (ZMod n)ˣ => coarseNielsenOrbit (r (c : ZMod n)) (sr 0) := by
  ext O
  constructor
  · rintro ⟨u, v, hgen, rfl⟩
    obtain ⟨c, hc, hcuv⟩ :=
      exists_coarseNielsenOrbit_eq hn (notMem_dihedralRotations_or_of_closure_eq_top hgen)
    obtain ⟨e, he, hcomm⟩ := exists_isUnit_commutatorElement_eq_dihedralR_two_mul hgen
    rw [hcomm] at hc
    have hcunit : IsUnit c := by
      rcases eq_or_eq_neg_of_isConj hn hc with rfl | rfl
      exacts [he, he.neg]
    exact ⟨hcunit.unit, hcuv.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, _, closure_dihedralR_dihedralSr_eq_top_iff.mpr c.isUnit, rfl⟩

/-- *For odd $`n \ne 1`, the generating pairs of {lean}`DihedralGroup n` have $`\varphi(n) / 2`
coarse Nielsen orbits*, one for each pair $`\pm c` of units of {lean}`ZMod n`. -/
theorem ncard_setOf_coarseNielsenOrbit_of_closure_eq_top_dihedralGroup (hn : Odd n) (hn1 : n ≠ 1) :
    {O | ∃ u v : DihedralGroup n, closure {u, v} = ⊤ ∧ coarseNielsenOrbit u v = O}.ncard =
      n.totient / 2 := by
  classical
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn1
  set f : (ZMod n)ˣ → Set (orbitRel.Quotient (exteriorInversionGroup (DihedralGroup n)) _) :=
    fun c => coarseNielsenOrbit (r (c : ZMod n)) (sr 0)
  -- Each fibre of `f` is a pair `{c, -c}` of distinct units.
  have hfib (c : (ZMod n)ˣ) : ({d ∈ Finset.univ | f d = f c} : Finset _) = {c, -c} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f, coarseNielsenOrbit_dihedralR_dihedralSr_zero_eq_iff hn,
      Units.ext_iff, Units.val_neg]
    exact or_congr eq_comm ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  have hcard : Fintype.card (ZMod n)ˣ = 2 * (Finset.univ.image f).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image f,
      Finset.sum_const_nat (m := 2) (fun O hO => ?_), mul_comm]
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hO
    rw [hfib, Finset.card_pair]
    exact fun h => ZMod.ne_neg_self hn c.ne_zero (Units.ext_iff.mp h)
  rw [setOf_coarseNielsenOrbit_eq_range hn, ← Set.image_univ, ← Finset.coe_univ,
    ← Finset.coe_image, Set.ncard_coe_finset, ← ZMod.card_units_eq_totient, hcard,
    Nat.mul_div_cancel_left _ two_pos]

end TauCeti
