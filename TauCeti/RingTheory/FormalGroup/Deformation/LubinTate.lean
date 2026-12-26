/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LazardRing.LeadingTerm
import scripts.DocRoles

set_option doc.verso true

/-!
# The generic Lubin–Tate law

Let $`F` be a commutative formal group law over a commutative ring $`R` and $`h` a natural number.
This file builds a generic deformation of $`F`, in the sense of Lubin and Tate, over the power
series ring $`R[[t_1, \ldots, t_{h-1}]]` ({forward}`FormalGroup.lubinTateLaw`). It is built through
Lazard coordinates: the coordinates $`x_{p^i - 1}`, $`0 < i < h`, of $`F` are moved by the
independent parameters $`t_i`. This is not the construction of Lubin and Tate, who start from a law
$`F_0` in a normal form. Setting every $`t_i` to zero gives back $`F`, so when $`F` lifts a law
$`F_0` over a field $`k` along a ring homomorphism $`\rho` from $`R` to $`k`, the generic law
reduces to $`F_0` along $`\rho` composed with the constant coefficient. Every commutative law over
$`k` has such a lift when $`\rho` is surjective ({name}`FormalGroup.exists_map_eq_of_surjective`).
Lubin and Tate show that, for $`F_0` of height $`h`, a deformation whose derivatives in the
parameters have suitable leading terms is universal. Their criterion applies to this law through its
leading terms $`C_{p^i}` described below; the universality of this law is not proved here.

The parameter $`t_i` enters the law in degree $`p^i` and not before, through the Lazard cocycle
$`C_{p^i}`, since the Lazard coordinate $`x_{p^i - 1}` does
({name}`TauCeti.LazardRing.homogeneousComponent_map_sub_map_eq_smul_lazardCocycle`). Precisely, if
two specializations $`g` and $`g'` of the parameters agree on the coefficients and on $`t_j`,
$`j < i`, then the two specialized laws agree below degree $`p^i` and differ by
$`(g t_i - g' t_i) C_{p^i}` in degree $`p^i`. Over the dual numbers $`k[\varepsilon]`, with
$`g t_i = g' t_i + \varepsilon`, this says that the derivative of the law in the direction $`t_i`
has leading term $`C_{p^i}`. In the proof of the Lubin–Tate theorem these leading terms show that
the derivatives of the generic law in the directions $`t_i` give a basis of the symmetric 2-cocycles
of $`F_0` modulo coboundaries.

The variable $`i \in \operatorname{Fin}(h - 1)` of $`R[[t_1, \ldots, t_{h-1}]]` stands for
$`t_{i+1}`, and moves the Lazard generator of index {forward}`TauCeti.lubinTateIndex` of hp and
$`i`, which is $`p^{i+1} - 1`. Only $`1 < p` is needed for the construction.

## Main definitions

* {forward}`TauCeti.lubinTateIndex` of hp and $`i`: the index $`p^{i + 1} - 1` of the Lazard
  generator moved by $`t_{i+1}`.
* {forward}`FormalGroup.lubinTateLaw` of $`F`, hp and $`h`: the generic Lubin–Tate deformation of
  $`F` over $`R[[t_1, \ldots, t_{h-1}]]`.

## Main results

* {forward}`FormalGroup.lift_lubinTateLaw_generator_lubinTateIndex` and
  {forward}`FormalGroup.lift_lubinTateLaw_generator_of_forall_ne`: the Lazard coordinates of the
  generic law.
* {forward}`FormalGroup.map_constantCoeff_lubinTateLaw`: setting the parameters to zero gives back
  $`F`.
* {forward}`FormalGroup.map_lubinTateLaw`: the generic law is natural in the coefficient ring.
* {forward}`FormalGroup.lubinTateLaw_of_le_one`: in height at most one there are no parameters.
* {forward}`FormalGroup.le_order_map_lubinTateLaw_sub_map` and
  {forward}`FormalGroup.homogeneousComponent_map_lubinTateLaw_sub_map_eq_smul_lazardCocycle`:
  specializations differing first in $`t_i` agree below degree $`p^i` and differ by a multiple of
  $`C_{p^i}` in degree $`p^i`.

## References

* J. Lubin and J. Tate, _Formal moduli for one-parameter formal Lie groups_, Bull. Soc. Math.
  France 94 (1966), §1 and §3.
-/

public section

noncomputable section

open MvPowerSeries TauCeti TauCeti.LazardRing

namespace TauCeti

variable {p : ℕ}

/-- The index $`p^{i + 1} - 1` of the Lazard generator moved by the Lubin–Tate parameter
$`t_{i+1}`. The generator of this index governs the part of degree $`p^{i + 1}` of a formal group
law. -/
def lubinTateIndex (hp : 1 < p) (i : ℕ) : ℕ+ :=
  ⟨p ^ (i + 1) - 1, Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hp)⟩

theorem coe_lubinTateIndex (hp : 1 < p) (i : ℕ) : (lubinTateIndex hp i : ℕ) = p ^ (i + 1) - 1 :=
  (rfl)

/-- The degree governed by the generator {lean}`lubinTateIndex hp i` is $`p^{i + 1}`. -/
theorem coe_lubinTateIndex_add_one (hp : 1 < p) (i : ℕ) :
    (lubinTateIndex hp i : ℕ) + 1 = p ^ (i + 1) := by
  rw [coe_lubinTateIndex, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

theorem lubinTateIndex_strictMono (hp : 1 < p) : StrictMono (lubinTateIndex hp) := fun i j hij ↦ by
  rw [← PNat.coe_lt_coe, ← Nat.add_lt_add_iff_right (k := 1), coe_lubinTateIndex_add_one,
    coe_lubinTateIndex_add_one]
  exact Nat.pow_lt_pow_right hp (by omega)

@[simp]
theorem lubinTateIndex_lt_lubinTateIndex_iff (hp : 1 < p) {i j : ℕ} :
    lubinTateIndex hp i < lubinTateIndex hp j ↔ i < j :=
  (lubinTateIndex_strictMono hp).lt_iff_lt

theorem lubinTateIndex_injective (hp : 1 < p) : Function.Injective (lubinTateIndex hp) :=
  (lubinTateIndex_strictMono hp).injective

end TauCeti

namespace FormalGroup

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] {p : ℕ} {h : ℕ}

/-- The movement of the Lazard coordinates in the generic Lubin–Tate law: $`t_{i+1}` on the
generator of index {lean}`lubinTateIndex hp` applied to $`i`, and $`0` on the others. -/
private def lubinTateShift (hp : 1 < p) (h : ℕ) : ℕ+ → MvPowerSeries (Fin (h - 1)) R :=
  Function.extend (fun i : Fin (h - 1) ↦ lubinTateIndex hp i) X 0

private theorem lubinTateShift_lubinTateIndex (hp : 1 < p) (i : Fin (h - 1)) :
    lubinTateShift (R := R) hp h (lubinTateIndex hp i) = X i :=
  ((lubinTateIndex_injective hp).comp Fin.val_injective).extend_apply _ _ i

private theorem lubinTateShift_of_forall_ne (hp : 1 < p) {n : ℕ+}
    (hn : ∀ i : Fin (h - 1), lubinTateIndex hp i ≠ n) :
    lubinTateShift (R := R) hp h n = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hn i hi

private theorem constantCoeff_lubinTateShift (hp : 1 < p) (n : ℕ+) :
    constantCoeff (lubinTateShift (R := R) hp h n) = 0 := by
  by_cases hn : ∃ i : Fin (h - 1), lubinTateIndex hp i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [lubinTateShift_lubinTateIndex, constantCoeff_X]
  · rw [lubinTateShift_of_forall_ne hp (not_exists.1 hn), map_zero]

private theorem map_lubinTateShift (hp : 1 < p) (g : R →+* S) (n : ℕ+) :
    MvPowerSeries.map g (lubinTateShift (R := R) hp h n) = lubinTateShift hp h n := by
  by_cases hn : ∃ i : Fin (h - 1), lubinTateIndex hp i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [lubinTateShift_lubinTateIndex, lubinTateShift_lubinTateIndex, map_X]
  · rw [lubinTateShift_of_forall_ne hp (not_exists.1 hn),
      lubinTateShift_of_forall_ne hp (not_exists.1 hn), map_zero]

variable (F : FormalGroup R) [F.IsComm] (hp : 1 < p)

/-- The homomorphism out of the Lazard ring classifying the generic Lubin–Tate law: the Lazard
coordinates of {lean}`F` moved by {name}`lubinTateShift`. -/
private def lubinTateHom (h : ℕ) : LazardRing →+* MvPowerSeries (Fin (h - 1)) R :=
  homEquiv.symm fun n ↦ C (LazardRing.lift ⟨F, inferInstance⟩ (generator n)) + lubinTateShift hp h n

@[simp]
private theorem lubinTateHom_apply_generator (n : ℕ+) :
    lubinTateHom F hp h (generator n) =
      C (LazardRing.lift ⟨F, inferInstance⟩ (generator n)) + lubinTateShift hp h n :=
  homEquiv_symm_apply_generator _ n

/-- *The generic Lubin–Tate law.* The commutative formal group law over $`R[[t_1, \ldots, t_{h-1}]]`
whose Lazard coordinates are those of {lean}`F`, except that the coordinate $`x_{p^i - 1}` is moved
by $`t_i` for $`0 < i < h`; the variable $`i` in {lean}`Fin (h - 1)` stands for $`t_{i+1}`. -/
def lubinTateLaw (h : ℕ) : FormalGroup (MvPowerSeries (Fin (h - 1)) R) :=
  LazardRing.formalGroup.map (lubinTateHom F hp h)

instance : (F.lubinTateLaw hp h).IsComm :=
  isComm_map _ _

/-- The homomorphism out of the Lazard ring classifying the generic Lubin–Tate law. -/
private theorem lift_lubinTateLaw :
    LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩ = lubinTateHom F hp h := by
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext (LazardRing.coe_lift_symm _).symm

/-- The Lazard coordinate $`x_{p^{i+1} - 1}` of the generic Lubin–Tate law is that of {lean}`F` plus
the parameter $`t_{i+1}`. -/
@[simp]
theorem lift_lubinTateLaw_generator_lubinTateIndex (i : Fin (h - 1)) :
    LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩ (generator (lubinTateIndex hp i)) =
      C (LazardRing.lift ⟨F, inferInstance⟩ (generator (lubinTateIndex hp i))) + X i := by
  rw [lift_lubinTateLaw, lubinTateHom_apply_generator, lubinTateShift_lubinTateIndex]

/-- The Lazard coordinates of the generic Lubin–Tate law at generators other than the
$`x_{p^i - 1}`, $`0 < i < h`, are those of {lean}`F`. -/
theorem lift_lubinTateLaw_generator_of_forall_ne {n : ℕ+}
    (hn : ∀ i : Fin (h - 1), lubinTateIndex hp i ≠ n) :
    LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩ (generator n) =
      C (LazardRing.lift ⟨F, inferInstance⟩ (generator n)) := by
  rw [lift_lubinTateLaw, lubinTateHom_apply_generator, lubinTateShift_of_forall_ne hp hn,
    _root_.add_zero]

/-- Setting the Lubin–Tate parameters to zero gives back {lean}`F`. -/
@[simp]
theorem map_constantCoeff_lubinTateLaw : (F.lubinTateLaw hp h).map constantCoeff = F := by
  have h₁ : constantCoeff.comp (lubinTateHom F hp h) = LazardRing.lift ⟨F, inferInstance⟩ :=
    ringHom_ext fun n ↦ by simp [constantCoeff_lubinTateShift]
  rw [lubinTateLaw, map_comp, h₁, map_lift]

/-- The generic Lubin–Tate law is natural in the coefficient ring: its base change along the
coefficientwise map of {lean}`g` is the generic law of the base change of {lean}`F` along {lean}`g`.
-/
theorem map_lubinTateLaw (g : R →+* S) :
    (F.lubinTateLaw hp h).map (MvPowerSeries.map g) = (F.map g).lubinTateLaw hp h := by
  rw [lubinTateLaw, lubinTateLaw, map_comp]
  congr 1
  ext n
  simp [map_lubinTateShift, LazardRing.lift_map]

/-- In height at most one the generic Lubin–Tate law has no parameters: it is {lean}`F` over the
power series ring in no variables. -/
theorem lubinTateLaw_of_le_one (hh : h ≤ 1) : F.lubinTateLaw hp h = F.map C := by
  have h₁ : lubinTateHom F hp h = C.comp (LazardRing.lift ⟨F, inferInstance⟩) :=
    ringHom_ext fun n ↦ by
      rw [lubinTateHom_apply_generator,
        lubinTateShift_of_forall_ne hp fun i ↦ absurd i.isLt (by omega), _root_.add_zero,
        RingHom.comp_apply]
  rw [lubinTateLaw, h₁, ← map_comp, map_lift]

variable {F hp}

/-- Specializations agreeing on the coefficients agree on every constant. -/
private theorem apply_C_eq {g g' : MvPowerSeries (Fin (h - 1)) R →+* A}
    (hC : g.comp C = g'.comp C) (a : R) : g (C a) = g' (C a) :=
  RingHom.congr_fun hC a

/-- Specializations agreeing on the coefficients and on $`t_j`, $`j < i`, agree on the Lazard
coordinates of the generic law below the index {lean}`lubinTateIndex hp i`. -/
private theorem apply_lubinTateLaw_coordinate_eq {g g' : MvPowerSeries (Fin (h - 1)) R →+* A}
    (hC : g.comp C = g'.comp C) {i : Fin (h - 1)} (hX : ∀ j < i, g (X j) = g' (X j)) {m : ℕ+}
    (hm : m < lubinTateIndex hp i) :
    (g.comp (lubinTateHom F hp h)) (generator m) =
      (g'.comp (lubinTateHom F hp h)) (generator m) := by
  rw [RingHom.comp_apply, RingHom.comp_apply, lubinTateHom_apply_generator, map_add, map_add,
    apply_C_eq hC]
  congr 1
  by_cases hn : ∃ j : Fin (h - 1), lubinTateIndex hp j = m
  · obtain ⟨j, rfl⟩ := hn
    rw [lubinTateShift_lubinTateIndex]
    exact hX j (Fin.lt_def.2 ((lubinTateIndex_lt_lubinTateIndex_iff hp).1 hm))
  · rw [lubinTateShift_of_forall_ne hp (not_exists.1 hn), map_zero, map_zero]

/-- *The parameter {lean}`(X i : MvPowerSeries (Fin (h - 1)) R)` does not enter below degree
$`p^{i + 1}`.* If two specializations {lean}`g` and {lean}`g'` of the generic Lubin–Tate law agree
on the coefficients and on $`X(j)` for $`j < i`, the specialized laws agree below degree
$`p^{i + 1}`. -/
theorem le_order_map_lubinTateLaw_sub_map {g g' : MvPowerSeries (Fin (h - 1)) R →+* A}
    (hC : g.comp C = g'.comp C) {i : Fin (h - 1)} (hX : ∀ j < i, g (X j) = g' (X j)) :
    ((p ^ (i + 1 : ℕ) : ℕ) : ℕ∞) ≤
      (((F.lubinTateLaw hp h).map g).toPowerSeries -
        ((F.lubinTateLaw hp h).map g').toPowerSeries).order := by
  rw [lubinTateLaw, map_comp, map_comp, ← coe_lubinTateIndex_add_one hp]
  exact succ_le_order_map_sub_map fun _ hm ↦ apply_lubinTateLaw_coordinate_eq hC hX hm

/-- *The parameter {lean}`(X i : MvPowerSeries (Fin (h - 1)) R)` enters through $`C_{p^{i+1}}`.* If
two specializations {lean}`g` and {lean}`g'` of the generic Lubin–Tate law agree on the coefficients
and on $`X(j)` for $`j < i`, the specialized laws differ by {lean}`g (X i) - g' (X i)` times
$`C_{p^{i+1}}` in degree $`p^{i + 1}`. -/
theorem homogeneousComponent_map_lubinTateLaw_sub_map_eq_smul_lazardCocycle
    {g g' : MvPowerSeries (Fin (h - 1)) R →+* A}
    (hC : g.comp C = g'.comp C) {i : Fin (h - 1)} (hX : ∀ j < i, g (X j) = g' (X j)) :
    homogeneousComponent (p ^ (i + 1 : ℕ))
        (((F.lubinTateLaw hp h).map g).toPowerSeries -
          ((F.lubinTateLaw hp h).map g').toPowerSeries) =
      ↑((g (X i) - g' (X i)) • lazardCocycle (p ^ (i + 1 : ℕ)) A) := by
  rw [lubinTateLaw, map_comp, map_comp, ← coe_lubinTateIndex_add_one hp,
    homogeneousComponent_map_sub_map_eq_smul_lazardCocycle fun _ hm ↦
      apply_lubinTateLaw_coordinate_eq hC hX hm]
  simp only [RingHom.comp_apply, lubinTateHom_apply_generator, lubinTateShift_lubinTateIndex,
    map_add, apply_C_eq hC, add_sub_add_left_eq_sub]

end FormalGroup
