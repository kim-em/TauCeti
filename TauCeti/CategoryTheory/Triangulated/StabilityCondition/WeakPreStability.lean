/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Shift
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak pre-stability conditions

Let $`C` be an essentially small pretriangulated category and $`v` (an additive map from $`K_0(C)`
to $`\Lambda`) a class map, as for {name}`TauCeti.PreStabilityCondition`. A _weak pre-stability
condition_ with respect to $`v` (BLMNPS, Definition 14.1) is a slicing $`P` of $`C` together with a
central charge $`Z` (an additive map from $`\Lambda` to $`\mathbb{C}`) such that every nonzero
object $`E` of a slice $`P \varphi` has its central charge $`Z(v[E])` on the ray
$`\mathbb{R}_{>0} \cdot \exp(i\pi\varphi)` when $`\varphi` is not an integer, and on the closed ray
$`\mathbb{R}_{\ge 0} \cdot \exp(i\pi\varphi)` when it is. So the central charge may vanish on a
nonzero object of a slice, but only when its phase is an integer.

The _zero-charge part_ $`A^0(\sigma)` of $`\sigma` is the property of lying in $`P(1)` with central
charge zero. For every integer $`n`, the objects of $`P(n)` with central charge zero are, up to
isomorphism, the shifts $`F[n - 1]` of the objects $`F` of $`A^0(\sigma)`:
$`P(n) \cap \{Z = 0\} = A^0(\sigma)[n - 1]`. So $`A^0(\sigma)` determines every nonzero object with
central charge zero that lies in a slice.

Pre-stability conditions are the weak pre-stability conditions whose zero-charge part contains only
zero objects ({forward}`TauCeti.PreStabilityCondition.equivWeakPreStabilityCondition`). A nonzero
object of a slice of non-integer phase has nonzero central charge. So if $`A^0(\sigma)` has a
nonzero object, then for $`t \notin \mathbb{Z}` no weak pre-stability condition on the slicing
$`\varphi \mapsto P (\varphi + t)` has central charge $`c \cdot Z` for a complex number $`c`, and
the formula
$`\lambda \cdot (Z, P) = (\exp(-i\pi\lambda) Z, \varphi \mapsto P(\varphi + \operatorname{Re} \lambda))`
for the action of $`\mathbb{C}` on pre-stability conditions does not give a weak pre-stability
condition when $`\operatorname{Re} \lambda \notin \mathbb{Z}`.

## Main definitions

* {forward}`TauCeti.WeakPreStabilityCondition` $`v`: weak pre-stability conditions with respect to
  $`v`.
* {forward}`TauCeti.WeakPreStabilityCondition.zeroCharge`: the zero-charge part $`A^0(\sigma)`.
* {forward}`TauCeti.PreStabilityCondition.toWeakPreStabilityCondition`: a pre-stability condition as
  a weak one.
* {forward}`TauCeti.WeakPreStabilityCondition.toPreStabilityCondition`: a weak pre-stability
  condition with $`A^0(\sigma) = 0` as a pre-stability condition.
* {forward}`TauCeti.PreStabilityCondition.equivWeakPreStabilityCondition`: pre-stability conditions
  are the weak pre-stability conditions with $`A^0(\sigma) = 0`.

## Main results

* {forward}`TauCeti.WeakPreStabilityCondition.exists_eq_intCast_of_Z_eq_zero`,
  {forward}`TauCeti.WeakPreStabilityCondition.Z_ne_zero_of_mem`: a nonzero object of a slice with
  central charge zero has integer phase; a nonzero object of a slice of non-integer phase has
  nonzero central charge.
* {forward}`TauCeti.WeakPreStabilityCondition.P_intCast_and_Z_eq_zero_iff`:
  $`P(n) \cap \{Z = 0\} = A^0(\sigma)[n - 1]` for every integer $`n`.
* {forward}`TauCeti.PreStabilityCondition.isZero_of_zeroCharge`,
  {forward}`TauCeti.PreStabilityCondition.zeroCharge_toWeakPreStabilityCondition`: a pre-stability
  condition, as a weak one, has $`A^0 = 0`.
* {forward}`TauCeti.WeakPreStabilityCondition.not_forall_Z_eq_mul_of_slicing_eq_shift`: when
  $`A^0(\sigma) \ne 0`, no weak pre-stability condition on the slicing
  $`\varphi \mapsto P (\varphi + t)` with $`t \notin \mathbb{Z}` has central charge $`c \cdot Z`.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  _Stability conditions in families_, Publ. Math. IHÉS 133 (2021), Definitions 14.1 and 14.3.
* Tom Bridgeland, _Stability conditions on triangulated categories_, Ann. of Math. 166 (2007),
  Definition 5.1.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ]

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A weak pre-stability condition with respect to the class map
{lean}`v : TriangulatedK0.{w} C →+ Λ` (BLMNPS, Definition 14.1): a slicing of {lean}`C` and a
central charge $`Z` (an additive map from $`\Lambda` to $`\mathbb{C}`) such that every nonzero
object $`E` of the slice $`P \varphi` has central charge $`Z(v[E]) = m \cdot \exp(i\pi\varphi)` for
some real $`m \ge 0`, with $`m > 0` unless $`\varphi` is an integer. -/
@[ext]
structure WeakPreStabilityCondition where
  /-- The slicing. -/
  slicing : Slicing C
  /-- The central charge. -/
  Z : Λ →+ ℂ
  /-- Every nonzero object of $`P \varphi` has central charge on the closed ray
  $`\mathbb{R}_{\ge 0} \cdot \exp(i\pi\varphi)`, and on the open ray unless {lean}`φ` is an integer.
-/
  mem_ray (φ : ℝ) (E : C) (hE : slicing.P φ E) (hE' : ¬ IsZero E) :
    ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → ∃ n : ℤ, φ = n) ∧
      Z (v (TriangulatedK0.of E)) = (m : ℂ) * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)

namespace WeakPreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakPreStabilityCondition v) {E : C}

/-- A nonzero object of a slice whose central charge is zero has integer phase. -/
theorem exists_eq_intCast_of_Z_eq_zero {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) = 0) : ∃ n : ℤ, φ = n := by
  obtain ⟨m, -, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h] at hZ
  exact hm (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hZ).resolve_right (Complex.exp_ne_zero _)))

/-- A nonzero object of a slice whose phase is not an integer has nonzero central charge. -/
theorem Z_ne_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E)
    (hφ : ∀ n : ℤ, φ ≠ n) : σ.Z (v (TriangulatedK0.of E)) ≠ 0 := fun hZ ↦
  (σ.exists_eq_intCast_of_Z_eq_zero hE hE' hZ).elim hφ

/-- The zero-charge part $`A^0(\sigma)` of a weak pre-stability condition: the objects of the slice
$`P(1)` with central charge zero (compare BLMNPS, Definition 14.3, where $`A^0` is taken in the
heart $`P((0, 1])`). -/
def zeroCharge : ObjectProperty C :=
  fun E ↦ σ.slicing.P 1 E ∧ σ.Z (v (TriangulatedK0.of E)) = 0

/-- An object lies in the zero-charge part $`A^0(\sigma)` when it lies in $`P(1)` and has central
charge zero. -/
@[simp]
lemma zeroCharge_def : σ.zeroCharge E ↔ σ.slicing.P 1 E ∧ σ.Z (v (TriangulatedK0.of E)) = 0 :=
  Iff.rfl

instance : σ.zeroCharge.IsClosedUnderIsomorphisms where
  of_iso e hE := by
    rw [zeroCharge_def] at hE ⊢
    rw [← TriangulatedK0.of_congr e]
    exact ⟨(σ.slicing.P 1).prop_of_iso e hE.1, hE.2⟩

instance : σ.zeroCharge.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, σ.zeroCharge_def.2
    ⟨(σ.slicing.P 1).prop_of_isZero (isZero_zero C), by simp⟩⟩

/-- *$`P(n) \cap \{Z = 0\} = A^0(\sigma)[n - 1]`.* For every integer {lean}`n`, an object {lean}`E`
lies in $`P(n)` and has central charge zero exactly when it is isomorphic to $`F[n - 1]` for an
object $`F` of the zero-charge part $`A^0(\sigma)`. -/
theorem P_intCast_and_Z_eq_zero_iff (n : ℤ) :
    σ.slicing.P n E ∧ σ.Z (v (TriangulatedK0.of E)) = 0 ↔
      σ.zeroCharge.map (shiftFunctor C (n - 1)) E := by
  constructor
  · rintro ⟨hE, hZ⟩
    refine ⟨E⟦1 - n⟧, σ.zeroCharge_def.2 ⟨?_, ?_⟩,
      ⟨(shiftFunctorCompIsoId C (1 - n) (n - 1) (by abel)).app E⟩⟩
    · have h := (σ.slicing.shift_int_iff n (1 - n) E).2 hE
      rwa [show (n : ℝ) + ((1 - n : ℤ) : ℝ) = 1 by push_cast; ring] at h
    · rw [σ.Z.map_map_triangulatedK0_of_shift, hZ, smul_zero]
  · rintro ⟨F, hF, ⟨e⟩⟩
    obtain ⟨hF, hFZ⟩ := σ.zeroCharge_def.1 hF
    refine ⟨(σ.slicing.P n).prop_of_iso e ?_, ?_⟩
    · have h := (σ.slicing.shift_int_iff 1 (n - 1) F).2 hF
      rwa [show (1 : ℝ) + ((n - 1 : ℤ) : ℝ) = n by push_cast; ring] at h
    · rw [← TriangulatedK0.of_congr e, σ.Z.map_map_triangulatedK0_of_shift, hFZ, smul_zero]

/-- A weak pre-stability condition whose zero-charge part $`A^0(\sigma)` contains only zero objects
is a pre-stability condition: its nonzero semistable objects have nonzero central charge. -/
def toPreStabilityCondition (h : ∀ E, σ.zeroCharge E → IsZero E) : PreStabilityCondition v where
  slicing := σ.slicing
  Z := σ.Z
  mem_ray φ E hE hE' := by
    obtain ⟨m, hm₀, hm, hZ⟩ := σ.mem_ray φ E hE hE'
    refine ⟨m, hm₀.lt_of_ne fun hm' ↦ hE' ?_, hZ⟩
    obtain ⟨n, rfl⟩ := hm hm'.symm
    obtain ⟨F, hF, ⟨e⟩⟩ := (σ.P_intCast_and_Z_eq_zero_iff n).1 ⟨hE, by simp [hZ, ← hm']⟩
    exact ((shiftFunctor C (n - 1)).map_isZero (h F hF)).of_iso e.symm

/-- The slicing of {lean}`σ.toPreStabilityCondition h` is that of {lean}`σ`. -/
@[simp]
lemma toPreStabilityCondition_slicing (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toPreStabilityCondition h).slicing = σ.slicing :=
  (rfl)

/-- The central charge of {lean}`σ.toPreStabilityCondition h` is that of {lean}`σ`. -/
@[simp]
lemma toPreStabilityCondition_Z (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toPreStabilityCondition h).Z = σ.Z :=
  (rfl)

/-- *The formula for the action of $`\mathbb{C}` does not preserve weak pre-stability conditions
with $`A^0 \ne 0`.* If the zero-charge part $`A^0(\sigma)` has a nonzero object and the real number
{lean}`t` is not an integer, no weak pre-stability condition with slicing
{lean}`fun φ => σ.slicing.P (φ + t)` has central charge $`c \cdot Z` for a complex number {lean}`c`.
For $`c = \exp(-i\pi\lambda)` and $`t = \operatorname{Re} \lambda` this is the pair
$`(\exp(-i\pi\lambda) Z, \varphi \mapsto P(\varphi + \operatorname{Re} \lambda))` given by the
action of $`\lambda \in \mathbb{C}` on pre-stability conditions; for $`\lambda = 1/2`,
$`A^0(\sigma)` lands in the slice of phase $`1/2` with central charge zero. -/
theorem not_forall_Z_eq_mul_of_slicing_eq_shift (hE : σ.zeroCharge E) (hE' : ¬ IsZero E) {t : ℝ}
    (ht : ∀ n : ℤ, t ≠ n) {τ : WeakPreStabilityCondition v}
    (hτ : τ.slicing = σ.slicing.shift t) (c : ℂ) : ¬ ∀ x, τ.Z x = c * σ.Z x := by
  obtain ⟨hP, hZ⟩ := σ.zeroCharge_def.1 hE
  intro h
  refine τ.Z_ne_zero_of_mem (φ := 1 - t) ?_ hE' (fun n hn ↦ ht (1 - n) (by push_cast; linarith))
    (by rw [h, hZ, mul_zero])
  rw [hτ, Slicing.shift_def, sub_add_cancel]
  exact hP

end WeakPreStabilityCondition

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E : C}

/-- A pre-stability condition is a weak pre-stability condition: the central charge of a nonzero
semistable object lies on the open ray, so on the closed one. -/
def toWeakPreStabilityCondition : WeakPreStabilityCondition v where
  slicing := σ.slicing
  Z := σ.Z
  mem_ray φ E hE hE' := by
    obtain ⟨m, hm, hZ⟩ := σ.mem_ray φ E hE hE'
    exact ⟨m, hm.le, fun hm' ↦ absurd hm' hm.ne', hZ⟩

/-- The slicing of {lean}`σ.toWeakPreStabilityCondition` is that of {lean}`σ`. -/
@[simp]
lemma toWeakPreStabilityCondition_slicing : σ.toWeakPreStabilityCondition.slicing = σ.slicing :=
  (rfl)

/-- The central charge of {lean}`σ.toWeakPreStabilityCondition` is that of {lean}`σ`. -/
@[simp]
lemma toWeakPreStabilityCondition_Z : σ.toWeakPreStabilityCondition.Z = σ.Z :=
  (rfl)

/-- A pre-stability condition, as a weak one, has zero-charge part $`A^0 = 0`: its objects are
zero. -/
theorem isZero_of_zeroCharge (hE : σ.toWeakPreStabilityCondition.zeroCharge E) : IsZero E := by
  rw [WeakPreStabilityCondition.zeroCharge_def, toWeakPreStabilityCondition_slicing,
    toWeakPreStabilityCondition_Z] at hE
  by_contra hE'
  exact σ.Z_ne_zero_of_mem hE.1 hE' hE.2

/-- *$`A^0 = 0`*: the zero-charge part of a pre-stability condition, as a weak one, consists of the
zero objects. -/
theorem zeroCharge_toWeakPreStabilityCondition :
    σ.toWeakPreStabilityCondition.zeroCharge = (IsZero : ObjectProperty C) :=
  funext fun _ ↦ propext ⟨σ.isZero_of_zeroCharge,
    σ.toWeakPreStabilityCondition.zeroCharge.prop_of_isZero⟩

variable (v) in
/-- *Pre-stability conditions are the weak pre-stability conditions with $`A^0 = 0`.* A
pre-stability condition is a weak one whose zero-charge part contains only zero objects, and a weak
pre-stability condition whose zero-charge part contains only zero objects is a pre-stability
condition. -/
def equivWeakPreStabilityCondition :
    PreStabilityCondition v ≃
      {τ : WeakPreStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E} where
  toFun σ := ⟨σ.toWeakPreStabilityCondition, fun _ ↦ σ.isZero_of_zeroCharge⟩
  invFun τ := τ.val.toPreStabilityCondition τ.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- {name}`equivWeakPreStabilityCondition` sends {lean}`σ` to {lean}`σ.toWeakPreStabilityCondition`.
-/
@[simp]
lemma equivWeakPreStabilityCondition_apply_coe :
    (equivWeakPreStabilityCondition v σ : WeakPreStabilityCondition v) =
      σ.toWeakPreStabilityCondition :=
  (rfl)

/-- The inverse of {name}`equivWeakPreStabilityCondition` sends {lean}`τ` to
{lean}`τ.val.toPreStabilityCondition τ.property`. -/
@[simp]
lemma equivWeakPreStabilityCondition_symm_apply
    (τ : {τ : WeakPreStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E}) :
    (equivWeakPreStabilityCondition v).symm τ = τ.val.toPreStabilityCondition τ.property :=
  (rfl)

end PreStabilityCondition

end TauCeti
