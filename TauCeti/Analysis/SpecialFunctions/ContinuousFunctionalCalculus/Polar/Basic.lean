/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Algebra.Algebra.StrictPositivity

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar decomposition of an invertible element

Let $`A` be a unital star algebra with a real continuous functional calculus and a compatible order,
for instance a unital C⋆-algebra or the algebra {forward_lean}`Matrix n n 𝕜` of square matrices over
$`\mathbb{R}` or $`\mathbb{C}`. Every invertible $`a : A^x` factors uniquely as

$`a = \sqrt{a a^\star} \cdot u = u \cdot \sqrt{a^\star a}`

with $`u` unitary, the _polar decomposition_ of $`a`. The positive factors are the square roots
{name}`CFC.sqrt` applied to $`a \cdot \operatorname{star}(a)` and {name}`CFC.sqrt` applied to
$`\operatorname{star}(a) \cdot a` of the continuous functional calculus; they are strictly positive,
hence invertible, and the unitary factor is $`u = (\sqrt{a a^\star})^{-1} \cdot a`.

The factorization is unique in the strongest sense: if $`a = p \cdot v` with $`p \ge 0` and $`v`
unitary, then $`p = \sqrt{a a^\star}` and $`v` equals {forward}`Units.polarUnitary` $`a`, and
likewise for $`a = v \cdot p`. Consequently the polar decomposition is equivariant for unitary
multiplication on either side: for unitaries $`v`, $`w`, the positive factor of $`v a w` is the
conjugate $`v \sqrt{a a^\star} v^\star`, and its unitary factor is $`v u w`. The unitary factor of
$`a^\star` is $`u^\star`. For continuity under an isometric real continuous functional calculus, see
{module -checked}`TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity`.

For matrices, this is the decomposition of an invertible real matrix into a positive-definite
symmetric matrix times an orthogonal one, and of an invertible complex matrix into a
positive-definite Hermitian matrix times a unitary one; see
{module -checked}`TauCeti.Analysis.Matrix.Polar`.

Operators on Hilbert spaces and linear maps between inner product spaces have their own polar
decomposition $`T = U |T|` with a partial isometry $`U`, for maps that need not be invertible
({name (scope := "TauCeti.Analysis.InnerProductSpace.Polar.Bounded")}`ContinuousLinearMap.polarFactor`,
{name (scope := "TauCeti.Analysis.InnerProductSpace.Polar.Finite")}`LinearMap.polarFactor`). This
file instead works in an abstract algebra, where invertibility makes the factor an element of the
unitary submonoid $`\operatorname{unitary}(A)`, as needed for groups of units such as
$`\operatorname{GL}(n, \mathbb{C})` and their unitary subgroups.

## Main declarations

* {forward}`CFC.sqrt_unitary_mul_mul_star`, {forward}`CFC.rpow_unitary_mul_mul_star`: the square
  root and the real powers commute with conjugation by a unitary.
* {forward}`Units.polarUnitary` $`a`: the unitary factor of the polar decomposition of $`a`.
* {forward}`Units.sqrt_mul_star_mul_polarUnitary`, {forward}`Units.polarUnitary_mul_sqrt_star_mul`:
  the left and right polar decompositions $`a = \sqrt{a a^\star} u` and $`a = u \sqrt{a^\star a}`.
* {forward}`Units.mul_eq_iff_sqrt_mul_star_eq_and_polarUnitary_eq`,
  {forward}`Units.mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq`: uniqueness of both
  factorizations; {forward}`Units.sqrt_star_mul_eq`: the two positive factors are conjugate by the
  unitary factor.
* {forward}`Units.polarUnitary_unitary_mul_mul_unitary`,
  {forward}`Units.sqrt_unitary_mul_mul_unitary`: unitary equivariance;
  {forward}`Units.polarUnitary_neg`: the unitary factor is odd.
* {forward}`Units.coe_polarUnitary_map`: naturality of the unitary factor for unital star ring
  homomorphisms.
* {forward}`Units.polarUnitary_mul_eq_mul_polarUnitary`,
  {forward}`Units.polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary`: the unitary factor
  intertwines any two self-adjoint elements, and any two unitary elements, that $`a` intertwines.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Section 2.5 (the polar decomposition of
  $`\operatorname{GL}(n, \mathbb{R})` and $`\operatorname{GL}(n, \mathbb{C})`).
* Kenneth R. Davidson, _C⋆-Algebras by Example_, Fields Institute Monographs 6, American
  Mathematical Society, 1996, Section I.5 (the polar decomposition of an invertible element).
-/

public section

noncomputable section

open Ring
open scoped NNReal

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [StarOrderedRing A]

variable [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsSemitopologicalRing A] [T2Space A]

namespace CFC

/-- The square root commutes with conjugation by a unitary:
$`\sqrt{u x u^\star} = u \sqrt{x} u^\star`. Both sides vanish when {lean}`x` is not nonnegative. -/
theorem sqrt_unitary_mul_mul_star (u : unitary A) (x : A) :
    sqrt ((u : A) * x * star (u : A)) = u * sqrt x * star (u : A) := by
  by_cases hx : 0 ≤ x
  · refine sqrt_unique ?_ (star_right_conjugate_nonneg (sqrt_nonneg x) _)
    calc (u : A) * sqrt x * star (u : A) * ((u : A) * sqrt x * star (u : A))
        = u * sqrt x * (star (u : A) * u) * sqrt x * star (u : A) := by noncomm_ring
      _ = u * x * star (u : A) := by
        rw [Unitary.star_mul_self_of_mem u.property, mul_one, mul_assoc (u : A) (sqrt x),
          sqrt_mul_sqrt_self x]
  · have hux : ¬0 ≤ (u : A) * x * star (u : A) := by
      rwa [Unitary.isUnit_coe.star_right_conjugate_nonneg_iff]
    rw [sqrt_of_not_nonneg hx, sqrt_of_not_nonneg hux, mul_zero, zero_mul]

/-- Real powers commute with conjugation by a unitary: $`(u x u^\star)^s = u x^s u^\star`.
Conjugation by {lean}`u` is a continuous star algebra automorphism, which commutes with the
continuous functional calculus; when $`x^s` is the junk value $`0`, so is $`(u x u^\star)^s`. -/
theorem rpow_unitary_mul_mul_star (u : unitary A) (x : A) (s : ℝ) :
    ((u : A) * x * star (u : A)) ^ s = u * x ^ s * star (u : A) := by
  rw [rpow_def, rpow_def]
  by_cases hx : 0 ≤ x
  · by_cases hf : ContinuousOn (fun t : ℝ≥0 ↦ t ^ s) (spectrum ℝ≥0 x)
    · exact (StarAlgHomClass.map_cfc (S := ℝ) (Unitary.conjStarAlgAut ℝ A u) _ x hf
        ((continuous_mul_const _).comp (continuous_const_mul _)) hx
        (star_right_conjugate_nonneg hx _)).symm
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ (by simpa using hf),
        mul_zero, zero_mul]
  · have hux : ¬0 ≤ (u : A) * x * star (u : A) := by
      rwa [Unitary.isUnit_coe.star_right_conjugate_nonneg_iff]
    rw [cfc_apply_of_not_predicate _ hx, cfc_apply_of_not_predicate _ hux, mul_zero, zero_mul]

end CFC

namespace Units

variable (a : Aˣ)

/-- The positive factor $`\sqrt{a a^\star}` of the polar decomposition of a unit is strictly
positive. -/
theorem isStrictlyPositive_sqrt_mul_star :
    IsStrictlyPositive (CFC.sqrt ((a : A) * star (a : A))) :=
  (isStrictlyPositive_mul_star a).sqrt

/-- The positive factor $`\sqrt{a^\star a}` of the right polar decomposition of a unit is strictly
positive. -/
theorem isStrictlyPositive_sqrt_star_mul :
    IsStrictlyPositive (CFC.sqrt (star (a : A) * a)) :=
  (isStrictlyPositive_star_mul a).sqrt

/-- The unitary factor $`u = (\sqrt{a a^\star})^{-1} a` of the polar decomposition
$`a = \sqrt{a a^\star} u` of a unit {lean}`a`. -/
def polarUnitary : unitary A :=
  ⟨(CFC.sqrt ((a : A) * star (a : A)))⁻¹ʳ * a, by
    -- `p = √(a a⋆)` is invertible and self-adjoint with `p p = a a⋆`, so `p⁻¹ a (p⁻¹ a)⋆ = 1`.
    have key {p : A} (hp : IsUnit p) (hps : IsSelfAdjoint p) (hpp : p * p = a * star (a : A)) :
        p⁻¹ʳ * a ∈ unitary A := by
      refine (hp.ringInverse.mul a.isUnit).mem_unitary_iff_mul_star_self.2 ?_
      rw [star_mul, ← inverse_star, hps.star_eq, mul_assoc, ← mul_assoc (a : A), ← hpp,
        ← mul_assoc, ← mul_assoc, inverse_mul_cancel _ hp, one_mul, mul_inverse_cancel _ hp]
    exact key (isStrictlyPositive_sqrt_mul_star a).isUnit (CFC.sqrt_nonneg _).isSelfAdjoint
      (CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg (a : A)))⟩

/-- The unitary factor of {lean}`a` is $`(\sqrt{a a^\star})^{-1} a`. -/
theorem coe_polarUnitary :
    (a.polarUnitary : A) = (CFC.sqrt ((a : A) * star (a : A)))⁻¹ʳ * a :=
  (rfl)

/-- *The polar decomposition* $`a = \sqrt{a a^\star} u` of a unit, with $`u` $`=`
{lean}`a.polarUnitary` unitary. -/
@[simp]
theorem sqrt_mul_star_mul_polarUnitary :
    CFC.sqrt ((a : A) * star (a : A)) * a.polarUnitary = a := by
  rw [coe_polarUnitary, ← mul_assoc,
    mul_inverse_cancel _ (isStrictlyPositive_sqrt_mul_star a).isUnit, one_mul]

/-- *Uniqueness of the positive factor.* If $`a = p v` with $`p \ge 0` and {lean}`v` unitary, then
{lean}`p` is $`\sqrt{a a^\star}`. -/
theorem sqrt_mul_star_eq_of_mul_eq {p : A} (hp : 0 ≤ p) {v : unitary A} (h : p * v = a) :
    CFC.sqrt ((a : A) * star (a : A)) = p := by
  refine CFC.sqrt_unique ?_ hp
  rw [← h, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (v : A),
    Unitary.mul_star_self_of_mem v.property, one_mul]

/-- *Uniqueness of the unitary factor.* If $`a = p v` with $`p \ge 0` and {lean}`v` unitary, then
{lean}`v` is {lean}`a.polarUnitary`. -/
theorem polarUnitary_eq_of_mul_eq {p : A} (hp : 0 ≤ p) {v : unitary A} (h : p * v = a) :
    a.polarUnitary = v := by
  refine Subtype.ext ?_
  rw [coe_polarUnitary, sqrt_mul_star_eq_of_mul_eq a hp h, ← h, ← mul_assoc,
    inverse_mul_cancel _ ?_, one_mul]
  rw [← sqrt_mul_star_eq_of_mul_eq a hp h]
  exact (isStrictlyPositive_sqrt_mul_star a).isUnit

/-- The polar decomposition characterizes its two factors: $`a = p v` with $`p \ge 0` and {lean}`v`
unitary exactly when $`p = \sqrt{a a^\star}` and {lean}`v = a.polarUnitary`. -/
theorem mul_eq_iff_sqrt_mul_star_eq_and_polarUnitary_eq {p : A} (hp : 0 ≤ p) {v : unitary A} :
    p * v = a ↔ CFC.sqrt ((a : A) * star (a : A)) = p ∧ a.polarUnitary = v := by
  refine ⟨fun h ↦ ⟨sqrt_mul_star_eq_of_mul_eq a hp h, polarUnitary_eq_of_mul_eq a hp h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact sqrt_mul_star_mul_polarUnitary a

/-- The two positive factors are conjugate by the unitary factor:
$`\sqrt{a^\star a} = u^\star \sqrt{a a^\star} u`. -/
theorem sqrt_star_mul_eq :
    CFC.sqrt (star (a : A) * a) =
      star (a.polarUnitary : A) * CFC.sqrt ((a : A) * star (a : A)) * a.polarUnitary := by
  refine CFC.sqrt_unique ?_ (star_left_conjugate_nonneg (CFC.sqrt_nonneg _) _)
  have hp := (CFC.sqrt_nonneg ((a : A) * star (a : A))).isSelfAdjoint.star_eq
  conv_rhs => rw [← sqrt_mul_star_mul_polarUnitary a]
  rw [star_mul, hp]
  calc star (a.polarUnitary : A) * CFC.sqrt ((a : A) * star (a : A)) * a.polarUnitary *
        (star (a.polarUnitary : A) * CFC.sqrt ((a : A) * star (a : A)) * a.polarUnitary)
      = star (a.polarUnitary : A) * CFC.sqrt ((a : A) * star (a : A)) *
          ((a.polarUnitary : A) * star (a.polarUnitary : A)) *
          CFC.sqrt ((a : A) * star (a : A)) * a.polarUnitary := by noncomm_ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem a.polarUnitary.property, mul_one]; noncomm_ring

/-- *The right polar decomposition* $`a = u \sqrt{a^\star a}` of a unit, with the same unitary
factor $`u` $`=` {lean}`a.polarUnitary` as the left one. -/
@[simp]
theorem polarUnitary_mul_sqrt_star_mul :
    a.polarUnitary * CFC.sqrt (star (a : A) * a) = a := by
  rw [sqrt_star_mul_eq, ← mul_assoc, ← mul_assoc,
      Unitary.mul_star_self_of_mem a.polarUnitary.property,
    one_mul, sqrt_mul_star_mul_polarUnitary]

/-- For invertible {lean}`x` and strictly positive {lean}`b`, the right polar decomposition of
$`\operatorname{sqrt}(b) \cdot x` has positive factor
$`\operatorname{sqrt}(\operatorname{star}(x) \cdot b \cdot x)`. -/
theorem _root_.IsUnit.exists_unitary_mul_sqrt_star_left_conjugate {b x : A} (hx : IsUnit x)
    (hb : IsStrictlyPositive b) :
    ∃ u : unitary A, (u : A) * CFC.sqrt (star x * b * x) = CFC.sqrt b * x := by
  obtain ⟨y, hy⟩ := hb.sqrt.isUnit.mul hx
  have hy' : star (y : A) * (y : A) = star x * b * x := by
    rw [hy, star_mul, hb.sqrt.isSelfAdjoint.star_eq, mul_assoc (star x) (CFC.sqrt b),
      ← mul_assoc (CFC.sqrt b), CFC.sqrt_mul_sqrt_self _ hb.nonneg, mul_assoc]
  rw [← hy', ← hy]
  exact ⟨y.polarUnitary, y.polarUnitary_mul_sqrt_star_mul⟩

/-- *Uniqueness of the right positive factor.* If $`a = v q` with {lean}`v` unitary and $`q \ge 0`,
then {lean}`q` is $`\sqrt{a^\star a}`. -/
theorem sqrt_star_mul_eq_of_mul_eq {q : A} (hq : 0 ≤ q) {v : unitary A} (h : v * q = a) :
    CFC.sqrt (star (a : A) * a) = q := by
  refine CFC.sqrt_unique ?_ hq
  rw [← h, star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star (v : A)),
    Unitary.star_mul_self_of_mem v.property, one_mul]

/-- *Uniqueness of the unitary factor, on the right.* If $`a = v q` with {lean}`v` unitary and
$`q \ge 0`, then {lean}`v` is {lean}`a.polarUnitary`. -/
theorem polarUnitary_eq_of_mul_eq' {q : A} (hq : 0 ≤ q) {v : unitary A} (h : v * q = a) :
    a.polarUnitary = v := by
  refine polarUnitary_eq_of_mul_eq a (star_right_conjugate_nonneg hq (v : A)) ?_
  rw [mul_assoc, Unitary.star_mul_self_of_mem v.property, mul_one, h]

/-- The right polar decomposition characterizes its two factors: $`a = v q` with {lean}`v` unitary
and $`q \ge 0` exactly when {lean}`v = a.polarUnitary` and $`q = \sqrt{a^\star a}`. -/
theorem mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq {q : A} (hq : 0 ≤ q) {v : unitary A} :
    v * q = a ↔ a.polarUnitary = v ∧ CFC.sqrt (star (a : A) * a) = q := by
  refine ⟨fun h ↦ ⟨polarUnitary_eq_of_mul_eq' a hq h, sqrt_star_mul_eq_of_mul_eq a hq h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact polarUnitary_mul_sqrt_star_mul a

/-! ### Special cases and equivariance -/

/-- A unitary is its own unitary factor. -/
@[simp]
theorem polarUnitary_toUnits (v : unitary A) : (Unitary.toUnits v).polarUnitary = v :=
  polarUnitary_eq_of_mul_eq _ zero_le_one (one_mul _)

/-- A nonnegative unit has trivial unitary factor. -/
theorem polarUnitary_eq_one {a : Aˣ} (ha : 0 ≤ (a : A)) : a.polarUnitary = 1 :=
  polarUnitary_eq_of_mul_eq a ha (mul_one _)

/-- The identity has trivial unitary factor. -/
@[simp]
theorem polarUnitary_one : (1 : Aˣ).polarUnitary = 1 :=
  polarUnitary_eq_one zero_le_one

/-- The unitary factor of the adjoint is the adjoint of the unitary factor. -/
@[simp]
theorem polarUnitary_star : (star a).polarUnitary = star a.polarUnitary := by
  refine polarUnitary_eq_of_mul_eq _ (CFC.sqrt_nonneg (star (a : A) * a)) ?_
  have h := congrArg star (polarUnitary_mul_sqrt_star_mul a)
  rw [star_mul, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq] at h
  rw [Unitary.coe_star, coe_star, h]

/-- The polar decomposition of $`v a w`, for unitaries {lean}`v` and {lean}`w`: it is
$`(v \sqrt{a a^\star} v^\star)(v u w)`. -/
private theorem unitary_mul_mul_unitary_eq (v w : unitary A) :
    (v : A) * CFC.sqrt ((a : A) * star (a : A)) * star (v : A) *
        ((v * a.polarUnitary * w : unitary A) : A) =
      ((Unitary.toUnits v * a * Unitary.toUnits w : Aˣ) : A) := by
  simp only [Units.val_mul, Unitary.val_toUnits_apply, Submonoid.coe_mul]
  conv_rhs => rw [← sqrt_mul_star_mul_polarUnitary a]
  calc (v : A) * CFC.sqrt ((a : A) * star (a : A)) * star (v : A) *
        ((v : A) * a.polarUnitary * w)
      = v * CFC.sqrt ((a : A) * star (a : A)) * (star (v : A) * v) * a.polarUnitary * w := by
        noncomm_ring
    _ = _ := by rw [Unitary.star_mul_self_of_mem v.property, mul_one, mul_assoc (v : A)]

/-- *Unitary equivariance of the unitary factor.* For unitaries {lean}`v` and {lean}`w`, the unitary
factor of $`v a w` is $`v u w`. -/
@[simp]
theorem polarUnitary_unitary_mul_mul_unitary (v w : unitary A) :
    (Unitary.toUnits v * a * Unitary.toUnits w).polarUnitary = v * a.polarUnitary * w :=
  polarUnitary_eq_of_mul_eq _
    (star_right_conjugate_nonneg (CFC.sqrt_nonneg ((a : A) * star (a : A))) (v : A))
    (unitary_mul_mul_unitary_eq a v w)

/-- The unitary factor is odd: the unitary factor of $`-a = \sqrt{a a^\star} (-u)` is $`-u`. -/
@[simp]
theorem polarUnitary_neg : (-a).polarUnitary = -a.polarUnitary :=
  polarUnitary_eq_of_mul_eq _ (CFC.sqrt_nonneg ((a : A) * star (a : A))) <| by
    rw [Unitary.coe_neg, mul_neg, sqrt_mul_star_mul_polarUnitary, Units.val_neg]

/-- *Unitary equivariance of the positive factor.* For unitaries {lean}`v` and {lean}`w`, the
positive factor of $`v a w` is the conjugate $`v \sqrt{a a^\star} v^\star`. -/
theorem sqrt_unitary_mul_mul_unitary (v w : unitary A) :
    CFC.sqrt (((Unitary.toUnits v * a * Unitary.toUnits w : Aˣ) : A) *
        star ((Unitary.toUnits v * a * Unitary.toUnits w : Aˣ) : A)) =
      v * CFC.sqrt ((a : A) * star (a : A)) * star (v : A) :=
  sqrt_mul_star_eq_of_mul_eq _
    (star_right_conjugate_nonneg (CFC.sqrt_nonneg ((a : A) * star (a : A))) (v : A))
    (unitary_mul_mul_unitary_eq a v w)


/-- *Naturality of the unitary factor*: a unital star ring homomorphism sends the unitary factor
of {lean}`a` to the unitary factor of the image of {lean}`a`. -/
theorem coe_polarUnitary_map {B : Type*} [PartialOrder B] [Ring B] [StarRing B]
    [StarOrderedRing B] [TopologicalSpace B] [Algebra ℝ B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint]
    [IsSemitopologicalRing B] [T2Space B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    [StarHomClass F A B] (φ : F) :
    ((Units.map (φ : A →* B) a).polarUnitary : B) = φ (a.polarUnitary : A) :=
  congrArg Subtype.val (polarUnitary_eq_of_mul_eq (v := ⟨_, Unitary.map_mem φ a.polarUnitary.prop⟩)
    _ (map_nonneg φ (CFC.sqrt_nonneg ((a : A) * star (a : A))))
    (by simp [← map_mul, sqrt_mul_star_mul_polarUnitary]))

/-- *The unitary factor intertwines what {lean}`a` intertwines.* If {lean}`(a : A) * x = y * a` and
{lean}`x * star (a : A) = star (a : A) * y`, then also $`u x = y u` for the unitary factor $`u` $`=`
{lean}`a.polarUnitary`. The second hypothesis follows from the first when {lean}`x` and {lean}`y`
are both self-adjoint ({forward}`Units.polarUnitary_mul_eq_mul_polarUnitary`) or both unitary
({forward}`Units.polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary`). -/
theorem polarUnitary_mul_eq_mul_polarUnitary_of_mul_star_eq {x y : A}
    (h : (a : A) * x = y * a) (h' : x * star (a : A) = star (a : A) * y) :
    (a.polarUnitary : A) * x = y * a.polarUnitary := by
  -- `y` commutes with `a a⋆`, hence with its square root and the inverse of that square root.
  have hc : Commute ((a : A) * star (a : A)) y := by
    rw [Commute, SemiconjBy, mul_assoc, ← h', ← mul_assoc, h, mul_assoc]
  obtain ⟨s, hs⟩ := (isStrictlyPositive_sqrt_mul_star a).isUnit
  have hinv : Commute (CFC.sqrt ((a : A) * star (a : A)))⁻¹ʳ y := by
    rw [← hs, inverse_unit]
    have hsq : Commute (CFC.sqrt ((a : A) * star (a : A))) y := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ (mul_star_self_nonneg _)]
      exact (IsSelfAdjoint.mul_star_self (a : A)).commute_cfc hc _
    exact (hs ▸ hsq).units_inv_left
  rw [coe_polarUnitary, mul_assoc, h, ← mul_assoc, hinv.eq, mul_assoc]

/-- *The unitary factor intertwines what {lean}`a` intertwines.* If {lean}`(a : A) * x = y * a` for
self-adjoint {lean}`x` and {lean}`y`, then also $`u x = y u` for the unitary factor $`u` $`=`
{lean}`a.polarUnitary`. In particular, if {lean}`a` conjugates a projection $`p` to a projection
$`q`, then so does the unitary $`u`. -/
theorem polarUnitary_mul_eq_mul_polarUnitary {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (h : (a : A) * x = y * a) :
    (a.polarUnitary : A) * x = y * a.polarUnitary :=
  polarUnitary_mul_eq_mul_polarUnitary_of_mul_star_eq a h <| by
    simpa only [star_mul, hx.star_eq, hy.star_eq] using congrArg star h

/-- *The unitary factor intertwines the unitaries that {lean}`a` intertwines.* If
{lean}`(a : A) * x = y * a` for unitary {lean}`x` and {lean}`y`, then also $`u x = y u` for the
unitary factor $`u` $`=` {lean}`a.polarUnitary`. In particular, if an invertible {lean}`a`
conjugates a unitary {lean}`y` to a unitary {lean}`x`, then so does the unitary $`u`. -/
theorem polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary {x y : A}
    (hx : x ∈ unitary A) (hy : y ∈ unitary A) (h : (a : A) * x = y * a) :
    (a.polarUnitary : A) * x = y * a.polarUnitary :=
  polarUnitary_mul_eq_mul_polarUnitary_of_mul_star_eq a h <| by
    -- `x⋆ a⋆ = a⋆ y⋆`; multiply by `x` on the left and by `y` on the right.
    have h' : star x * star (a : A) = star (a : A) * star y := by
      simpa only [star_mul] using congrArg star h
    calc x * star (a : A) = x * (star (a : A) * star y) * y := by
          rw [mul_assoc x, mul_assoc (star (a : A)), Unitary.star_mul_self_of_mem hy, mul_one]
      _ = x * (star x * star (a : A)) * y := by rw [h']
      _ = star (a : A) * y := by rw [← mul_assoc x, Unitary.mul_star_self_of_mem hx, one_mul]

end Units
