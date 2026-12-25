/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.TorusCharacter
import TauCeti.Analysis.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{Spin}^c` lift of the rotations of an oriented plane

Let $`u, w` be orthogonal vectors with $`Q(u) \cdot Q(w) = 1`, for instance an orthonormal pair for
$`Q(v) = -\|v\|^2`. The circle subgroup {name}`CliffordAlgebra.spinCircle`,
$`y \mapsto \operatorname{Re} y + \operatorname{Im} y J` with $`J = \iota u \iota w`, is a double
cover of the rotations of the plane of $`u` and $`w`: when $`Q(u) < 0` the element $`y` rotates that
plane, oriented by $`(u, w)`, by $`y^2` (when $`Q(u) > 0` it rotates it by $`y^{-2}`). In
$`\operatorname{Spin}^c(Q)` this double cover is undone by twisting with the same circle element.
The class

$`[\operatorname{Re} y + \operatorname{Im} y J, y] \in \operatorname{Spin}^c(Q)`

depends only on $`z = y^2`, because replacing $`y` by $`-y` changes the sign of both entries
({forward}`CliffordAlgebra.spinCGroup.mk_spinCircle_neg`). This defines a homomorphism
$`\operatorname{spinCCircle} : U(1) \to \operatorname{Spin}^c(Q)`. Since
$`\cos (\theta / 2) + \sin (\theta / 2) J` is $`\exp(\theta(J) / 2)`, its angle form is

$`\operatorname{spinCCircle}(\exp(i \theta)) = [\exp(\theta J / 2), \exp(i \theta / 2)]`

({forward}`CliffordAlgebra.spinCCircle_exp`). At $`\theta = 2\pi` both entries equal $`-1`, and
$`[-1, -1] = 1`. When $`Q(u) < 0` the rotation of
{forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` $`z` is the rotation of the plane,
oriented by $`(u, w)`, by $`z`, fixing the orthogonal complement (when $`Q(u) > 0` it is the
rotation by $`z^{-1}`); its determinant character is $`z`. So
{forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` lifts
$`z \mapsto (\text{its rotation}, z)` along
$`\operatorname{Spin}^c(Q) \to \operatorname{SO}(Q) \times U(1)`. For a finite-dimensional
nondegenerate form it is the only homomorphism from the circle doing so
({forward}`CliffordAlgebra.eq_spinCCircle`).

This is the structure-group form of the canonical $`\operatorname{Spin}^c` structure of an oriented
plane field $`\xi` on an oriented Riemannian three-manifold. The oriented orthonormal frames adapted
to $`\xi` form a circle bundle, and the $`\operatorname{Spin}^c` structure is associated to it
through {forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle`; its determinant line is
$`\xi`, regarded as a complex line. The construction is natural under quadratic isometries
({forward}`CliffordAlgebra.spinCGroupMap_spinCCircle`). In particular it is compatible with the
stabilization $`V \to \mathbb{R} \times V` by a line, which turns the three-dimensional structure on
$`Y` into a four-dimensional one on $`S^1 \times Y`.

In dimension four, take $`Q(v) = -\|v\|^2`, a positively oriented orthonormal basis
$`(b_0, b_1, b_2, b_3)` and the plane $`\langle b_2, b_3\rangle`. The element
{forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` $`z` acts on each half-spinor space
with weights $`1` and $`z` on the two eigenspaces of $`c(b_0) c(b_1)`. On $`W^+` it fixes the
$`-i`-eigenspace of $`c(b_0) c(b_1)` and multiplies its $`i`-eigenspace by $`z`. On $`W^-` the roles
of the two eigenspaces are exchanged. Since $`c(b_2) c(b_3) = c(b_0) c(b_1)` on $`W^+`, these are
the $`-2i`- and $`2i`-eigenspaces of $`c(b_0) c(b_1) + c(b_2) c(b_3)` in $`W^+`: the circle acts
trivially on the first and through its determinant character on the second.

## Main definitions

* {forward}`CliffordAlgebra.spinCCircle` (with arguments Q, hQ, u, w, huw, h): the homomorphism
  $`U(1) \to \operatorname{Spin}^c(Q)`,
  $`y^2 \mapsto [\operatorname{Re} y + \operatorname{Im} y \iota u \iota w, y]`.

## Main results

* {forward}`CliffordAlgebra.spinCGroup.mk_spinCircle_neg`:
  $`[\operatorname{Re} y + \operatorname{Im}(y, J), y]` is unchanged when $`y` is replaced by $`-y`.
* {forward}`CliffordAlgebra.spinCCircle_sq` and {forward}`CliffordAlgebra.spinCCircle_exp`: the
  defining formula and its angle form.
* {forward}`CliffordAlgebra.det_spinCCircle`: the determinant character of
  {forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` $`z` is $`z`.
* {forward}`CliffordAlgebra.toSpecialOrthogonal_spinCCircle_apply_left`,
  {forward}`CliffordAlgebra.toSpecialOrthogonal_spinCCircle_apply_right` and
  {forward}`CliffordAlgebra.toSpecialOrthogonal_spinCCircle_apply_of_isOrtho`:
  {forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` $`z` rotates the plane of $`u` and
  $`w`, oriented by $`(u, w)`, by $`z` when $`Q(u) < 0` (by $`z^{-1}` when $`Q(u) > 0`) and fixes
  the vectors orthogonal to it.
* {forward}`CliffordAlgebra.eq_spinCCircle`: uniqueness of a homomorphic lift of these rotations
  with determinant character the identity.
* {forward}`CliffordAlgebra.spinCGroupMap_spinCCircle`: naturality under quadratic isometries.
* {forward}`CliffordAlgebra.coe_spinCGroupHalfSpinRep_one_spinCCircle_apply_of_eq_I_smul`,
  {forward}`CliffordAlgebra.coe_spinCGroupHalfSpinRep_one_spinCCircle_apply_of_eq_neg_I_smul`,
  {forward}`CliffordAlgebra.coe_spinCGroupHalfSpinRep_neg_one_spinCCircle_apply_of_eq_I_smul` and
  {forward}`CliffordAlgebra.coe_spinCGroupHalfSpinRep_neg_one_spinCCircle_apply_of_eq_neg_I_smul`:
  the weights of the half-spin representations of $`\operatorname{Spin}^c(4)` on the lift of the
  rotations of $`\langle b_2, b_3\rangle`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field).
-/

public section

noncomputable section

open Module Module.End

namespace CliffordAlgebra

section Lift

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M} (hQ : Q ≠ 0)
  {u w : M} (huw : Q.IsOrtho u w) (h : Q u * Q w = 1)

/-- *Simultaneous sign change*:
$`[-(\operatorname{Re} y + \operatorname{Im}(y, J)), -y] = [\operatorname{Re} y + \operatorname{Im}(y, J), y]`
in $`\operatorname{Spin}^c(Q)`, where $`J = \iota u \iota w`. -/
theorem spinCGroup.mk_spinCircle_neg (y : Circle) :
    spinCGroup.mk Q hQ (spinCircle Q u w huw h (-y), -y) =
      spinCGroup.mk Q hQ (spinCircle Q u w huw h y, y) := by
  rw [← neg_one_mul y, map_mul, spinCircle_neg_one, ← Prod.mk_mul_mk, map_mul,
    spinCGroup.mk_negOne_neg_one, one_mul]

/-- The class $`[\operatorname{Re} y + \operatorname{Im}(y, J), y]` is trivial when $`y^2 = 1`. -/
private theorem mk_spinCircle_eq_one_of_sq_eq_one {y : Circle} (hy : y ^ 2 = 1) :
    spinCGroup.mk Q hQ (spinCircle Q u w huw h y, y) = 1 := by
  have hy' := congrArg ((↑) : Circle → ℂ) hy
  rw [Circle.coe_pow, Circle.coe_one, sq, mul_self_eq_one_iff] at hy'
  rcases hy' with hy' | hy'
  · rw [show y = 1 from Circle.ext (by simpa using hy'), map_one, Prod.mk_one_one, map_one]
  · rw [show y = -1 from Circle.ext (by simpa using hy'), spinCircle_neg_one,
      spinCGroup.mk_negOne_neg_one]

variable (Q u w) in
/-- *The $`\operatorname{Spin}^c` lift of the rotations of an oriented plane.* For orthogonal
$`u, w` with {lean}`Q u * Q w = 1` and $`J = \iota u \iota w`, the homomorphism
$`U(1) \to \operatorname{Spin}^c(Q)` sending $`y^2` to
$`[\operatorname{Re} y + \operatorname{Im}(y, J), y]`; the class does not depend on the choice of
square root $`y` ({name}`CliffordAlgebra.spinCGroup.mk_spinCircle_neg`). The element $`z` rotates
the plane of {lean}`u` and {lean}`w`, oriented by $`(u, w)`, by $`z` when {lean}`Q u < 0` and by
$`z^{-1}` when {lean}`Q u > 0`; its determinant character is $`z`. -/
def spinCCircle : Circle →* spinCGroup Q hQ :=
  (powMonoidHom 2 : Circle →* Circle).liftOfRightInverse
    (fun z ↦ (z.exists_pow_nat_eq two_ne_zero).choose)
    (fun z ↦ (z.exists_pow_nat_eq two_ne_zero).choose_spec)
    ⟨(spinCGroup.mk Q hQ).comp ((spinCircle Q u w huw h).prod (MonoidHom.id Circle)),
      fun _ hy ↦ mk_spinCircle_eq_one_of_sq_eq_one hQ huw h hy⟩

/-- *The defining formula*:
$`\operatorname{spinCCircle}(y^2) = [\operatorname{Re} y + \operatorname{Im} y \iota u \iota w, y]`.
-/
@[simp]
theorem spinCCircle_sq (y : Circle) :
    spinCCircle Q hQ u w huw h (y ^ 2) = spinCGroup.mk Q hQ (spinCircle Q u w huw h y, y) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y

/-- *The angle form*:
$`\operatorname{spinCCircle}(\exp(i \theta)) = [\exp(\theta J / 2), \exp(i \theta / 2)]`, where
$`\exp(\theta(J) / 2) = \cos(\theta / 2) + \sin(\theta / 2, J)` is the circle element
$`\exp(i(\theta) / 2)` of {name}`spinCircle`. -/
theorem spinCCircle_exp (θ : ℝ) :
    spinCCircle Q hQ u w huw h (Circle.exp θ) =
      spinCGroup.mk Q hQ (spinCircle Q u w huw h (Circle.exp (θ / 2)), Circle.exp (θ / 2)) := by
  rw [← spinCCircle_sq, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero]

/-- *The determinant character of {forward (full := CliffordAlgebra.spinCCircle)}`spinCCircle` $`z`
is {lean}`z`.* -/
@[simp]
theorem det_spinCCircle (z : Circle) :
    spinCGroup.det Q hQ (spinCCircle Q hQ u w huw h z) = z := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCCircle_sq, spinCGroup.det_mk]

/-- *{name}`spinCCircle` rotates its plane, first vector.* The element {lean}`z` moves {lean}`u` to
$`\operatorname{Re}(z, u) - \operatorname{Im}(z, Q, u, w)`; for {lean}`Q u = -1` this is the
rotation of {lean}`u` towards {lean}`w` by {lean}`z`, and for {lean}`Q u = 1` the rotation by
$`z^{-1}`. -/
@[simp]
theorem toSpecialOrthogonal_spinCCircle_apply_left (z : Circle) :
    (spinCGroup.toSpecialOrthogonal Q hQ (spinCCircle Q hQ u w huw h z) : M ≃ₗ[ℝ] M) u =
      (z : ℂ).re • u - ((z : ℂ).im * Q u) • w := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCCircle_sq, spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply,
    spinVectorAction_spinCircle_left huw h, Circle.coe_pow]

/-- *{name}`spinCCircle` rotates its plane, second vector.* The element {lean}`z` moves {lean}`w` to
$`\operatorname{Re}(z, w) + \operatorname{Im}(z, Q, w, u)`; for {lean}`Q w = -1` this is the
rotation of {lean}`w` away from {lean}`u` by {lean}`z`, and for {lean}`Q w = 1` the rotation by
$`z^{-1}`. -/
@[simp]
theorem toSpecialOrthogonal_spinCCircle_apply_right (z : Circle) :
    (spinCGroup.toSpecialOrthogonal Q hQ (spinCCircle Q hQ u w huw h z) : M ≃ₗ[ℝ] M) w =
      (z : ℂ).re • w + ((z : ℂ).im * Q w) • u := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCCircle_sq, spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply,
    spinVectorAction_spinCircle_right huw h, Circle.coe_pow]

/-- *{name}`spinCCircle` fixes the orthogonal complement of its plane.* -/
@[simp]
theorem toSpecialOrthogonal_spinCCircle_apply_of_isOrtho {v : M} (hu : Q.IsOrtho u v)
    (hw : Q.IsOrtho w v) (z : Circle) :
    (spinCGroup.toSpecialOrthogonal Q hQ (spinCCircle Q hQ u w huw h z) : M ≃ₗ[ℝ] M) v = v := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCCircle_sq, spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply,
    spinVectorAction_spinCircle_of_isOrtho huw h hu hw]

/-- *Uniqueness of the lift.* For a finite-dimensional nondegenerate form, a homomorphism
$`U(1) \to \operatorname{Spin}^c(Q)` with the same rotations as {name}`spinCCircle` and with the
identity as determinant character is {name}`spinCCircle`. -/
theorem eq_spinCCircle [FiniteDimensional ℝ M] (hQn : Q.Nondegenerate)
    {φ : Circle →* spinCGroup Q hQ}
    (hrot : (spinCGroup.toSpecialOrthogonal Q hQ).comp φ =
      (spinCGroup.toSpecialOrthogonal Q hQ).comp (spinCCircle Q hQ u w huw h))
    (hdet : (spinCGroup.det Q hQ).comp φ = MonoidHom.id Circle) :
    φ = spinCCircle Q hQ u w huw h := by
  refine spinCGroup.hom_ext_of_isSquare Q hQ hQn Circle.isSquare (MonoidHom.ext fun z ↦ ?_)
  simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, det_spinCCircle]
  exact Prod.ext (DFunLike.congr_fun hrot z) (DFunLike.congr_fun hdet z)

/-- *Naturality under quadratic isometries*: the map of $`\operatorname{Spin}^c` groups induced by
{lean}`f` carries the lift of the rotations of the plane of {lean}`u` and {lean}`w` to the lift of
the rotations of the plane of {lean}`f u` and {lean}`f w`. For the stabilization
$`V \to \mathbb{R} \times V` by a line, this extends the plane lift on $`V` to
$`\mathbb{R} \times V`. -/
theorem spinCGroupMap_spinCCircle {N : Type*} [AddCommGroup N] [Module ℝ N]
    {P : QuadraticForm ℝ N} (f : Q →qᵢ P) (hP : P ≠ 0) (huw' : P.IsOrtho (f u) (f w))
    (h' : P (f u) * P (f w) = 1) (z : Circle) :
    f.spinCGroupMap hQ hP (spinCCircle Q hQ u w huw h z) =
      spinCCircle P hP (f u) (f w) huw' h' z := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCCircle_sq, spinCCircle_sq, QuadraticMap.Isometry.spinCGroupMap_mk,
    QuadraticMap.Isometry.spinGroupMap_spinCircle f huw h huw' h']

end Lift

/-! ### The weights on the half-spinors in dimension four -/

section HalfSpin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (hQ₀ : Q ≠ 0) (b : OrthonormalBasis (Fin 4) ℝ V)
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) {o : Orientation ℝ V (Fin 4)} (hb : b.toBasis.orientation = o)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)

omit [Fact (finrank ℝ V = 4)] in
/-- The circle subgroup of $`\langle b_2, b_3\rangle` is the torus element $`(1, y)`. -/
private theorem spinCircle_eq_spinTorus (y : Circle) :
    spinCircle Q (b 2) (b 3) (b.isOrtho_apply hQ (by decide)) (b.map_apply_mul_map_apply hQ 2 3)
      y = b.spinTorus hQ (1, y) := by
  rw [OrthonormalBasis.spinTorus_apply, map_one, one_mul]

/-- On each eigenspace of the chirality, $`\operatorname{spinCCircle}(y^2)` acts as {lean}`y` times
the torus element $`(1, y)`. -/
private theorem spinCGroupHalfSpinRep_spinCCircle_sq (ε : ℂ) (y : Circle) :
    spinCGroupHalfSpinRep o ρ ε hQ₀
        (spinCCircle Q hQ₀ (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) (y ^ 2)) =
      (y : ℂ) • halfSpinRep o ρ ε (b.spinTorus hQ (1, y)) := by
  rw [spinCCircle_sq, spinCGroupHalfSpinRep_mk, spinCHalfSpinRep_apply,
    spinCircle_eq_spinTorus b hQ]

include hb

/-- *The weight {lean}`z` on $`W^+`*: the lift of the rotations of $`\langle b_2, b_3\rangle` acts
by {lean}`z` on a positive half-spinor on which $`c(b_0) c(b_1)` acts by $`i`. -/
theorem coe_spinCGroupHalfSpinRep_one_spinCCircle_apply_of_eq_I_smul (z : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) 1}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = Complex.I • (ψ : W)) :
    (spinCGroupHalfSpinRep o ρ 1 hQ₀
        (spinCCircle Q hQ₀ (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) z) ψ : W) = (z : ℂ) • (ψ : W) := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCGroupHalfSpinRep_spinCCircle_sq hQ₀ b hQ, halfSpinRep_one_spinTorus b hQ ρ hb,
    one_mul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_I_smul b hQ o ρ y hψ, smul_smul]
  simp [sq]

/-- *The weight $`1` on $`W^+`*: the lift of the rotations of $`\langle b_2, b_3\rangle` fixes a
positive half-spinor on which $`c(b_0) c(b_1)` acts by $`-i`. -/
theorem coe_spinCGroupHalfSpinRep_one_spinCCircle_apply_of_eq_neg_I_smul (z : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) 1}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = -Complex.I • (ψ : W)) :
    (spinCGroupHalfSpinRep o ρ 1 hQ₀
        (spinCCircle Q hQ₀ (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) z) ψ : W) = ψ := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCGroupHalfSpinRep_spinCCircle_sq hQ₀ b hQ, halfSpinRep_one_spinTorus b hQ ρ hb,
    one_mul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_neg_I_smul b hQ o ρ y hψ, smul_smul]
  simp

/-- *The weight $`1` on $`W^-`*: the lift of the rotations of $`\langle b_2, b_3\rangle` fixes a
negative half-spinor on which $`c(b_0) c(b_1)` acts by $`i`. -/
theorem coe_spinCGroupHalfSpinRep_neg_one_spinCCircle_apply_of_eq_I_smul (z : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) (-1)}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = Complex.I • (ψ : W)) :
    (spinCGroupHalfSpinRep o ρ (-1) hQ₀
        (spinCCircle Q hQ₀ (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) z) ψ : W) = ψ := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCGroupHalfSpinRep_spinCCircle_sq hQ₀ b hQ, halfSpinRep_neg_one_spinTorus b hQ ρ hb,
    one_mul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_I_smul b hQ o ρ y⁻¹ hψ, smul_smul]
  simp

/-- *The weight {lean}`z` on $`W^-`*: the lift of the rotations of $`\langle b_2, b_3\rangle` acts
by {lean}`z` on a negative half-spinor on which $`c(b_0) c(b_1)` acts by $`-i`. -/
theorem coe_spinCGroupHalfSpinRep_neg_one_spinCCircle_apply_of_eq_neg_I_smul (z : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) (-1)}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = -Complex.I • (ψ : W)) :
    (spinCGroupHalfSpinRep o ρ (-1) hQ₀
        (spinCCircle Q hQ₀ (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) z) ψ : W) = (z : ℂ) • (ψ : W) := by
  obtain ⟨y, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [spinCGroupHalfSpinRep_spinCCircle_sq hQ₀ b hQ, halfSpinRep_neg_one_spinTorus b hQ ρ hb,
    one_mul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_neg_I_smul b hQ o ρ y⁻¹ hψ, smul_smul]
  simp [sq]

end HalfSpin

end CliffordAlgebra
