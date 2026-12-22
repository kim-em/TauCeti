/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.FinTwo
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Complex.MulLeft
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group of an elliptic curve with complex multiplication

Let $`E = \mathbb{C}/\Lambda` be a complex elliptic curve, and choose an $`\mathbb{R}`-basis $`b` of
$`\mathbb{C}` spanning the rational structure $`\Lambda \otimes \mathbb{Q}` of
$`H_1(E, \mathbb{Q})`. The Deligne torus acts on $`H_1(E, \mathbb{R}) = \mathbb{C}` through the
tautological representation, a real point $`z \in \mathbb{C}^x` acting by multiplication by $`z`,
and in the basis $`b` this is the homomorphism $`h_b : S \to \operatorname{GL}_{2,\mathbb{R}}`
({name}`TauCeti.DeligneTorus.comoduleDeligneHom`).

Suppose that $`E` has complex multiplication: some non-real $`\alpha \in \mathbb{C}` preserves the
rational span of $`b`, so that multiplication by $`\alpha` has a rational matrix $`A` in the basis
$`b`. Then the centralizer of $`A` in $`\operatorname{GL}_2` is the torus
$`\operatorname{Res}_{K/\mathbb{Q}} \mathbb{G}_m` of the imaginary quadratic field
$`K = \mathbb{Q}(\alpha)`, and this file proves that it is exactly the Mumford–Tate group:
$`\operatorname{MT}(H_1(E, \mathbb{Q})) = \operatorname{Res}_{K/\mathbb{Q}} \mathbb{G}_m`. The
inclusion $`\operatorname{MT} \subseteq \operatorname{Res}_{K/\mathbb{Q}} \mathbb{G}_m` is
{name}`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom`, since
multiplication by $`\alpha` commutes with the action of $`S`. The point is the reverse inclusion.

## The argument

Write $`L = \mathbb{Q}[x, y][1/N]` for $`N(x, y) = \det (x \cdot 1 + y \cdot A)`, the norm form of
$`K` in the basis $`(1, \alpha)`. The matrix $`x \cdot 1 + y \cdot A` is a point of
$`\operatorname{GL}_2` over $`L` commuting with $`A`, and every point of $`\operatorname{GL}_2` over
a $`\mathbb{Q}`-algebra $`R` that commutes with $`A` comes from a unique algebra map $`L \to R`:
since multiplication by $`\alpha` is not a real scalar, the lower-left entry of $`A` is nonzero
({name}`Complex.toMatrix_mulLeft_apply_ne_zero`), and a matrix commuting with $`A` is determined by
its first column. So the kernel of the point $`x \cdot 1 + y \cdot A` is the centralizer ideal
({name}`TauCeti.GeneralLinear.ker_pencilPoint`).

Applied to the coefficient matrix of the representation, it factors the rational coordinate map
$`O(\operatorname{GL}_2) \to O(S)` of $`h_b` through $`L`, and the map $`L \to O(S)` is injective:
at the real point $`z = x_0 + y_0 \alpha` of $`S` it evaluates a polynomial at $`(x_0, y_0)`, and
these points cover $`\mathbb{R}^2 \setminus \{0\}`. So every rational function vanishing on
$`h_b(S)`, and in particular every function in the Mumford–Tate ideal, lies in the centralizer
ideal.

## Main declarations

* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal`:
  if multiplication by a non-real $`\alpha` has rational matrix $`A` in the basis $`b`, the
  Mumford–Tate group of $`h_b` is the centralizer of $`A` in $`\operatorname{GL}_2`.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq`:
  for the elliptic curve $`\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau)` with $`\tau^2 = p + q \tau`,
  $`p, q \in \mathbb{Q}`, in the basis $`(1, \tau)`, the Mumford–Tate group is the centralizer of
  {forward_lean}`!![0, p; 1, q]`.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tautologicalComodule_eq_centralizerHopfIdeal`:
  $`\operatorname{MT}(H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})) = \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`,
  the centralizer of $`J = [[0, -1], [1, 0]]`.

## References

* J. S. Milne, _Shimura varieties and moduli_, §6, Propositions 6.3–6.4 and Corollary 6.5,
  pp. 494–495, and the discussion of elliptic curves with complex multiplication there.
* J. S. Milne, _Introduction to Shimura varieties_, §2, the aside after Definition 2.16, p. 31.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- $`O(S)` as a $`\mathbb{Q}`-algebra through $`\mathbb{R}`, the target of the rational coordinate
maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

private local instance : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-! ### The Mumford–Tate group of a CM elliptic curve -/

section Tautological

variable (b : Module.Basis (Fin 2) ℝ ℂ) {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℚ}

/-- If multiplication by a non-real {lean}`α` has rational matrix {lean}`A` in an
$`\mathbb{R}`-basis of $`\mathbb{C}`, the lower-left entry of {lean}`A` is nonzero
({name}`Complex.toMatrix_mulLeft_apply_ne_zero`). -/
private theorem apply_one_zero_ne_zero (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    A 1 0 ≠ 0 := fun h ↦
  Complex.toMatrix_mulLeft_apply_ne_zero b hα (i := 1) (j := 0) (by decide)
    (by rw [← hA, Matrix.map_apply, h, map_zero])

/-- The real point $`z \in \mathbb{C}^x` of {name}`S` sends the coefficient matrix of the
tautological representation in the basis {lean}`b` to the matrix of multiplication by {lean}`z`. -/
private theorem map_coefficientMatrix_realPoint (z : ℂˣ) :
    letI := tautologicalComodule
    (Comodule.coefficientMatrix (C := S) b).map (realPointsMulEquiv.symm z).ofConv =
      LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (z : ℂ)) := by
  let := tautologicalComodule
  rw [← Comodule.toMatrix_endOfPoint]
  ext i j
  simp only [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    endOfPoint_real_tautologicalComodule]
  simp

/-- The matrix of multiplication by $`x + y \alpha` is $`x \cdot 1 + y \cdot A`. -/
private theorem toMatrix_mulLeft_add_mul
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) (x y : ℝ) :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ ((x : ℂ) + y * α)) = pencil A x y := by
  have hl : LinearMap.mulLeft ℝ ((x : ℂ) + y * α) =
      x • LinearMap.id + y • LinearMap.mulLeft ℝ α := by
    ext v
    simp [add_mul, mul_assoc, Complex.real_smul]
  rw [hl, map_add, map_smul, map_smul, LinearMap.toMatrix_id, ← hA, pencil_def,
    Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- The coefficient matrix of the tautological representation in the basis {lean}`b`, as the
rational coordinate map applied to the generic matrix, commutes with {lean}`A`. -/
private theorem commute_map_genericMatrix_rationalCoordinateMap
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    Commute (A.map (algebraMap ℚ S))
      ((genericMatrix ℚ 2).map (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom) := by
  let := tautologicalComodule
  -- the rational coordinate map kills the centralizer ideal, which contains the Mumford–Tate ideal
  refine (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix A _).mp fun x hx ↦ ?_
  rw [RingHom.mem_ker, RingHom.coe_coe, RingHom.toRatAlgHom_apply, rationalCoordinateMap_apply]
  exact mem_rationalCoordinateKernel.mp
    (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _
      (centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom b _
        (map_mulLeft_comp_tautologicalComodule_coact α) A hA hx))

/-- A polynomial killed by the lift $`\mathbb{Q}[x, y] \to O(S)` of the coefficient matrix vanishes
at every nonzero real point $`(x_0, y_0)`: there it is the value of the real point
$`x_0 + y_0 \alpha` of {name}`S`. -/
private theorem aeval_eq_zero_of_aeval_pencilCoord_eq_zero (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α))
    {p : MvPolynomial (Fin 2) ℚ}
    (hp : letI := tautologicalComodule
      MvPolynomial.aeval (pencilCoord A ((genericMatrix ℚ 2).map
        (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom)) p = 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : MvPolynomial.aeval v p = 0 := by
  let := tautologicalComodule
  have hz : ((v 0 : ℂ) + v 1 * α) ≠ 0 := by
    intro hz
    have him : v 1 * α.im = 0 := by simpa using congrArg Complex.im hz
    have hv1 : v 1 = 0 := (mul_eq_zero.mp him).resolve_right hα
    have hv0 : v 0 = 0 := by simpa [hv1] using congrArg Complex.re hz
    exact hv (funext fun k ↦ by fin_cases k <;> simp [hv0, hv1])
  let g := realPointsMulEquiv.symm (Units.mk0 _ hz)
  have hP : g.ofConv.restrictScalars ℚ ∘ pencilCoord A ((genericMatrix ℚ 2).map
      (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom) = v := by
    have hc : ((genericMatrix ℚ 2).map
        (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom).map
          (g.ofConv.restrictScalars ℚ) =
        (Comodule.coefficientMatrix (C := S) b).map g.ofConv :=
      congrArg (Matrix.map · g.ofConv)
        (map_genericMatrix_rationalCoordinateMap_comoduleDeligneHom b)
    rw [map_pencilCoord, hc, map_coefficientMatrix_realPoint, Units.val_mk0,
      toMatrix_mulLeft_add_mul b hA, pencilCoord_pencil A (apply_one_zero_ne_zero b hα hA)]
  have h := congrArg (g.ofConv.restrictScalars ℚ) hp
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h
  rw [← hP]
  exact h

/-- The map $`\mathbb{Q}[x, y][1/N] \to O(S)` through which the rational coordinate map of $`h_b`
factors is injective. -/
private theorem injective_pencilLift_rationalCoordinateMap (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    Function.Injective (pencilLift (apply_one_zero_ne_zero b hα hA)
      (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom
      (commute_map_genericMatrix_rationalCoordinateMap b hA)) := by
  let := tautologicalComodule
  refine (injective_iff_map_eq_zero _).mpr fun ℓ hℓ ↦ ?_
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (pencilNorm A)) ℓ
  dsimp only at hℓ ⊢
  suffices p = 0 by rw [this, IsLocalization.mk'_zero]
  -- `p` vanishes on the box `(ℝ \ {0})²`, so it is zero
  apply MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective
  rw [map_zero]
  refine MvPolynomial.funext_set (fun _ ↦ {0}ᶜ) (fun _ ↦ (Set.finite_singleton 0).infinite_compl)
    fun v hv ↦ ?_
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_zero]
  refine aeval_eq_zero_of_aeval_pencilCoord_eq_zero b hα hA ?_
    fun h ↦ hv 0 (Set.mem_univ _) (by simp [h])
  rw [← pencilLift_algebraMap (apply_one_zero_ne_zero b hα hA) _
    (commute_map_genericMatrix_rationalCoordinateMap b hA),
    ← IsLocalization.mk'_spec (PencilRing A) p s, map_mul, hℓ, zero_mul]

/-- *The Mumford–Tate group of a CM elliptic curve is its CM torus.* Let {lean}`b` be an
$`\mathbb{R}`-basis of $`\mathbb{C}`, and let {lean}`α` be a non-real complex number such that
multiplication by {lean}`α` has rational matrix {lean}`A` in the basis {lean}`b`; that is, {lean}`α`
is an imaginary quadratic number preserving the rational span $`V` of {lean}`b`, and
$`V = H_1(\mathbb{C}/\Lambda, \mathbb{Q})` for a lattice $`\Lambda` with complex multiplication by
$`\mathbb{Q}(\alpha)`. Then the Mumford–Tate group of the tautological representation of {name}`S`
in the basis {lean}`b` is the centralizer of {lean}`A` in $`\operatorname{GL}_2`, the torus
$`\operatorname{Res}_{\mathbb{Q}(\alpha)/\mathbb{Q}} \mathbb{G}_m`.

The hypothesis that {lean}`α` is not real is necessary: for $`\alpha = 1` and $`A = 1` the
centralizer is all of $`\operatorname{GL}_2`, while the Mumford–Tate group of
$`H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q})` is a proper subgroup
({name}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tautologicalComodule_ne_bot`). -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm A) := by
  let := tautologicalComodule
  refine le_antisymm (fun f hf ↦ ?_)
    (centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _ _
      (map_mulLeft_comp_tautologicalComodule_coact α) _ hA)
  have hA0 := apply_one_zero_ne_zero b hα hA
  rw [← HopfIdeal.mem_toIdeal, ← ker_pencilPoint A hA0, RingHom.mem_ker, RingHom.coe_coe]
  refine injective_pencilLift_rationalCoordinateMap b hα hA ?_
  rw [← AlgHom.comp_apply, pencilLift_comp_pencilPoint, map_zero, RingHom.toRatAlgHom_apply,
    rationalCoordinateMap_apply]
  exact mem_rationalCoordinateKernel.mp
    (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _ (HopfIdeal.mem_toIdeal.mpr hf))

/-- *The Mumford–Tate group of $`\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau)` with complex
multiplication.* Let {lean}`τ` satisfy $`\tau^2 = p + q \tau` with $`p, q \in \mathbb{Q}`, and let
{lean}`b` be the $`\mathbb{R}`-basis $`(1, \tau)` of $`\mathbb{C}`, spanning
$`H_1(\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau), \mathbb{Q})`. Multiplication by {lean}`τ` has matrix
{lean}`!![0, p; 1, q]` in this basis, and the Mumford–Tate group is its centralizer in
$`\operatorname{GL}_2`, the torus $`\operatorname{Res}_{\mathbb{Q}(\tau)/\mathbb{Q}} \mathbb{G}_m`.
-/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq {τ : ℂ}
    (hb0 : b 0 = 1) (hb1 : b 1 = τ) {p q : ℚ} (hτ : τ ^ 2 = p + q * τ) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![0, p; 1, q]) := by
  -- `τ` is not real, since `1` and `τ` are linearly independent over `ℝ`
  have hτ' : τ.im ≠ 0 := by
    intro h
    have hb : b 1 = τ.re • b 0 := by
      rw [hb0, hb1, Complex.real_smul, mul_one]
      exact Complex.ext (by simp) (by simp [h])
    have h1 := congrArg (fun v ↦ b.repr v 1) hb
    simp only [map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same] at h1
    simp at h1
  refine mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal b hτ' ?_
  have h0 : b.repr (τ * b 0) = Finsupp.single 1 1 := by
    rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
  have h1 : b.repr (τ * b 1) = Finsupp.single 0 (p : ℝ) + Finsupp.single 1 (q : ℝ) := by
    have hτb : τ * b 1 = (p : ℝ) • b 0 + (q : ℝ) • b 1 := by
      rw [hb0, hb1, ← sq, hτ, Complex.real_smul, Complex.real_smul]
      simp
    rw [hτb, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single_one, Finsupp.smul_single_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, h0, h1]

/-- *$`\operatorname{MT}(H_1(\mathbb{C}/\mathbb{Z}[i], \mathbb{Q}))`
$`= \operatorname{Res}_{\mathbb{Q}(i)/\mathbb{Q}} \mathbb{G}_m`.*
In the basis $`(1, i)` of the tautological representation of {name}`S` on $`\mathbb{C}`, the
Mumford–Tate group is exactly the centralizer of $`J = [[0, -1], [1, 0]]` in $`\operatorname{GL}_2`;
the inclusion of the Mumford–Tate group in it is
{name}`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule`. -/
theorem mumfordTateHopfIdeal_tautologicalComodule_eq_centralizerHopfIdeal :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![0, -1; 1, 0]) := by
  have h := mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq
    Complex.basisOneI (τ := Complex.I) (p := -1) (q := 0) (by simp) (by simp) (by simp)
  simpa using h

end Tautological

end TauCeti.DeligneTorus
