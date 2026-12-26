/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Swap
public import TauCeti.Topology.Circle.Loop
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral matrices acting on the torus

An invertible integral $`2 \times 2` matrix $`A` acts on the torus $`S^1 \times S^1` by the monomial
homeomorphism $`(a, b) \mapsto (a^A_{00} \cdot b^A_{01}, a^A_{10} \cdot b^A_{11})`. These are the
linear homeomorphisms of the torus $`\mathbb{R}^2 / \mathbb{Z}^2` read in the coordinates
$`S^1 = \mathbb{R} / \mathbb{Z}`: the map carries the $`(p, q)` curve
{forward_lean}`TauCeti.torusCurve p q` to the $`A(p, q)` curve, so it acts on the first homology of
the torus by $`A`. Every homeomorphism of the torus is isotopic to exactly one of them, which is why
gluings of solid tori along their boundary tori, as in Dehn filling, are normally given by such a
matrix. Up to homotopy rather than isotopy, this is
{name (scope := "TauCeti.Topology.Circle.TorusHomotopy")}`Homeomorph.existsUnique_homotopic_torusHomeomorph`.

## Main definitions

* {forward_lean}`Matrix.torusMap M`: the monomial self-map of $`S^1 \times S^1` induced by any
  integral matrix $`M`.
* {forward_lean}`Matrix.torusContinuousMap M`: the same map, as a continuous map.
* {forward_lean}`Matrix.GeneralLinearGroup.torusHomeomorph A`: the homeomorphism of
  $`S^1 \times S^1` induced by $`A`.
* {forward}`Matrix.GeneralLinearGroup.torusHomeomorphHom`:
  {forward_lean (ns := Matrix.GeneralLinearGroup)}`fun (A : GL (Fin 2) ℤ) => torusHomeomorph A` as a
  homomorphism from $`\mathrm{GL}_2(\mathbb{Z})` to the group of homeomorphisms of
  $`S^1 \times S^1`.

## Main results

* {forward}`Matrix.torusMap_torusMap`, {forward}`Matrix.torusMap_one`: the integral matrices act on
  the torus through a monoid action.
* {forward}`Matrix.torusContinuousMap_comp`, {forward}`Matrix.torusContinuousMap_one`: the same for
  the continuous maps.
* {forward}`Matrix.GeneralLinearGroup.torusHomeomorph_one`,
  {forward}`Matrix.GeneralLinearGroup.torusHomeomorph_mul`,
  {forward}`Matrix.GeneralLinearGroup.symm_torusHomeomorph`: the matrices act through a group
  action.
* {forward}`Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve`: the $`(p, q)` curve goes to the
  $`A(p, q)` curve.
* {forward}`Matrix.GeneralLinearGroup.torusHomeomorph_swap`: the matrix exchanging the coordinates
  acts by exchanging the circle factors.
* {forward}`TauCeti.exists_torusHomeomorph_eq_torusGluing`: the determinant-one gluing
  {forward_lean}`TauCeti.torusGluing p q s t` is induced by the matrix $`[[p, -t], [q, s]]`.
-/

public section

noncomputable section

open TauCeti

namespace Matrix

/-- The *monomial self-map of the torus* $`S^1 \times S^1` defined by an integral $`2 \times 2`
matrix {lean}`M`, invertible or not:
$`(a, b) \mapsto (a^M_{00} \cdot b^M_{01}, a^M_{10} \cdot b^M_{11})`. For invertible {lean}`M` it is
the homeomorphism {forward}`Matrix.GeneralLinearGroup.torusHomeomorph`. -/
def torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) : Circle × Circle :=
  (q.1 ^ M 0 0 * q.2 ^ M 0 1, q.1 ^ M 1 0 * q.2 ^ M 1 1)

/-- The formula for the self-map of the torus induced by a matrix. -/
@[simp]
theorem torusMap_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) :
    M.torusMap q = (q.1 ^ M 0 0 * q.2 ^ M 0 1, q.1 ^ M 1 0 * q.2 ^ M 1 1) :=
  (rfl)

/-- The self-map of the torus induced by a product of matrices is the composite of their
self-maps. -/
theorem torusMap_torusMap (M N : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) :
    M.torusMap (N.torusMap q) = (M * N).torusMap q := by
  simp only [torusMap, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← _root_.zpow_mul',
    _root_.zpow_add]
  exact Prod.ext (mul_mul_mul_comm _ _ _ _) (mul_mul_mul_comm _ _ _ _)

/-- The identity matrix induces the identity of the torus. -/
theorem torusMap_one (q : Circle × Circle) : torusMap 1 q = q := by
  simp [torusMap]

/-- The self-map of the torus induced by a matrix is continuous. -/
@[fun_prop]
theorem continuous_torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) : Continuous M.torusMap := by
  unfold torusMap
  fun_prop

/-- The monomial self-map {lean}`Matrix.torusMap M` of the torus, as a continuous map. -/
def torusContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ) : C(Circle × Circle, Circle × Circle) :=
  ⟨M.torusMap, M.continuous_torusMap⟩

@[simp]
theorem coe_torusContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ⇑M.torusContinuousMap = M.torusMap :=
  (rfl)

/-- The continuous self-map of the torus induced by a product of matrices is the composite of
their continuous self-maps. -/
theorem torusContinuousMap_comp (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    M.torusContinuousMap.comp N.torusContinuousMap = (M * N).torusContinuousMap :=
  ContinuousMap.ext (torusMap_torusMap M N)

/-- The identity matrix induces the identity map of the torus. -/
@[simp]
theorem torusContinuousMap_one : torusContinuousMap 1 = ContinuousMap.id (Circle × Circle) :=
  ContinuousMap.ext torusMap_one

namespace GeneralLinearGroup

/-- The *homeomorphism of the torus* $`S^1 \times S^1` induced by an invertible integral
$`2 \times 2` matrix {lean}`A`, $`(a, b) \mapsto (a^A_{00} \cdot b^A_{01}, a^A_{10} \cdot b^A_{11})`
({forward}`Matrix.GeneralLinearGroup.torusHomeomorph_apply`). It carries the $`(p, q)` curve to the
$`A(p, q)` curve ({forward}`Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve`). -/
def torusHomeomorph (A : GL (Fin 2) ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := Matrix.torusMap A
  invFun := Matrix.torusMap ↑A⁻¹
  left_inv q := by rw [torusMap_torusMap, Units.inv_mul, torusMap_one]
  right_inv q := by rw [torusMap_torusMap, Units.mul_inv, torusMap_one]
  continuous_toFun := continuous_torusMap _
  continuous_invFun := continuous_torusMap _

/-- The formula for the homeomorphism of the torus induced by a matrix. -/
@[simp]
theorem torusHomeomorph_apply (A : GL (Fin 2) ℤ) (q : Circle × Circle) :
    A.torusHomeomorph q = (q.1 ^ A 0 0 * q.2 ^ A 0 1, q.1 ^ A 1 0 * q.2 ^ A 1 1) :=
  (rfl)

/-- The homeomorphism of the torus induced by an invertible matrix is its monomial self-map. -/
theorem coe_torusHomeomorph (A : GL (Fin 2) ℤ) : ⇑A.torusHomeomorph = Matrix.torusMap A :=
  (rfl)

/-- The homeomorphism of the torus induced by an invertible matrix, as a continuous map, is the
continuous monomial self-map of the matrix. -/
@[simp]
theorem toContinuousMap_torusHomeomorph (A : GL (Fin 2) ℤ) :
    A.torusHomeomorph.toContinuousMap =
      (A : Matrix (Fin 2) (Fin 2) ℤ).torusContinuousMap :=
  (rfl)

/-- The identity matrix acts on the torus by the identity. -/
@[simp]
theorem torusHomeomorph_one : (1 : GL (Fin 2) ℤ).torusHomeomorph = Homeomorph.refl _ :=
  Homeomorph.ext torusMap_one

/-- The action of a product of matrices is the composite of their actions. -/
theorem torusHomeomorph_mul (A B : GL (Fin 2) ℤ) :
    (A * B).torusHomeomorph = B.torusHomeomorph.trans A.torusHomeomorph :=
  Homeomorph.ext fun q ↦ (torusMap_torusMap A B q).symm

/-- *{forward_lean (ns := Matrix.GeneralLinearGroup)}`fun (A : GL (Fin 2) ℤ) => torusHomeomorph A`
is a homomorphism* from $`\mathrm{GL}_2(\mathbb{Z})` to the group of homeomorphisms of
$`S^1 \times S^1`. -/
def torusHomeomorphHom : GL (Fin 2) ℤ →* (Circle × Circle ≃ₜ Circle × Circle) where
  toFun := torusHomeomorph
  map_one' := torusHomeomorph_one
  map_mul' A B := torusHomeomorph_mul A B

@[simp]
theorem torusHomeomorphHom_apply (A : GL (Fin 2) ℤ) : torusHomeomorphHom A = A.torusHomeomorph :=
  (rfl)

/-- The inverse of the action of a matrix is the action of the inverse matrix. -/
@[simp]
theorem symm_torusHomeomorph (A : GL (Fin 2) ℤ) : A.torusHomeomorph.symm = A⁻¹.torusHomeomorph :=
  (rfl)

/-- *The action on curves.* The homeomorphism of the torus induced by {lean}`A` carries the
$`(p, q)` curve $`t \mapsto (\exp(2 \pi i p t), \exp(2 \pi i q t))` to the
$`(A_{00} p + A_{01} q, A_{10} p + A_{11} q)` curve. -/
theorem torusHomeomorph_torusCurve (A : GL (Fin 2) ℤ) (p q : ℤ) (t : unitInterval) :
    A.torusHomeomorph (torusCurve p q t) =
      torusCurve (A 0 0 * p + A 0 1 * q) (A 1 0 * p + A 1 1 * q) t := by
  simp only [torusHomeomorph_apply, torusCurve_apply, ← Circle.exp_zsmul, ← Circle.exp_add,
    zsmul_eq_mul]
  push_cast
  exact Prod.ext (congrArg Circle.exp (by ring)) (congrArg Circle.exp (by ring))

/-- The matrix exchanging the two coordinates acts on the torus by exchanging the two circle
factors. -/
@[simp]
theorem torusHomeomorph_swap :
    (swap ℤ (0 : Fin 2) 1).torusHomeomorph = Homeomorph.prodComm Circle Circle :=
  Homeomorph.ext fun q ↦ Prod.ext (by simp [Matrix.swap]) (by simp [Matrix.swap])

end GeneralLinearGroup

end Matrix

namespace TauCeti

/-- The determinant-one gluing $`(a, b) \mapsto (a^p b^{-t}, a^q b^s)` is the homeomorphism of the
torus induced by the invertible matrix $`[[p, -t], [q, s]]`. -/
theorem exists_torusHomeomorph_eq_torusGluing (p q s t : ℤ) (h : s * p + t * q = 1) :
    ∃ A : GL (Fin 2) ℤ, (A : Matrix (Fin 2) (Fin 2) ℤ) = !![p, -t; q, s] ∧
      A.torusHomeomorph = torusGluing p q s t h := by
  let M : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    .mk !![p, -t; q, s] (by rw [Matrix.det_fin_two_of]; linear_combination h)
  refine ⟨Matrix.SpecialLinearGroup.toGL M, rfl, Homeomorph.ext fun x ↦ ?_⟩
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_mk, torusGluing_apply]
  simp

end TauCeti
