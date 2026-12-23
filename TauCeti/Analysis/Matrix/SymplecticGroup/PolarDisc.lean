/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polar coordinates on $`\operatorname{Sp}(2, \mathbb{R})`: an open disc times a circle

A real symplectic $`2 \times 2` matrix $`A` factors as $`A = P U`, with $`P = \sqrt{A A^T}` positive
definite and symplectic and $`U` orthogonal and symplectic, that is, a rotation. This file writes
both factors in explicit coordinates, for $`\operatorname{Sp}(2, \mathbb{R})` =
{name}`TauCeti.GLSymplectic` $`\iota` $`\mathbb{R}` with a one-element index type $`\iota`.

* *The positive factor.* The symmetric matrices in the symplectic Lie algebra
  $`\mathfrak{sp}(2, \mathbb{R})` are exactly the matrices $`[[a, b], [b, -a]]`
  ({forward}`TauCeti.GLSymplectic.spSymmMatrix`, {forward}`TauCeti.GLSymplectic.eq_spSymmMatrix`),
  so $`P = \exp [[a, b], [b, -a]]` for a unique $`(a, b) \in \mathbb{R}^2`. The point $`(a, b)` is
  recorded through the disc coordinate $`(a, b) / \sqrt{1 + a^2 + b^2}` of the open unit disc, whose
  inverse is $`v / \sqrt{1 - \|v\|^2}`. This is Mathlib's {name}`Homeomorph.unitBall`; it is a
  diffeomorphism of the open disc onto the plane
  ({name (scope := "TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph")}`TauCeti.unitBallDiffeomorph`).
* *The orthogonal factor.* The rotation $`U` is the realification of a $`1 \times 1` unitary matrix
  $`(z)`, $`|z| = 1`, which has the entries
  $`\operatorname{Re} z, -\operatorname{Im} z; \operatorname{Im} z, \operatorname{Re} z`
  ({name}`Matrix.realify_apply_inl_inl` and its siblings). The point $`z` of the circle is the
  determinant of $`(z)` ({name}`Matrix.UnitaryGroup.detCircleEquivOfUnique`), so it is the value
  $`\rho(A)` of the map {name}`TauCeti.GLSymplectic.maslovPhase` whose winding along a loop of
  symplectic matrices is its Maslov index
  ({forward}`TauCeti.GLSymplectic.polarDiscHomeomorph_apply_snd`).

Together, $`A \mapsto ((a, b) / \sqrt{1 + a^2 + b^2}, z)` is a homeomorphism from
$`\operatorname{Sp}(2, \mathbb{R})` onto the product of the open unit disc and the circle
({forward}`TauCeti.GLSymplectic.polarDiscHomeomorph`), with inverse
$`(v, z) \mapsto \exp [[a, b], [b, -a]] \cdot \operatorname{realify}(z)`,
$`(a, b) = v / \sqrt{1 - \|v\|^2}`
({forward}`TauCeti.GLSymplectic.val_polarDiscHomeomorph_symm_apply`). It is the case $`n = 1` of the
Cartan decomposition {name}`TauCeti.GLSymplectic.leftCartanHomeomorph` in the factor order
$`A = P U`.

The matrix with polar coordinates $`(v, 1)` is the positive factor $`P` of every matrix with disc
coordinate $`v`, and the trace of the matrix with polar coordinates $`(v, z)` is
$`\operatorname{Re} z \cdot \operatorname{trace}(P)`
({forward}`TauCeti.GLSymplectic.trace_polarDiscHomeomorph_symm`). Since $`P` is positive
semidefinite of determinant one, {tactic}`trace P ≥ 2`
({forward}`TauCeti.GLSymplectic.two_le_polarTrace`), with equality exactly at the centre of the disc
({forward}`TauCeti.GLSymplectic.polarTrace_eq_two_iff`).

## Main definitions

* {forward}`TauCeti.GLSymplectic.spSymmMatrix`: the matrix $`[[a, b], [b, -a]]`, with scalar blocks.
* {forward}`TauCeti.GLSymplectic.spSymmHomeomorph`: the coordinates $`(a, b)` on the symmetric
  elements of $`\mathfrak{sp}(2, \mathbb{R})`.
* {forward}`TauCeti.GLSymplectic.polarDiscHomeomorph`: the homeomorphism
  $`\operatorname{Sp}(2, \mathbb{R}) \simeq_{t} \operatorname{ball}(0_{\mathbb{R}^2}, 1) \times \operatorname{Circle}`.
* {forward}`TauCeti.GLSymplectic.polarTrace`: the trace of the positive polar factor, as a function
  of the disc coordinate.

## Main results

* {forward}`TauCeti.GLSymplectic.polarDiscHomeomorph_apply_snd`: the circle coordinate is
  $`\rho(A)`.
* {forward}`TauCeti.GLSymplectic.coe_polarDiscHomeomorph_apply_fst`: the disc coordinate is
  $`(a, b) / \sqrt{1 + a^2 + b^2}`, with $`[[a, b], [b, -a]] = \log \sqrt{A A^T}`.
* {forward}`TauCeti.GLSymplectic.val_polarDiscHomeomorph_symm_apply`: the inverse map.
* {forward}`TauCeti.GLSymplectic.sqrt_mul_star_eq_exp_spSymmMatrix` and
  {forward}`TauCeti.GLSymplectic.coe_polarUnitary_eq_realify_diagonal_maslovPhase`: the two polar
  factors of $`A` in these coordinates.
* {forward}`TauCeti.GLSymplectic.trace_polarDiscHomeomorph_symm`: the trace of the matrix with polar
  coordinates $`(v, z)` is $`\operatorname{Re} z \cdot \operatorname{polarTrace}(\iota, v)`.
* {forward}`TauCeti.GLSymplectic.two_le_polarTrace`,
  {forward}`TauCeti.GLSymplectic.polarTrace_eq_two_iff`: the trace of the positive polar factor is
  at least $`2`, with equality exactly at the centre.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (the polar
  decomposition of symplectic matrices and the map $`\rho`).
-/

public section

noncomputable section

open Matrix Metric
open scoped MatrixOrder

namespace TauCeti.GLSymplectic

variable {ι : Type*} [DecidableEq ι]

/-! ### Symmetric elements of $`\mathfrak{sp}(2, \mathbb{R})` -/

variable (ι) in
/-- The matrix $`[[a, b], [b, -a]]`, with scalar $`\iota \times \iota` blocks. For a one-element
index type every symmetric element of the symplectic Lie algebra $`\mathfrak{sp}(2, \mathbb{R})` has
this form ({forward}`TauCeti.GLSymplectic.eq_spSymmMatrix`). -/
def spSymmMatrix (a b : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (diagonal fun _ ↦ a) (diagonal fun _ ↦ b) (diagonal fun _ ↦ b) (diagonal fun _ ↦ -a)

/-- {name}`TauCeti.GLSymplectic.spSymmMatrix` in block form. -/
theorem spSymmMatrix_def (a b : ℝ) :
    spSymmMatrix ι a b =
      fromBlocks (diagonal fun _ ↦ a) (diagonal fun _ ↦ b) (diagonal fun _ ↦ b)
        (diagonal fun _ ↦ -a) :=
  (rfl)

@[simp]
theorem spSymmMatrix_apply_inl_inl (a b : ℝ) (i j : ι) :
    spSymmMatrix ι a b (.inl i) (.inl j) = if i = j then a else 0 := by
  simp [spSymmMatrix_def, diagonal_apply]

@[simp]
theorem spSymmMatrix_apply_inl_inr (a b : ℝ) (i j : ι) :
    spSymmMatrix ι a b (.inl i) (.inr j) = if i = j then b else 0 := by
  simp [spSymmMatrix_def, diagonal_apply]

@[simp]
theorem spSymmMatrix_apply_inr_inl (a b : ℝ) (i j : ι) :
    spSymmMatrix ι a b (.inr i) (.inl j) = if i = j then b else 0 := by
  simp [spSymmMatrix_def, diagonal_apply]

@[simp]
theorem spSymmMatrix_apply_inr_inr (a b : ℝ) (i j : ι) :
    spSymmMatrix ι a b (.inr i) (.inr j) = if i = j then -a else 0 := by
  simp [spSymmMatrix_def, diagonal_apply]

variable (ι) in
@[simp]
theorem spSymmMatrix_zero : spSymmMatrix ι 0 0 = 0 := by
  ext (i | i) (j | j) <;> simp

theorem isSelfAdjoint_spSymmMatrix (a b : ℝ) : IsSelfAdjoint (spSymmMatrix ι a b) := by
  ext (i | i) (j | j) <;> simp [eq_comm]

theorem continuous_spSymmMatrix : Continuous fun p : ℝ × ℝ ↦ spSymmMatrix ι p.1 p.2 := by
  simp only [spSymmMatrix_def]
  fun_prop

variable [Fintype ι]

theorem spSymmMatrix_mem_sp (a b : ℝ) : spSymmMatrix ι a b ∈ LieAlgebra.Symplectic.sp ι ℝ := by
  rw [mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    by_cases h : i = j <;> simp [h, eq_comm]

variable [Unique ι]

/-- *The symmetric elements of $`\mathfrak{sp}(2, \mathbb{R})`*: a symmetric $`2 \times 2` matrix in
the symplectic Lie algebra is $`[[a, b], [b, -a]]`. -/
theorem eq_spSymmMatrix {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hX : IsSelfAdjoint X)
    (hXsp : X ∈ LieAlgebra.Symplectic.sp ι ℝ) :
    X = spSymmMatrix ι (X (.inl default) (.inl default)) (X (.inl default) (.inr default)) := by
  obtain ⟨-, -, h⟩ := (mem_symplecticLieAlgebra_iff X).1 hXsp
  have hs : ∀ i j, X j i = X i j := fun i j ↦ by
    simpa using congrFun (congrFun hX i) j
  ext (i | i) (j | j) <;> simp [Subsingleton.elim i default,
    Subsingleton.elim j default, h, hs (.inl default) (.inr default)]

variable (ι) in
/-- The coordinates $`(a, b)` of the symmetric elements $`[[a, b], [b, -a]]` of the symplectic Lie
algebra $`\mathfrak{sp}(2, \mathbb{R})`, a homeomorphism onto the Euclidean plane. -/
def spSymmHomeomorph : {X : selfAdjoint (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) //
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ∈ LieAlgebra.Symplectic.sp ι ℝ} ≃ₜ
    EuclideanSpace ℝ (Fin 2) where
  toFun X := !₂[(X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (.inl default) (.inl default),
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (.inl default) (.inr default)]
  invFun v := ⟨⟨spSymmMatrix ι (v 0) (v 1), isSelfAdjoint_spSymmMatrix _ _⟩,
    spSymmMatrix_mem_sp _ _⟩
  left_inv X := Subtype.ext (Subtype.ext (eq_spSymmMatrix X.val.property X.property).symm)
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> exact (continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem _ _
  continuous_invFun := (((continuous_spSymmMatrix (ι := ι)).comp
    (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) (((continuous_apply 0).comp
    (PiLp.continuous_ofLp 2 _)).prodMk ((continuous_apply 1).comp
      (PiLp.continuous_ofLp 2 _)))).subtype_mk _).subtype_mk _

@[simp]
theorem spSymmHomeomorph_apply (X : {X : selfAdjoint (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) //
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ∈ LieAlgebra.Symplectic.sp ι ℝ}) :
    spSymmHomeomorph ι X = !₂[(X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (.inl default) (.inl default),
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (.inl default) (.inr default)] :=
  (rfl)

@[simp]
theorem coe_spSymmHomeomorph_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (((spSymmHomeomorph ι).symm v : selfAdjoint (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = spSymmMatrix ι (v 0) (v 1) :=
  (rfl)

/-! ### Polar coordinates -/

variable (ι) in
/-- *Polar coordinates on $`\operatorname{Sp}(2, \mathbb{R})`*: writing $`A = P U` with
$`P = \exp [[a, b], [b, -a]]` and $`U = \operatorname{realify}(z)` the rotation by a point $`z` of
the circle, the map $`A \mapsto ((a, b) / \sqrt{1 + a^2 + b^2}, z)` is a homeomorphism from
$`\operatorname{Sp}(2, \mathbb{R})` onto the product of the open unit disc and the circle. The
circle coordinate is $`\rho(A)` ({forward}`TauCeti.GLSymplectic.polarDiscHomeomorph_apply_snd`). -/
def polarDiscHomeomorph : GLSymplectic ι ℝ ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle :=
  (leftCartanHomeomorph ι).symm.trans
    (((spSymmHomeomorph ι).trans Homeomorph.unitBall).prodCongr
      (UnitaryGroup.detCircleEquivOfUnique ι).toHomeomorph)

/-- The circle coordinate of $`A \in \operatorname{Sp}(2, \mathbb{R})` is $`\rho(A)`, the map
{name}`TauCeti.GLSymplectic.maslovPhase` that defines the Maslov index. -/
@[simp]
theorem polarDiscHomeomorph_apply_snd (A : GLSymplectic ι ℝ) :
    (polarDiscHomeomorph ι A).2 = maslovPhase A := by
  rw [← maslovPhase_inclusion_polarUnitary, maslovPhase_inclusion,
    ← unitaryGroupEquivSymplecticInfOrthogonal_leftCartanHomeomorph_symm_apply_snd,
    ContinuousMulEquiv.symm_apply_apply]
  exact UnitaryGroup.detCircleEquivOfUnique_apply _

/-- The disc coordinate of $`A \in \operatorname{Sp}(2, \mathbb{R})` is $`x / \sqrt{1 + \|x\|^2}`,
where $`x = (a, b)` are the entries of the logarithm $`[[a, b], [b, -a]]` of the positive polar
factor $`\sqrt{A A^T}`. -/
theorem coe_polarDiscHomeomorph_apply_fst (A : GLSymplectic ι ℝ) :
    ((polarDiscHomeomorph ι A).1 : EuclideanSpace ℝ (Fin 2)) =
      let L := cfc Real.log (CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)))
      let x : EuclideanSpace ℝ (Fin 2) := !₂[L (.inl default) (.inl default),
        L (.inl default) (.inr default)]
      (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
  rw [← coe_leftCartanHomeomorph_symm_apply_fst]
  simp [polarDiscHomeomorph, Homeomorph.unitBall_apply_coe,
    OpenPartialHomeomorph.univUnitBall_apply]

/-- The inverse of the polar coordinates on $`\operatorname{Sp}(2, \mathbb{R})` sends $`(v, z)` to
$`\exp [[a, b], [b, -a]] \cdot \operatorname{realify}(z)`, where $`(a, b) = v / \sqrt{1 - \|v\|^2}`.
-/
theorem val_polarDiscHomeomorph_symm_apply (p : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    (((polarDiscHomeomorph ι).symm p : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      let y : EuclideanSpace ℝ (Fin 2) := (√(1 - ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ •
        (p.1 : EuclideanSpace ℝ (Fin 2))
      NormedSpace.exp (spSymmMatrix ι (y 0) (y 1)) *
        (diagonal fun _ : ι ↦ (p.2 : ℂ)).realify := by
  -- `simp` cannot use these lemmas: `Homeomorph.unitBall` types the ball as `ball 0 1`, not as
  -- `univUnitBall.target`, so they only match up to unfolding.
  have hy : (Homeomorph.unitBall.symm p.1 : EuclideanSpace ℝ (Fin 2)) =
      (√(1 - ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ • (p.1 : EuclideanSpace ℝ (Fin 2)) :=
    (OpenPartialHomeomorph.toHomeomorphSourceTarget_symm_apply_coe
      OpenPartialHomeomorph.univUnitBall p.1).trans
      (OpenPartialHomeomorph.univUnitBall_symm_apply _)
  simp [polarDiscHomeomorph, ContinuousMulEquiv.symm_toHomeomorph, hy]

/-- The identity has disc coordinate $`0` and circle coordinate $`1`. -/
@[simp]
theorem polarDiscHomeomorph_one :
    polarDiscHomeomorph ι 1 = (⟨0, mem_ball_self one_pos⟩, 1) := by
  rw [← Homeomorph.eq_symm_apply]
  refine Subtype.ext (Units.ext ?_)
  simp [val_polarDiscHomeomorph_symm_apply]

/-- The two polar factors of $`A \in \operatorname{Sp}(2, \mathbb{R})` in polar coordinates. -/
private theorem polar_eq_polarDiscHomeomorph (A : GLSymplectic ι ℝ) :
    CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      (let v : EuclideanSpace ℝ (Fin 2) := (polarDiscHomeomorph ι A).1
      let y : EuclideanSpace ℝ (Fin 2) := (√(1 - ‖v‖ ^ 2))⁻¹ • v
      NormedSpace.exp (spSymmMatrix ι (y 0) (y 1))) ∧
    ((A : GL (ι ⊕ ι) ℝ).polarUnitary : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      (diagonal fun _ : ι ↦ ((polarDiscHomeomorph ι A).2 : ℂ)).realify := by
  have h := val_polarDiscHomeomorph_symm_apply (ι := ι) (polarDiscHomeomorph ι A)
  rw [Homeomorph.symm_apply_apply,
    ← UnitaryGroup.coe_detCircleEquivOfUnique_symm_apply (n := ι)] at h
  rw [← UnitaryGroup.coe_detCircleEquivOfUnique_symm_apply (n := ι)]
  exact GeneralLinearGroup.sqrt_mul_star_eq_exp_and_polarUnitary_eq_realify
    (isSelfAdjoint_spSymmMatrix _ _) _ h

/-- *The positive polar factor in polar coordinates*: $`\sqrt{A A^T} = \exp [[a, b], [b, -a]]`,
where $`(a, b) = v / \sqrt{1 - \|v\|^2}` for the disc coordinate $`v` of {lean}`A`. -/
theorem sqrt_mul_star_eq_exp_spSymmMatrix (A : GLSymplectic ι ℝ) :
    CFC.sqrt (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      let v : EuclideanSpace ℝ (Fin 2) := (polarDiscHomeomorph ι A).1
      let y : EuclideanSpace ℝ (Fin 2) := (√(1 - ‖v‖ ^ 2))⁻¹ • v
      NormedSpace.exp (spSymmMatrix ι (y 0) (y 1)) :=
  (polar_eq_polarDiscHomeomorph A).1

/-- *The orthogonal polar factor in polar coordinates*: the orthogonal polar factor of
$`A \in \operatorname{Sp}(2, \mathbb{R})` is the rotation $`\operatorname{realify}(\rho(A))`, with
entries
$`\operatorname{Re} \rho(A), -\operatorname{Im} \rho(A); \operatorname{Im} \rho(A), \operatorname{Re} \rho(A)`.
-/
theorem coe_polarUnitary_eq_realify_diagonal_maslovPhase (A : GLSymplectic ι ℝ) :
    ((A : GL (ι ⊕ ι) ℝ).polarUnitary : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      (diagonal fun _ : ι ↦ (maslovPhase A : ℂ)).realify := by
  rw [← polarDiscHomeomorph_apply_snd]
  exact (polar_eq_polarDiscHomeomorph A).2

/-! ### The trace in polar coordinates -/

variable (ι) in
/-- The trace of the matrix of $`\operatorname{Sp}(2, \mathbb{R})` with polar coordinates $`(v, 1)`.
That matrix is the positive polar factor $`\sqrt{A A^T}` of every
$`A \in \operatorname{Sp}(2, \mathbb{R})` with disc coordinate {lean}`v`, and the trace of the
matrix with polar coordinates $`(v, z)` is $`\operatorname{Re} z` times this number
({forward}`TauCeti.GLSymplectic.trace_polarDiscHomeomorph_symm`). -/
def polarTrace (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (((polarDiscHomeomorph ι).symm (v, 1) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).trace

/-- The matrix with polar coordinates $`(v, 1)` is positive semidefinite: it is the positive polar
factor of itself. -/
private theorem posSemidef_polarDiscHomeomorph_symm_one
    (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (((polarDiscHomeomorph ι).symm (v, 1) : GL (ι ⊕ ι) ℝ) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).PosSemidef := by
  set A := (polarDiscHomeomorph ι).symm (v, 1)
  have h := sqrt_mul_star_eq_exp_spSymmMatrix A
  rw [Homeomorph.apply_symm_apply] at h
  rw [← nonneg_iff_posSemidef]
  convert CFC.sqrt_nonneg (((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
    star ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) using 1
  rw [h, val_polarDiscHomeomorph_symm_apply]
  simp

/-- *The trace in polar coordinates.* The trace of the matrix of $`\operatorname{Sp}(2, \mathbb{R})`
with polar coordinates $`(v, z)` is $`\operatorname{Re} z \cdot`
{lean}`TauCeti.GLSymplectic.polarTrace ι v`. -/
theorem trace_polarDiscHomeomorph_symm (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (z : Circle) :
    (((polarDiscHomeomorph ι).symm (v, z) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).trace =
      (z : ℂ).re * polarTrace ι v := by
  set P := (((polarDiscHomeomorph ι).symm (v, 1) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  have hP : P (.inr default) (.inl default) = P (.inl default) (.inr default) := by
    simpa using (posSemidef_polarDiscHomeomorph_symm_one v).isHermitian.apply (.inl default)
      (.inr default)
  have hz : (((polarDiscHomeomorph ι).symm (v, z) : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      P * (diagonal fun _ : ι ↦ (z : ℂ)).realify := by
    simp [P, val_polarDiscHomeomorph_symm_apply]
  have hl : (P * (diagonal fun _ : ι ↦ (z : ℂ)).realify) (.inl default) (.inl default) =
      P (.inl default) (.inl default) * (z : ℂ).re +
        P (.inl default) (.inr default) * (z : ℂ).im := by
    rw [Matrix.mul_apply]
    simp
  have hr : (P * (diagonal fun _ : ι ↦ (z : ℂ)).realify) (.inr default) (.inr default) =
      -(P (.inr default) (.inl default) * (z : ℂ).im) +
        P (.inr default) (.inr default) * (z : ℂ).re := by
    rw [Matrix.mul_apply]
    simp
  rw [hz, polarTrace, trace_sum_unique, trace_sum_unique, hl, hr, hP]
  ring

/-- The trace of the positive polar factor is at least $`2`, with equality only at the centre of the
disc: a positive semidefinite $`2 \times 2` matrix of determinant one has trace at least $`2`, with
equality only for the identity. -/
private theorem two_le_polarTrace_and_eq_center (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    2 ≤ polarTrace ι v ∧ (polarTrace ι v = 2 → v = ⟨0, mem_ball_self one_pos⟩) := by
  rw [polarTrace]
  have hP := posSemidef_polarDiscHomeomorph_symm_one (ι := ι) v
  set A := (polarDiscHomeomorph ι).symm (v, 1)
  have hdet : ((A : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).det = 1 :=
    SymplecticGroup.det_eq_one (mem_iff_mem_symplecticGroup.1 A.property)
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 := by
    rw [Fintype.card_sum, Fintype.card_unique]
    norm_num
  -- The determinant–trace inequality and its equality case, with `n = 2` and `det P = 1`.
  have hle := hP.card_mul_re_det_rpow_le_re_trace
  have heq := hP.card_mul_re_det_rpow_eq_re_trace_iff
  simp only [RCLike.re_to_real, hdet, Real.one_rpow, mul_one, hcard] at hle heq
  refine ⟨hle, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := heq.1 h.symm
  have hc₁ : c = 1 := by
    rw [hc, trace_smul, trace_one, smul_eq_mul, hcard] at h
    linarith
  have hA : A = 1 := Subtype.ext <| Units.ext <| by
    rw [hc, hc₁, one_smul, OneMemClass.coe_one, Units.val_one]
  have := congrArg (fun B ↦ (polarDiscHomeomorph ι B).1) hA
  simpa [A] using this

/-- The trace of the positive polar factor of a matrix of $`\operatorname{Sp}(2, \mathbb{R})` is at
least $`2`. -/
theorem two_le_polarTrace (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : 2 ≤ polarTrace ι v :=
  (two_le_polarTrace_and_eq_center v).1

/-- The trace of the positive polar factor of a matrix of $`\operatorname{Sp}(2, \mathbb{R})` is
$`2` exactly at the centre of the disc, that is, exactly for the matrices of
$`\operatorname{Sp}(2, \mathbb{R})` that are rotations. -/
theorem polarTrace_eq_two_iff {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 1} :
    polarTrace ι v = 2 ↔ v = ⟨0, mem_ball_self one_pos⟩ := by
  refine ⟨(two_le_polarTrace_and_eq_center v).2, ?_⟩
  rintro rfl
  rw [polarTrace, ← polarDiscHomeomorph_one (ι := ι), Homeomorph.symm_apply_apply]
  simp [trace_one]

end TauCeti.GLSymplectic
