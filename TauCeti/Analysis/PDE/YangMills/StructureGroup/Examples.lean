/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Examples
import TauCeti.RepresentationTheory.SU2.StandardBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Concrete compact matrix structure groups

This file records the basic concrete examples of {name}`TauCeti.CompactMatrixStructureGroup`:

* *$`U(1)` ({forward_lean (ns := TauCeti.YangMills)}`CompactMatrixStructureGroup.unitary (Fin 1)`):*
  since $`\mathfrak{u}(1) = i\mathbb{R}` is abelian and $`\operatorname{Ad}` is trivial
  ({name}`ClosedSubgroup.matrixAdjointRepresentation_eq_id_of_unique`), every symmetric
  positive-definite real bilinear form on $`\mathfrak{u}(1)` is $`\operatorname{Ad}(U(1))`-invariant
  and defines a structure group ({forward}`TauCeti.YangMills.unitaryOneOfBilinForm`).
* *$`\operatorname{SU}(2)`
  ({forward_lean (ns := TauCeti.YangMills)}`CompactMatrixStructureGroup.specialUnitary (Fin 2)`):*
  with the trace inner product $`\langle X, Y\rangle = -\operatorname{Re} \operatorname{tr}(X Y)`,
  the quaternion basis {forward_lean}`i = !![0, 1; -1, 0]`, {forward_lean}`j = !![0, I; I, 0]`,
  {forward_lean}`k = !![I, 0; 0, -I]` satisfies
  $`\langle i, i\rangle = \langle j, j\rangle = \langle k, k\rangle = 2`, pairwise orthogonality,
  and $`[i, j] = 2k`, $`[j, k] = 2i`, $`[k, i] = 2j`.
* *The finite group $`\{\pm 1\} \subset U(1)` ({forward}`TauCeti.YangMills.pmOne`):* wrapping
  {name}`TauCeti.Lie.pmOneSubgroup`, its Lie algebra is trivial ({lean}`(⊥ : Prop)`), so its Lie
  algebra is a subsingleton.

For the subgroup-only {name}`ClosedSubgroup` examples—including {name}`TauCeti.Lie.pmOneSubgroup`
and the disconnected counterexample $`T^2 \rtimes \mathbb{Z}/2 \subset U(2)`
({name}`TauCeti.Lie.torusSemidirectZ2Subgroup`), which carries an {name}`LieAlgebra.ad`-invariant
inner product that fails $`\operatorname{Ad}`-invariance—see
{module}`TauCeti.Geometry.Lie.Subgroup.Unitary.Examples`.

## Main definitions

* {forward}`TauCeti.YangMills.unitaryOneOfBilinForm`: equips $`U(1)` with any symmetric
  positive-definite bilinear form on $`\mathfrak{u}(1)`.
* {forward}`TauCeti.YangMills.su2I`, {forward}`TauCeti.YangMills.su2J`,
  {forward}`TauCeti.YangMills.su2K`: the standard quaternion basis of $`\mathfrak{su}(2)`.
* {forward}`TauCeti.YangMills.pmOne`: the finite structure group $`\{\pm 1\} \subset U(1)`.

## Main results

* {forward}`TauCeti.YangMills.innerForm_su2I_self`,
  {forward}`TauCeti.YangMills.innerForm_su2J_self`,
  {forward}`TauCeti.YangMills.innerForm_su2K_self`,
  {forward}`TauCeti.YangMills.innerForm_su2I_su2J`,
  {forward}`TauCeti.YangMills.innerForm_su2J_su2K`,
  {forward}`TauCeti.YangMills.innerForm_su2K_su2I`, {forward}`TauCeti.YangMills.lie_su2I_su2J`,
  {forward}`TauCeti.YangMills.lie_su2J_su2K`, {forward}`TauCeti.YangMills.lie_su2K_su2I`.
* {forward}`TauCeti.YangMills.pmOne_group`, {forward}`TauCeti.YangMills.pmOne_innerForm`,
  {forward}`TauCeti.YangMills.subsingleton_matrixLieAlgebra_pmOne`.

## References

* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436 (2022),
  §1.1.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), §1.1 and §6.1, (6.1)–(6.2).
-/

public section

open scoped ComplexConjugate Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.YangMills

/-! ### $`U(1)`: arbitrary inner products on $`\mathfrak{u}(1)` -/

section UnitaryOne

/-- Every symmetric positive-definite real bilinear form on $`\mathfrak{u}(1)` is automatically
$`\operatorname{Ad}(U(1))`-invariant and therefore defines a
{lean}`CompactMatrixStructureGroup (Fin 1)`. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def unitaryOneOfBilinForm
    (B : LinearMap.BilinForm ℝ (ClosedSubgroup.unitaryGroup (Fin 1) ℂ).matrixLieAlgebra)
    (hSymm : B.IsSymm) (hPos : B.toQuadraticMap.PosDef) :
    CompactMatrixStructureGroup (Fin 1) where
  group := ClosedSubgroup.unitaryGroup (Fin 1) ℂ
  innerForm := B
  isSymm_innerForm := hSymm
  posDef_innerForm := hPos
  isInvariantForm_innerForm := TauCeti.Representation.isInvariantForm_iff.mpr fun g X Y ↦ by
    simp

/-- The underlying subgroup of {name}`unitaryOneOfBilinForm` is $`U(1)`. -/
@[simp]
theorem unitaryOneOfBilinForm_group
    (B : LinearMap.BilinForm ℝ (ClosedSubgroup.unitaryGroup (Fin 1) ℂ).matrixLieAlgebra)
    (hSymm : B.IsSymm) (hPos : B.toQuadraticMap.PosDef) :
    (unitaryOneOfBilinForm B hSymm hPos).group = ClosedSubgroup.unitaryGroup (Fin 1) ℂ := (rfl)

/-- The inner product of {lean}`unitaryOneOfBilinForm B` evaluates to {lean}`B`. -/
@[simp]
theorem unitaryOneOfBilinForm_innerForm_apply
    (B : LinearMap.BilinForm ℝ (ClosedSubgroup.unitaryGroup (Fin 1) ℂ).matrixLieAlgebra)
    (hSymm : B.IsSymm) (hPos : B.toQuadraticMap.PosDef)
    (X Y : (ClosedSubgroup.unitaryGroup (Fin 1) ℂ).matrixLieAlgebra) :
    (unitaryOneOfBilinForm B hSymm hPos).innerForm X Y = B X Y := (rfl)

end UnitaryOne

/-! ### $`\operatorname{SU}(2)`: quaternion basis and commutation relations -/

section SpecialUnitaryTwo

private def su2OfCoord (x : Fin 3 → ℝ) :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).group.matrixLieAlgebra :=
  ⟨SU2.toMatrix (suTwoEquiv x), by
    rw [CompactMatrixStructureGroup.specialUnitary_group,
      ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff]
    exact ⟨SU2.conjTranspose_toMatrix _, SU2.trace_toMatrix _⟩⟩

private theorem innerForm_su2OfCoord (x y : Fin 3 → ℝ) :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm
        (su2OfCoord x) (su2OfCoord y) = (x ⬝ᵥ y) / 2 :=
  (ClosedSubgroup.matrixTraceForm_apply (su2OfCoord x) (su2OfCoord y)).trans <| by
    dsimp [su2OfCoord]; rw [trace_toMatrix_suTwoEquiv_mul]; simp; ring

private theorem coe_su2OfCoord (x : Fin 3 → ℝ) :
    (su2OfCoord x : Matrix (Fin 2) (Fin 2) ℂ) = SU2.toMatrix (suTwoEquiv x) := rfl

private theorem lie_su2OfCoord (x y : Fin 3 → ℝ) :
    ⁅su2OfCoord x, su2OfCoord y⁆ = su2OfCoord (x ⨯₃ y) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, ← Ring.lie_def,
    coe_su2OfCoord, coe_su2OfCoord, coe_su2OfCoord, ← LieHom.map_lie, lie_suTwoEquiv]

private theorem smul_su2OfCoord (c : ℝ) (x : Fin 3 → ℝ) :
    c • su2OfCoord x = su2OfCoord (c • x) :=
  Subtype.ext (by simp [su2OfCoord, map_smul])

/-- The quaternion basis element {forward_lean}`i = !![0, 1; -1, 0]` of $`\mathfrak{su}(2)`. -/
def su2I : (CompactMatrixStructureGroup.specialUnitary (Fin 2)).group.matrixLieAlgebra :=
  su2OfCoord ((-2 : ℝ) • Pi.single 1 1)

/-- The quaternion basis element {forward_lean}`j = !![0, I; I, 0]` of $`\mathfrak{su}(2)`. -/
def su2J : (CompactMatrixStructureGroup.specialUnitary (Fin 2)).group.matrixLieAlgebra :=
  su2OfCoord ((-2 : ℝ) • Pi.single 0 1)

/-- The quaternion basis element {forward_lean}`k = !![I, 0; 0, -I]` of $`\mathfrak{su}(2)`. -/
def su2K : (CompactMatrixStructureGroup.specialUnitary (Fin 2)).group.matrixLieAlgebra :=
  su2OfCoord ((-2 : ℝ) • Pi.single 2 1)

/-- The underlying matrix of {name}`su2I` is {lean}`!![0, 1; -1, 0]`. -/
@[simp] theorem coe_su2I : (su2I : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  simp only [su2I, su2OfCoord, toMatrix_suTwoEquiv]; ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply]
  · linear_combination -Complex.I_sq
  · linear_combination Complex.I_sq

/-- The underlying matrix of {name}`su2J` is {forward_lean}`!![0, I; I, 0]`. -/
@[simp] theorem coe_su2J : (su2J : Matrix (Fin 2) (Fin 2) ℂ) = !![0, Complex.I; Complex.I, 0] := by
  simp only [su2J, su2OfCoord, toMatrix_suTwoEquiv]; ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply]

/-- The underlying matrix of {name}`su2K` is {forward_lean}`!![I, 0; 0, -I]`. -/
@[simp] theorem coe_su2K :
    (su2K : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I] := by
  simp only [su2K, su2OfCoord, toMatrix_suTwoEquiv]; ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply]

/-- Trace-metric normalization of the quaternion basis element $`i \in \mathfrak{su}(2)`:
$`\langle i, i\rangle = -\operatorname{Re} tr (i^2) = 2`. -/
theorem innerForm_su2I_self :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2I su2I = 2 := by
  rw [su2I, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Trace-metric normalization of the quaternion basis element $`j \in \mathfrak{su}(2)`:
$`\langle j, j\rangle = -\operatorname{Re} tr (j^2) = 2`. -/
theorem innerForm_su2J_self :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2J su2J = 2 := by
  rw [su2J, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Trace-metric normalization of the quaternion basis element $`k \in \mathfrak{su}(2)`:
$`\langle k, k\rangle = -\operatorname{Re} tr (k^2) = 2`. -/
theorem innerForm_su2K_self :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2K su2K = 2 := by
  rw [su2K, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Trace-metric orthogonality of the quaternion basis elements $`i` and $`j` in
$`\mathfrak{su}(2)`: $`\langle i, j\rangle = 0`. -/
theorem innerForm_su2I_su2J :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2I su2J = 0 := by
  rw [su2I, su2J, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Trace-metric orthogonality of the quaternion basis elements $`j` and $`k` in
$`\mathfrak{su}(2)`: $`\langle j, k\rangle = 0`. -/
theorem innerForm_su2J_su2K :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2J su2K = 0 := by
  rw [su2J, su2K, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Trace-metric orthogonality of the quaternion basis elements $`k` and $`i` in
$`\mathfrak{su}(2)`: $`\langle k, i\rangle = 0`. -/
theorem innerForm_su2K_su2I :
    (CompactMatrixStructureGroup.specialUnitary (Fin 2)).innerForm su2K su2I = 0 := by
  rw [su2K, su2I, innerForm_su2OfCoord]; simp [dotProduct, Fin.sum_univ_three]

/-- Signed quaternion commutator convention in $`\mathfrak{su}(2)`: $`[i, j] = 2k`. -/
theorem lie_su2I_su2J : ⁅su2I, su2J⁆ = (2 : ℝ) • su2K := by
  rw [su2I, su2J, su2K, lie_su2OfCoord, smul_su2OfCoord]; congr 1; ext i
  fin_cases i <;> norm_num [crossProduct]

/-- Signed quaternion commutator convention in $`\mathfrak{su}(2)`: $`[j, k] = 2i`. -/
theorem lie_su2J_su2K : ⁅su2J, su2K⁆ = (2 : ℝ) • su2I := by
  rw [su2J, su2K, su2I, lie_su2OfCoord, smul_su2OfCoord]; congr 1; ext i
  fin_cases i <;> norm_num [crossProduct]

/-- Signed quaternion commutator convention in $`\mathfrak{su}(2)`: $`[k, i] = 2j`. -/
theorem lie_su2K_su2I : ⁅su2K, su2I⁆ = (2 : ℝ) • su2J := by
  rw [su2K, su2I, su2J, lie_su2OfCoord, smul_su2OfCoord]; congr 1; ext i
  fin_cases i <;> norm_num [crossProduct]

end SpecialUnitaryTwo

/-! ### Finite group $`\{\pm 1\} \subset U(1)` -/

section FinitePmOne

/-- $`\{\pm 1\} \subset U(1)` as a compact matrix structure group. -/
-- The type of `innerForm` depends on `group`, so `pmOne_innerForm` needs `group` to reduce.
@[expose]
def pmOne : CompactMatrixStructureGroup (Fin 1) :=
  CompactMatrixStructureGroup.ofTraceForm TauCeti.Lie.pmOneSubgroup

/-- The underlying subgroup of {name}`pmOne` is {name}`TauCeti.Lie.pmOneSubgroup`. -/
@[simp] theorem pmOne_group : pmOne.group = TauCeti.Lie.pmOneSubgroup := (rfl)

/-- The inner product of {name}`pmOne` is the trace form on {name}`TauCeti.Lie.pmOneSubgroup`. -/
@[simp]
theorem pmOne_innerForm : pmOne.innerForm = TauCeti.Lie.pmOneSubgroup.matrixTraceForm := (rfl)

/-- The Lie algebra {lean}`pmOne.group.matrixLieAlgebra` has a single element. -/
theorem subsingleton_matrixLieAlgebra_pmOne : Subsingleton pmOne.group.matrixLieAlgebra := by
  rw [pmOne_group, TauCeti.Lie.matrixLieAlgebra_pmOneSubgroup]; exact LieSubalgebra.subsingleton_bot

end FinitePmOne

end TauCeti.YangMills
