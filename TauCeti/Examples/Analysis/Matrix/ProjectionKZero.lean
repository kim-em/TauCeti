/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
public import Mathlib.Analysis.Complex.Basic

set_option doc.verso true

/-!
# Checks for the projection monoid and $`K_0` of $`\mathbb{C}`

The projection monoid $`V(A)` compares matrix projections of different sizes through rectangular
matrices. For $`A = \mathbb{C}` the $`1 \times 2` matrix $`v = \begin{pmatrix} 1 & 0 \end{pmatrix}`
has $`v^{\mathsf{H}} v = \operatorname{diag}(1, 0)` in $`M_2(\mathbb{C})` and
$`v v^{\mathsf{H}} = 1` in $`M_1(\mathbb{C})`, so $`[\operatorname{diag}(1, 0)] = [1]` in
$`V(\mathbb{C})`, although the two matrices have different sizes. The rank identifies
$`V(\mathbb{C})` with $`\mathbb{N}` and $`K_0(\mathbb{C})` with $`\mathbb{Z}`, with
$`[1_n] \mapsto n`. Over the zero algebra every matrix projection is zero, so $`V(0)` and $`K_0(0)`
are trivial.

For the unital algebra $`\mathbb{C}`, the forced unitization is
$`\mathbb{C}^+ \cong \mathbb{C} \times \mathbb{C}`. Writing $`K_0^p(\mathbb{C})` for the projection
$`K_0`-group of $`\mathbb{C}` itself,
$`K_0(\mathbb{C}^+) \cong K_0^p(\mathbb{C}) \times K_0(\mathbb{C}) \cong \mathbb{Z}^2`, with the
class of the unit of $`\mathbb{C}^+` sent to $`(1, 1)`; the augmentation induces the second
projection, and its kernel $`\mathbb{Z} \times 0`, the $`K_0`-group of $`\mathbb{C}` defined through
the unitization, is $`K_0^p(\mathbb{C}) \cong \mathbb{Z}`.
-/

public section

open Matrix Algebra

namespace TauCeti.ProjectionKZeroExample

/-- The projection $`\operatorname{diag}(1, 0)` in $`M_2(\mathbb{C})`. -/
def diagOneZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- $`\operatorname{diag}(1, 0)` is a projection. -/
theorem isStarProjection_diagOneZero : IsStarProjection diagOneZero := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, diagOneZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [IsSelfAdjoint, diagOneZero, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The row $`v = \begin{pmatrix} 1 & 0 \end{pmatrix}` implements the equivalence of
$`\operatorname{diag}(1, 0)` in $`M_2(\mathbb{C})` with $`1` in $`M_1(\mathbb{C})`:
$`v^{\mathsf{H}} v = \operatorname{diag}(1, 0)` and $`v v^{\mathsf{H}} = 1`. -/
theorem isMurrayVonNeumannEquivalent_diagOneZero_one :
    IsMurrayVonNeumannEquivalent diagOneZero (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨isStarProjection_diagOneZero, .one _, !![1, 0], ?_, ?_⟩
  · rw [diagOneZero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- *$`[\operatorname{diag}(1, 0)] = [1]` in $`V(\mathbb{C})`.* The classes agree although the
representatives have different sizes. -/
theorem mk_diagOneZero :
    ProjectionMonoid.mk diagOneZero isStarProjection_diagOneZero =
      ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) (.one _) :=
  ProjectionMonoid.mk_eq_mk isMurrayVonNeumannEquivalent_diagOneZero_one

/-- Under the rank isomorphism $`V(\mathbb{C}) \simeq_{+} \mathbb{N}`, the class of
$`\operatorname{diag}(1, 0)` maps to $`1`.
-/
theorem rankAddEquiv_mk_diagOneZero :
    ProjectionMonoid.rankAddEquiv ℂ
      (ProjectionMonoid.mk diagOneZero isStarProjection_diagOneZero) = 1 := by
  rw [mk_diagOneZero, ProjectionMonoid.rankAddEquiv_mk, rank_one, Fintype.card_fin]

/-- Under the rank isomorphism `K₀(ℂ) ≃+ ℤ`, the class `[1ₙ]` maps to `n`. -/
example (n : ℕ) :
    ProjectionKZero.rankAddEquiv ℂ (GrothendieckAddGroup.of
      (ProjectionMonoid.mk (1 : Matrix (Fin n) (Fin n) ℂ) (.one _))) = n :=
  ProjectionKZero.rankAddEquiv_of_mk_one ℂ n

/-- In $`K_0(\mathbb{C})` the class $`[1_n]` is {lean}`n` times the class of the identity of size
one. -/
theorem of_mk_one_eq_nsmul (n : ℕ) :
    (GrothendieckAddGroup.of (ProjectionMonoid.mk (1 : Matrix (Fin n) (Fin n) ℂ) (.one _)) :
        ProjectionKZero ℂ) =
      n • GrothendieckAddGroup.of (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) (.one _)) :=
  by rw [ProjectionMonoid.mk_one, Fintype.card_fin, map_nsmul]

/-- Over the zero algebra `Fin 0 → ℂ` the projection monoid is trivial. -/
example : Subsingleton (ProjectionMonoid (Fin 0 → ℂ)) := inferInstance

/-- Over the zero algebra `Fin 0 → ℂ` the projection `K₀`-group is trivial. -/
example : Subsingleton (ProjectionKZero (Fin 0 → ℂ)) := inferInstance

/-- $`K_0(\mathbb{C}^+) \cong \mathbb{Z}^2`, through the splitting
$`\mathbb{C}^+ \cong \mathbb{C} \times \mathbb{C}` and the rank. -/
noncomputable def kZeroUnitizationEquiv : ProjectionKZero (Unitization ℂ ℂ) ≃+ ℤ × ℤ :=
  (UnitizationKZero.unitalProdEquiv ℂ ℂ).trans
    ((ProjectionKZero.rankAddEquiv ℂ).prodCongr (ProjectionKZero.rankAddEquiv ℂ))

/-- $`K_0(\mathbb{C}^+) \cong \mathbb{Z}^2` is the rank on each component of
$`K_0(\mathbb{C}^+) \cong K_0^p(\mathbb{C}) \times K_0(\mathbb{C})`. -/
theorem kZeroUnitizationEquiv_apply (x : ProjectionKZero (Unitization ℂ ℂ)) :
    kZeroUnitizationEquiv x =
      (ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.unitalProdEquiv ℂ ℂ x).1,
        ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.unitalProdEquiv ℂ ℂ x).2) :=
  (rfl)

/-- Under `K₀(ℂ⁺) ≅ ℤ²` the class of the unit of `ℂ⁺` is `(1, 1)`. -/
example : kZeroUnitizationEquiv (GrothendieckAddGroup.of
    (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ ℂ)) (.one _))) = (1, 1) := by
  rw [kZeroUnitizationEquiv_apply, UnitizationKZero.unitalProdEquiv_apply,
    ProjectionKZero.map_of_mk, ProjectionKZero.prodEquiv_of_mk,
    ProjectionKZero.rankAddEquiv_of_mk, ProjectionKZero.rankAddEquiv_of_mk]
  simp [Matrix.map_one]

/-- Under `K₀(ℂ⁺) ≅ ℤ²` the homomorphism induced by the augmentation `ε : ℂ⁺ → ℂ` is the second
projection. -/
example (x : ProjectionKZero (Unitization ℂ ℂ)) :
    ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.augmentation ℂ ℂ x) =
      (kZeroUnitizationEquiv x).2 := by
  rw [kZeroUnitizationEquiv_apply, UnitizationKZero.unitalProdEquiv_apply_snd]

/-- The kernel of `K₀(ε)`, the `K₀`-group of `ℂ` through its unitization, is `ℤ`. -/
noncomputable example : UnitizationKZero ℂ ℂ ≃+ ℤ :=
  (UnitizationKZero.unitalEquiv ℂ ℂ).trans (ProjectionKZero.rankAddEquiv ℂ)

end TauCeti.ProjectionKZeroExample
