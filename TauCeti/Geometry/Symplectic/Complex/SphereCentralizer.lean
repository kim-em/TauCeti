/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Topology.Algebra.Quaternion.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# A continuous section of the unitary group over the unit sphere

Let $`V` be a real inner product space of dimension four with an orthogonal complex structure $`J_0`
and a unitary frame $`e`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`. The unitary group $`U(V, J_0)`, the
orthogonal transformations commuting with $`J_0`, acts transitively on the unit sphere of $`V`, and
the orbit map $`g \mapsto g e_0` has a continuous section on the whole sphere: in the complex
coordinates $`(a, b)` of a unit vector $`u` ({name}`OrthonormalBasis.complexCoords`), the matrix

$`\begin{pmatrix} a & -\overline{b} \\ b & \overline{a} \end{pmatrix}`

is unitary, of determinant one, with first column $`(a, b)`: it is the matrix of the unit quaternion
with first column $`(a, b)` ({name}`Quaternion.toComplexMatrix_ofFirstColumn`). The transformation
acting by this matrix in the complex coordinates of $`e`
({name}`OrthonormalBasis.unitaryGroupToCentralizer`) is
{forward}`OrthonormalBasis.sphereCentralizer` applied to $`e` and $`u`. It commutes with $`J_0`,
which acts in these coordinates by $`i`, sends $`e_0` to $`u`
({forward}`OrthonormalBasis.sphereCentralizer_apply_zero`), and depends continuously on $`u`
({forward}`OrthonormalBasis.continuous_sphereCentralizer`).

This is the identification of the unit sphere $`S^3 \subseteq \mathbb{C}^2` with
$`\operatorname{SU}(2)`, read in a unitary frame. Composed with a continuous family of unit vectors,
it corrects a continuous family of unitary frames into one whose first vector is prescribed; this
reduces the unitary frames of a rank-four bundle with a complex structure and a unit section to the
circle of unitary transformations fixing $`e_0`.

## Main definitions

* {forward}`OrthonormalBasis.sphereCentralizer` applied to $`e` and $`u`: the element of
  $`U(V, J_0)` acting in the complex coordinates of $`e` by the matrix
  $`\begin{pmatrix} a & -\overline{b} \\ b & \overline{a} \end{pmatrix}` of the coordinates
  $`(a, b)` of $`u`.

## Main results

* {forward}`OrthonormalBasis.complexCoords_sphereCentralizer_apply`: its action in complex
  coordinates.
* {forward}`OrthonormalBasis.sphereCentralizer_apply_zero`: it sends $`e_0` to $`u`.
* {forward}`OrthonormalBasis.continuous_sphereCentralizer`: it depends continuously on $`u`.

## References

* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in Mathematics
  98, Springer, 1985, Chapter I (the identification of $`\operatorname{SU}(2)` with the unit
  quaternions and the unit sphere of $`\mathbb{C}^2`).
-/

public section

noncomputable section

open Metric

open scoped Matrix ComplexConjugate Quaternion

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)

omit [CompleteSpace V] in
/-- The complex coordinates $`(a, b)` of a unit vector satisfy $`\|a\|^2 + \|b\|^2 = 1`. -/
private theorem norm_complexCoords_sq_add (u : sphere (0 : V) 1) :
    ‖e.complexCoords 2 u 0‖ ^ 2 + ‖e.complexCoords 2 u 1‖ ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (e.norm_toLp_complexCoords (n := 2) u)
  simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp,
    mem_sphere_zero_iff_norm.1 u.property, one_pow] using h

/-- The unit quaternion with first column the complex coordinates $`(a, b)` of a unit vector
{lean}`u`. -/
private def sphereQuaternion (u : sphere (0 : V) 1) : unitary ℍ[ℝ] :=
  ⟨Quaternion.ofFirstColumn (e.complexCoords 2 u),
    (Quaternion.ofFirstColumn_mem_unitary_iff _).2 (e.norm_complexCoords_sq_add u)⟩

omit [CompleteSpace V] in
private theorem continuous_sphereQuaternion : Continuous e.sphereQuaternion := by
  have : FiniteDimensional ℝ V := e.toBasis.finiteDimensional_of_finite
  have hu : Continuous fun u : sphere (0 : V) 1 ↦ e.complexCoords 2 (u : V) :=
    (e.complexCoords 2).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtypeVal
  -- `ofFirstColumn z` is the quaternion with real coordinates `(re a, im a, -re b, im b)`.
  have h (z : Fin 2 → ℂ) : Quaternion.ofFirstColumn z = Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 ![(z 0).re, (z 0).im, -(z 1).re, (z 1).im]) := by
    ext <;> simp
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, sphereQuaternion, h]
  fun_prop

/-- The special unitary matrix {forward_lean}`!![a, -conj b; b, conj a]` of a unit vector {lean}`u`
with complex coordinates $`(a, b)`: the image under
{name}`Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup` of the unit quaternion with first
column $`(a, b)`. -/
private def sphereMatrix (u : sphere (0 : V) 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨_, Matrix.specialUnitaryGroup_le_unitaryGroup
    (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup (e.sphereQuaternion u)).property⟩

omit [CompleteSpace V] in
private theorem continuous_sphereMatrix : Continuous e.sphereMatrix := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, sphereMatrix]
  exact continuous_subtypeVal.comp
    (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.continuous.comp
      e.continuous_sphereQuaternion)

/-- *The unitary transformation sending $`e_0` to a unit vector {lean}`u`.* For a unitary frame
{lean}`e` of an orthogonal complex structure {lean}`J₀` on a four-dimensional space,
$`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the element of $`U(V, J_0)` acting in the complex coordinates
of {lean}`e` by the unitary matrix {forward_lean}`!![a, -conj b; b, conj a]`, where $`(a, b)` are
the complex coordinates of {lean}`u`
({forward}`OrthonormalBasis.complexCoords_sphereCentralizer_apply`). It sends $`e_0` to {lean}`u`
({forward}`OrthonormalBasis.sphereCentralizer_apply_zero`) and depends continuously on {lean}`u`
({forward}`OrthonormalBasis.continuous_sphereCentralizer`). -/
def sphereCentralizer (u : sphere (0 : V) 1) : Subgroup.centralizer {J₀} :=
  e.unitaryGroupToCentralizer hJ₀ h₀ h₂ (e.sphereMatrix u)

/-- In the complex coordinates of {lean}`e`, {name}`sphereCentralizer` applied to $`e` and $`u` acts
by the matrix {forward_lean}`!![a, -conj b; b, conj a]` of the complex coordinates $`(a, b)` of
{lean}`u`. -/
theorem complexCoords_sphereCentralizer_apply (u : sphere (0 : V) 1) (v : V) :
    e.complexCoords 2 (((e.sphereCentralizer hJ₀ h₀ h₂ u : unitary (V →L[ℝ] V)) :
        V →L[ℝ] V) v) =
      !![e.complexCoords 2 u 0, -conj (e.complexCoords 2 u 1);
        e.complexCoords 2 u 1, conj (e.complexCoords 2 u 0)] *ᵥ e.complexCoords 2 v := by
  rw [sphereCentralizer, complexCoords_unitaryGroupToCentralizer_apply, sphereMatrix,
    Subtype.coe_mk, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, sphereQuaternion, Subtype.coe_mk,
    Quaternion.toComplexMatrix_ofFirstColumn]

/-- *{name}`sphereCentralizer` applied to $`e` and $`u` sends $`e_0` to {lean}`u`.* -/
@[simp]
theorem sphereCentralizer_apply_zero (u : sphere (0 : V) 1) :
    ((e.sphereCentralizer hJ₀ h₀ h₂ u : unitary (V →L[ℝ] V)) : V →L[ℝ] V) (e 0) = u := by
  refine (e.complexCoords 2).injective ?_
  rw [complexCoords_sphereCentralizer_apply]
  simp only [complexCoords_two_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e.inner_eq_ite]

/-- *{name}`sphereCentralizer` applied to $`e` and $`u` depends continuously on $`u`*, for the
operator norm. -/
@[fun_prop]
theorem continuous_sphereCentralizer : Continuous (e.sphereCentralizer hJ₀ h₀ h₂) :=
  (e.continuous_unitaryGroupToCentralizer hJ₀ h₀ h₂).comp e.continuous_sphereMatrix

end OrthonormalBasis
