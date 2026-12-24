/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.AlmostComplex.UnitaryGroup
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import TauCeti.LinearAlgebra.Complex.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted orthonormal bases of an orthogonal complex structure

An orthogonal almost complex structure $`J` on a finite-dimensional real inner product space of
dimension $`2 \cdot n` admits an orthonormal basis $`(u_1, J u_1, \ldots, u_n, J u_n)`. The
statement includes dimension zero. Every such basis is a Darboux basis for the associated symplectic
form $`\omega(v, w) = \langle J v, w \rangle`
({name}`TauCeti.AlmostComplexStructure.symplecticForm`) and therefore induces the symplectic
orientation {name}`TauCeti.SymplecticForm.orientation` of $`\omega`
({forward}`TauCeti.AlmostComplexStructure.toBasis_orientation_eq_symplecticForm_orientation`).

The construction takes a complex orthonormal basis for the Hermitian metric induced by $`J`, whose
coordinates are a real linear isometry with $`\mathbb{C}^n` turning $`J` into multiplication by
$`i`, then uses {name}`TauCeti.complexEuclideanRealLinearIsometryEquiv` to place each real
coordinate immediately before its imaginary coordinate. Both constructions preserve the original
norm and real scalar action.

Conversely, every even-dimensional real inner product space carries an orthogonal almost complex
structure: transport multiplication by $`i` along a real linear isometry with $`\mathbb{C}^n`. In
dimension four, any unit vector extends to an oriented unitary orthonormal frame for a compatible
symplectic form
({forward (full := TauCeti.AlmostComplexStructure.exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one)}`exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one`).

In dimension four, an adapted orthonormal basis can also be chosen to depend continuously on the
complex structure. For an orthogonal complex structure $`K`, a unit vector $`a` and a vector $`c`
outside the complex line spanned by $`a` and $`K a`, the vectors $`(a, K a, u, K u)`, with $`u` the
normalized component of $`c` orthogonal to $`a` and $`K a`, form an orthonormal basis adapted to
$`K`. The orthogonal transformation carrying a fixed basis adapted to $`J_0` to it depends
continuously on $`K` while $`c` stays outside that complex line.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.exists_linearIsometryEquiv_euclideanSpace`: an orthogonal
  almost complex structure is multiplication by $`i` in a real linear isometry with $`\mathbb{C}^n`.
* {forward}`TauCeti.SymplecticForm.apply_map_map_eq_im_inner`: in such an isometry, a symplectic
  form whose metric $`\omega(\cdot, J \cdot)` is the inner product is the imaginary part of the
  Hermitian product.
* {forward}`TauCeti.AlmostComplexStructure.exists_adapted_orthonormalBasis`: adapted orthonormal
  bases exist in every even dimension $`2 \cdot n`.
* {forward}`TauCeti.AlmostComplexStructure.exists_orthonormal_forall_inner_apply_eq_zero`: up to
  half the dimension, there are families of $`r` vectors orthonormal for the Hermitian metric of
  $`J`.
* {forward}`TauCeti.AlmostComplexStructure.exists_forall_norm_apply_eq`: orthogonal almost complex
  structures exist in even dimension.
* {forward}`TauCeti.AlmostComplexStructure.toBasis_orientation_eq_symplecticForm_orientation`: every
  adapted orthonormal basis in dimension $`2 \cdot n` induces the symplectic orientation of
  $`\omega(v, w) = \langle J v, w \rangle`.
* {forward}`TauCeti.AlmostComplexStructure.orthonormal_of_norm_eq_one_of_inner_eq_zero`: unit
  vectors $`\xi`, $`\eta` with $`\eta` orthogonal to $`\xi` and $`J \xi` give the orthonormal family
  $`(\xi, J \xi, \eta, J \eta)`.
* {forward}`TauCeti.AlmostComplexStructure.exists_unitary_orthonormalBasis_of_norm_eq_one`,
  {forward (full := TauCeti.AlmostComplexStructure.exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one)}`exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one`,
  and
  {forward (full := TauCeti.AlmostComplexStructure.exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation)}`exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation`:
  existence of oriented unitary frames and completion of a unit vector in dimension four.
* {forward}`OrthonormalBasis.exists_almostComplexStructure_finFour`: every orthonormal four-frame
  carries an almost complex structure with $`J e_0 = e_1` and $`J e_2 = e_3`, without an orientation
  assumption.
* {forward}`OrthonormalBasis.complexCoords_two_almostComplexStructure_apply`,
  {forward}`TauCeti.AlmostComplexStructure.basisOfOrthonormalBasisFinFour_equivFun_apply`: for such
  a unitary frame, the complex coordinates {name}`OrthonormalBasis.complexCoords` turn $`J` into
  multiplication by $`i`, and they are the coordinates of the complex basis $`(e_0, e_2)` of
  $`(V, J)`, hence a $`\mathbb{C}`-linear equivalence from the complex vector space $`(V, J)` to
  $`\mathbb{C}^2`. {forward}`OrthonormalBasis.complexCoords_two_unitary_apply` is the first
  statement for an orthogonal complex structure $`J_0` in {name}`unitary` of the continuous
  $`\mathbb{R}`-linear maps from $`V` to $`V`.
* {forward}`TauCeti.AlmostComplexStructure.unitaryGroupFrameEquiv`: for such a unitary frame and the
  form $`Q(v) = -\|v\|^2`, the isomorphism $`U(2) \simeq_{*} U(V, J)` sending a unitary matrix to
  the rotation acting as that matrix in the complex coordinates
  ({forward (full := TauCeti.AlmostComplexStructure.complexCoords_unitaryGroupFrameEquiv_apply)}`complexCoords_unitaryGroupFrameEquiv_apply`,
  {forward (full := TauCeti.AlmostComplexStructure.complexCoords_unitaryGroupFrameEquiv_symm_apply)}`complexCoords_unitaryGroupFrameEquiv_symm_apply`).
* {forward}`TauCeti.AlmostComplexStructure.exists_complexCoords_apply_eq_mulVec_of_norm_map`: a real
  linear map preserving norms and commuting with $`J` acts as a unitary matrix in the complex
  coordinates of a unitary frame.
* {forward}`OrthonormalBasis.centralizerToUnitaryGroup`: for a unitary frame of an orthogonal
  complex structure $`J_0`, a unitary continuous $`\mathbb{R}`-linear map from $`V` to $`V`, the
  continuous homomorphism $`U(V, J_0) \to U(2)` from the orthogonal transformations commuting with
  $`J_0`, sending each to its matrix in the complex coordinates
  ({forward}`OrthonormalBasis.complexCoords_centralizerToUnitaryGroup_apply`,
  {forward}`OrthonormalBasis.coe_centralizerToUnitaryGroup_apply`,
  {forward}`OrthonormalBasis.continuous_centralizerToUnitaryGroup`).
* {forward}`OrthonormalBasis.unitaryGroupToCentralizer`: conversely, the orthogonal transformation
  commuting with $`J_0` acting as a given unitary matrix in the complex coordinates
  ({forward}`OrthonormalBasis.complexCoords_unitaryGroupToCentralizer_apply`,
  {forward}`OrthonormalBasis.continuous_unitaryGroupToCentralizer`), inverse to
  {forward}`OrthonormalBasis.centralizerToUnitaryGroup`
  ({forward}`OrthonormalBasis.unitaryGroupToCentralizer_centralizerToUnitaryGroup`).
* {forward}`OrthonormalBasis.centralizerContinuousMulEquivUnitaryGroup`: the two maps together, as
  an isomorphism of topological groups $`U(V, J_0) \simeq_{\mathrm{t}*} U(2)`.
* {forward}`TauCeti.AlmostComplexStructure.exists_complexCoords_eq_mulVec_complexCoords`,
  {forward}`OrthonormalBasis.exists_forall_centralizerToUnitaryGroup_eq_mul_mul_inv`: the complex
  coordinates of two unitary frames differ by a unitary matrix $`U`, so changing the frame
  conjugates the matrices {forward}`OrthonormalBasis.centralizerToUnitaryGroup` by $`U`.
* {forward}`OrthonormalBasis.detCircle_centralizerToUnitaryGroup_eq`: the complex determinant, the
  determinant of the matrix of $`g` in a unitary frame, does not depend on the frame.
* {forward}`OrthonormalBasis.mul_eq_mul_of_forall_apply_eq`,
  {forward}`OrthonormalBasis.inv_apply_apply_eq_apply_inv_apply`,
  {forward}`OrthonormalBasis.inv_mul_mul_mem_centralizer`,
  {forward}`OrthonormalBasis.mul_mul_inv_mem_centralizer`,
  {forward}`OrthonormalBasis.centralizerToUnitaryGroup_inv_mul_mul`: an orthogonal transformation
  $`g` carrying a unitary frame $`e` of $`J_0` to a unitary frame $`e'` of another orthogonal
  complex structure $`J_0'` intertwines $`J_0` and $`J_0'`, so conjugation by $`g` carries
  $`U(V, J_0')` to $`U(V, J_0)` and back, and the matrix of $`g^{-1} h' g` in $`e` is the matrix of
  $`h'` in $`e'`.
* {forward}`ContinuousLinearMap.orthonormal_adaptedFourFrame`,
  {forward}`ContinuousLinearMap.adaptedFourBasis`: for an orthogonal complex structure $`K`, a unit
  vector $`a` and a vector $`c` with nonzero residual
  {forward}`ContinuousLinearMap.complexLineResidual`, the vectors $`(a, K a, u, K u)`, with $`u` the
  normalized residual of $`c`, form an orthonormal basis.
* {forward}`OrthonormalBasis.apply_unitaryToAdaptedFourBasis_apply`,
  {forward}`OrthonormalBasis.continuousOn_unitaryToAdaptedFourBasis`: the orthogonal transformation
  carrying a basis adapted to $`J_0` to the basis $`(a, K a, u, K u)` intertwines $`J_0` with $`K`,
  and depends continuously on $`K`.
* {forward}`TauCeti.AlmostComplexStructure.basisOfOrthonormalBasis`: for an orthonormal basis with
  $`e(2k + 1) = J(e(2k))`, the vectors $`e(2k)` form a basis of the complex vector space
  $`(V, J)`, with coordinates $`\langle e(2k), x \rangle + i \langle e(2k + 1), x \rangle`.
* {forward}`TauCeti.AlmostComplexStructure.basisOfOrthonormalBasisFinFour`: its case of an
  orthonormal four-frame with $`J e_0 = e_1` and $`J e_2 = e_3`, the basis $`(e_0, e_2)` with
  coordinates $`\langle e_0, x \rangle + i \langle e_1, x \rangle` and
  $`\langle e_2, x \rangle + i \langle e_3, x \rangle`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §5.
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 2.1.
-/

public section

namespace TauCeti.AlmostComplexStructure

open Module
open scoped RealInnerProductSpace

section EvenDimension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *A unitary frame from $`\mathbb{C}^n`.* An orthogonal almost complex structure {lean}`J` on a
finite-dimensional real inner product space is multiplication by $`i` in some real linear isometry
$`\Phi : \mathbb{C}^n \simeq V`: $`\Phi(i \cdot x) = J(\Phi(x))`. -/
theorem exists_linearIsometryEquiv_euclideanSpace (J : AlmostComplexStructure V)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] V),
      ∀ x, Φ (Complex.I • x) = J (Φ x) := by
  let := J.complexInnerProductSpace hJ
  let := J.complexInnerProductSpace_isScalarTower hJ
  have hI (v : V) : Complex.I • v = J v := by
    rw [J.complexInnerProductSpace_smul_def hJ]
    simp
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let b := stdOrthonormalBasis ℂ V
  let f : V ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    { b.repr.toLinearEquiv.restrictScalars ℝ with norm_map' := b.repr.norm_map }
  exact ⟨_, f.symm, fun x ↦ (b.repr.symm.map_smul Complex.I x).trans (hI _)⟩

/-- An orthogonal complex structure admits an orthonormal basis consisting of consecutive
pairs $`(u_1, J u_1, \ldots, u_n, J u_n)`, including the empty basis in dimension zero. -/
theorem exists_adapted_orthonormalBasis (J : AlmostComplexStructure V) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (n : ℕ) (hdim : finrank ℝ V = 2 * n) :
    ∃ b : OrthonormalBasis (Fin (2 * n)) ℝ V,
      ∀ k : Fin n, b ⟨2 * k.val + 1, by omega⟩ = J (b ⟨2 * k.val, by omega⟩) := by
  obtain ⟨m, Φ, hΦ⟩ := J.exists_linearIsometryEquiv_euclideanSpace hJ
  obtain rfl : m = n := by
    have h := Φ.toLinearEquiv.finrank_eq
    rw [hdim, ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h
    omega
  let e := Φ.symm.trans (complexEuclideanRealLinearIsometryEquiv m)
  refine ⟨OrthonormalBasis.ofRepr e, fun k ↦ ?_⟩
  have hsingle :
      (complexEuclideanRealLinearIsometryEquiv m).symm
          (EuclideanSpace.single ⟨2 * k.val + 1, by omega⟩ (1 : ℝ)) =
        Complex.I • (complexEuclideanRealLinearIsometryEquiv m).symm
          (EuclideanSpace.single ⟨2 * k.val, by omega⟩ (1 : ℝ)) := by
    ext j
    simp only [complexEuclideanRealLinearIsometryEquiv_symm_apply,
      PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.single_apply, Fin.ext_iff, complexRealIndexEquiv_apply_val]
    split_ifs <;> first | omega | norm_num
  simp only [OrthonormalBasis.coe_ofRepr, e, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm]
  rw [hsingle]
  exact hΦ _

/-- Up to half the dimension, there are families of {lean}`r` vectors that are orthonormal for the
Hermitian metric of an orthogonal almost complex structure {lean}`J`: $`u` is orthonormal and
$`\langle J u_i, u_j \rangle = 0` for all $`i` and $`j`. -/
theorem exists_orthonormal_forall_inner_apply_eq_zero {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {r : ℕ} (hr : 2 * r ≤ finrank ℝ V) :
    ∃ u : Fin r → V, Orthonormal ℝ u ∧ ∀ i j, ⟪J (u i), u j⟫ = 0 := by
  obtain ⟨n, hn⟩ := J.even_finrank_real
  obtain ⟨b, hb⟩ := exists_adapted_orthonormalBasis J (norm_apply hJ) n (by omega)
  refine ⟨fun i ↦ b ⟨2 * i, by omega⟩, ?_, fun i j ↦ ?_⟩
  · exact b.orthonormal.comp _ fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  · rw [← hb ⟨i, by omega⟩]
    exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)

/-- An even-dimensional real inner product space admits an orthogonal almost complex structure,
including the zero structure in dimension zero. -/
theorem exists_forall_norm_apply_eq (hV : Even (finrank ℝ V)) :
    ∃ J : AlmostComplexStructure V, ∀ v, ‖J v‖ = ‖v‖ := by
  obtain ⟨n, hn⟩ := hV
  -- A real linear isometry `e : V ≃ ℂⁿ`; then `J = e⁻¹ ∘ (i • ·) ∘ e`.
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (by omega))).repr.trans
      (complexEuclideanRealLinearIsometryEquiv n).symm
  let L := DistribSMul.toLinearMap ℝ (EuclideanSpace ℂ (Fin n)) Complex.I
  refine ⟨⟨e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap, ?_⟩, fun v ↦ ?_⟩
  · ext v
    simp [L, smul_smul]
  · simp [L, norm_smul]

/-- *Every adapted orthonormal basis induces the symplectic orientation.* For a symplectic form
{lean}`ω` and an almost complex structure {lean}`J` satisfying
$`\omega(v, w) = \langle J v, w \rangle` on a $`2 \cdot n`-dimensional real inner product space, any
orthonormal basis {lean}`b` with $`b(2k + 1) = J(b(2k))` is a Darboux basis of {lean}`ω` and
therefore induces {lean}`ω.orientation`.
-/
theorem toBasis_orientation_eq_symplecticForm_orientation {n : ℕ} {ω : SymplecticForm V}
    {J : AlmostComplexStructure V} (hω : ∀ v w, ω v w = ⟪J v, w⟫) (hdim : finrank ℝ V = 2 * n)
    {b : OrthonormalBasis (Fin (2 * n)) ℝ V}
    (hb : ∀ k : Fin n, b ⟨2 * k.val + 1, by omega⟩ = J (b ⟨2 * k.val, by omega⟩)) :
    b.toBasis.orientation = ω.orientation hdim := by
  let E : Fin n × Fin 2 ≃ Fin (2 * n) :=
    (finProdFinEquiv (m := n) (n := 2)).trans (finCongr (Nat.mul_comm n 2))
  let c : Basis (Fin n × Fin 2) ℝ V := b.toBasis.reindex E.symm
  have hc (p : Fin n × Fin 2) : c p = b (E p) := by simp [c]
  have hE0 (i : Fin n) : E (i, 0) = ⟨2 * i.val, by omega⟩ := by
    ext; simp [E, finProdFinEquiv]
  have hE1 (i : Fin n) : E (i, 1) = ⟨2 * i.val + 1, by omega⟩ := by
    ext; simp [E, finProdFinEquiv]; omega
  have hb_inner := orthonormal_iff_ite.1 b.orthonormal
  have hcd : ω.IsDarbouxBasis c := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hc, hc, hE0, hE0, hω, ← hb i, hb_inner, ite_eq_right_iff]
      intro h
      simp only [Fin.ext_iff] at h
      omega
    · rw [hc, hc, hE1, hE1, hb i, hω, J.apply_apply, inner_neg_left, hb_inner, neg_eq_zero,
        ite_eq_right_iff]
      intro h
      simp only [Fin.ext_iff] at h
      omega
    · rw [hc, hc, hE0, hE1, hω, ← hb i, hb_inner]
      have hij : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]
        omega
      simp only [hij]
  have hre : c.reindex E = b.toBasis := Basis.eq_of_apply_eq fun x ↦ by simp [c]
  rw [← hre]
  exact hcd.orientation_reindex hdim (Nat.mul_comm n 2)

end EvenDimension

section OrthonormalFour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For an orthogonal almost complex structure {lean}`J`, unit vectors {lean}`ξ` and {lean}`η` with
{lean}`η` orthogonal to {lean}`ξ` and to {lean}`J ξ` give the orthonormal family
{lean}`(ξ, J ξ, η, J η)`. -/
theorem orthonormal_of_norm_eq_one_of_inner_eq_zero {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {ξ η : V} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hξη : ⟪ξ, η⟫ = 0) (hJξη : ⟪J ξ, η⟫ = 0) :
    Orthonormal ℝ ![ξ, J ξ, η, J η] := by
  have hskew (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ :=
    J.bilinForm_apply_left_eq_neg_apply_right (g := innerₗ V) hJ v w
  have hξJη : ⟪ξ, J η⟫ = 0 := by rw [← neg_eq_zero, ← hskew, hJξη]
  have hJξJη : ⟪J ξ, J η⟫ = 0 := by rw [hJ, hξη]
  refine ⟨fun i ↦ by fin_cases i <;> simp [hξ, hη, J.norm_apply hJ], fun {i j} hij ↦ ?_⟩
  have hξJ := J.inner_self_apply hJ ξ
  have hηJη := J.inner_self_apply hJ η
  fin_cases i <;> fin_cases j <;> dsimp only <;> first
    | exact absurd rfl hij
    | exact hξJ | exact hξη | exact hξJη | exact hJξη | exact hJξJη | exact hηJη
    | (rw [real_inner_comm]; first
        | exact hξJ | exact hξη | exact hξJη | exact hJξη | exact hJξJη | exact hηJη)

end OrthonormalFour

end TauCeti.AlmostComplexStructure

/-! ### Adapted orthonormal bases depending continuously on the complex structure -/

namespace ContinuousLinearMap

open Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The component of {lean}`c` orthogonal to {lean}`a` and {lean}`K a`,
{lean}`c - ⟪a, c⟫ • a - ⟪K a, c⟫ • K a`. For an orthogonal complex structure {lean}`K` and a unit
vector {lean}`a`, the vectors {lean}`a` and {lean}`K a` are orthonormal and span the complex line of
{lean}`a`. -/
def complexLineResidual (K : V →L[ℝ] V) (a c : V) : V :=
  c - ⟪a, c⟫ • a - ⟪K a, c⟫ • K a

theorem complexLineResidual_def (K : V →L[ℝ] V) (a c : V) :
    K.complexLineResidual a c = c - ⟪a, c⟫ • a - ⟪K a, c⟫ • K a :=
  (rfl)

/-- The residual is orthogonal to {lean}`a`, for a unit vector {lean}`a` orthogonal to {lean}`K a`.
-/
theorem inner_complexLineResidual {K : V →L[ℝ] V} {a : V} (ha : ‖a‖ = 1) (haK : ⟪a, K a⟫ = 0)
    (c : V) : ⟪a, K.complexLineResidual a c⟫ = 0 := by
  simp only [complexLineResidual, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha,
    haK]
  ring

/-- The residual is orthogonal to {lean}`K a`, for a unit vector {lean}`K a` orthogonal to
{lean}`a`. -/
theorem inner_apply_complexLineResidual {K : V →L[ℝ] V} {a : V} (hKa : ‖K a‖ = 1)
    (haK : ⟪a, K a⟫ = 0) (c : V) : ⟪K a, K.complexLineResidual a c⟫ = 0 := by
  simp only [complexLineResidual, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hKa, real_inner_comm a (K a), haK]
  ring

/-- The residual depends continuously on $`K`. -/
theorem continuous_complexLineResidual (a c : V) :
    Continuous fun K : V →L[ℝ] V ↦ K.complexLineResidual a c := by
  unfold complexLineResidual
  fun_prop

/-- In dimension greater than two, some vector of a basis lies outside the span of {lean}`a` and
{lean}`K a`: its residual is nonzero. -/
theorem exists_complexLineResidual_ne_zero [FiniteDimensional ℝ V] (hV : 2 < finrank ℝ V)
    (K : V →L[ℝ] V) (a : V) {ι : Type*} (b : Basis ι ℝ V) :
    ∃ i, K.complexLineResidual a (b i) ≠ 0 := by
  by_contra! h
  have hle : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ (Set.range ![a, K a]) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : b i = ⟪a, b i⟫ • a + ⟪K a, b i⟫ • K a := by
      have h' := h i
      rwa [complexLineResidual, sub_sub, sub_eq_zero] at h'
    rw [hi]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h2 := (Submodule.finrank_mono hle).trans (finrank_range_le_card _)
  rw [finrank_top, Fintype.card_fin] at h2
  omega

/-- The vectors $`(a, K a, u, K u)`, where $`u` is the normalized residual of {lean}`c`, the
normalized component of {lean}`c` orthogonal to {lean}`a` and {lean}`K a`. -/
noncomputable def adaptedFourFrame (K : V →L[ℝ] V) (a c : V) : Fin 4 → V :=
  ![a, K a, ‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c,
    K (‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c)]

theorem adaptedFourFrame_def (K : V →L[ℝ] V) (a c : V) :
    K.adaptedFourFrame a c = ![a, K a, ‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c,
      K (‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c)] :=
  (rfl)

@[simp]
theorem adaptedFourFrame_zero (K : V →L[ℝ] V) (a c : V) : K.adaptedFourFrame a c 0 = a :=
  (rfl)

@[simp]
theorem adaptedFourFrame_one (K : V →L[ℝ] V) (a c : V) : K.adaptedFourFrame a c 1 = K a :=
  (rfl)

@[simp]
theorem adaptedFourFrame_two (K : V →L[ℝ] V) (a c : V) :
    K.adaptedFourFrame a c 2 = ‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c :=
  (rfl)

@[simp]
theorem adaptedFourFrame_three (K : V →L[ℝ] V) (a c : V) :
    K.adaptedFourFrame a c 3 = K (‖K.complexLineResidual a c‖⁻¹ • K.complexLineResidual a c) :=
  (rfl)

/-- For an orthogonal complex structure {lean}`K`, a unit vector {lean}`a` and a vector {lean}`c`
outside the complex line of {lean}`a`, the vectors $`(a, K a, u, K u)` are orthonormal. -/
theorem orthonormal_adaptedFourFrame {K : V →L[ℝ] V} (hK : ∀ v w, ⟪K v, K w⟫ = ⟪v, w⟫)
    (hK₂ : ∀ v, K (K v) = -v) {a c : V} (ha : ‖a‖ = 1) (hr : K.complexLineResidual a c ≠ 0) :
    Orthonormal ℝ (K.adaptedFourFrame a c) := by
  let J := TauCeti.AlmostComplexStructure.ofContinuousLinearMap K hK₂
  -- `J` acts as `K`: `hK` says `J` is orthogonal and the family `(a, J a, u, J u)` below is
  -- `K.adaptedFourFrame a c`.
  have hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫ := fun v w ↦ by simpa [J] using hK v w
  have haK : ⟪a, K a⟫ = 0 := by simpa [J] using J.inner_self_apply hJ a
  have hKa : ‖K a‖ = 1 := by simpa [J] using (J.norm_apply hJ a).trans ha
  convert TauCeti.AlmostComplexStructure.orthonormal_of_norm_eq_one_of_inner_eq_zero hJ ha
    (norm_smul_inv_norm hr) (by rw [inner_smul_right, inner_complexLineResidual ha haK, mul_zero])
    (by simp [J, inner_smul_right, inner_apply_complexLineResidual hKa haK c]) using 1
  simp [J, adaptedFourFrame_def]

variable [Fact (finrank ℝ V = 4)]

/-- The orthonormal basis $`(a, K a, u, K u)` of a four-dimensional space adapted to an orthogonal
complex structure {lean}`K`, for a unit vector {lean}`a` and a vector {lean}`c` outside the complex
line of {lean}`a`, where $`u` is the normalized residual of {lean}`c`. -/
noncomputable def adaptedFourBasis (K : V →L[ℝ] V) (hK : ∀ v w, ⟪K v, K w⟫ = ⟪v, w⟫)
    (hK₂ : ∀ v, K (K v) = -v) {a c : V} (ha : ‖a‖ = 1) (hr : K.complexLineResidual a c ≠ 0) :
    OrthonormalBasis (Fin 4) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_adaptedFourFrame hK hK₂ ha hr)
    ((Fintype.card_fin 4).trans (Fact.out : finrank ℝ V = 4).symm)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_adaptedFourFrame hK hK₂ ha hr)

/-- The vectors of {name}`adaptedFourBasis` are $`(a, K a, u, K u)`. -/
@[simp]
theorem coe_adaptedFourBasis {K : V →L[ℝ] V} (hK : ∀ v w, ⟪K v, K w⟫ = ⟪v, w⟫)
    (hK₂ : ∀ v, K (K v) = -v) {a c : V} (ha : ‖a‖ = 1) (hr : K.complexLineResidual a c ≠ 0) :
    (K.adaptedFourBasis hK hK₂ ha hr : Fin 4 → V) = K.adaptedFourFrame a c := by
  rw [adaptedFourBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

end ContinuousLinearMap

namespace TauCeti.AlmostComplexStructure

open Module
open scoped RealInnerProductSpace

section DimensionFour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

local instance finiteDimensional_of_finrank_eq_four : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- Four-dimensional specialization of {name}`toBasis_orientation_eq_symplecticForm_orientation`: a
unitary orthonormal basis {lean}`e` ({lean}`J (e 0) = e 1`, {lean}`J (e 2) = e 3`) induces
the orientation of {lean}`ω` when $`\omega(v, w) = \langle J v, w \rangle`. -/
theorem toBasis_orientation_eq_symplecticForm_orientation_four {ω : SymplecticForm V}
    {J : AlmostComplexStructure V} (hω : ∀ v w, ω v w = ⟪J v, w⟫)
    {e : OrthonormalBasis (Fin 4) ℝ V} (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) :
    e.toBasis.orientation = ω.orientation Fact.out :=
  toBasis_orientation_eq_symplecticForm_orientation (n := 2) hω Fact.out fun k ↦ by
    fin_cases k
    · exact h₀.symm
    · exact h₂.symm

/-- Given an orthogonal almost complex structure {lean}`J` on a four-dimensional real inner product
space {lean}`V` and a unit vector {lean}`ξ`, there exists a unitary orthonormal basis $`e` extending
$`e 0 = \xi`, $`J(e(0)) = e(1)`, $`J(e(2)) = e(3)`. -/
theorem exists_unitary_orthonormalBasis_of_norm_eq_one {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {ξ : V} (hξ : ‖ξ‖ = 1) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V, e 0 = ξ ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  classical
  obtain ⟨η, hη_norm, hηK⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    ({ξ, J ξ} : Finset V) (by
      rw [Fact.out (p := finrank ℝ V = 4)]
      exact Finset.card_le_two.trans_lt (by norm_num))
  -- `J` as a continuous linear map: `K v` unfolds to `J v`, so `hJ` and `J.apply_apply` apply to
  -- `K`. Since `η` is a unit vector orthogonal to `ξ` and `J ξ`, it is its own residual.
  let K : V →L[ℝ] V := LinearMap.toContinuousLinearMap J.toLinearMap
  have hr : K.complexLineResidual ξ η = η := by
    simp [ContinuousLinearMap.complexLineResidual_def, K, hηK ξ (by simp), hηK (J ξ) (by simp)]
  have hr₀ : K.complexLineResidual ξ η ≠ 0 := by
    rw [hr, ← norm_ne_zero_iff, hη_norm]
    exact one_ne_zero
  have he := K.coe_adaptedFourBasis hJ J.apply_apply hξ hr₀
  refine ⟨K.adaptedFourBasis hJ J.apply_apply hξ hr₀, ?_, ?_, ?_⟩
  · simp [he]
  · simp [he, K]
  · simp [he, hr, hη_norm, K]

/-- *Every pair $`(\omega, J)` whose associated bilinear form $`\omega(\cdot, J \cdot)` is the inner
product induces an oriented unitary orthonormal frame extending any given unit vector {lean}`ξ`.* -/
theorem exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one
    {ω : SymplecticForm V} {J : AlmostComplexStructure V} (hg : ∀ v w, ⟪v, w⟫ = ω v (J w))
    {ξ : V} (hξ : ‖ξ‖ = 1) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      e.toBasis.orientation = ω.orientation Fact.out ∧
        e 0 = ξ ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  have hinv := ω.invariant_of_apply_apply_eq_inner fun v w ↦ (hg v w).symm
  have hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫ := fun v w ↦ by
    rw [hg, hg]
    exact hinv.associatedBilinForm_invariant v w
  have hω : ∀ v w, ω v w = ⟪J v, w⟫ := fun v w ↦ by
    rw [hg]
    exact hinv.symplecticForm_apply_eq_associatedBilinForm_apply_left_apply v w
  obtain ⟨e, he₀, h₀, h₂⟩ := exists_unitary_orthonormalBasis_of_norm_eq_one hJ hξ
  exact ⟨e, toBasis_orientation_eq_symplecticForm_orientation_four hω h₀ h₂, he₀, h₀, h₂⟩

/-- *Every pair $`(\omega, J)` whose associated bilinear form $`\omega(\cdot, J \cdot)` is the inner
product admits a positively oriented unitary orthonormal frame for the orientation of {lean}`ω`.* -/
theorem exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    {ω : SymplecticForm V} {J : AlmostComplexStructure V} (hg : ∀ v w, ⟪v, w⟫ = ω v (J w)) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      e.toBasis.orientation = ω.orientation Fact.out ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  have hv : finrank ℝ V = 4 := Fact.out
  let ξ := stdOrthonormalBasis ℝ V ⟨0, by omega⟩
  have hξ : ‖ξ‖ = 1 := (stdOrthonormalBasis ℝ V).orthonormal.1 _
  obtain ⟨e, he, _, h₀, h₂⟩ :=
    exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation_of_norm_eq_one hg hξ
  exact ⟨e, he, h₀, h₂⟩

end DimensionFour

section ComplexBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} {n : ℕ} {e : OrthonormalBasis (Fin (2 * n)) ℝ V}

/-- The even vectors $`e(2k)` of an orthonormal basis adapted to {lean}`J`, $`e(2k + 1) = J(e(2k))`,
span the complex vector space $`(V, J)`. -/
private theorem top_le_span_apply_two_mul
    (hb : ∀ k : Fin n, e ⟨2 * k.val + 1, by omega⟩ = J (e ⟨2 * k.val, by omega⟩)) :
    letI := J.complexModule
    ⊤ ≤ Submodule.span ℂ (Set.range fun k : Fin n ↦ e ⟨2 * k.val, by omega⟩) := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  set S := Submodule.span ℂ (Set.range fun k : Fin n ↦ e ⟨2 * k.val, by omega⟩)
  have hS (i : Fin (2 * n)) : e i ∈ S := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k : Fin n,
        i = ⟨2 * k.val, by omega⟩ ∨ i = ⟨2 * k.val + 1, by omega⟩ :=
      ⟨⟨i.val / 2, by omega⟩, by simp only [Fin.ext_iff]; omega⟩
    · exact Submodule.subset_span ⟨k, rfl⟩
    · rw [hb k, ← J.complexModule_I_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  intro x _
  rw [← e.sum_repr' x]
  exact S.sum_mem fun i _ ↦ S.smul_of_tower_mem _ (hS i)

/-- The even vectors $`e(2k)` of an orthonormal basis adapted to {lean}`J` are linearly independent
over $`\mathbb{C}` in $`(V, J)`: they span it, and there are $`n = \dim_{\mathbb{C}} (V, J)` of
them. -/
private theorem linearIndependent_apply_two_mul
    (hb : ∀ k : Fin n, e ⟨2 * k.val + 1, by omega⟩ = J (e ⟨2 * k.val, by omega⟩)) :
    letI := J.complexModule
    LinearIndependent ℂ fun k : Fin n ↦ e ⟨2 * k.val, by omega⟩ := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e.toBasis
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_apply_two_mul hb) ?_
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex, Module.finrank_eq_card_basis e.toBasis] at h
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- *The complex basis of an adapted orthonormal basis.* If {lean}`e` is an orthonormal basis with
$`e(2k + 1) = J(e(2k))` for every $`k`, as produced by {name}`exists_adapted_orthonormalBasis`, then
the vectors $`e(2k)` form a basis of the complex vector space $`(V, J)`. The $`k`-th coordinate of
$`x` in it is $`\langle e(2k), x \rangle + i \langle e(2k + 1), x \rangle`
({forward}`basisOfOrthonormalBasis_repr_apply`). -/
noncomputable def basisOfOrthonormalBasis
    (hb : ∀ k : Fin n, e ⟨2 * k.val + 1, by omega⟩ = J (e ⟨2 * k.val, by omega⟩)) :
    letI := J.complexModule
    Basis (Fin n) ℂ V :=
  letI := J.complexModule
  Basis.mk (linearIndependent_apply_two_mul hb) (top_le_span_apply_two_mul hb)

/-- The {lean}`k`-th vector of the complex basis of an adapted orthonormal basis {lean}`e` is
$`e(2k)`. -/
@[simp]
theorem basisOfOrthonormalBasis_apply
    (hb : ∀ k : Fin n, e ⟨2 * k.val + 1, by omega⟩ = J (e ⟨2 * k.val, by omega⟩)) (k : Fin n) :
    letI := J.complexModule
    basisOfOrthonormalBasis hb k = e ⟨2 * k.val, by omega⟩ := by
  simp [basisOfOrthonormalBasis]

/-- The {lean}`k`-th coordinate of {lean}`x` in the complex basis of an adapted orthonormal basis
{lean}`e` is $`\langle e(2k), x \rangle + i \langle e(2k + 1), x \rangle`. -/
@[simp]
theorem basisOfOrthonormalBasis_repr_apply
    (hb : ∀ k : Fin n, e ⟨2 * k.val + 1, by omega⟩ = J (e ⟨2 * k.val, by omega⟩)) (x : V)
    (k : Fin n) :
    letI := J.complexModule
    (basisOfOrthonormalBasis hb).repr x k =
      (⟪e ⟨2 * k.val, by omega⟩, x⟫ : ℂ) + Complex.I * ⟪e ⟨2 * k.val + 1, by omega⟩, x⟫ := by
  let := J.complexModule
  have hx := (basisOfOrthonormalBasis hb).sum_repr x
  have ho (i j : Fin (2 * n)) : ⟪e i, e j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 e.orthonormal i j
  -- Pairing `x = ∑ⱼ cⱼ • e (2j)` with `e (2k)` and `e (2k + 1)` reads off `c k`.
  have hpair (j : Fin n) :
      ((⟨2 * k.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ ↔ k = j) ∧
        ((⟨2 * k.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ ↔ False) ∧
        ((⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ ↔ False) ∧
        ((⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ ↔ k = j) := by
    simp only [Fin.ext_iff, iff_false]
    omega
  obtain ⟨hre, him⟩ : ⟪e ⟨2 * k.val, by omega⟩, x⟫ = ((basisOfOrthonormalBasis hb).repr x k).re ∧
      ⟪e ⟨2 * k.val + 1, by omega⟩, x⟫ = ((basisOfOrthonormalBasis hb).repr x k).im := by
    constructor <;> (conv_lhs => rw [← hx]) <;>
      simp [inner_sum, J.complexModule_smul_def, ← hb, inner_add_right, real_inner_smul_right, ho,
        hpair]
  rw [hre, him, mul_comm]
  exact (Complex.re_add_im _).symm

section FinFour

variable {e : OrthonormalBasis (Fin 4) ℝ V}

/-- *The complex basis of a unitary four-frame.* If {lean}`e` is an orthonormal basis with
$`J e_0 = e_1` and $`J e_2 = e_3`, then $`e_0, e_2` is a basis of the complex vector space
$`(V, J)`: the case $`n = 2` of {name}`basisOfOrthonormalBasis`, for frames indexed by
{lean}`Fin 4`. The coordinates of $`x` in it are
$`z_0(x) = \langle e_0, x \rangle + i \langle e_1, x \rangle` and
$`z_2(x) = \langle e_2, x \rangle + i \langle e_3, x \rangle`
({forward}`basisOfOrthonormalBasisFinFour_repr_apply_zero`,
{forward}`basisOfOrthonormalBasisFinFour_repr_apply_one`).
-/
noncomputable def basisOfOrthonormalBasisFinFour (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) :
    letI := J.complexModule
    Basis (Fin 2) ℂ V :=
  basisOfOrthonormalBasis (n := 2) (e := e) fun k ↦ by
    fin_cases k
    exacts [h₀.symm, h₂.symm]

/-- The first vector of the basis $`(e_0, e_2)` of $`(V, J)` is $`e_0`. -/
@[simp]
theorem basisOfOrthonormalBasisFinFour_zero (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) :
    letI := J.complexModule
    basisOfOrthonormalBasisFinFour h₀ h₂ 0 = e 0 :=
  basisOfOrthonormalBasis_apply _ 0

/-- The second vector of the basis $`(e_0, e_2)` of $`(V, J)` is $`e_2`. -/
@[simp]
theorem basisOfOrthonormalBasisFinFour_one (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) :
    letI := J.complexModule
    basisOfOrthonormalBasisFinFour h₀ h₂ 1 = e 2 :=
  basisOfOrthonormalBasis_apply _ 1

/-- The first coordinate of {lean}`x` in the basis $`(e_0, e_2)` of $`(V, J)` is
$`z_0(x) = \langle e_0, x \rangle + i \langle e_1, x \rangle`. -/
@[simp]
theorem basisOfOrthonormalBasisFinFour_repr_apply_zero (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (x : V) :
    letI := J.complexModule
    (basisOfOrthonormalBasisFinFour h₀ h₂).repr x 0 = (⟪e 0, x⟫ : ℂ) + Complex.I * ⟪e 1, x⟫ :=
  basisOfOrthonormalBasis_repr_apply _ x 0

/-- The second coordinate of {lean}`x` in the basis $`(e_0, e_2)` of $`(V, J)` is
$`z_2(x) = \langle e_2, x \rangle + i \langle e_3, x \rangle`. -/
@[simp]
theorem basisOfOrthonormalBasisFinFour_repr_apply_one (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (x : V) :
    letI := J.complexModule
    (basisOfOrthonormalBasisFinFour h₀ h₂).repr x 1 = (⟪e 2, x⟫ : ℂ) + Complex.I * ⟪e 3, x⟫ :=
  basisOfOrthonormalBasis_repr_apply _ x 1

/-- *Complex coordinates of a unitary frame.* For a unitary frame {lean}`e`, $`J e_0 = e_1` and
$`J e_2 = e_3`, the coordinates of the complex basis $`(e_0, e_2)` of $`(V, J)`
({name}`basisOfOrthonormalBasisFinFour`) are the complex coordinates {lean}`e.complexCoords 2`. So
these are a $`\mathbb{C}`-linear equivalence from $`(V, J)` to $`\mathbb{C}^2`. -/
theorem basisOfOrthonormalBasisFinFour_equivFun_apply (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (v : V) :
    letI := J.complexModule
    (basisOfOrthonormalBasisFinFour h₀ h₂).equivFun v = e.complexCoords 2 v := by
  let := J.complexModule
  rw [OrthonormalBasis.complexCoords_two_apply]
  ext i
  fin_cases i <;> simp [mul_comm]

end FinFour

end ComplexBasis

end TauCeti.AlmostComplexStructure

namespace TauCeti.SymplecticForm

open scoped RealInnerProductSpace

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- *A symplectic form in a unitary frame is the imaginary part of the Hermitian product.* If the
inner product of {lean}`V` is the metric $`\omega(\cdot, J \cdot)` and a real linear isometry
$`\Phi : F \to V` from a complex inner product space turns multiplication by $`i` into {lean}`J`,
then $`\omega(\Phi(x), \Phi(y)) = \operatorname{Im} \langle x, y \rangle`. -/
theorem apply_map_map_eq_im_inner (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (Φ : F →ₗᵢ[ℝ] V)
    (hΦ : ∀ x, Φ (Complex.I • x) = J (Φ x)) (x y : F) :
    ω (Φ x) (Φ y) = (inner ℂ x y).im := by
  let := InnerProductSpace.complexToReal (G := F)
  -- `Φ y = J (Φ (-i • y))`, and the metric of `J` is the inner product.
  have hy : Φ y = J (Φ ((-Complex.I) • y)) := by
    rw [← hΦ, smul_smul]
    simp
  rw [hy, hg, Φ.inner_map_map, real_inner_eq_re_inner ℂ, inner_smul_right]
  simp

end TauCeti.SymplecticForm

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthonormal four-frame carries an almost complex structure rotating its two coordinate
planes: $`J e_0 = e_1` and $`J e_2 = e_3`. -/
theorem exists_almostComplexStructure_finFour (e : OrthonormalBasis (Fin 4) ℝ V) :
    ∃ J : TauCeti.AlmostComplexStructure V, J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  let L := e.toBasis.constr ℝ ![e 1, -e 0, e 3, -e 2]
  have hL (i : Fin 4) : L (e i) = ![e 1, -e 0, e 3, -e 2] i := e.toBasis.constr_basis ℝ _ i
  have hsquare : L.comp L = -LinearMap.id := by
    apply e.toBasis.ext
    intro i
    fin_cases i <;> simp [LinearMap.comp_apply, hL, map_neg]
  exact ⟨⟨L, hsquare⟩, hL 0, hL 2⟩

section ComplexCoords

variable {J : TauCeti.AlmostComplexStructure V} {e : OrthonormalBasis (Fin 4) ℝ V}

/-- In the complex coordinates {name}`OrthonormalBasis.complexCoords` of a unitary frame {lean}`e`,
$`J e_0 = e_1` and $`J e_2 = e_3`, the complex structure {lean}`J` is multiplication by $`i`. -/
theorem complexCoords_two_almostComplexStructure_apply (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (v : V) : e.complexCoords 2 (J v) = Complex.I • e.complexCoords 2 v := by
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂, J.apply_apply]
  obtain ⟨z, rfl⟩ := (e.complexCoords 2).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply, complexCoords_two_symm_apply,
    complexCoords_two_symm_apply]
  simp only [map_add, map_smul, h₀, h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  module

end ComplexCoords

section UnitaryToAdaptedFourBasis

open Module
open scoped RealInnerProductSpace

variable [Fact (finrank ℝ V = 4)] [CompleteSpace V]

open scoped Classical in
/-- The orthogonal transformation of {lean}`V` carrying the orthonormal basis {lean}`β` to the basis
$`(a, K a, u, K u)` adapted to {lean}`K` ({name}`ContinuousLinearMap.adaptedFourBasis`), where
$`a = \beta 0` and $`u` is the normalized residual of {lean}`c`, when {lean}`K` is a complex
structure and {lean}`c` lies outside the complex line of $`a`; and $`1` otherwise. -/
noncomputable def unitaryToAdaptedFourBasis (β : OrthonormalBasis (Fin 4) ℝ V) (c : V)
    (K : unitary (V →L[ℝ] V)) : unitary (V →L[ℝ] V) :=
  if h : (∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v) ∧
      (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0 then
    Unitary.linearIsometryEquiv.symm (β.equiv ((K : V →L[ℝ] V).adaptedFourBasis
      (Unitary.inner_map_map K) h.1 (β.orthonormal.1 0) h.2) (Equiv.refl _))
  else 1

variable {β : OrthonormalBasis (Fin 4) ℝ V} {c : V} {K : unitary (V →L[ℝ] V)}

/-- When {lean}`K` is a complex structure and {lean}`c` lies outside the complex line of
{lean}`β 0`, {name}`unitaryToAdaptedFourBasis` carries {lean}`β i` to the {lean}`i`-th adapted
vector. -/
theorem unitaryToAdaptedFourBasis_apply_basis (hK₂ : ∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v)
    (hr : (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0) (i : Fin 4) :
    (β.unitaryToAdaptedFourBasis c K : V →L[ℝ] V) (β i) =
      (K : V →L[ℝ] V).adaptedFourFrame (β 0) c i := by
  rw [unitaryToAdaptedFourBasis, dite_eq_left ⟨hK₂, hr⟩]
  simp

private theorem unitaryToAdaptedFourBasis_apply_eq_sum
    (hK₂ : ∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v)
    (hr : (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0) (v : V) :
    (β.unitaryToAdaptedFourBasis c K : V →L[ℝ] V) v =
      ∑ i, ⟪β i, v⟫ • (K : V →L[ℝ] V).adaptedFourFrame (β 0) c i := by
  conv_lhs => rw [← β.sum_repr' v]
  simp [map_sum, map_smul, unitaryToAdaptedFourBasis_apply_basis hK₂ hr]

/-- {name}`unitaryToAdaptedFourBasis` intertwines {lean}`J₀` with {lean}`K`, when {lean}`β` is
adapted to {lean}`J₀`: {lean}`β 1 = J₀ (β 0)` and {lean}`β 3 = J₀ (β 2)`. -/
theorem apply_unitaryToAdaptedFourBasis_apply {J₀ : V →L[ℝ] V} (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (hβ₁ : β 1 = J₀ (β 0)) (hβ₃ : β 3 = J₀ (β 2))
    (hK₂ : ∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v)
    (hr : (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0) (v : V) :
    (K : V →L[ℝ] V) ((β.unitaryToAdaptedFourBasis c K : V →L[ℝ] V) v) =
      (β.unitaryToAdaptedFourBasis c K : V →L[ℝ] V) (J₀ v) := by
  have hΦ := unitaryToAdaptedFourBasis_apply_basis hK₂ hr
  set Φ : V →L[ℝ] V := ((β.unitaryToAdaptedFourBasis c K : unitary (V →L[ℝ] V)) : V →L[ℝ] V)
  have key : (((K : V →L[ℝ] V) ∘L Φ : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      ((Φ ∘L J₀ : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
    refine β.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_coe, Function.comp_apply]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [hΦ, ← hβ₁]
    · rw [hΦ 1, hβ₁, hJ₀, map_neg, hΦ 0]
      simp [hK₂]
    · simp [hΦ, ← hβ₃]
    · rw [hΦ 3, hβ₃, hJ₀, map_neg, hΦ 2]
      simp [hK₂]
  exact LinearMap.congr_fun key v

variable (β c) in
/-- {name}`unitaryToAdaptedFourBasis` depends continuously on the complex structure $`K`, while
{lean}`c` stays outside the complex line of {lean}`β 0`. -/
theorem continuousOn_unitaryToAdaptedFourBasis :
    ContinuousOn (β.unitaryToAdaptedFourBasis c)
      {K | (∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v) ∧
        (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0} := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
  have hK : Continuous fun K : unitary (V →L[ℝ] V) ↦ (K : V →L[ℝ] V) := continuous_subtypeVal
  have hres : Continuous fun K : unitary (V →L[ℝ] V) ↦
      (K : V →L[ℝ] V).complexLineResidual (β 0) c :=
    (ContinuousLinearMap.continuous_complexLineResidual _ _).comp hK
  have hunit : ContinuousOn (fun K : unitary (V →L[ℝ] V) ↦
      ‖(K : V →L[ℝ] V).complexLineResidual (β 0) c‖⁻¹ •
        (K : V →L[ℝ] V).complexLineResidual (β 0) c)
      {K | (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0} :=
    (hres.norm.continuousOn.inv₀ fun _ hK ↦ norm_ne_zero_iff.2 hK).smul hres.continuousOn
  have hvec (i : Fin 4) : ContinuousOn
      (fun K : unitary (V →L[ℝ] V) ↦ (K : V →L[ℝ] V).adaptedFourFrame (β 0) c i)
      {K | (∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v) ∧
        (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0} := by
    fin_cases i
    · exact continuousOn_const
    · exact (hK.clm_apply continuous_const).continuousOn
    · exact hunit.mono fun _ hK ↦ hK.2
    · exact hK.continuousOn.clm_apply (hunit.mono fun _ hK ↦ hK.2)
  have hsum : ContinuousOn (fun K : unitary (V →L[ℝ] V) ↦
      ∑ i, ⟪β i, v⟫ • (K : V →L[ℝ] V).adaptedFourFrame (β 0) c i)
      {K | (∀ v, (K : V →L[ℝ] V) ((K : V →L[ℝ] V) v) = -v) ∧
        (K : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0} :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.smul (hvec i)
  exact hsum.congr fun K hK ↦ unitaryToAdaptedFourBasis_apply_eq_sum hK.1 hK.2 v

end UnitaryToAdaptedFourBasis

end OrthonormalBasis

namespace TauCeti.AlmostComplexStructure

section UnitaryGroupFrame

open scoped Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} {e : OrthonormalBasis (Fin 4) ℝ V} {Q : QuadraticForm ℝ V}

/-- The real linear automorphism of {lean}`V` acting as the matrix {lean}`g` in the complex
coordinates {lean}`e.complexCoords 2` of the frame {lean}`e`. -/
private noncomputable def frameRotation (e : OrthonormalBasis (Fin 4) ℝ V)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : V ≃ₗ[ℝ] V :=
  (e.complexCoords 2).trans
    (((Matrix.UnitaryGroup.toLinearEquiv g).restrictScalars ℝ).trans (e.complexCoords 2).symm)

private theorem complexCoords_frameRotation_apply (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : V) :
    e.complexCoords 2 (frameRotation e g v) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v :=
  (e.complexCoords 2).apply_symm_apply _

/-- The automorphism {lean}`frameRotation e g` preserves norms, because {lean}`g` is unitary and the
complex coordinates are isometric. -/
private theorem norm_frameRotation_apply (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : V) :
    ‖frameRotation e g v‖ = ‖v‖ := by
  rw [← e.norm_toLp_complexCoords (n := 2), complexCoords_frameRotation_apply,
    ← e.norm_toLp_complexCoords (n := 2) v]
  have h := Matrix.UnitaryGroup.toLinearIsometryEquiv_apply g
    (WithLp.toLp 2 (e.complexCoords 2 v))
  rw [WithLp.ofLp_toLp] at h
  rw [← h, LinearIsometryEquiv.norm_map]

/-- The automorphism {lean}`frameRotation e g` is a rotation: it preserves norms
({name}`norm_frameRotation_apply`), and its real determinant is $`|\det g|^2 = 1`. -/
private theorem frameRotation_mem_specialOrthogonalGroup (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    frameRotation e g ∈ QuadraticMap.specialOrthogonalGroup Q := by
  refine QuadraticMap.mem_specialOrthogonalGroup_iff.2
    ⟨QuadraticMap.mem_orthogonalGroup_iff.2 fun v ↦ ?_, Units.ext ?_⟩
  · rw [hQ, hQ, norm_frameRotation_apply]
  · rw [LinearEquiv.coe_det, Units.val_one]
    have h := LinearMap.det_conj
      (((Matrix.UnitaryGroup.toLinearEquiv g).restrictScalars ℝ : (Fin 2 → ℂ) ≃ₗ[ℝ] _) :
        (Fin 2 → ℂ) →ₗ[ℝ] _) (e.complexCoords 2).symm
    refine h.trans ?_
    have hg := Matrix.det_of_mem_unitary g.property
    rw [Unitary.mem_iff_star_mul_self] at hg
    have hn : (Complex.normSq (g : Matrix (Fin 2) (Fin 2) ℂ).det : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact hg
    refine (LinearMap.det_restrictScalars_eq_normSq
      (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ))).trans ?_
    rw [Matrix.toLin'_apply', Matrix.det_mulVecLin]
    exact_mod_cast hn

/-- The rotation {lean}`frameRotation e g` commutes with {lean}`J` for a unitary frame {lean}`e`,
because the complex coordinates turn {lean}`J` into multiplication by $`i`. -/
private theorem frameRotation_apply_almostComplexStructure (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : V) :
    frameRotation e g (J v) = J (frameRotation e g v) := by
  refine (e.complexCoords 2).injective ?_
  rw [complexCoords_frameRotation_apply, e.complexCoords_two_almostComplexStructure_apply h₀ h₂,
    e.complexCoords_two_almostComplexStructure_apply h₀ h₂, complexCoords_frameRotation_apply,
    Matrix.mulVec_smul]

/-- For a unitary frame {lean}`e`, the homomorphism $`U(2) \to U(V, J)` sending $`g` to the rotation
acting as $`g` in the complex coordinates of {lean}`e`. -/
private noncomputable def frameRotationHom (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) : Matrix.unitaryGroup (Fin 2) ℂ →* J.unitaryGroup Q where
  toFun g := ⟨⟨frameRotation e g, frameRotation_mem_specialOrthogonalGroup hQ g⟩,
    mem_unitaryGroup_iff.2 (frameRotation_apply_almostComplexStructure h₀ h₂ g)⟩
  map_one' := Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun v ↦
    (e.complexCoords 2).injective <| by
      rw [complexCoords_frameRotation_apply]
      simp
  map_mul' g g' := Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun v ↦
    (e.complexCoords 2).injective <| by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp]
      rw [complexCoords_frameRotation_apply, complexCoords_frameRotation_apply,
        complexCoords_frameRotation_apply, Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec]

/-- *A complex linear isometry is a unitary matrix in a unitary frame.* A real linear map {lean}`A`
of {lean}`V` preserving norms and commuting with {lean}`J` acts as a unitary matrix in the complex
coordinates of a unitary frame {lean}`e`, $`J e_0 = e_1` and $`J e_2 = e_3`: these coordinates are
$`\mathbb{C}`-linear for {lean}`J` and carry {lean}`V` isometrically onto $`\mathbb{C}^2`. -/
theorem exists_complexCoords_apply_eq_mulVec_of_norm_map (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) (A : V →ₗ[ℝ] V) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (hJA : ∀ v, A (J v) = J (A v)) :
    ∃ g : Matrix.unitaryGroup (Fin 2) ℂ, ∀ v, e.complexCoords 2 (A v) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  -- The complex coordinates of `e` are `ℂ`-linear for the complex structure `J` on `V`.
  let C := (basisOfOrthonormalBasisFinFour h₀ h₂).equivFun
  have hCv (v : V) : C v = e.complexCoords 2 v :=
    basisOfOrthonormalBasisFinFour_equivFun_apply h₀ h₂ v
  have hC (z : Fin 2 → ℂ) : ‖C.symm z‖ = ‖WithLp.toLp 2 z‖ := by
    rw [← OrthonormalBasis.norm_toLp_complexCoords (n := 2) e, ← hCv, LinearEquiv.apply_symm_apply]
  -- The matrix `g` is `A` read in the complex coordinates, a `ℂ`-linear isometry of `ℂ²`.
  let L : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toLinearMap ∘ₗ
        C.toLinearMap ∘ₗ
        ((isComplexLinearMap_iff_apply J J A).2 hJA).toComplexLinearMap ∘ₗ
        C.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toLinearMap
      norm_map' x := by
        obtain ⟨z, rfl⟩ := (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.surjective x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          IsComplexLinearMap.toComplexLinearMap_apply, WithLp.coe_symm_linearEquiv,
          WithLp.coe_linearEquiv, hCv]
        rw [OrthonormalBasis.norm_toLp_complexCoords (n := 2), hA, hC] }
  refine ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv.symm (L.toLinearIsometryEquiv rfl),
    fun v ↦ ?_⟩
  have h := congrArg WithLp.ofLp (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply
    (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm (L.toLinearIsometryEquiv rfl))
    (WithLp.toLp 2 (e.complexCoords 2 v)))
  rw [MulEquiv.apply_symm_apply, LinearIsometry.toLinearIsometryEquiv_apply] at h
  dsimp only at h
  rw [← h]
  simp only [L, LinearIsometry.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    IsComplexLinearMap.toComplexLinearMap_apply, WithLp.coe_linearEquiv,
    WithLp.coe_symm_linearEquiv, WithLp.ofLp_toLp, hCv]
  rw [← hCv v, LinearEquiv.symm_apply_apply]

/-- *The complex coordinates of two unitary frames differ by a unitary matrix.* For two unitary
frames {lean}`e` and {lean}`e'` of an almost complex structure {lean}`J`, $`J e_0 = e_1`,
$`J e_2 = e_3` and likewise for {lean}`e'`, there is a unitary matrix $`U` with
{lean}`∀ (U : Matrix (Fin 2) (Fin 2) ℂ) v, e'.complexCoords 2 v = U *ᵥ e.complexCoords 2 v` for
every $`v`. It is the matrix, in the coordinates of {lean}`e`, of the isometry carrying {lean}`e'`
to {lean}`e`, which commutes with {lean}`J`. -/
theorem exists_complexCoords_eq_mulVec_complexCoords {e' : OrthonormalBasis (Fin 4) ℝ V}
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (h₀' : J (e' 0) = e' 1) (h₂' : J (e' 2) = e' 3) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ v, e'.complexCoords 2 v =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v := by
  -- The isometry `f` carries the frame `e'` to the frame `e`.
  let f : V ≃ₗᵢ[ℝ] V := e'.repr.trans e.repr.symm
  have hf (i : Fin 4) : f (e' i) = e i := by
    simp [f, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
  have he : e'.map f = e := DFunLike.ext _ _ fun i ↦ by rw [OrthonormalBasis.map_apply, hf]
  -- `f` commutes with `J`, as both frames are unitary: check on the frame `e'`.
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂, J.apply_apply]
  have h₁' : J (e' 1) = -e' 0 := by rw [← h₀', J.apply_apply]
  have h₃' : J (e' 3) = -e' 2 := by rw [← h₂', J.apply_apply]
  have hJf :
      f.toLinearEquiv.toLinearMap ∘ₗ J.toLinearMap = J.toLinearMap ∘ₗ f.toLinearEquiv.toLinearMap :=
    e'.toBasis.ext fun i ↦ by
      fin_cases i <;> simp [hf, h₀, h₁, h₂, h₃, h₀', h₁', h₂', h₃']
  obtain ⟨U, hU⟩ := exists_complexCoords_apply_eq_mulVec_of_norm_map h₀ h₂
    f.toLinearEquiv.toLinearMap f.norm_map (LinearMap.congr_fun hJf)
  refine ⟨U, fun v ↦ ?_⟩
  rw [← OrthonormalBasis.complexCoords_map_apply (n := 2) e' f v, he]
  exact hU v

/-- Every rotation in $`U(V, J)` acts as a unitary matrix in the complex coordinates of the unitary
frame {lean}`e`. -/
private theorem exists_complexCoords_apply_eq_mulVec (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (A : J.unitaryGroup Q) :
    ∃ g : Matrix.unitaryGroup (Fin 2) ℂ, ∀ v, e.complexCoords 2
        (((A : QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v := by
  have hA (v : V) : ‖((A : QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v‖ = ‖v‖ := by
    have h := QuadraticMap.map_app_of_mem_orthogonalGroup
      (QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup Q
        (A : QuadraticMap.specialOrthogonalGroup Q).property) v
    rw [hQ, hQ, neg_inj] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  exact exists_complexCoords_apply_eq_mulVec_of_norm_map h₀ h₂
    ((A : QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V).toLinearMap hA
    (mem_unitaryGroup_iff.1 A.property)

/-- *The unitary group in a unitary frame.* For a unitary frame {lean}`e`, $`J e_0 = e_1` and
$`J e_2 = e_3`, of a space with $`Q(v) = -\|v\|^2`, the isomorphism $`U(2) \simeq_{*} U(V, J)`
sending a unitary matrix $`g` to the rotation acting as $`g` in the complex coordinates
{lean}`e.complexCoords 2` ({forward}`complexCoords_unitaryGroupFrameEquiv_apply`,
{forward}`complexCoords_unitaryGroupFrameEquiv_symm_apply`).
-/
noncomputable def unitaryGroupFrameEquiv (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) : Matrix.unitaryGroup (Fin 2) ℂ ≃* J.unitaryGroup Q :=
  MulEquiv.ofBijective (frameRotationHom hQ h₀ h₂)
    ⟨fun g g' h ↦ Subtype.ext <| Matrix.toLin'.injective <| LinearMap.ext fun z ↦ by
        obtain ⟨v, rfl⟩ := (e.complexCoords 2).surjective z
        have h' := congrArg (fun A : J.unitaryGroup Q ↦ e.complexCoords 2
          (((A : QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v)) h
        simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
          (complexCoords_frameRotation_apply g v).symm.trans
            (h'.trans (complexCoords_frameRotation_apply g' v)),
      fun A ↦ by
        obtain ⟨g, hg⟩ := exists_complexCoords_apply_eq_mulVec hQ h₀ h₂ A
        refine ⟨g, Subtype.ext (Subtype.ext (LinearEquiv.ext fun v ↦
          (e.complexCoords 2).injective ?_))⟩
        rw [hg]
        exact complexCoords_frameRotation_apply g v⟩

/-- The rotation {lean}`unitaryGroupFrameEquiv hQ h₀ h₂ g` acts as {lean}`g` in the complex
coordinates of the frame. -/
theorem complexCoords_unitaryGroupFrameEquiv_apply (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : V) :
    e.complexCoords 2
        (((unitaryGroupFrameEquiv hQ h₀ h₂ g : QuadraticMap.specialOrthogonalGroup Q) :
          V ≃ₗ[ℝ] V) v) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v :=
  complexCoords_frameRotation_apply g v

/-- A rotation {lean}`A` in $`U(V, J)` acts as the unitary matrix
{lean}`(unitaryGroupFrameEquiv hQ h₀ h₂).symm A` in the complex coordinates of the frame. -/
theorem complexCoords_unitaryGroupFrameEquiv_symm_apply (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (A : J.unitaryGroup Q) (v : V) :
    e.complexCoords 2 (((A : QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v) =
      ((unitaryGroupFrameEquiv hQ h₀ h₂).symm A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        e.complexCoords 2 v := by
  conv_lhs => rw [← (unitaryGroupFrameEquiv hQ h₀ h₂).apply_symm_apply A]
  exact complexCoords_unitaryGroupFrameEquiv_apply hQ h₀ h₂ _ v

end UnitaryGroupFrame

end TauCeti.AlmostComplexStructure

namespace OrthonormalBasis

section CentralizerUnitaryGroup

open scoped Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)

/-- The matrix of a real linear map of {lean}`V` in the complex coordinates
{lean}`e.complexCoords 2`: its column $`j` is the complex coordinate vector of the image of the
$`j`-th complex basis vector. -/
private noncomputable def complexCoordsMatrix (A : V →L[ℝ] V) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ e.complexCoords 2 (A ((e.complexCoords 2).symm (Pi.single j 1))) i

omit [CompleteSpace V] in
private theorem complexCoordsMatrix_eq {A : V →L[ℝ] V} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ v, e.complexCoords 2 (A v) = U *ᵥ e.complexCoords 2 v) :
    e.complexCoordsMatrix A = U := by
  ext i j
  rw [complexCoordsMatrix, Matrix.of_apply, hU, LinearEquiv.apply_symm_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]

include hJ₀ h₀ h₂ in
/-- In the complex coordinates {name}`OrthonormalBasis.complexCoords` of a unitary frame {lean}`e`
of an orthogonal complex structure {lean}`J₀`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the complex
structure {lean}`J₀` is multiplication by $`i`. -/
theorem complexCoords_two_unitary_apply (v : V) :
    e.complexCoords 2 ((J₀ : V →L[ℝ] V) v) = Complex.I • e.complexCoords 2 v := by
  simpa using complexCoords_two_almostComplexStructure_apply
    (J := TauCeti.AlmostComplexStructure.ofContinuousLinearMap _ hJ₀) (by simpa using h₀)
    (by simpa using h₂) v

include hJ₀ h₀ h₂ in
/-- An orthogonal transformation commuting with {lean}`J₀` acts as a unitary matrix in the complex
coordinates of a unitary frame {lean}`e`. -/
private theorem exists_complexCoords_apply_eq_mulVec (g : Subgroup.centralizer {J₀}) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ v, e.complexCoords 2 (((g : unitary (V →L[ℝ] V)) :
      V →L[ℝ] V) v) = (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v := by
  have hg := Subgroup.mem_centralizer_singleton_iff.1 g.property
  exact TauCeti.AlmostComplexStructure.exists_complexCoords_apply_eq_mulVec_of_norm_map
    (J := TauCeti.AlmostComplexStructure.ofContinuousLinearMap _ hJ₀) (by simpa using h₀)
    (by simpa using h₂) ((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V).toLinearMap (Unitary.norm_map _)
    fun v ↦ by
      simpa using congrArg (fun A : unitary (V →L[ℝ] V) ↦ (A : V →L[ℝ] V) v) hg

include hJ₀ h₀ h₂ in
private theorem complexCoordsMatrix_mem_unitaryGroup (g : Subgroup.centralizer {J₀}) :
    e.complexCoordsMatrix ((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨U, hU⟩ := e.exists_complexCoords_apply_eq_mulVec hJ₀ h₀ h₂ g
  rw [e.complexCoordsMatrix_eq hU]
  exact U.property

include hJ₀ h₀ h₂ in
private theorem complexCoords_apply_eq_complexCoordsMatrix_mulVec
    (g : Subgroup.centralizer {J₀}) (v : V) :
    e.complexCoords 2 (((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V) v) =
      e.complexCoordsMatrix ((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V) *ᵥ e.complexCoords 2 v := by
  obtain ⟨U, hU⟩ := e.exists_complexCoords_apply_eq_mulVec hJ₀ h₀ h₂ g
  rw [e.complexCoordsMatrix_eq hU, hU]

/-- *The unitary matrix of a complex rotation.* For a unitary frame {lean}`e` of an orthogonal
complex structure {lean}`J₀`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the homomorphism
$`U(V, J_0) \to U(2)` from the orthogonal transformations commuting with {lean}`J₀` to unitary
matrices, sending $`g` to its matrix in the complex coordinates {lean}`e.complexCoords 2`
({forward}`OrthonormalBasis.complexCoords_centralizerToUnitaryGroup_apply`). -/
noncomputable def centralizerToUnitaryGroup :
    Subgroup.centralizer {J₀} →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨e.complexCoordsMatrix ((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V),
    e.complexCoordsMatrix_mem_unitaryGroup hJ₀ h₀ h₂ g⟩
  map_one' := Subtype.ext (e.complexCoordsMatrix_eq fun v ↦ by simp)
  map_mul' g g' := Subtype.ext (e.complexCoordsMatrix_eq fun v ↦ by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp,
      Submonoid.mk_mul_mk, ← Matrix.mulVec_mulVec]
    rw [e.complexCoords_apply_eq_complexCoordsMatrix_mulVec hJ₀ h₀ h₂,
      e.complexCoords_apply_eq_complexCoordsMatrix_mulVec hJ₀ h₀ h₂])

/-- The matrix {lean}`e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g` is the action of {lean}`g` in the
complex coordinates of the frame. -/
theorem complexCoords_centralizerToUnitaryGroup_apply (g : Subgroup.centralizer {J₀}) (v : V) :
    e.complexCoords 2 (((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V) v) =
      (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        e.complexCoords 2 v :=
  e.complexCoords_apply_eq_complexCoordsMatrix_mulVec hJ₀ h₀ h₂ g v

/-- The entry $`(i, j)` of the matrix {lean}`e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g` is the
{lean}`i`-th complex coordinate of the image under {lean}`g` of the {lean}`j`-th complex basis
vector. -/
theorem coe_centralizerToUnitaryGroup_apply (g : Subgroup.centralizer {J₀}) (i j : Fin 2) :
    (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g : Matrix (Fin 2) (Fin 2) ℂ) i j =
      e.complexCoords 2
        (((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V) ((e.complexCoords 2).symm (Pi.single j 1))) i := by
  rw [complexCoords_centralizerToUnitaryGroup_apply, LinearEquiv.apply_symm_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]

/-- The entry $`(i, j)` of the matrix {lean}`e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g` is
$`\langle e(2i), g(e(2j)) \rangle + i \langle e(2i + 1), g(e(2j)) \rangle`. -/
theorem coe_centralizerToUnitaryGroup_apply_eq_inner (g : Subgroup.centralizer {J₀})
    (i j : Fin 2) :
    (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (inner ℝ (e ⟨2 * i.val, by omega⟩) (((g : unitary (V →L[ℝ] V)) : V →L[ℝ] V)
          (e ⟨2 * j.val, by omega⟩)) : ℂ) +
        Complex.I * inner ℝ (e ⟨2 * i.val + 1, by omega⟩) (((g : unitary (V →L[ℝ] V)) :
          V →L[ℝ] V) (e ⟨2 * j.val, by omega⟩)) := by
  rw [coe_centralizerToUnitaryGroup_apply, complexCoords_two_symm_apply, complexCoords_two_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The matrix of a complex rotation depends continuously on it, for the operator norm. -/
@[fun_prop]
theorem continuous_centralizerToUnitaryGroup :
    Continuous (e.centralizerToUnitaryGroup hJ₀ h₀ h₂) := by
  have : FiniteDimensional ℝ V := e.toBasis.finiteDimensional_of_finite
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact ((continuous_apply i).comp
    ((e.complexCoords 2).toLinearMap.continuous_of_finiteDimensional.comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).clm_apply continuous_const))).congr
    fun g ↦ (e.coe_centralizerToUnitaryGroup_apply hJ₀ h₀ h₂ g i j).symm

/-- {name}`OrthonormalBasis.centralizerToUnitaryGroup`, the unitary matrices of the orthogonal
transformations commuting with {lean}`J₀` in the complex coordinates of {lean}`e`, as a continuous
homomorphism. -/
noncomputable def centralizerToUnitaryGroupContinuousMonoidHom :
    Subgroup.centralizer {J₀} →ₜ* Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨e.centralizerToUnitaryGroup hJ₀ h₀ h₂, e.continuous_centralizerToUnitaryGroup hJ₀ h₀ h₂⟩

@[simp]
theorem centralizerToUnitaryGroupContinuousMonoidHom_apply (g : Subgroup.centralizer {J₀}) :
    e.centralizerToUnitaryGroupContinuousMonoidHom hJ₀ h₀ h₂ g =
      e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g :=
  (rfl)

include hJ₀ h₀ h₂ in
/-- *The complex rotation of a unitary matrix.* For a unitary frame {lean}`e` of an orthogonal
complex structure {lean}`J₀`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the orthogonal transformation
commuting with {lean}`J₀` that acts as the unitary matrix {lean}`U` in the complex coordinates
{lean}`e.complexCoords 2`
({forward}`OrthonormalBasis.complexCoords_unitaryGroupToCentralizer_apply`). It is inverse to
{name}`OrthonormalBasis.centralizerToUnitaryGroup`
({forward}`OrthonormalBasis.centralizerToUnitaryGroup_unitaryGroupToCentralizer`,
{forward}`OrthonormalBasis.unitaryGroupToCentralizer_centralizerToUnitaryGroup`). -/
noncomputable def unitaryGroupToCentralizer (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Subgroup.centralizer {J₀} :=
  ⟨Unitary.linearIsometryEquiv.symm
      { toLinearEquiv := TauCeti.AlmostComplexStructure.frameRotation e U
        norm_map' := TauCeti.AlmostComplexStructure.norm_frameRotation_apply U },
    Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (ContinuousLinearMap.ext fun v ↦ by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        Unitary.coe_symm_linearIsometryEquiv_apply]
      simpa using TauCeti.AlmostComplexStructure.frameRotation_apply_almostComplexStructure
        (J := TauCeti.AlmostComplexStructure.ofContinuousLinearMap _ hJ₀) (by simpa using h₀)
        (by simpa using h₂) U v))⟩

/-- The complex rotation {lean}`e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U` is the rotation
{lean}`TauCeti.AlmostComplexStructure.frameRotation e U`. -/
private theorem coe_unitaryGroupToCentralizer_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) (v : V) :
    ((e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U : unitary (V →L[ℝ] V)) : V →L[ℝ] V) v =
      TauCeti.AlmostComplexStructure.frameRotation e U v := by
  rw [unitaryGroupToCentralizer, Unitary.coe_symm_linearIsometryEquiv_apply]
  -- The linear isometry equivalence with underlying linear equivalence `frameRotation e U`
  -- applies `frameRotation e U` by definition.
  rfl

/-- The complex rotation {lean}`e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U` acts as {lean}`U` in the
complex coordinates of the frame. -/
theorem complexCoords_unitaryGroupToCentralizer_apply (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (v : V) :
    e.complexCoords 2 (((e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U : unitary (V →L[ℝ] V)) :
        V →L[ℝ] V) v) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v := by
  rw [coe_unitaryGroupToCentralizer_apply,
    TauCeti.AlmostComplexStructure.complexCoords_frameRotation_apply]

/-- The matrix of the complex rotation {lean}`e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U` is {lean}`U`.
-/
@[simp]
theorem centralizerToUnitaryGroup_unitaryGroupToCentralizer (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    e.centralizerToUnitaryGroup hJ₀ h₀ h₂ (e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U) = U :=
  Subtype.ext
    (e.complexCoordsMatrix_eq (e.complexCoords_unitaryGroupToCentralizer_apply hJ₀ h₀ h₂ U))

/-- The complex rotation of the matrix of {lean}`g` is {lean}`g`. -/
@[simp]
theorem unitaryGroupToCentralizer_centralizerToUnitaryGroup (g : Subgroup.centralizer {J₀}) :
    e.unitaryGroupToCentralizer hJ₀ h₀ h₂ (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g) = g :=
  Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ (e.complexCoords 2).injective <| by
    rw [complexCoords_unitaryGroupToCentralizer_apply,
      complexCoords_centralizerToUnitaryGroup_apply]))

/-- The complex rotation of a unitary matrix depends continuously on it, for the operator norm. -/
@[fun_prop]
theorem continuous_unitaryGroupToCentralizer :
    Continuous (e.unitaryGroupToCentralizer hJ₀ h₀ h₂) := by
  have : FiniteDimensional ℝ V := e.toBasis.finiteDimensional_of_finite
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_clm_apply.2 fun v ↦ ?_))
  have hM : Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e.complexCoords 2 v :=
    continuous_subtypeVal.matrix_mulVec continuous_const
  exact ((e.complexCoords 2).symm.toLinearMap.continuous_of_finiteDimensional.comp hM).congr
    fun U ↦ (e.complexCoords 2).symm_apply_eq.2
      (e.complexCoords_unitaryGroupToCentralizer_apply hJ₀ h₀ h₂ U v).symm

/-- *The unitary group of $`(V, J_0)` is $`U(2)`.* For a unitary frame {lean}`e` of an orthogonal
complex structure {lean}`J₀`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the orthogonal transformations
commuting with {lean}`J₀` are, as a topological group, the unitary $`2 \times 2` matrices: $`g`
corresponds to its matrix {name}`OrthonormalBasis.centralizerToUnitaryGroup` in the complex
coordinates of {lean}`e`, with inverse {name}`OrthonormalBasis.unitaryGroupToCentralizer`. -/
noncomputable def centralizerContinuousMulEquivUnitaryGroup :
    Subgroup.centralizer {J₀} ≃ₜ* Matrix.unitaryGroup (Fin 2) ℂ where
  toMulEquiv :=
    { e.centralizerToUnitaryGroup hJ₀ h₀ h₂ with
      invFun := e.unitaryGroupToCentralizer hJ₀ h₀ h₂
      left_inv := e.unitaryGroupToCentralizer_centralizerToUnitaryGroup hJ₀ h₀ h₂
      right_inv := e.centralizerToUnitaryGroup_unitaryGroupToCentralizer hJ₀ h₀ h₂ }
  continuous_toFun := e.continuous_centralizerToUnitaryGroup hJ₀ h₀ h₂
  continuous_invFun := e.continuous_unitaryGroupToCentralizer hJ₀ h₀ h₂

@[simp]
theorem centralizerContinuousMulEquivUnitaryGroup_apply (g : Subgroup.centralizer {J₀}) :
    e.centralizerContinuousMulEquivUnitaryGroup hJ₀ h₀ h₂ g =
      e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g :=
  (rfl)

@[simp]
theorem centralizerContinuousMulEquivUnitaryGroup_symm_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (e.centralizerContinuousMulEquivUnitaryGroup hJ₀ h₀ h₂).symm U =
      e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U :=
  (rfl)

/-- The complex rotation of a product of unitary matrices is the product of their rotations. -/
@[simp]
theorem unitaryGroupToCentralizer_mul (U U' : Matrix.unitaryGroup (Fin 2) ℂ) :
    e.unitaryGroupToCentralizer hJ₀ h₀ h₂ (U * U') =
      e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U * e.unitaryGroupToCentralizer hJ₀ h₀ h₂ U' :=
  map_mul (e.centralizerContinuousMulEquivUnitaryGroup hJ₀ h₀ h₂).symm U U'

/-- The complex rotation of the identity matrix is the identity. -/
@[simp]
theorem unitaryGroupToCentralizer_one : e.unitaryGroupToCentralizer hJ₀ h₀ h₂ 1 = 1 :=
  map_one (e.centralizerContinuousMulEquivUnitaryGroup hJ₀ h₀ h₂).symm

variable (e' : OrthonormalBasis (Fin 4) ℝ V) (h₀' : (J₀ : V →L[ℝ] V) (e' 0) = e' 1)
  (h₂' : (J₀ : V →L[ℝ] V) (e' 2) = e' 3)

/-- *Changing the unitary frame conjugates the unitary matrices.* For two unitary frames {lean}`e`
and {lean}`e'` of an orthogonal complex structure {lean}`J₀`, there is a unitary matrix $`U` such
that the matrix of every orthogonal transformation commuting with {lean}`J₀` in the frame {lean}`e'`
is $`U` times its matrix in the frame {lean}`e` times $`U^{-1}`. -/
theorem exists_forall_centralizerToUnitaryGroup_eq_mul_mul_inv :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ g : Subgroup.centralizer {J₀},
      e'.centralizerToUnitaryGroup hJ₀ h₀' h₂' g =
        U * e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g * U⁻¹ := by
  obtain ⟨U, hU⟩ := TauCeti.AlmostComplexStructure.exists_complexCoords_eq_mulVec_complexCoords
    (J := TauCeti.AlmostComplexStructure.ofContinuousLinearMap _ hJ₀) (by simpa using h₀)
    (by simpa using h₂) (by simpa using h₀') (by simpa using h₂')
  refine ⟨U, fun g ↦ eq_mul_inv_iff_mul_eq.2 (Subtype.ext (Matrix.ext_iff_mulVec.2 fun z ↦ ?_))⟩
  -- Both sides act on the coordinates `z = e.complexCoords 2 v` as `v ↦ e'.complexCoords 2 (g v)`.
  obtain ⟨v, rfl⟩ := (e.complexCoords 2).surjective z
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← hU, ← complexCoords_centralizerToUnitaryGroup_apply,
    ← complexCoords_centralizerToUnitaryGroup_apply, hU]

/-- *The complex determinant does not depend on the unitary frame.* For two unitary frames {lean}`e`
and {lean}`e'` of an orthogonal complex structure {lean}`J₀`, the matrices of an orthogonal
transformation commuting with {lean}`J₀` in the two frames have the same determinant, as a point of
the unit circle. -/
theorem detCircle_centralizerToUnitaryGroup_eq (g : Subgroup.centralizer {J₀}) :
    Matrix.UnitaryGroup.detCircle (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g) =
      Matrix.UnitaryGroup.detCircle (e'.centralizerToUnitaryGroup hJ₀ h₀' h₂' g) := by
  obtain ⟨U, hU⟩ := e.exists_forall_centralizerToUnitaryGroup_eq_mul_mul_inv hJ₀ h₀ h₂ e' h₀' h₂'
  rw [hU, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

end CentralizerUnitaryGroup

/-! ### Changing the complex structure -/

section ChangeComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ J₀' : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)
  (e' : OrthonormalBasis (Fin 4) ℝ V) (hJ₀' : ∀ v, (J₀' : V →L[ℝ] V) ((J₀' : V →L[ℝ] V) v) = -v)
  (h₀' : (J₀' : V →L[ℝ] V) (e' 0) = e' 1) (h₂' : (J₀' : V →L[ℝ] V) (e' 2) = e' 3)
  {g : unitary (V →L[ℝ] V)} (hg : ∀ i, (g : V →L[ℝ] V) (e i) = e' i)

include hJ₀ h₀ h₂ hJ₀' h₀' h₂' hg in
/-- *An orthogonal transformation carrying a unitary frame to a unitary frame intertwines the
complex structures.* If {lean}`e` is a unitary frame of {lean}`J₀` and {lean}`e'` one of
{lean}`J₀'`, an orthogonal transformation {lean}`g` with $`g e_i = e'_i` satisfies
$`J_0' g = g J_0`. -/
theorem mul_eq_mul_of_forall_apply_eq : J₀' * g = g * J₀ := by
  -- Both sides send `e₀, e₁, e₂, e₃` to `e'₁, -e'₀, e'₃, -e'₂`.
  have h₁ : (J₀ : V →L[ℝ] V) (e 1) = -e 0 := by rw [← h₀, hJ₀]
  have h₃ : (J₀ : V →L[ℝ] V) (e 3) = -e 2 := by rw [← h₂, hJ₀]
  have h₁' : (J₀' : V →L[ℝ] V) (e' 1) = -e' 0 := by rw [← h₀', hJ₀']
  have h₃' : (J₀' : V →L[ℝ] V) (e' 3) = -e' 2 := by rw [← h₂', hJ₀']
  refine Subtype.ext (ContinuousLinearMap.coe_injective (e.toBasis.ext fun i ↦ ?_))
  simp only [Submonoid.coe_mul, ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
    OrthonormalBasis.coe_toBasis]
  fin_cases i <;> simp [hg, h₀, h₁, h₂, h₃, h₀', h₁', h₂', h₃']

include hJ₀ h₀ h₂ hJ₀' h₀' h₂' hg in
/-- Conjugation by an orthogonal transformation carrying a unitary frame of {lean}`J₀` to a unitary
frame of {lean}`J₀'` carries the orthogonal transformations commuting with {lean}`J₀'` to those
commuting with {lean}`J₀`. -/
theorem inv_mul_mul_mem_centralizer (h' : Subgroup.centralizer {J₀'}) :
    g⁻¹ * (h' : unitary (V →L[ℝ] V)) * g ∈ Subgroup.centralizer {J₀} := by
  have hJ : J₀ = g⁻¹ * J₀' * g := by
    rw [mul_assoc, e.mul_eq_mul_of_forall_apply_eq hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg,
      inv_mul_cancel_left]
  rw [Subgroup.mem_centralizer_singleton_iff, hJ]
  simpa only [inv_inv] using
    (Commute.conj_iff g⁻¹).2 (Subgroup.mem_centralizer_singleton_iff.1 h'.property)

include hJ₀ h₀ h₂ hJ₀' h₀' h₂' hg in
/-- An orthogonal transformation {lean}`g` carrying a unitary frame of {lean}`J₀` to a unitary frame
of {lean}`J₀'` satisfies $`g^{-1} J_0' = J_0 g^{-1}` on vectors. -/
theorem inv_apply_apply_eq_apply_inv_apply (v : V) :
    ((g⁻¹ : unitary (V →L[ℝ] V)) : V →L[ℝ] V) ((J₀' : V →L[ℝ] V) v) =
      (J₀ : V →L[ℝ] V) (((g⁻¹ : unitary (V →L[ℝ] V)) : V →L[ℝ] V) v) := by
  have hJ : g⁻¹ * J₀' = J₀ * g⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← e.mul_eq_mul_of_forall_apply_eq hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg, mul_inv_cancel_right]
  exact congrArg (fun u : unitary (V →L[ℝ] V) ↦ (u : V →L[ℝ] V) v) hJ

include hJ₀ h₀ h₂ hJ₀' h₀' h₂' hg in
/-- Conjugation by an orthogonal transformation carrying a unitary frame of {lean}`J₀` to a unitary
frame of {lean}`J₀'` carries the orthogonal transformations commuting with {lean}`J₀` to those
commuting with {lean}`J₀'`. -/
theorem mul_mul_inv_mem_centralizer (h : Subgroup.centralizer {J₀}) :
    g * (h : unitary (V →L[ℝ] V)) * g⁻¹ ∈ Subgroup.centralizer {J₀'} := by
  simpa only [inv_inv] using e'.inv_mul_mul_mem_centralizer hJ₀' h₀' h₂' e hJ₀ h₀ h₂
    (Unitary.inv_apply_eq_of_forall_apply_eq hg) h

include hg in
/-- *Conjugating by a change of unitary frames preserves the unitary matrices.* If {lean}`e` is a
unitary frame of {lean}`J₀`, {lean}`e'` one of {lean}`J₀'`, and {lean}`g` an orthogonal
transformation with $`g e_i = e'_i`, then the matrix of $`g^{-1} h' g` in the frame {lean}`e` is the
matrix of {lean}`h'` in the frame {lean}`e'`, for every orthogonal transformation {lean}`h'`
commuting with {lean}`J₀'`. -/
theorem centralizerToUnitaryGroup_inv_mul_mul (h' : Subgroup.centralizer {J₀'}) :
    e.centralizerToUnitaryGroup hJ₀ h₀ h₂
        ⟨g⁻¹ * (h' : unitary (V →L[ℝ] V)) * g,
          e.inv_mul_mul_mem_centralizer hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg h'⟩ =
      e'.centralizerToUnitaryGroup hJ₀' h₀' h₂' h' :=
  Subtype.ext (Matrix.ext fun i j ↦ by
    simp only [coe_centralizerToUnitaryGroup_apply_eq_inner, Unitary.inner_inv_mul_mul_apply, hg])

end ChangeComplexStructure

end OrthonormalBasis
