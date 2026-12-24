/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Symplectic.Complex.CoordinateSpace
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Geometry.Symplectic.Lagrangian.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import Mathlib.Analysis.InnerProductSpace.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle` of a complex inner product
space

A complex inner product space $`E` is a real symplectic vector space for the form

$`\omega(v, w) = \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`
({forward}`TauCeti.imInnerSymplecticForm`),

the form $`\langle i v, w \rangle_{\mathbb{R}}` of the orthogonal complex structure given by
multiplication by $`i`. It is compatible with multiplication by $`i`, and its compatible metric
$`\omega(\cdot, i \cdot)` is the real inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. A real subspace is Lagrangian
exactly when $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` vanishes on it and its
real dimension is half that of $`E`, and exactly when its real orthogonal complement is its image
under multiplication by $`i`.

On standard complex coordinate space $`\mathbb{C}^n` =
{forward_lean (ns := TauCeti)}`EuclideanSpace ℂ ι` this is the standard symplectic form
$`\omega_0 = \Sigma_j dx_j \land dy_j` in the coordinates $`z_j = x_j + i y_j`. The real-linear
identification

$`(x, y) \mapsto x + i y`,

the inverse of the real and imaginary parts {name}`TauCeti.complexEuclideanEquivRealProd`, of the
doubled real space $`\mathbb{R}^n \times \mathbb{R}^n` with $`\mathbb{C}^n` carries the standard
symplectic form {name}`TauCeti.stdSymplecticForm` to
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, the product complex structure
$`J_0(x, y) = (-y, x)` to multiplication by $`i`, and the sum of the real inner products of the two
factors to $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. Being a continuous linear
equivalence, it is its own differential at every point
({name (scope := "Mathlib.Analysis.Calculus.FDeriv.Equiv")}`ContinuousLinearEquiv.fderiv`). So a
real subspace of $`\mathbb{C}^n` is Lagrangian exactly when its image in
$`\mathbb{R}^n \times \mathbb{R}^n` is Lagrangian for the standard form. On $`\mathbb{C}^n` the form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` also agrees with the coordinate form
{name}`TauCeti.stdComplexPiSymplecticForm` of $`\iota \to \mathbb{C}`, and on $`\mathbb{C}` with the
area form {name}`TauCeti.stdComplexSymplecticForm`.

These are the conventions in which holomorphic discs in $`\mathbb{C}^n` with boundary on a
Lagrangian submanifold are studied; the corresponding statements for maps are in
{module -checked}`TauCeti.Geometry.Symplectic.Complex.ImInner.Manifold`.

The statements about compatibility and Lagrangian subspaces specialise, through
{forward}`TauCeti.imInnerSymplecticForm_def`, those for an orthogonal almost complex structure $`J`
on a real inner product space ({name}`TauCeti.AlmostComplexStructure.symplecticForm_compatible`,
{name}`TauCeti.AlmostComplexStructure.symplecticForm_associatedBilinForm_apply`,
{name}`TauCeti.AlmostComplexStructure.orthogonal_symplecticForm` and
{name}`TauCeti.AlmostComplexStructure.isLagrangian_symplecticForm_iff_orthogonal_eq`).

## Main declarations

* {forward}`TauCeti.imInnerSymplecticForm`: the symplectic form
  $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, with
  {forward}`TauCeti.imInnerSymplecticForm_def`, {forward}`TauCeti.imInnerSymplecticForm_compatible`,
  {forward}`TauCeti.imInnerSymplecticForm_associatedBilinForm_apply` and
  {forward}`TauCeti.imInnerSymplecticForm_apply_ofComplexModule_eq_inner`; unit scalars preserve it
  ({forward}`TauCeti.imInnerSymplecticForm_circle_smul`). On $`\mathbb{C}` it is the determinant in
  the basis $`(1, i)` ({forward}`TauCeti.det_orthonormalBasisOneI_eq_imInnerSymplecticForm`).
* {forward}`TauCeti.isLagrangian_imInnerSymplecticForm_iff` and
  {forward}`TauCeti.isLagrangian_imInnerSymplecticForm_iff_orthogonal_eq`: its Lagrangian subspaces;
  {forward}`TauCeti.isLagrangian_imInnerSymplecticForm_span_iff` tests the span of a frame of as
  many vectors as the complex dimension.
* {forward}`TauCeti.isSymplectomorphism_complexEuclideanEquivRealProd_symm` and
  {forward}`TauCeti.isComplexLinearMap_complexEuclideanEquivRealProd_symm`:
  $`(x, y) \mapsto x + i y` carries the standard symplectic form and complex structure of
  $`\mathbb{R}^n \times \mathbb{R}^n` to those of $`\mathbb{C}^n`; with
  {name}`TauCeti.real_inner_complexEuclideanEquivRealProd_symm`, it carries the standard compatible
  triple.
* {forward}`TauCeti.isLagrangian_imInnerSymplecticForm_iff_map`: Lagrangian subspaces of
  $`\mathbb{C}^n` in real coordinates.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Sections 2.1–2.3 (the standard structure of $`\mathbb{C}^n` and its Lagrangian subspaces).
-/

public section

namespace TauCeti

open Complex Module
open scoped InnerProductSpace

/-! ### The symplectic form of a complex inner product space -/

section InnerProductSpace

/- The real inner product `Re ⟪·, ·⟫_ℂ` of a complex inner product space is not a global instance
in Mathlib; it is used here, and appears in the statements about the compatible metric and the
real orthogonal complement. -/
attribute [local instance] InnerProductSpace.complexToReal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The *symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`* of a
complex inner product space, regarded as a real vector space. It is the form
$`\langle i v, w \rangle_{\mathbb{R}}` of multiplication by $`i`
({name}`TauCeti.AlmostComplexStructure.symplecticForm`). -/
noncomputable def imInnerSymplecticForm : SymplecticForm E :=
  (AlmostComplexStructure.ofComplexModule E).symplecticForm
    AlmostComplexStructure.real_inner_ofComplexModule_ofComplexModule

/-- The symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is the
symplectic form of the orthogonal complex structure given by multiplication by $`i`. -/
theorem imInnerSymplecticForm_def :
    imInnerSymplecticForm E = (AlmostComplexStructure.ofComplexModule E).symplecticForm
      AlmostComplexStructure.real_inner_ofComplexModule_ofComplexModule :=
  (rfl)

variable {E}

/-- The symplectic form of a complex inner product space is the imaginary part of the inner
product. -/
@[simp]
theorem imInnerSymplecticForm_apply (v w : E) :
    imInnerSymplecticForm E v w = (⟪v, w⟫_ℂ).im := by
  simp [imInnerSymplecticForm, real_inner_eq_re_inner, inner_smul_left]

/-- The symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is the form
$`\langle i \cdot, \cdot \rangle_{\mathbb{R}}` of multiplication by $`i`. -/
theorem imInnerSymplecticForm_apply_eq_real_inner (v w : E) :
    imInnerSymplecticForm E v w = ⟪Complex.I • v, w⟫_ℝ := by
  simp [imInnerSymplecticForm]

/-- The metric $`\omega(\cdot, i \cdot)` associated with
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` and multiplication by $`i` is the
real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. -/
theorem imInnerSymplecticForm_associatedBilinForm_apply (v w : E) :
    (imInnerSymplecticForm E).associatedBilinForm (AlmostComplexStructure.ofComplexModule E) v w =
      ⟪v, w⟫_ℝ :=
  AlmostComplexStructure.symplecticForm_associatedBilinForm_apply _ v w

/-- The metric $`\operatorname{Im} \langle \cdot, i \cdot \rangle_{\mathbb{C}}` of the symplectic
form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` and multiplication by $`i` is
the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. -/
theorem imInnerSymplecticForm_apply_ofComplexModule_eq_inner (v w : E) :
    imInnerSymplecticForm E v (AlmostComplexStructure.ofComplexModule E w) = ⟪v, w⟫_ℝ :=
  (imInnerSymplecticForm E).apply_ofComplexModule_eq_inner imInnerSymplecticForm_apply v w

/-- The symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is compatible
with multiplication by $`i`. -/
theorem imInnerSymplecticForm_compatible :
    (imInnerSymplecticForm E).Compatible (AlmostComplexStructure.ofComplexModule E) :=
  AlmostComplexStructure.symplecticForm_compatible _

/-- Unit scalars preserve the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` of a complex inner product space. -/
theorem imInnerSymplecticForm_circle_smul (g : Circle) (u w : E) :
    imInnerSymplecticForm E (g • u) (g • w) = imInnerSymplecticForm E u w := by
  -- `⟪g u, g w⟫ = conj g g ⟪u, w⟫ = |g|² ⟪u, w⟫`.
  simp [Circle.smul_def, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.mul_conj]

/-- The symplectic complement of a real subspace {lean}`W` for
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is the real orthogonal complement of
$`i W`. -/
theorem orthogonal_imInnerSymplecticForm (W : Submodule ℝ E) :
    (imInnerSymplecticForm E).orthogonal W =
      (W.map (AlmostComplexStructure.ofComplexModule E).toLinearMap)ᗮ :=
  AlmostComplexStructure.orthogonal_symplecticForm _ W

/-- A real subspace is isotropic for $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
exactly when the imaginary part of the inner product vanishes on it. -/
theorem isIsotropic_imInnerSymplecticForm_iff {W : Submodule ℝ E} :
    (imInnerSymplecticForm E).IsIsotropic W ↔ ∀ v ∈ W, ∀ w ∈ W, (⟪v, w⟫_ℂ).im = 0 := by
  simp [SymplecticForm.isIsotropic_iff]

/-- *Lagrangian subspaces of a complex inner product space.* In finite dimension, a real subspace is
Lagrangian for $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when the
imaginary part of the inner product vanishes on it and its real dimension is half that of the space.
-/
theorem isLagrangian_imInnerSymplecticForm_iff [FiniteDimensional ℂ E] {W : Submodule ℝ E} :
    (imInnerSymplecticForm E).IsLagrangian W ↔
      (∀ v ∈ W, ∀ w ∈ W, (⟪v, w⟫_ℂ).im = 0) ∧ 2 * finrank ℝ W = finrank ℝ E := by
  rw [← isIsotropic_imInnerSymplecticForm_iff]
  exact ⟨fun h ↦ ⟨h.isIsotropic, h.two_mul_finrank⟩,
    fun h ↦ h.1.isLagrangian_of_finrank h.2⟩

/-- *Lagrangian spans.* In finite dimension, the real span of a real-linearly independent family of
as many vectors as the complex dimension is Lagrangian for
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when
$`\operatorname{Im} \langle v(i), v(j) \rangle_{\mathbb{C}}` vanishes for all $`i` and $`j`. -/
theorem isLagrangian_imInnerSymplecticForm_span_iff [FiniteDimensional ℂ E] {ι : Type*}
    [Fintype ι] {v : ι → E} (hv : LinearIndependent ℝ v) (hcard : Fintype.card ι = finrank ℂ E) :
    (imInnerSymplecticForm E).IsLagrangian (Submodule.span ℝ (Set.range v)) ↔
      ∀ i j, (⟪v i, v j⟫_ℂ).im = 0 := by
  rw [isLagrangian_imInnerSymplecticForm_iff, ← isIsotropic_imInnerSymplecticForm_iff,
    SymplecticForm.isIsotropic_span_iff, finrank_span_eq_card hv, finrank_real_of_complex, hcard]
  simp

/-- In finite dimension, a real subspace {lean}`W` is Lagrangian for
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` exactly when its real orthogonal
complement is $`i W`. -/
theorem isLagrangian_imInnerSymplecticForm_iff_orthogonal_eq [FiniteDimensional ℂ E]
    {W : Submodule ℝ E} :
    (imInnerSymplecticForm E).IsLagrangian W ↔
      Wᗮ = W.map (AlmostComplexStructure.ofComplexModule E).toLinearMap :=
  AlmostComplexStructure.isLagrangian_symplecticForm_iff_orthogonal_eq _

/-- On the complex line, $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is the
standard area form. -/
theorem imInnerSymplecticForm_complex : imInnerSymplecticForm ℂ = stdComplexSymplecticForm := by
  apply SymplecticForm.toBilinForm_injective
  ext z w
  simp [Complex.mul_im]
  ring

/-- In the orthonormal basis $`(1, i)` of $`\mathbb{C}`, the determinant is the area form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. -/
theorem det_orthonormalBasisOneI_eq_imInnerSymplecticForm (u v : ℂ) :
    Complex.orthonormalBasisOneI.toBasis.det ![u, v] = imInnerSymplecticForm ℂ u v := by
  -- The determinant of `(1, i)` is the volume form of `ℂ`, whose area form is `Im (conj u * v)`.
  have := Complex.finrank_real_complex_fact
  rw [← Orientation.volumeForm_robust Complex.orientation Complex.orthonormalBasisOneI rfl,
    ← Orientation.areaForm_to_volumeForm, Complex.areaForm, imInnerSymplecticForm_apply,
    RCLike.inner_apply, mul_comm]

end InnerProductSpace

/-! ### Real coordinates of complex Euclidean space -/

section EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- *The standard symplectic form of $`\mathbb{C}^n`.* The identification $`(x, y) \mapsto x + i y`
carries the standard symplectic form $`\langle x_1, y_2 \rangle - \langle y_1, x_2 \rangle` of the
doubled real space to $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`:
$`\operatorname{Im} \langle x_1 + i y_1, x_2 + i y_2 \rangle_{\mathbb{C}} = \Sigma_j (x_{1j} y_{2j} - y_{1j} x_{2j})`,
the form $`\omega_0 = \Sigma_j dx_j \land dy_j`. -/
theorem isSymplectomorphism_complexEuclideanEquivRealProd_symm :
    SymplecticForm.IsSymplectomorphism stdSymplecticForm
      (imInnerSymplecticForm (EuclideanSpace ℂ ι))
      (complexEuclideanEquivRealProd ι).symm.toLinearEquiv := by
  refine SymplecticForm.isSymplectomorphism_iff.2 fun u w ↦ ?_
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, imInnerSymplecticForm_apply,
    PiLp.inner_apply, complexEuclideanEquivRealProd_symm_apply, stdSymplecticForm_apply,
    Complex.im_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im]
  ring

omit [Fintype ι] in
/-- The identification $`(x, y) \mapsto x + i y` carries the product complex structure
$`J_0(x, y) = (-y, x)` of the doubled real space to multiplication by $`i`. -/
theorem isComplexLinearMap_complexEuclideanEquivRealProd_symm :
    IsComplexLinearMap (AlmostComplexStructure.product (EuclideanSpace ℝ ι))
      (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι))
      (complexEuclideanEquivRealProd ι).symm.toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun p ↦ ?_
  ext i
  apply Complex.ext <;> simp

/-- On $`\mathbb{C}^n`, the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` agrees with the coordinate form
{name}`TauCeti.stdComplexPiSymplecticForm` of $`\iota \to \mathbb{C}`. -/
theorem imInnerSymplecticForm_euclideanSpace_apply (v w : EuclideanSpace ℂ ι) :
    imInnerSymplecticForm (EuclideanSpace ℂ ι) v w =
      stdComplexPiSymplecticForm ι (WithLp.ofLp v) (WithLp.ofLp w) := by
  simp only [imInnerSymplecticForm_apply, PiLp.inner_apply, Complex.im_sum,
    stdComplexPiSymplecticForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im]
  ring

/-- *Lagrangian subspaces of $`\mathbb{C}^n` in real coordinates.* A real subspace of
$`\mathbb{C}^n` is Lagrangian for $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
exactly when the subspace of $`\mathbb{R}^n \times \mathbb{R}^n` formed by the real and imaginary
parts of its vectors is Lagrangian for the standard symplectic form. -/
theorem isLagrangian_imInnerSymplecticForm_iff_map {W : Submodule ℝ (EuclideanSpace ℂ ι)} :
    (imInnerSymplecticForm (EuclideanSpace ℂ ι)).IsLagrangian W ↔
      stdSymplecticForm.IsLagrangian
        (W.map (complexEuclideanEquivRealProd ι).toLinearEquiv.toLinearMap) :=
  (isSymplectomorphism_complexEuclideanEquivRealProd_symm.symm.isLagrangian_map_iff).symm

end EuclideanSpace

end TauCeti
