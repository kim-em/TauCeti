/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.BaseChange.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\bar{\partial}^2` and $`\partial^2` on complexified tangent vectors

Let $`J` be a smooth almost complex structure on a manifold $`M` and let $`F` be a complex normed
space. A complex-valued $`k`-form at $`x`, a real alternating map on $`T_x M`, extends
complex-multilinearly to the complexified tangent space $`\mathbb{C} \otimes_{\mathbb{R}} T_x M`;
for one- and two-forms these are {name}`ContinuousAlternatingMap.liftBaseChangeFinOne` and
{name}`ContinuousAlternatingMap.liftBaseChangeFinTwo`. The Nijenhuis tensor $`N_J` extends
complex-bilinearly by {name}`LinearMap.BilinMap.baseChange`. The tangent vectors of type $`(1,0)`
and $`(0,1)` at $`x` are the $`i`- and $`-i`-eigenvectors of the complexification of $`J`.

For a smooth function $`f`, the extensions of the squares of $`\bar{\partial}` and $`\partial` are
$`\bar{\partial}\bar{\partial} f(X, Y) = -\partial f(N_J(X, Y)) / 4` and
$`\partial\partial f(X, Y) = -\bar{\partial} f(N_J(X, Y)) / 4` for all complexified tangent vectors
$`X` and $`Y`, in particular for two vectors of type $`(0,1)`, respectively $`(1,0)`. Since $`N_J`
maps a vector of type $`(1,0)` and any second vector to a vector of type $`(0,1)`, and the extension
of the $`(1,0)`-form $`\partial f` vanishes on the vectors of type $`(0,1)`
({name}`TauCeti.SmoothForm.isOfType_one_zero_iff_eigenspace_le_ker`),
$`\bar{\partial}\bar{\partial} f(X, Y)` vanishes as soon as $`X` or $`Y` has type $`(1,0)`;
symmetrically $`\partial\partial f(X, Y)` vanishes as soon as $`X` or $`Y` has type $`(0,1)`.

On real tangent vectors $`v` and $`w` the same formulas read
$`\bar{\partial}\bar{\partial} f(v, w) = -\partial f(N_J(v, w)^{1,0}) / 4` and
$`\partial\partial f(v, w) = -\bar{\partial} f(N_J(v, w)^{0,1}) / 4`: the $`(0,2)`-form
$`\bar{\partial}\bar{\partial} f` takes the value $`\bar{\partial}\bar{\partial} f(v, w)` on the
$`(0,1)`-parts $`v^{0,1}` and $`w^{0,1}`, and $`N_J(v^{0,1}, w^{0,1}) = N_J(v, w)^{1,0}`, and
symmetrically for $`\partial\partial f`. With the normalization $`N' = N_J / 4` of the Nijenhuis
tensor the formulas read $`\bar{\partial}\bar{\partial} f(X, Y) = -\partial f(N'(X, Y))` and
$`\partial\partial f(X, Y) = -\bar{\partial} f(N'(X, Y))`.

## Main declarations

* {forward}`TauCeti.SmoothAlmostComplexStructure.liftBaseChangeFinTwo_delBar_delBar_apply`,
  {forward}`TauCeti.SmoothAlmostComplexStructure.liftBaseChangeFinTwo_del_del_apply`:
  $`\bar{\partial}^2` and $`\partial^2` on functions through the complex-bilinear extension of the
  Nijenhuis tensor.
* {forward}`TauCeti.SmoothAlmostComplexStructure.liftBaseChangeFinTwo_delBar_delBar_eq_zero_of_mem_left`
  and its companions: the vanishing of $`\bar{\partial}\bar{\partial} f` and $`\partial\partial f`
  off the vectors of type $`(0,1)`, respectively $`(1,0)`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.delBar_delBar_apply_eq_liftBaseChangeFinOne_holomorphicPart`
  and
  {forward}`TauCeti.SmoothAlmostComplexStructure.del_del_apply_eq_liftBaseChangeFinOne_antiholomorphicPart`:
  the formulas on real tangent vectors through their $`(0,1)`- and $`(1,0)`-parts.
* In the namespace {name}`TauCeti.SmoothAlmostComplexStructure`,
  {forward (full := TauCeti.SmoothAlmostComplexStructure.liftBaseChangeFinTwo_delBar_delBar_apply_inv_four_smul_nijenhuis)}`liftBaseChangeFinTwo_delBar_delBar_apply_inv_four_smul_nijenhuis`
  and
  {forward (full := TauCeti.SmoothAlmostComplexStructure.liftBaseChangeFinTwo_del_del_apply_inv_four_smul_nijenhuis)}`liftBaseChangeFinTwo_del_del_apply_inv_four_smul_nijenhuis`:
  the formulas for the normalization $`N' = N_J / 4`.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

noncomputable section

open Module.End
open LinearMap (BilinMap)
open scoped Manifold ContDiff TensorProduct

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TauCeti

/-! ### The squares of $`\bar{\partial}` and $`\partial` on complexified tangent vectors -/

namespace SmoothAlmostComplexStructure

variable [FiniteDimensional ℝ E] (J : SmoothAlmostComplexStructure I M)

/-- *$`\bar{\partial}^2` on functions through the complexified Nijenhuis tensor.* For a smooth
function {lean}`f` and complexified tangent vectors {lean}`X` and {lean}`Y`, in particular two
vectors of type $`(0,1)`, $`\bar{\partial}\bar{\partial} f(X, Y) = -\partial f(N_J(X, Y)) / 4`, with
the forms extended complex-multilinearly and $`N_J` complex-bilinearly. -/
theorem liftBaseChangeFinTwo_delBar_delBar_apply (f : SmoothForm I M F 0) (x : M)
    (X Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.delBar (J.delBar f)).val x).liftBaseChangeFinTwo ℂ X Y =
      -(4 : ℂ)⁻¹ • ((J.del f).val x).liftBaseChangeFinOne ℂ
        (BilinMap.baseChange ℂ (J.nijenhuis x).toLinearMap₁₂ X Y) :=
  ContinuousAlternatingMap.liftBaseChangeFinTwo_apply_of_eq_smul ℂ (J.delBar_delBar_apply f x) X Y

/-- *$`\partial^2` on functions through the complexified Nijenhuis tensor.* For a smooth function
{lean}`f` and complexified tangent vectors {lean}`X` and {lean}`Y`, in particular two vectors of
type $`(1,0)`, $`\partial\partial f(X, Y) = -\bar{\partial} f(N_J(X, Y)) / 4`, with the forms
extended complex-multilinearly and $`N_J` complex-bilinearly. -/
theorem liftBaseChangeFinTwo_del_del_apply (f : SmoothForm I M F 0) (x : M)
    (X Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.del (J.del f)).val x).liftBaseChangeFinTwo ℂ X Y =
      -(4 : ℂ)⁻¹ • ((J.delBar f).val x).liftBaseChangeFinOne ℂ
        (BilinMap.baseChange ℂ (J.nijenhuis x).toLinearMap₁₂ X Y) :=
  ContinuousAlternatingMap.liftBaseChangeFinTwo_apply_of_eq_smul ℂ (J.del_del_apply f x) X Y

/-- *$`\bar{\partial}^2` on real tangent vectors through their $`(0,1)`-parts.* For a smooth
function {lean}`f` and real tangent vectors {lean}`v` and {lean}`w`,
$`\bar{\partial}\bar{\partial} f(v, w) = -\partial f(N_J(v, w)^{1,0}) / 4`, with $`\partial f`
extended complex-linearly. -/
theorem delBar_delBar_apply_eq_liftBaseChangeFinOne_holomorphicPart (f : SmoothForm I M F 0)
    (x : M) (v w : TangentSpace I x) :
    (J.delBar (J.delBar f)).val x ![v, w] =
      -(4 : ℂ)⁻¹ • ((J.del f).val x).liftBaseChangeFinOne ℂ
        ((J.almostComplexStructureAt x).holomorphicPart (J.nijenhuis x v w)) := by
  rw [← ((SmoothForm.isOfType_zero_zero f J).delBar.delBar.apply x)
      |>.liftBaseChangeFinTwo_antiholomorphicPart_antiholomorphicPart
        (J.almostComplexStructureAt_apply x · |>.symm),
    liftBaseChangeFinTwo_delBar_delBar_apply,
    baseChange_nijenhuis_antiholomorphicPart_antiholomorphicPart]

/-- *$`\partial^2` on real tangent vectors through their $`(1,0)`-parts.* For a smooth function
{lean}`f` and real tangent vectors {lean}`v` and {lean}`w`,
$`\partial\partial f(v, w) = -\bar{\partial} f(N_J(v, w)^{0,1}) / 4`, with
$`\partial\operatorname{bar}(f)` extended complex-linearly. -/
theorem del_del_apply_eq_liftBaseChangeFinOne_antiholomorphicPart (f : SmoothForm I M F 0)
    (x : M) (v w : TangentSpace I x) :
    (J.del (J.del f)).val x ![v, w] =
      -(4 : ℂ)⁻¹ • ((J.delBar f).val x).liftBaseChangeFinOne ℂ
        ((J.almostComplexStructureAt x).antiholomorphicPart (J.nijenhuis x v w)) := by
  rw [← ((SmoothForm.isOfType_zero_zero f J).del.del.apply x)
      |>.liftBaseChangeFinTwo_holomorphicPart_holomorphicPart
        (J.almostComplexStructureAt_apply x · |>.symm),
    liftBaseChangeFinTwo_del_del_apply, baseChange_nijenhuis_holomorphicPart_holomorphicPart]

/-- *$`\bar{\partial}^2` for the normalized Nijenhuis tensor.* With the convention $`N' = N_J / 4`,
for a smooth function {lean}`f` and complexified tangent vectors {lean}`X` and {lean}`Y`, in
particular two vectors of type $`(0,1)` or two real vectors $`1 \otimes v` and $`1 \otimes w`,
$`\bar{\partial}\bar{\partial} f(X, Y) = -\partial f(N'(X, Y))`. -/
theorem liftBaseChangeFinTwo_delBar_delBar_apply_inv_four_smul_nijenhuis (f : SmoothForm I M F 0)
    (x : M) (X Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.delBar (J.delBar f)).val x).liftBaseChangeFinTwo ℂ X Y =
      -((J.del f).val x).liftBaseChangeFinOne ℂ
        (BilinMap.baseChange ℂ ((4 : ℝ)⁻¹ • J.nijenhuis x).toLinearMap₁₂ X Y) := by
  rw [← neg_one_smul ℂ]
  refine ContinuousAlternatingMap.liftBaseChangeFinTwo_apply_of_eq_smul ℂ (fun v w ↦ ?_) X Y
  simp [delBar_delBar_apply, ContinuousAlternatingMap.vecCons_smul, ← Complex.coe_smul]

/-- *$`\partial^2` for the normalized Nijenhuis tensor.* With the convention $`N' = N_J / 4`, for a
smooth function {lean}`f` and complexified tangent vectors {lean}`X` and {lean}`Y`, in particular
two vectors of type $`(1,0)` or two real vectors $`1 \otimes v` and $`1 \otimes w`,
$`\partial\partial f(X, Y) = -\bar{\partial} f(N'(X, Y))`. -/
theorem liftBaseChangeFinTwo_del_del_apply_inv_four_smul_nijenhuis (f : SmoothForm I M F 0)
    (x : M) (X Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.del (J.del f)).val x).liftBaseChangeFinTwo ℂ X Y =
      -((J.delBar f).val x).liftBaseChangeFinOne ℂ
        (BilinMap.baseChange ℂ ((4 : ℝ)⁻¹ • J.nijenhuis x).toLinearMap₁₂ X Y) := by
  rw [← neg_one_smul ℂ]
  refine ContinuousAlternatingMap.liftBaseChangeFinTwo_apply_of_eq_smul ℂ (fun v w ↦ ?_) X Y
  simp [del_del_apply, ContinuousAlternatingMap.vecCons_smul, ← Complex.coe_smul]

variable {x : M} {X Y : ℂ ⊗[ℝ] TangentSpace I x}

/-- $`\bar{\partial}\bar{\partial} f(X, Y)` vanishes when {lean}`X` has type $`(1,0)`. -/
theorem liftBaseChangeFinTwo_delBar_delBar_eq_zero_of_mem_left (f : SmoothForm I M F 0)
    (hX : X ∈ eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I)
    (Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.delBar (J.delBar f)).val x).liftBaseChangeFinTwo ℂ X Y = 0 := by
  have hf : (J.del f).IsOfType J 1 0 := (SmoothForm.isOfType_zero_zero f J).del
  rw [liftBaseChangeFinTwo_delBar_delBar_apply,
    SmoothForm.isOfType_one_zero_iff_eigenspace_le_ker.1 hf x
      (J.baseChange_nijenhuis_mem_eigenspace_neg_of_mem_left hX Y), smul_zero]

/-- $`\bar{\partial}\bar{\partial} f(X, Y)` vanishes when {lean}`Y` has type $`(1,0)`. -/
theorem liftBaseChangeFinTwo_delBar_delBar_eq_zero_of_mem_right (f : SmoothForm I M F 0)
    (X : ℂ ⊗[ℝ] TangentSpace I x)
    (hY : Y ∈ eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I) :
    ((J.delBar (J.delBar f)).val x).liftBaseChangeFinTwo ℂ X Y = 0 := by
  rw [ContinuousAlternatingMap.liftBaseChangeFinTwo_swap,
    J.liftBaseChangeFinTwo_delBar_delBar_eq_zero_of_mem_left f hY, neg_zero]

/-- $`\partial\partial f(X, Y)` vanishes when {lean}`X` has type $`(0,1)`. -/
theorem liftBaseChangeFinTwo_del_del_eq_zero_of_mem_left (f : SmoothForm I M F 0)
    (hX : X ∈ eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) (-Complex.I))
    (Y : ℂ ⊗[ℝ] TangentSpace I x) :
    ((J.del (J.del f)).val x).liftBaseChangeFinTwo ℂ X Y = 0 := by
  have hf : (J.delBar f).IsOfType J 0 1 := (SmoothForm.isOfType_zero_zero f J).delBar
  have hN := J.baseChange_nijenhuis_mem_eigenspace_neg_of_mem_left hX Y
  rw [_root_.neg_neg] at hN
  rw [liftBaseChangeFinTwo_del_del_apply,
    SmoothForm.isOfType_zero_one_iff_eigenspace_le_ker.1 hf x hN, smul_zero]

/-- $`\partial\partial f(X, Y)` vanishes when {lean}`Y` has type $`(0,1)`. -/
theorem liftBaseChangeFinTwo_del_del_eq_zero_of_mem_right (f : SmoothForm I M F 0)
    (X : ℂ ⊗[ℝ] TangentSpace I x)
    (hY : Y ∈ eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) (-Complex.I)) :
    ((J.del (J.del f)).val x).liftBaseChangeFinTwo ℂ X Y = 0 := by
  rw [ContinuousAlternatingMap.liftBaseChangeFinTwo_swap,
    J.liftBaseChangeFinTwo_del_del_eq_zero_of_mem_left f hY, neg_zero]

end SmoothAlmostComplexStructure

end TauCeti
