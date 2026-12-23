/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group
public import TauCeti.NumberTheory.Modular.Generators
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-one modular group as the triangle group $`\Delta(3, 2, \infty)`

Let $`\rho = e^{2\pi i/3}`. The hyperbolic triangle
{forward (full := TauCeti.ModularGroup.triangle)}`ModularGroup.triangle` with vertices $`\rho`, $`i`
and the ideal vertex $`\infty`, listed counterclockwise, is the left half of the standard
fundamental domain of the modular group. Its angles are $`\pi / 3` at $`\rho`, $`\pi / 2` at $`i`
and $`0` at $`\infty`.

Its sides lie on the unit circle, the imaginary axis and the vertical line
$`\operatorname{Re} z = -1/2`. The products of the reflections in consecutive sides are the vertex
transformations $`S T : z \mapsto -1 / (z + 1)` at $`\rho`, $`S : z \mapsto -1 / z` at $`i`, and
$`T^{-1} : z \mapsto z - 1` at $`\infty`. Since $`S` and $`T` generate
$`\operatorname{SL}(2, \mathbb{Z})`, the triangle group of this triangle is the image of
$`\operatorname{PSL}(2, \mathbb{Z})` in $`\operatorname{PSL}(2, \mathbb{R})`.

Poincaré's polygon theorem for triangle groups then gives the classical presentation of the
modular group from its fundamental polygon:

$`\operatorname{PSL}(2, \mathbb{Z})` is isomorphic to
$`\Delta(3, 2, \infty) = \langle x, y, z \mid x^3, y^2, z y x \rangle`,

with $`x \mapsto S T`, $`y \mapsto S` and $`z \mapsto T^{-1}`; the cusp entry $`\infty` is encoded
by the exponent $`0`, which imposes no relation. The typed angle triple $`(3, 2, \infty)` also
counts the elliptic orbits of the level-one group from the polygon: there are exactly two, the
orbits of $`\rho` and $`i`.

Precomposing with the mirror automorphism of $`\Delta(3, 2, \infty)` gives the presentation with
$`x \mapsto U = S T^{-1}`, $`y \mapsto S` and $`z \mapsto T`, in which the cusp generator is $`T`
itself rather than its inverse. In this normalization the action of
$`\operatorname{PSL}(2, \mathbb{Z})` on the cosets of a finite-index subgroup is a permutation
triple whose third permutation is the action of $`T`.

## Main declarations

* {forward}`TauCeti.ModularGroup.triangle`: the triangle with vertices $`\rho`, $`i`, $`\infty`.
* {forward}`TauCeti.ModularGroup.interiorAngle_triangle_zero`,
  {forward (full := TauCeti.ModularGroup.interiorAngle_triangle_one)}`interiorAngle_triangle_one`
  and
  {forward (full := TauCeti.ModularGroup.interiorAngle_triangle_two)}`interiorAngle_triangle_two`:
  its angles $`\pi / 3`, $`\pi / 2` and $`0`.
* {forward}`TauCeti.ModularGroup.vertexReflectionComp_triangle_zero`,
  {forward (full := TauCeti.ModularGroup.vertexReflectionComp_triangle_one)}`vertexReflectionComp_triangle_one`
  and
  {forward (full := TauCeti.ModularGroup.vertexReflectionComp_triangle_two)}`vertexReflectionComp_triangle_two`:
  its vertex transformations are the images of $`S T`, $`S` and $`T^{-1}`.
* {forward}`TauCeti.ModularGroup.triangleGroup_triangle`: its triangle group is the effective
  level-one group {lean}`psl2zToPSL2R.range`.
* {forward}`TauCeti.ModularGroup.triangleGroupEquiv`: the presentation
  $`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})`.
* {forward}`TauCeti.ModularGroup.modularEquiv`: the presentation
  $`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})` sending $`x`, $`y`, $`z` to
  $`U = S T^{-1}`, $`S` and $`T`.
* {forward}`TauCeti.ModularGroup.natCard_ellipticOrbits_psl2zToPSL2RRange`: the effective level-one
  group has two elliptic orbits.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, §10.6 (triangle groups).
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §4.3 (Poincaré's theorem and the signature).
* Jean-Pierre Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer,
  1973, Chapter VII, §1 (the generators $`S`, $`T` and the fundamental domain).
-/

public section

noncomputable section

open MulAction UpperHalfPlane
open _root_.UpperHalfPlane (I)
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom)
open TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Real

namespace TauCeti.ModularGroup

/-! ### The triangle with vertices {name}`ρ`, $`i`, $`\infty` -/

private theorem ρ_ne_infty : (.inl ρ : ℍ ⊕ OnePoint ℝ) ≠ .inr ∞ := Sum.inl_ne_inr

private theorem I_ne_infty : (.inl I : ℍ ⊕ OnePoint ℝ) ≠ .inr ∞ := Sum.inl_ne_inr

private theorem ρ_ne_I : (.inl ρ : ℍ ⊕ OnePoint ℝ) ≠ .inl I :=
  fun h ↦ I_ne_ρ (Sum.inl_injective h).symm

private theorem re_ρ_lt_re_I : (toComplex (.inl ρ)).re < (toComplex (.inl I)).re := by
  norm_num [UpperHalfPlane.ρ, UpperHalfPlane.I]

private theorem normSq_ρ : Complex.normSq (toComplex (.inl ρ) - ((0 : ℝ) : ℂ)) = 1 ^ 2 := by
  rw [toComplex_inl, Complex.ofReal_zero, sub_zero, Complex.normSq_eq_norm_sq, norm_ρ]

private theorem normSq_I : Complex.normSq (toComplex (.inl I) - ((0 : ℝ) : ℂ)) = 1 ^ 2 := by
  simp [UpperHalfPlane.I]

/-- *The modular triangle*: the hyperbolic triangle with vertices $`\rho = e^{2\pi i/3}`, $`i` and
the ideal vertex $`\infty`, listed counterclockwise. It is the left half of the standard fundamental
domain of the modular group, and its triangle group is the level-one modular group
({forward}`TauCeti.ModularGroup.triangleGroup_triangle`). -/
def triangle : ConvexPolygon 3 :=
  ConvexPolygon.triangleInfty ρ_ne_infty I_ne_infty re_ρ_lt_re_I

/-- The vertices of the modular triangle are {name}`ρ`, $`i` and $`\infty`. -/
@[simp]
theorem vertex_triangle : triangle.vertex = ![.inl ρ, .inl I, .inr ∞] :=
  ConvexPolygon.vertex_triangleInfty ..

/-- The angle of the modular triangle at {name}`ρ` is $`\pi / 3`. -/
@[simp]
theorem interiorAngle_triangle_zero : triangle.interiorAngle 0 = π / 3 := by
  have hsub : (0 : Fin 3) - 1 = 2 := by decide
  rw [ConvexPolygon.interiorAngle_def, hsub, zero_add, vertex_triangle]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [vertexAngle_infty_of_re_lt one_pos ρ_ne_infty I_ne_infty normSq_ρ normSq_I re_ρ_lt_re_I]
  have hre : (toComplex (.inl ρ : ℍ ⊕ OnePoint ℝ)).re = -Real.cos (π / 3) := by
    norm_num [UpperHalfPlane.ρ, Real.cos_pi_div_three]
  rw [hre, sub_zero, div_one, ← Real.cos_pi_sub, Real.arccos_cos (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  ring

/-- The angle of the modular triangle at $`i` is $`\pi / 2`. -/
@[simp]
theorem interiorAngle_triangle_one : triangle.interiorAngle 1 = π / 2 := by
  have hadd : (1 : Fin 3) + 1 = 2 := by decide
  rw [ConvexPolygon.interiorAngle_def, sub_self, hadd, vertex_triangle]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [vertexAngle_infty_of_lt_re one_pos ρ_ne_infty I_ne_infty normSq_ρ normSq_I re_ρ_lt_re_I]
  simp [UpperHalfPlane.I]

/-- The angle of the modular triangle at the ideal vertex $`\infty` is $`0`. -/
@[simp]
theorem interiorAngle_triangle_two : triangle.interiorAngle 2 = 0 :=
  triangle.interiorAngle_eq_zero_of_vertex_eq_inr (ξ := ∞) (by simp)

/-! ### The vertex transformations -/

-- `Matrix.SpecialLinearGroup.mk` comes from mathlib4 #45242.
/-- The element $`z \mapsto (z - 1/2) / (z + 1/2)` of $`\operatorname{SL}(2, \mathbb{R})`, whose
geodesic line is the unit semicircle. -/
private def unitCircleMatrix : SL(2, ℝ) :=
  .mk !![1, -1 / 2; 1, 1 / 2] (by norm_num [Matrix.det_fin_two])

private theorem coe_unitCircleMatrix :
    (unitCircleMatrix : Matrix (Fin 2) (Fin 2) ℝ) = !![1, -1 / 2; 1, 1 / 2] := by
  rw [unitCircleMatrix, Matrix.SpecialLinearGroup.coe_mk]

/-- Conjugating {name}`unitCircleMatrix` by {name}`J` and dividing by it gives $`-S`. -/
private theorem conjJ_unitCircleMatrix_mul_inv :
    Matrix.SpecialLinearGroup.conjJ unitCircleMatrix * unitCircleMatrix⁻¹ =
      -Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) _root_.ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      coe_unitCircleMatrix, _root_.ModularGroup.coe_S]

/-- In $`\operatorname{PSL}(2, \mathbb{R})`, conjugating {name}`unitCircleMatrix` by {name}`J` and
dividing by it gives $`S`. -/
private theorem pslConjJ_unitCircleMatrix_mul_inv :
    pslConjJ (unitCircleMatrix : PSL(2, ℝ)) * (unitCircleMatrix : PSL(2, ℝ))⁻¹ =
      psl2zToPSL2R (_root_.ModularGroup.S : PSL(2, ℤ)) := by
  rw [pslConjJ_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, conjJ_unitCircleMatrix_mul_inv]
  simp

/-- The unit semicircle is the geodesic line of {name}`unitCircleMatrix`. -/
private theorem mem_range_geodesicLine_unitCircleMatrix {z : ℍ} (hz : Complex.normSq z = 1) :
    z ∈ Set.range (geodesicLine (unitCircleMatrix : PSL(2, ℝ))) := by
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, hz]
  simp [unitCircleMatrix]
  ring

/-- The side of the modular triangle from {name}`ρ` to $`i` lies on the unit semicircle. -/
private theorem range_geodesicLine_sideGeodesic_zero :
    Set.range (geodesicLine (unitCircleMatrix : PSL(2, ℝ))) =
      Set.range (geodesicLine (triangle.sideGeodesic 0)) := by
  have h : IsGeodesicFromTo (triangle.sideGeodesic 0) (.inl ρ) (.inl I) := by
    simpa using triangle.isGeodesicFromTo_sideGeodesic 0
  have hρ : Complex.normSq (ρ : ℂ) = 1 := by simpa using normSq_ρ
  have hI : Complex.normSq (I : ℂ) = 1 := by simp
  exact range_geodesicLine_eq_of_mem (fun h ↦ ρ_ne_I (congrArg _ h))
    (mem_range_geodesicLine_unitCircleMatrix hρ) (mem_range_geodesicLine_unitCircleMatrix hI)
    h.left_mem_range h.right_mem_range

/-- The side of the modular triangle from $`i` to $`\infty` lies on the imaginary axis. -/
private theorem exists_sideGeodesic_one :
    ∃ s : ℝ, triangle.sideGeodesic 1 = 1 * ↑(Matrix.SpecialLinearGroup.dilation s) := by
  have h : IsGeodesicFromTo (triangle.sideGeodesic 1) (.inl I) (.inr ∞) := by
    simpa using triangle.isGeodesicFromTo_sideGeodesic 1
  exact IsGeodesicFromTo.exists_eq_mul_dilation
    (isGeodesicFromTo_inl_inr.2 ⟨⟨0, by rw [geodesicLine_zero, one_smul]⟩, one_smul _ _⟩) h

/-- The side of the modular triangle from $`\infty` to {name}`ρ` lies on the vertical line
$`\operatorname{Re} z = -1/2`. -/
private theorem exists_sideGeodesic_two :
    ∃ s : ℝ, triangle.sideGeodesic 2 =
      upperRightHom (-1 / 2 : ℝ) * pslS * ↑(Matrix.SpecialLinearGroup.dilation s) := by
  have h : IsGeodesicFromTo (triangle.sideGeodesic 2) (.inr ∞) (.inl ρ) := by
    simpa using triangle.isGeodesicFromTo_sideGeodesic 2
  refine IsGeodesicFromTo.exists_eq_mul_dilation
    (isGeodesicFromTo_mul_pslS_iff.2 (isGeodesicFromTo_inl_inr.2 ⟨?_, ?_⟩)) h
  · rw [mem_range_geodesicLine_iff, ← AddChar.map_neg_eq_inv,
      TauCeti.UpperHalfPlane.upperRightHom_smul, vadd_re]
    norm_num [UpperHalfPlane.ρ]
  · exact Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty _

/-- The transformation of the modular triangle at $`i` is $`S : z \mapsto -1 / z`. -/
@[simp]
theorem vertexReflectionComp_triangle_one :
    triangle.vertexReflectionComp 1 = psl2zToPSL2R (_root_.ModularGroup.S : PSL(2, ℤ)) := by
  obtain ⟨s, hs⟩ := exists_sideGeodesic_one
  rw [ConvexPolygon.vertexReflectionComp_one, hs, geodesicReflectionComp_mul_dilation_left]
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq
    range_geodesicLine_sideGeodesic_zero with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
  · simp only [ht, geodesicReflectionComp_mul_dilation_right, geodesicReflectionComp_mul_pslS_right]
    simpa [geodesicReflectionComp_def] using pslConjJ_unitCircleMatrix_mul_inv

/-- The transformation of the modular triangle at $`\infty` is $`T^{-1} : z \mapsto z - 1`. -/
@[simp]
theorem vertexReflectionComp_triangle_two :
    triangle.vertexReflectionComp 2 = psl2zToPSL2R (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ := by
  obtain ⟨s, hs⟩ := exists_sideGeodesic_one
  obtain ⟨t, ht⟩ := exists_sideGeodesic_two
  rw [ConvexPolygon.vertexReflectionComp_two, hs, ht, geodesicReflectionComp_mul_dilation_left,
    geodesicReflectionComp_mul_dilation_right, geodesicReflectionComp_mul_pslS_left,
    ← AddChar.map_zero_eq_one upperRightHom, geodesicReflectionComp_upperRightHom, map_inv,
    psl2zToPSL2R_T]
  norm_num [← AddChar.map_neg_eq_inv]

/-- The transformation of the modular triangle at {name}`ρ` is $`S T : z \mapsto -1 / (z + 1)`. -/
@[simp]
theorem vertexReflectionComp_triangle_zero :
    triangle.vertexReflectionComp 0 =
      psl2zToPSL2R ((_root_.ModularGroup.S : PSL(2, ℤ)) * _root_.ModularGroup.T) := by
  have h := triangle.vertexReflectionComp_two_mul_one_mul_zero
  rw [vertexReflectionComp_triangle_two, vertexReflectionComp_triangle_one, ← map_mul,
    mul_eq_one_iff_eq_inv] at h
  rw [← inv_inv (triangle.vertexReflectionComp 0), ← h, ← map_inv, mul_inv_rev, inv_inv,
    ModularGroup.S_inv_PSL2Z]

/-! ### The modular group as a triangle group -/

/-- *The level-one modular group is a triangle group.* The triangle group of the modular triangle,
generated by the products of the reflections in its sides, is the image of
$`\operatorname{PSL}(2, \mathbb{Z})` in $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem triangleGroup_triangle : triangle.triangleGroup = psl2zToPSL2R.range := by
  refine le_antisymm ?_ ?_
  · rw [ConvexPolygon.triangleGroup_eq_closure_range_vertexReflectionComp, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, vertexReflectionComp_triangle_zero.symm⟩
    · exact ⟨_, vertexReflectionComp_triangle_one.symm⟩
    · exact ⟨_, vertexReflectionComp_triangle_two.symm⟩
  · rw [← range_sl2zToPSL2R_eq_range_psl2zToPSL2R, MonoidHom.range_eq_map,
      ← _root_.SpecialLinearGroup.SL2Z_generators, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, rfl | rfl, rfl⟩
    · rw [← psl2zToPSL2R_mk, ← vertexReflectionComp_triangle_one]
      exact triangle.vertexReflectionComp_mem_triangleGroup 1
    · rw [← psl2zToPSL2R_mk, ← inv_inv (_root_.ModularGroup.T : PSL(2, ℤ)), map_inv,
        ← vertexReflectionComp_triangle_two]
      exact inv_mem (triangle.vertexReflectionComp_mem_triangleGroup 2)

private theorem interiorAngle_triangle_zero_eq_angle :
    triangle.interiorAngle 0 = (TriangleOrder.elliptic 3 (by norm_num)).angle := by
  rw [interiorAngle_triangle_zero, TriangleOrder.angle_elliptic, Nat.cast_ofNat]

private theorem interiorAngle_triangle_one_eq_angle :
    triangle.interiorAngle 1 = (TriangleOrder.elliptic 2 le_rfl).angle := by
  rw [interiorAngle_triangle_one, TriangleOrder.angle_elliptic, Nat.cast_ofNat]

private theorem interiorAngle_triangle_two_eq_angle :
    triangle.interiorAngle 2 = TriangleOrder.cusp.angle := by
  rw [interiorAngle_triangle_two, TriangleOrder.angle_cusp]

/-- The homomorphism from $`\Delta(3, 2, \infty)` to $`\operatorname{PSL}(2, \mathbb{Z})` sending
$`x`, $`y`, $`z` to $`S T`, $`S` and $`T^{-1}`. -/
private def triangleGroupHom : TriangleGroup 3 2 0 →* PSL(2, ℤ) :=
  TriangleGroup.lift ((_root_.ModularGroup.S : PSL(2, ℤ)) * _root_.ModularGroup.T)
    _root_.ModularGroup.S (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹
    (by simpa [R_def, QuotientGroup.mk_mul] using coe_R_pow_three)
    (by rw [pow_two, ModularGroup.S_mul_S_PSL2Z]) (pow_zero _)
    (by rw [← mul_assoc, mul_assoc _ _ (_root_.ModularGroup.S : PSL(2, ℤ)),
      ModularGroup.S_mul_S_PSL2Z, mul_one, inv_mul_cancel])

/-- Poincaré's theorem for the modular triangle: {name}`triangleGroupHom` is an isomorphism. -/
private theorem bijective_triangleGroupHom : Function.Bijective triangleGroupHom := by
  -- the triangle group of the modular triangle is presented by `Δ(p.order, q.order, r.order)`;
  -- identify these orders with `3`, `2`, `0` before comparing with `triangleGroupHom`
  suffices h : ∀ {a b c : ℕ} (_ : a = 3) (_ : b = 2) (_ : c = 0)
      (e : TriangleGroup a b c ≃* triangle.triangleGroup),
      (e (TriangleGroup.x a b c) : PSL(2, ℝ)) = triangle.vertexReflectionComp 0 →
      (e (TriangleGroup.y a b c) : PSL(2, ℝ)) = triangle.vertexReflectionComp 1 →
      Function.Bijective triangleGroupHom from
    h (TriangleOrder.order_elliptic 3 _) (TriangleOrder.order_elliptic 2 _)
      TriangleOrder.order_cusp _ (ConvexPolygon.coe_triangleGroupEquiv_x
        interiorAngle_triangle_zero_eq_angle interiorAngle_triangle_one_eq_angle
        interiorAngle_triangle_two_eq_angle)
      (ConvexPolygon.coe_triangleGroupEquiv_y interiorAngle_triangle_zero_eq_angle
        interiorAngle_triangle_one_eq_angle interiorAngle_triangle_two_eq_angle)
  intro a b c ha hb hc e hx hy
  subst ha hb hc
  have hcomp (u : TriangleGroup 3 2 0) :
      psl2zToPSL2R (triangleGroupHom u) = (e u : PSL(2, ℝ)) := by
    have : psl2zToPSL2R.comp triangleGroupHom = triangle.triangleGroup.subtype.comp e :=
      TriangleGroup.hom_ext _ _ _
        (by simp [triangleGroupHom, hx, vertexReflectionComp_triangle_zero])
        (by simp [triangleGroupHom, hy, vertexReflectionComp_triangle_one])
    exact DFunLike.congr_fun this u
  refine ⟨fun u v huv ↦ e.injective (Subtype.ext ?_), fun g ↦ ?_⟩
  · rw [← hcomp, ← hcomp, huv]
  · obtain ⟨u, hu⟩ := e.surjective ⟨psl2zToPSL2R g, triangleGroup_triangle ▸ ⟨g, rfl⟩⟩
    exact ⟨u, psl2zToPSL2R_injective (by rw [hcomp, hu])⟩

/-- *The presentation of the modular group.* $`\operatorname{PSL}(2, \mathbb{Z})` is the triangle
group $`\Delta(3, 2, \infty) = \langle x, y, z \mid x^3, y^2, z y x \rangle`, in which the cusp
imposes no power relation on $`z`. The isomorphism sends $`x`, $`y`, $`z` to $`S T`, $`S` and
$`T^{-1}`. It comes from Poincaré's polygon theorem for the modular triangle. -/
def triangleGroupEquiv : TriangleGroup 3 2 0 ≃* PSL(2, ℤ) :=
  MulEquiv.ofBijective triangleGroupHom bijective_triangleGroupHom

/-- The presentation $`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})` sends $`x`
to $`S T`. -/
@[simp]
theorem triangleGroupEquiv_x :
    triangleGroupEquiv (TriangleGroup.x 3 2 0) =
      (_root_.ModularGroup.S : PSL(2, ℤ)) * _root_.ModularGroup.T :=
  TriangleGroup.lift_x ..

/-- The presentation $`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})` sends $`y`
to $`S`. -/
@[simp]
theorem triangleGroupEquiv_y :
    triangleGroupEquiv (TriangleGroup.y 3 2 0) = (_root_.ModularGroup.S : PSL(2, ℤ)) :=
  TriangleGroup.lift_y ..

/-- The presentation $`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})` sends $`z`
to $`T^{-1}`. -/
@[simp]
theorem triangleGroupEquiv_z :
    triangleGroupEquiv (TriangleGroup.z 3 2 0) = (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ :=
  TriangleGroup.lift_z ..

/-- The inverse of {name}`triangleGroupEquiv` sends $`S` to $`y`. -/
@[simp]
theorem triangleGroupEquiv_symm_coe_S :
    triangleGroupEquiv.symm (_root_.ModularGroup.S : PSL(2, ℤ)) = TriangleGroup.y 3 2 0 :=
  triangleGroupEquiv.symm_apply_eq.mpr triangleGroupEquiv_y.symm

/-- The inverse of {name}`triangleGroupEquiv` sends $`R = S \cdot T` to $`x`. -/
@[simp]
theorem triangleGroupEquiv_symm_coe_R :
    triangleGroupEquiv.symm (R : PSL(2, ℤ)) = TriangleGroup.x 3 2 0 :=
  triangleGroupEquiv.symm_apply_eq.mpr (triangleGroupEquiv_x.trans coe_S_mul_coe_T).symm

/-- The modular triangle homomorphism is bijective, by comparison with the geometric
presentation precomposed with the mirror automorphism. -/
theorem modularHom_bijective : Function.Bijective modularHom := by
  have h : modularHom = (TriangleGroup.mirror.trans triangleGroupEquiv).toMonoidHom := by
    apply TriangleGroup.hom_ext <;> simp [U_def, mul_assoc]
  rw [h]
  exact (TriangleGroup.mirror.trans triangleGroupEquiv).bijective

/-- *The presentation of the modular group by its cusp generator.*
$`\operatorname{PSL}(2, \mathbb{Z})` is the triangle group $`\Delta(3, 2, \infty)` with $`x`, $`y`,
$`z` sent to $`U = S T^{-1}`, $`S` and $`T`, the elements of orders $`3`, $`2` and $`\infty` that
the permutation action on the cosets of a finite-index subgroup turns into a permutation triple. It
is {name}`TauCeti.ModularGroup.triangleGroupEquiv` precomposed with the mirror automorphism
{name}`TauCeti.TriangleGroup.mirror`. -/
def modularEquiv : TriangleGroup 3 2 0 ≃* PSL(2, ℤ) :=
  MulEquiv.ofBijective modularHom modularHom_bijective

/-- The presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`x` to
$`U = S T^{-1}`. -/
@[simp]
theorem modularEquiv_x : modularEquiv (TriangleGroup.x 3 2 0) = (U : PSL(2, ℤ)) := by
  exact modularHom_x

/-- The presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`y` to $`S`. -/
@[simp]
theorem modularEquiv_y :
    modularEquiv (TriangleGroup.y 3 2 0) = (_root_.ModularGroup.S : PSL(2, ℤ)) := by
  exact modularHom_y

/-- The presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`z` to $`T`. -/
@[simp]
theorem modularEquiv_z :
    modularEquiv (TriangleGroup.z 3 2 0) = (_root_.ModularGroup.T : PSL(2, ℤ)) := by
  exact modularHom_z

/-- The inverse of the presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`U = S T^{-1}`
to $`x`. -/
@[simp]
theorem modularEquiv_symm_U : modularEquiv.symm (U : PSL(2, ℤ)) = TriangleGroup.x 3 2 0 :=
  (MulEquiv.symm_apply_eq _).2 modularEquiv_x.symm

/-- The inverse of the presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`S` to $`y`. -/
@[simp]
theorem modularEquiv_symm_S :
    modularEquiv.symm (_root_.ModularGroup.S : PSL(2, ℤ)) = TriangleGroup.y 3 2 0 :=
  (MulEquiv.symm_apply_eq _).2 modularEquiv_y.symm

/-- The inverse of the presentation {name}`modularEquiv`
$`: \Delta(3, 2, \infty) \simeq_* \operatorname{PSL}(2, \mathbb{Z})` sends $`T` to $`z`. -/
@[simp]
theorem modularEquiv_symm_T :
    modularEquiv.symm (_root_.ModularGroup.T : PSL(2, ℤ)) = TriangleGroup.z 3 2 0 :=
  (MulEquiv.symm_apply_eq _).2 modularEquiv_z.symm

/-- *The elliptic orbits of the modular group*, from its triangle: the effective level-one group
has exactly two elliptic orbits, one for each finite vertex {name}`ρ` and $`i` of the modular
triangle. -/
theorem natCard_ellipticOrbits_psl2zToPSL2RRange :
    Nat.card psl2zToPSL2R.range.ellipticOrbits = 2 := by
  rw [← triangleGroup_triangle, ConvexPolygon.natCard_ellipticOrbits_triangleGroup
    interiorAngle_triangle_zero_eq_angle interiorAngle_triangle_one_eq_angle
    interiorAngle_triangle_two_eq_angle, Finset.card_filter, Fin.sum_univ_three]
  simp

end TauCeti.ModularGroup
