/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Basic
import TauCeti.LinearAlgebra.FreeModule.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The points modulo torsion along an isogeny

Let $`f : W_1 \to W_2` be a nonzero morphism of elliptic curves over a field, and write
$`E_1 = W_1(F) / \mathrm{torsion}` and $`E_2 = W_2(F) / \mathrm{torsion}` for the points modulo
torsion. A morphism acts additively on points, so it induces a map $`E_1 \to E_2`, again written
$`f`. Since $`\hat{f} \circ f` and $`f \circ \hat{f}` are multiplication by $`\deg f \ne 0` and
$`E_1`, $`E_2` are torsion-free, this map is injective. When $`E_2` is finitely generated, so is
$`E_1`, the two have the same rank $`r`, and the images of $`f` and of its dual have finite index,
with $`[E_2 : f E_1] \cdot [E_1 : \hat{f} E_2] = (\deg f)^r`. The index $`[E_2 : f E_1]` is the
index of $`f(W_1(F)) + W_2(F)_{\mathrm{tors}}` in $`W_2(F)`, which is how the cokernel of $`f` on
the points themselves is compared with it. Over a field with heights, the descended Néron–Tate
pairing scales by the degree, $`\langle f x, f y\rangle = \deg f \cdot \langle x, y\rangle`, by
{name}`TauCeti.Isogeny.Hom.neronTatePairing_pointMap`.

## Main definitions

* {forward}`TauCeti.Isogeny.Hom.pointModTorsionMap`: the map induced by a morphism on the points
  modulo torsion.

## Main results

* {forward}`TauCeti.Isogeny.Hom.neronTatePairingModTorsion_pointModTorsionMap`: the descended
  Néron–Tate pairing scales by the degree.
* {forward}`TauCeti.Isogeny.Hom.pointModTorsionMap_injective`: a nonzero morphism is injective on
  the points modulo torsion.
* {forward}`TauCeti.Isogeny.Hom.index_range_pointModTorsionMap`: $`[E_2 : f E_1]` is the index of
  $`f(W_1(F)) + W_2(F)_{\mathrm{tors}}` in $`W_2(F)`.
* {forward}`TauCeti.Isogeny.Hom.finrank_pointModTorsion_eq`: the two curves have the same rank.
* {forward}`TauCeti.Isogeny.Hom.index_mul_index_dual_eq_degree_pow`:
  $`[E_2 : f E_1] \cdot [E_1 : \hat{f} E_2]` is $`(\deg f)^r`; in particular $`[E_2 : f E_1]` is
  finite, {forward}`TauCeti.Isogeny.Hom.index_range_pointModTorsionMap_ne_zero`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.
-/

public section

open Height Matrix Module WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-! ### The map on the points modulo torsion -/

/-- *The map induced by a morphism on the points modulo torsion.* A morphism acts additively on
points, so it carries torsion points to torsion points. -/
noncomputable def pointModTorsionMap (f : Hom W₁ W₂) :
    PointModTorsion W₁ →ₗ[ℤ] PointModTorsion W₂ :=
  (Submodule.torsion ℤ W₁.Point).mapQ (Submodule.torsion ℤ W₂.Point)
    f.pointMapHom.toIntLinearMap fun P ⟨a, ha⟩ ↦
      ⟨a, by simpa [Submonoid.smul_def] using congrArg f.pointMap ha⟩

/-- The induced map sends the class of {lean}`P` to the class of {lean}`f.pointMap P`. -/
@[simp]
theorem pointModTorsionMap_mk (f : Hom W₁ W₂) (P : W₁.Point) :
    f.pointModTorsionMap (Submodule.Quotient.mk P) = Submodule.Quotient.mk (f.pointMap P) := by
  simp [pointModTorsionMap]

/-- The identity induces the identity. -/
@[simp]
theorem pointModTorsionMap_id : (id W₁).pointModTorsionMap = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun P ↦ by simp

/-- *The induced maps compose.* -/
@[simp]
theorem pointModTorsionMap_comp [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).pointModTorsionMap = g.pointModTorsionMap ∘ₗ f.pointModTorsionMap :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun P ↦ by simp [comp_pointMap]

/-- *$`\hat{f} \circ f` induces multiplication by $`\deg f`* on the points modulo torsion. -/
@[simp]
theorem dual_pointModTorsionMap_comp_pointModTorsionMap (f : Hom W₁ W₂) :
    f.dual.pointModTorsionMap ∘ₗ f.pointModTorsionMap = f.degree • LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun P ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pointModTorsionMap_mk, ← comp_pointMap,
      dual_comp_self, nsmul_pointMap, id_pointMap, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.Quotient.mk_smul]

/-- *$`f \circ \hat{f}` induces multiplication by $`\deg f`* on the points modulo torsion. -/
@[simp]
theorem pointModTorsionMap_comp_dual_pointModTorsionMap (f : Hom W₁ W₂) :
    f.pointModTorsionMap ∘ₗ f.dual.pointModTorsionMap = f.degree • LinearMap.id := by
  simpa only [dual_dual, degree_dual] using f.dual.dual_pointModTorsionMap_comp_pointModTorsionMap

variable [AdmissibleAbsValues F] in
/-- *The descended Néron–Tate pairing scales by the degree*:
$`\langle f x, f y\rangle = \deg f \cdot \langle x, y\rangle` on the points modulo torsion. -/
@[simp]
theorem neronTatePairingModTorsion_pointModTorsionMap (f : Hom W₁ W₂)
    (x y : PointModTorsion W₁) :
    neronTatePairingModTorsion W₂ (f.pointModTorsionMap x) (f.pointModTorsionMap y) =
      f.degree * neronTatePairingModTorsion W₁ x y := by
  induction x using Submodule.Quotient.induction_on with
  | _ P =>
    induction y using Submodule.Quotient.induction_on with
    | _ Q => simp

/-- *The index of the image modulo torsion, computed on points*: the index of the image of the
points of {lean}`W₁` modulo torsion in the points of {lean}`W₂` modulo torsion is the index of
$`f(W_1(F)) + W_2(F)_{\mathrm{tors}}` in $`W_2(F)`. -/
theorem index_range_pointModTorsionMap (f : Hom W₁ W₂) :
    (LinearMap.range f.pointModTorsionMap).toAddSubgroup.index =
      (f.pointMapHom.range ⊔ AddCommGroup.torsion W₂.Point).index := by
  -- the image modulo torsion is the image of `f(W₁(F))` under the quotient map
  have h : (LinearMap.range f.pointModTorsionMap).toAddSubgroup =
      f.pointMapHom.range.map (Submodule.torsion ℤ W₂.Point).mkQ.toAddMonoidHom := by
    rw [pointModTorsionMap, Submodule.range_mapQ]
    ext
    simp [← SetLike.mem_coe]
  rw [h, AddSubgroup.index_map, AddMonoidHom.range_eq_top_of_surjective
    (Submodule.torsion ℤ W₂.Point).mkQ.toAddMonoidHom (Submodule.mkQ_surjective _),
    AddSubgroup.index_top, mul_one, ← Submodule.torsion_int]
  congr 2
  ext P
  simp

/-- *A nonzero morphism is injective on the points modulo torsion*: $`\hat{f} \circ f` is
multiplication by $`\deg f \ne 0`, and the points modulo torsion are torsion-free. -/
theorem pointModTorsionMap_injective {f : Hom W₁ W₂} (hf : f ≠ 0) :
    Function.Injective f.pointModTorsionMap := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h := LinearMap.congr_fun f.dual_pointModTorsionMap_comp_pointModTorsionMap x
  rw [LinearMap.comp_apply, hx, map_zero, LinearMap.smul_apply, LinearMap.id_apply,
    ← natCast_zsmul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (by simpa [degree_eq_zero_iff] using hf)

/-- *Isogenous curves have the same rank*: a nonzero morphism {lean}`f` and its dual are injective
on the points modulo torsion. -/
theorem finrank_pointModTorsion_eq [Module.Finite ℤ (PointModTorsion W₂)] {f : Hom W₁ W₂}
    (hf : f ≠ 0) : finrank ℤ (PointModTorsion W₁) = finrank ℤ (PointModTorsion W₂) := by
  have : Module.Finite ℤ (PointModTorsion W₁) := .of_injective _ (pointModTorsionMap_injective hf)
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (pointModTorsionMap_injective hf))
    (LinearMap.finrank_le_finrank_of_injective
      (pointModTorsionMap_injective (dual_eq_zero_iff.not.2 hf)))

/-- *The indices of {lean}`f` and of its dual multiply to $`(\deg f)^r`*, for $`r` the rank:
$`[E_2 : f E_1] \cdot [E_1 : \hat{f} E_2] = (\deg f)^r`. -/
theorem index_mul_index_dual_eq_degree_pow [Module.Finite ℤ (PointModTorsion W₂)] {f : Hom W₁ W₂}
    (hf : f ≠ 0) :
    (LinearMap.range f.pointModTorsionMap).toAddSubgroup.index *
        (LinearMap.range f.dual.pointModTorsionMap).toAddSubgroup.index =
      f.degree ^ finrank ℤ (PointModTorsion W₁) := by
  have : Module.Finite ℤ (PointModTorsion W₁) := .of_injective _ (pointModTorsionMap_injective hf)
  let b₁ := finBasisOfFinrankEq ℤ (PointModTorsion W₁) rfl
  let b₂ := finBasisOfFinrankEq ℤ (PointModTorsion W₂) (finrank_pointModTorsion_eq hf).symm
  have hb₁ := LinearMap.index_range_eq_natAbs_det_toMatrix b₁ b₂ f.pointModTorsionMap
  have hb₂ := LinearMap.index_range_eq_natAbs_det_toMatrix b₂ b₁ f.dual.pointModTorsionMap
  -- in these bases the indices are the absolute determinants of the matrices of `f` and `f̂`,
  -- so their product is the absolute determinant of the matrix of `f̂ ∘ f`
  have hprod : (LinearMap.range f.pointModTorsionMap).toAddSubgroup.index *
      (LinearMap.range f.dual.pointModTorsionMap).toAddSubgroup.index =
        (LinearMap.toMatrix b₁ b₁
          (f.dual.pointModTorsionMap ∘ₗ f.pointModTorsionMap)).det.natAbs := by
    rw [hb₁, hb₂, mul_comm, ← Int.natAbs_mul, ← Matrix.det_mul, ← LinearMap.toMatrix_comp]
  -- and `f̂ ∘ f` is multiplication by `deg f`, whose matrix has determinant `(deg f) ^ r`
  rw [hprod, dual_pointModTorsionMap_comp_pointModTorsionMap, ← natCast_zsmul, map_smul,
    LinearMap.toMatrix_id, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    Int.natAbs_pow, Int.natAbs_natCast]

/-- *The image of a nonzero morphism modulo torsion has finite index*, its index and that of the
dual multiplying to $`(\deg f)^r \ne 0`. -/
theorem index_range_pointModTorsionMap_ne_zero [Module.Finite ℤ (PointModTorsion W₂)]
    {f : Hom W₁ W₂} (hf : f ≠ 0) :
    (LinearMap.range f.pointModTorsionMap).toAddSubgroup.index ≠ 0 :=
  left_ne_zero_of_mul <| (index_mul_index_dual_eq_degree_pow hf).symm ▸
    pow_ne_zero _ ((degree_eq_zero_iff f).not.2 hf)

end TauCeti.Isogeny.Hom
