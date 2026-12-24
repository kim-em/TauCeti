/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Stabilizer
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Product rotations and the factor swap of $`S^2 \times S^2`

On $`S^2 \times S^2`, realized as the product {lean}`OnePoint ℂ × OnePoint ℂ` of two Riemann
spheres, consider the split form
$`\omega_{a, b} = \operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})`
built from the Fubini–Study form $`\omega_{FS}` ({name}`OnePoint.fubiniStudyForm`, of total area
$`1`). For $`a = b > 0` this is the equal-area symplectic form of Gromov's description of the
symplectomorphism group of $`S^2 \times S^2`. Its symplectomorphisms acting trivially on
$`H_2(S^2 \times S^2; \mathbb{Z})` form the group $`G_0`
({name}`TauCeti.SmoothForm.homologicallyTrivialStabilizer`), which Gromov proves deformation
retracts onto the product rotations
$`\operatorname{PSU}(2) \times \operatorname{PSU}(2) \cong \operatorname{SO}(3) \times \operatorname{SO}(3)`.
This file constructs the product rotations and the factor swap inside the symplectomorphism group,
and places them with respect to $`G_0`.

*Product Möbius transformations.* A pair $`(g, h)` of Möbius transformations acts on
$`S^2 \times S^2` by $`(x, y) \mapsto (g \cdot x, h \cdot y)`. This is a continuous homomorphism
{forward}`TauCeti.moebiusProdHom` from
$`\operatorname{PSL}(2, \mathbb{C}) \times \operatorname{PSL}(2, \mathbb{C})` to
$`\operatorname{Diff}(S^2 \times S^2)` for the weak Whitney topology,
since the action is jointly smooth ({name}`Diffeomorph.prodSMulContinuousMonoidHom`). Being
holomorphic in each factor, these maps preserve the product complex structure $`J_0 = i \times i`
({forward}`TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`).

*Product rotations.* For nonzero $`a` and $`b`, the diffeomorphism of $`(g, h)` preserves
$`\omega_{a, b}` exactly when $`g` and $`h` lie in $`\operatorname{PSU}(2)`, the image of
$`\operatorname{SU}(2)` in $`\operatorname{PSL}(2, \mathbb{C})`
({forward}`TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`): a product map preserves a product
form exactly when each factor preserves its form, and for $`a \ne 0` the Möbius transformations
preserving $`a \cdot \omega_{FS}` are those of $`\operatorname{PSU}(2)`
({name}`OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff`). These product rotations
lie in $`G_0`, and more generally act trivially on every singular homology group
({forward}`TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`):
$`\operatorname{SU}(2) \times \operatorname{SU}(2)` is path connected, so its image is a path of
symplectomorphisms from the identity, along which the action on homology is constant.

*The factor swap.* For equal areas, the swap $`(x, y) \mapsto (y, x)` preserves $`\omega_{a, a}`
({name}`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`) but exchanges the
classes $`A = [S^2 \times pt]` and $`B = [pt \times S^2]`, so it is not in $`G_0`
({name (scope := "TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction")}`TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`).
Hence $`G_0` is a proper subgroup of the symplectomorphism group of the equal-area form
({name}`TauCeti.HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`
applied to
{name (scope := "TauCeti.Geometry.Manifold.Complex.FundamentalClass")}`TauCeti.complexHomologicalOrientation`).
Conjugating a product rotation by the swap exchanges its two factors
({forward}`TauCeti.prodComm_mul_moebiusProdHom_mul_prodComm`), the relation of the semidirect
product $`(\operatorname{PSU}(2) \times \operatorname{PSU}(2)) \rtimes \mathbb{Z}/2` in which the
factor exchange acts on the pairs of rotations.

## Main definitions

* {forward}`TauCeti.moebiusProdHom`: the factorwise action of
  $`\operatorname{PSL}(2, \mathbb{C}) \times \operatorname{PSL}(2, \mathbb{C})` on
  $`S^2 \times S^2`, as a continuous homomorphism into $`\operatorname{Diff}(S^2 \times S^2)`.

## Main results

* {forward}`TauCeti.moebiusProdHom_injective`: a pair of Möbius transformations is determined by its
  product transformation.
* {forward}`TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`: the product Möbius
  transformations preserve the product complex structure $`J_0 = i \times i`.
* {forward}`TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`: the product Möbius
  transformations preserving $`\omega_{a, b}` ($`a, b \ne 0`) are the product rotations.
* {forward}`TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`: the product rotations lie in
  $`G_0` (the factor swap does not:
  {name (scope := "TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction")}`TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`).
* {forward}`TauCeti.prodComm_mul_moebiusProdHom_mul_prodComm`: the swap conjugates the rotation
  $`(g, h)` to $`(h, g)`.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §2.4 (the symplectomorphism group of $`S^2 \times S^2`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52* (2012), §9.5.
-/

public section

noncomputable section

open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

/-- *Product Möbius transformations of $`S^2 \times S^2`.* The pair $`(g, h)` of Möbius
transformations acts on {lean}`OnePoint ℂ × OnePoint ℂ` by the diffeomorphism
$`(x, y) \mapsto (g \cdot x, h \cdot y)`. This is a continuous homomorphism into
$`\operatorname{Diff}(S^2 \times S^2)` for the weak Whitney topology. -/
def moebiusProdHom :
    PSL(2, ℂ) × PSL(2, ℂ) →ₜ*
      ((OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
        (OnePoint ℂ × OnePoint ℂ)) :=
  Diffeomorph.prodSMulContinuousMonoidHom 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
    𝓘(ℝ, ℂ) ∞ PSL(2, ℂ) (OnePoint ℂ) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ)
    PSL(2, ℂ) (OnePoint ℂ)

/-- The product Möbius transformation of $`(g, h)` is the product of the Möbius transformations of
{lean}`g` and of $`h`. -/
theorem moebiusProdHom_apply (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    moebiusProdHom g =
      (Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g.1).prodCongr
        (Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g.2) :=
  Diffeomorph.prodSMulContinuousMonoidHom_apply g

@[simp]
theorem moebiusProdHom_apply_apply (g : PSL(2, ℂ) × PSL(2, ℂ)) (x : OnePoint ℂ × OnePoint ℂ) :
    moebiusProdHom g x = (g.1 • x.1, g.2 • x.2) :=
  Diffeomorph.prodSMulContinuousMonoidHom_apply_apply g x

/-- *The product Möbius transformations are faithful*: $`\operatorname{PSL}(2, \mathbb{C})` acts
faithfully on the Riemann sphere, so a pair of Möbius transformations is determined by its product
transformation. -/
theorem moebiusProdHom_injective : Function.Injective moebiusProdHom := by
  intro g g' h
  refine Prod.ext (eq_of_smul_eq_smul fun z : OnePoint ℂ ↦ ?_)
    (eq_of_smul_eq_smul fun w : OnePoint ℂ ↦ ?_)
  · simpa using congrArg Prod.fst (DFunLike.congr_fun h (z, z))
  · simpa using congrArg Prod.snd (DFunLike.congr_fun h (w, w))

/-- *The product Möbius transformations preserve the product complex structure.* Pulling the product
$`J_0 = i \times i` of the complex structures of the two Riemann spheres back along the product
Möbius transformation of {lean}`g` gives $`J_0` again. -/
theorem pullback_moebiusProdHom_ofComplexManifold_prod (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))).pullback
          (moebiusProdHom g) =
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
  refine ((SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic _ _).2 ?_).symm
  -- Each component `(x, y) ↦ g.i • pr_i (x, y)` is a Möbius transformation after a holomorphic
  -- projection.
  have hcomp (i : PSL(2, ℂ)) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (i • · : OnePoint ℂ → _) :=
    isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) i).mdifferentiable (by simp))
  have h₁ : Prod.fst ∘ moebiusProdHom g = (g.1 • ·) ∘ Prod.fst := funext fun _ ↦ by simp
  have h₂ : Prod.snd ∘ moebiusProdHom g = (g.2 • ·) ∘ Prod.snd := funext fun _ ↦ by simp
  rw [SmoothAlmostComplexStructure.isPseudoholomorphic_prod_iff, h₁, h₂]
  exact ⟨(hcomp g.1).comp SmoothAlmostComplexStructure.isPseudoholomorphic_fst_prod,
    (hcomp g.2).comp SmoothAlmostComplexStructure.isPseudoholomorphic_snd_prod⟩

/-- *The product Möbius transformations preserving a split form are the product rotations.* For
nonzero {lean}`a` and {lean}`b`, the diffeomorphism $`(x, y) \mapsto (g \cdot x, h \cdot y)` of
$`S^2 \times S^2` preserves the split form
$`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})` exactly
when {lean}`g` and $`h` lie in $`\operatorname{PSU}(2)`. -/
theorem moebiusProdHom_mem_diffeomorphStabilizer_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    moebiusProdHom g ∈ SmoothForm.diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)) ↔
      g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range ∧
        g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range := by
  rw [← OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff ha,
    ← OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff hb, moebiusProdHom_apply]
  exact SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff

/-- A product rotation preserves every split form
$`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})`, whatever
the areas {lean}`a` and {lean}`b`. -/
private theorem moebiusProdHom_mem_diffeomorphStabilizer (a b : ℝ) {g : PSL(2, ℂ) × PSL(2, ℂ)}
    (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    moebiusProdHom g ∈ SmoothForm.diffeomorphStabilizer
      ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)) := by
  rw [moebiusProdHom_apply, SmoothTwoForm.prod_def]
  exact SmoothForm.prodCongr_mem_diffeomorphStabilizer
    (OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm a hg₁)
    (OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm b hg₂)

/-- *The product rotations of $`S^2 \times S^2` lie in $`G_0`.* For {lean}`g` and $`h` in
$`\operatorname{PSU}(2)` and all areas {lean}`a` and {lean}`b`, the rotation
$`(x, y) \mapsto (g \cdot x, h \cdot y)` preserves the split form
$`\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*(b \cdot \omega_{FS})` and acts
trivially on every singular homology group of $`S^2 \times S^2`; for
$`H_2(S^2 \times S^2; \mathbb{Z})` and $`a = b` this is membership in Gromov's group $`G_0`. -/
theorem moebiusProdHom_mem_homologicallyTrivialStabilizer {k : Type} [Ring k]
    {R : ModuleCat.{0} k} {m : ℕ} (a b : ℝ) {g : PSL(2, ℂ) × PSL(2, ℂ)}
    (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    moebiusProdHom g ∈
      ((a • OnePoint.fubiniStudyForm).prod
        (b • OnePoint.fubiniStudyForm)).homologicallyTrivialStabilizer R m := by
  -- `SU(2) × SU(2)` is path connected, so a path in it from the identity to a lift `(A, B)` of
  -- `g` gives a path of symplectomorphisms from the identity to the rotation of `g`.
  obtain ⟨A, hA⟩ := hg₁
  obtain ⟨B, hB⟩ := hg₂
  -- The rotations of `SU(2) × SU(2)`, as a continuous map into the stabilizer of the form.
  let ρ : C(Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SmoothForm.diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm))) :=
    ⟨fun p ↦ ⟨moebiusProdHom (Matrix.specialUnitaryGroup.toPSL p.1,
        Matrix.specialUnitaryGroup.toPSL p.2),
      moebiusProdHom_mem_diffeomorphStabilizer a b ⟨p.1, rfl⟩ ⟨p.2, rfl⟩⟩,
      (moebiusProdHom.continuous.comp
        ((Matrix.specialUnitaryGroup.continuous_toPSL.comp continuous_fst).prodMk
          (Matrix.specialUnitaryGroup.continuous_toPSL.comp continuous_snd))).subtype_mk _⟩
  have hρ : ρ 1 = 1 :=
    Subtype.ext ((congrArg moebiusProdHom (Prod.ext (map_one _) (map_one _))).trans (map_one _))
  have hg : ρ (A, B) = ⟨moebiusProdHom g, moebiusProdHom_mem_diffeomorphStabilizer a b
      ⟨A, hA⟩ ⟨B, hB⟩⟩ := Subtype.ext (congrArg moebiusProdHom (Prod.ext hA hB))
  have hj := (PathConnectedSpace.joined (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) (A, B)).map ρ.continuous
  rw [hρ, hg] at hj
  exact SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined hj

/-- *The swap exchanges the factors of a product rotation.* Conjugating the product Möbius
transformation of $`(g, h)` by the factor swap of $`S^2 \times S^2` gives that of $`(h, g)`. -/
theorem prodComm_mul_moebiusProdHom_mul_prodComm (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ * moebiusProdHom g *
        Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ =
      moebiusProdHom g.swap :=
  Diffeomorph.ext fun x ↦ by simp [Diffeomorph.coe_prodComm]

end TauCeti
