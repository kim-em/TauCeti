/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Topology.Algebra.Matrix.Flatten
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.Projectivization
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Lie.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex Lie group $`\operatorname{PSL}(n, \mathbb{C})`

The projective special linear group
$`\operatorname{PSL}(n, \mathbb{C}) = \operatorname{SL}(n, \mathbb{C}) / Z(\operatorname{SL}(n, \mathbb{C}))`
is an open subset of the projective space of $`n \times n` matrices: the class of $`A` is sent to
the line of $`A`, and this map {name}`Matrix.ProjectiveSpecialLinearGroup.toProjectivization` is an
open embedding ({name}`Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toProjectivization`). For
$`n = 2` its image is the complement of the determinant quadric in $`\mathbb{CP}^3`. This file gives
$`\operatorname{PSL}(n, \mathbb{C})` the complex analytic structure of this open subset and shows
that it is a complex analytic Lie group.

Listing the entries of a matrix along an enumeration of $`n \times n` ({name}`Matrix.entryEquiv`)
identifies the matrices with $`\mathbb{C}^{\operatorname{card} n \cdot \operatorname{card} n}`
({name}`Matrix.flattenEquiv`), and hence their projective space with the standard complex projective
space, which is an analytic manifold ({name}`Projectivization.instIsManifold`). The composite

{forward}`Matrix.ProjectiveSpecialLinearGroup.toProjectiveSpace` :
$`\operatorname{PSL}(n, \mathbb{C})` → {forward_lean}`ℙ ℂ (Fin (N + 1) → ℂ)`,

with $`N + 1 = \operatorname{card} n \cdot \operatorname{card} n`, is an open embedding, and the
charts of $`\operatorname{PSL}(n, \mathbb{C})` are pulled back along it
({forward}`Matrix.ProjectiveSpecialLinearGroup.instChartedSpace`). They are modelled on
$`\operatorname{Model}(n, \mathbb{C}) = \mathbb{C}^{\operatorname{card} n \cdot \operatorname{card} n - 1}`,
the model of $`\operatorname{SL}(n, \mathbb{C})`, and the embedding is an analytic local
diffeomorphism. So a map into $`\operatorname{PSL}(n, \mathbb{C})` is analytic exactly when it is
continuous and its composite with the embedding is
({forward}`Matrix.ProjectiveSpecialLinearGroup.contMDiff_iff_contMDiff_toProjectiveSpace_comp`).

The group operations are analytic. Near a pair of points, the lines of their matrices have analytic
homogeneous coordinates, normalized to $`1` in a fixed standard affine chart
({name}`Projectivization.contMDiffOn_insertNth_affineChart`). Products and inverses can be computed
on any representing matrices
({name}`Matrix.ProjectiveSpecialLinearGroup.toProjectivization_mul_of_eq_mk` and
{name}`Matrix.ProjectiveSpecialLinearGroup.toProjectivization_inv_of_eq_mk`), the inverse through
the adjugate, whose entries are polynomials. So the line of a product or an inverse has analytic
homogeneous coordinates near every point, and it depends analytically on the factors
({name}`Projectivization.contMDiffAt_of_eventually_eq_mk`). Hence
$`\operatorname{PSL}(n, \mathbb{C})` is a complex analytic Lie group
({forward}`Matrix.ProjectiveSpecialLinearGroup.instLieGroup`), and so a real analytic one on the
same charts. The projection
$`\operatorname{SL}(n, \mathbb{C}) \to \operatorname{PSL}(n, \mathbb{C})` is analytic for the
analytic structure of $`\operatorname{SL}(n, \mathbb{C})` as a level set of the determinant
({forward}`Matrix.ProjectiveSpecialLinearGroup.contMDiff_mk`).

For $`n = 2` this is the complex structure on the group of Möbius transformations of the Riemann
sphere that is needed to make their action on the sphere holomorphic and the orbit map of an
ordered triple of distinct points biholomorphic; neither statement is proved here.

## Main declarations

* {forward}`Matrix.ProjectiveSpecialLinearGroup.toProjectiveSpace`: the open embedding of
  $`\operatorname{PSL}(n, \mathbb{C})` into $`\mathbb{P}(\operatorname{Fin}(N + 1) \to \mathbb{C})`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.instChartedSpace`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.instIsManifold`: the analytic manifold structure.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isLocalDiffeomorph_toProjectiveSpace`: the embedding
  is an analytic local diffeomorphism.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.contMDiff_iff_contMDiff_toProjectiveSpace_comp`:
  maps into $`\operatorname{PSL}(n, \mathbb{C})` are analytic exactly when their composites with the
  embedding are.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.instLieGroup`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.instRealLieGroup`: the complex and real analytic Lie
  group structures.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.contMDiff_mk`: the projection from
  $`\operatorname{SL}(n, \mathbb{C})` is analytic.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Chapter 0, §1 (complex
  projective space and its affine charts).
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
-/

public noncomputable section

open Set Filter Topology Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n : Type*} [Fintype n] [Nonempty n]

/-! ### The embedding into projective space -/

variable [DecidableEq n]

variable (n) in
/-- The embedding of $`\operatorname{PSL}(n, \mathbb{C})` into the standard complex projective space
of dimension $`\operatorname{card} n \cdot \operatorname{card} n - 1`: the line of a representing
matrix, with its entries listed along {lean}`entryEquiv n`. -/
def toProjectiveSpace :
    ProjectiveSpecialLinearGroup n ℂ → ℙ ℂ (Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ) :=
  (flattenEquiv n ℂ).mapProjectivization ∘ toProjectivization n ℂ

theorem toProjectiveSpace_apply (g : ProjectiveSpecialLinearGroup n ℂ) :
    toProjectiveSpace n g = (flattenEquiv n ℂ).mapProjectivization (toProjectivization n ℂ g) :=
  (rfl)

@[simp]
theorem toProjectiveSpace_mk (A : SpecialLinearGroup n ℂ) :
    toProjectiveSpace n A =
      .mk ℂ (flattenEquiv n ℂ A) ((LinearEquiv.map_ne_zero_iff _).2 A.coe_ne_zero) := by
  simp [toProjectiveSpace_apply, ContinuousLinearEquiv.mapProjectivization_mk]

/-- The embedding of $`\operatorname{PSL}(n, \mathbb{C})` into projective space is an open
embedding. -/
theorem isOpenEmbedding_toProjectiveSpace : IsOpenEmbedding (toProjectiveSpace n) :=
  (flattenEquiv n ℂ).mapProjectivization.isOpenEmbedding.comp isOpenEmbedding_toProjectivization

/-- Reading the homogeneous coordinates of {lean}`toProjectiveSpace n g` as a matrix gives
homogeneous coordinates of {lean}`toProjectivization n ℂ g`. -/
theorem toProjectivization_eq_mk_of_toProjectiveSpace_eq_mk {g : ProjectiveSpecialLinearGroup n ℂ}
    {v : Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ} {hv : v ≠ 0}
    (h : toProjectiveSpace n g = .mk ℂ v hv) :
    toProjectivization n ℂ g =
      .mk ℂ ((flattenEquiv n ℂ).symm v) ((LinearEquiv.map_ne_zero_iff _).2 hv) := by
  apply (flattenEquiv n ℂ).mapProjectivization.injective
  rw [← toProjectiveSpace_apply, h, ContinuousLinearEquiv.mapProjectivization_mk]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-! ### The analytic structure -/

/-- The analytic charts of $`\operatorname{PSL}(n, \mathbb{C})`, pulled back from the projective
space of matrices along the open embedding {lean}`toProjectiveSpace n`. -/
@[instance_reducible]
instance instChartedSpace :
    ChartedSpace (SpecialLinearGroup.Model n ℂ) (ProjectiveSpecialLinearGroup n ℂ) :=
  (isOpenEmbedding_toProjectiveSpace (n := n)).isLocalHomeomorph.chartedSpaceComap

/-- $`\operatorname{PSL}(n, \mathbb{C})` is a complex analytic manifold. -/
instance instIsManifold (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r (ProjectiveSpecialLinearGroup n ℂ) :=
  (isOpenEmbedding_toProjectiveSpace (n := n)).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The embedding of $`\operatorname{PSL}(n, \mathbb{C})` into projective space is an analytic local
diffeomorphism. -/
theorem isLocalDiffeomorph_toProjectiveSpace (r : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r
      (toProjectiveSpace n) :=
  (isOpenEmbedding_toProjectiveSpace (n := n)).isLocalHomeomorph
    |>.isLocalDiffeomorph_chartedSpaceComap

/-- The embedding of $`\operatorname{PSL}(n, \mathbb{C})` into projective space is analytic. -/
theorem contMDiff_toProjectiveSpace (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r
      (toProjectiveSpace n) :=
  (isOpenEmbedding_toProjectiveSpace (n := n)).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- A map into $`\operatorname{PSL}(n, \mathbb{C})` is $`C^r` exactly when it is continuous and its
composite with the embedding into projective space is $`C^r`. -/
theorem contMDiff_iff_contMDiff_toProjectiveSpace_comp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M]
    [ChartedSpace H M] {r : ℕ∞ω} {f : M → ProjectiveSpecialLinearGroup n ℂ} :
    ContMDiff I 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r f ↔
      Continuous f ∧ ContMDiff I 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r (toProjectiveSpace n ∘ f) :=
  (isOpenEmbedding_toProjectiveSpace (n := n)).isLocalHomeomorph.contMDiff_chartedSpaceComap_iff

/-! ### The group operations are analytic -/

/-- Near a point of $`\operatorname{PSL}(n, \mathbb{C})` whose line lies in the standard affine
chart at $`i`, the homogeneous coordinates of the line normalized to $`1` at $`i`, read as a matrix,
represent the point and depend analytically on it. -/
private theorem exists_contMDiffAt_lift (g₀ : ProjectiveSpecialLinearGroup n ℂ) :
    ∃ L : ProjectiveSpecialLinearGroup n ℂ → Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ,
      ContMDiffAt 𝓘(ℂ, SpecialLinearGroup.Model n ℂ)
        𝓘(ℂ, Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ) ω L g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ hL : L g ≠ 0, toProjectiveSpace n g = .mk ℂ (L g) hL := by
  obtain ⟨i, hi⟩ := exists_mem_affineOpen (toProjectiveSpace n g₀)
  have hU : toProjectiveSpace n ⁻¹' affineOpen i ∈ 𝓝 g₀ :=
    ((isOpen_affineOpen i).preimage
      (isOpenEmbedding_toProjectiveSpace (n := n)).continuous).mem_nhds hi
  refine ⟨fun g ↦ Fin.insertNth i 1 (affineChart i (toProjectiveSpace n g)), ?_, ?_⟩
  · exact ((contMDiffOn_insertNth_affineChart i ω).contMDiffAt
      ((isOpen_affineOpen i).mem_nhds hi)).comp g₀ (contMDiff_toProjectiveSpace ω).contMDiffAt
  · filter_upwards [hU] with g hg
    refine ⟨Fin.insertNth_one_ne_zero i _, ?_⟩
    rw [← affineChart_symm_apply, (affineChart i).left_inv (by rwa [affineChart_source])]

omit [DecidableEq n] in
/-- The entries of the product of two matrices are polynomials in their entries. -/
private theorem contDiff_flattenEquiv_mul :
    ContDiff ℂ ω fun p : (Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ) ×
        (Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ) ↦
      flattenEquiv n ℂ ((flattenEquiv n ℂ).symm p.1 * (flattenEquiv n ℂ).symm p.2) := by
  refine contDiff_pi.2 fun k ↦ ?_
  simp only [flattenEquiv_apply, Matrix.mul_apply, flattenEquiv_symm_apply]
  fun_prop

/-- The entries of the adjugate of a matrix are polynomials in its entries. -/
private theorem contDiff_flattenEquiv_adjugate :
    ContDiff ℂ ω fun v : Fin (Fintype.card n * Fintype.card n - 1 + 1) → ℂ ↦
      flattenEquiv n ℂ ((flattenEquiv n ℂ).symm v).adjugate := by
  refine contDiff_pi.2 fun k ↦ ?_
  simp only [flattenEquiv_apply]
  refine ContDiff.matrix_adjugate (fun i j ↦ ?_) _ _
  simp only [flattenEquiv_symm_apply]
  exact contDiff_apply ℂ (fun _ ↦ ℂ) _

/-- Multiplication on $`\operatorname{PSL}(n, \mathbb{C})` is analytic. -/
private theorem contMDiff_mul_aux :
    ContMDiff (𝓘(ℂ, SpecialLinearGroup.Model n ℂ).prod 𝓘(ℂ, SpecialLinearGroup.Model n ℂ))
      𝓘(ℂ, SpecialLinearGroup.Model n ℂ) ω
      fun p : ProjectiveSpecialLinearGroup n ℂ × ProjectiveSpecialLinearGroup n ℂ ↦ p.1 * p.2 := by
  refine contMDiff_iff_contMDiff_toProjectiveSpace_comp.2 ⟨continuous_mul, fun p ↦ ?_⟩
  obtain ⟨L₁, hL₁, hev₁⟩ := exists_contMDiffAt_lift (n := n) p.1
  obtain ⟨L₂, hL₂, hev₂⟩ := exists_contMDiffAt_lift (n := n) p.2
  refine contMDiffAt_of_eventually_eq_mk
    (F := fun q : ProjectiveSpecialLinearGroup n ℂ × ProjectiveSpecialLinearGroup n ℂ ↦
      flattenEquiv n ℂ ((flattenEquiv n ℂ).symm (L₁ q.1) * (flattenEquiv n ℂ).symm (L₂ q.2)))
    (contDiff_flattenEquiv_mul.contMDiff.contMDiffAt.comp p
      ((hL₁.comp p contMDiffAt_fst).prodMk_space (hL₂.comp p contMDiffAt_snd))) ?_
  filter_upwards [continuousAt_fst.eventually hev₁, continuousAt_snd.eventually hev₂] with q hq₁ hq₂
  obtain ⟨_, hq₁⟩ := hq₁
  obtain ⟨_, hq₂⟩ := hq₂
  obtain ⟨hAB, hmul⟩ := toProjectivization_mul_of_eq_mk
    (toProjectivization_eq_mk_of_toProjectiveSpace_eq_mk hq₁)
    (toProjectivization_eq_mk_of_toProjectiveSpace_eq_mk hq₂)
  refine ⟨(LinearEquiv.map_ne_zero_iff _).2 hAB, ?_⟩
  simp only [Function.comp_apply, toProjectiveSpace_apply, hmul,
    ContinuousLinearEquiv.mapProjectivization_mk]

/-- Inversion on $`\operatorname{PSL}(n, \mathbb{C})` is analytic. -/
private theorem contMDiff_inv_aux :
    ContMDiff 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) ω
      fun g : ProjectiveSpecialLinearGroup n ℂ ↦ g⁻¹ := by
  refine contMDiff_iff_contMDiff_toProjectiveSpace_comp.2 ⟨continuous_inv, fun g ↦ ?_⟩
  obtain ⟨L, hL, hev⟩ := exists_contMDiffAt_lift (n := n) g
  refine contMDiffAt_of_eventually_eq_mk
    (F := fun h ↦ flattenEquiv n ℂ ((flattenEquiv n ℂ).symm (L h)).adjugate)
    (contDiff_flattenEquiv_adjugate.contMDiff.contMDiffAt.comp g hL) ?_
  filter_upwards [hev] with h hh
  obtain ⟨_, hh⟩ := hh
  obtain ⟨hA, hinv⟩ :=
    toProjectivization_inv_of_eq_mk (toProjectivization_eq_mk_of_toProjectiveSpace_eq_mk hh)
  refine ⟨(LinearEquiv.map_ne_zero_iff _).2 hA, ?_⟩
  simp only [Function.comp_apply, toProjectiveSpace_apply, hinv,
    ContinuousLinearEquiv.mapProjectivization_mk]

/-- $`\operatorname{PSL}(n, \mathbb{C})` is a complex analytic Lie group. -/
instance instLieGroup :
    LieGroup 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) ω (ProjectiveSpecialLinearGroup n ℂ) where
  contMDiff_mul := contMDiff_mul_aux
  contMDiff_inv := contMDiff_inv_aux

/-- $`\operatorname{PSL}(n, \mathbb{C})` is a real analytic Lie group on the same charts. -/
instance (priority := 100) instRealLieGroup :
    LieGroup 𝓘(ℝ, SpecialLinearGroup.Model n ℂ) ω (ProjectiveSpecialLinearGroup n ℂ) :=
  LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)

/-! ### The projection from $`\operatorname{SL}(n, \mathbb{C})` -/

open scoped Matrix.Norms.Operator in
attribute [local instance] Matrix.linftyOpTopologicalSpace in
/-- The projection $`\operatorname{SL}(n, \mathbb{C}) \to \operatorname{PSL}(n, \mathbb{C})` is
analytic, for the analytic structure of $`\operatorname{SL}(n, \mathbb{C})` as a level set of the
determinant. -/
theorem contMDiff_mk (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) 𝓘(ℂ, SpecialLinearGroup.Model n ℂ) r
      (QuotientGroup.mk : SpecialLinearGroup n ℂ → ProjectiveSpecialLinearGroup n ℂ) := by
  refine contMDiff_iff_contMDiff_toProjectiveSpace_comp.2
    ⟨QuotientGroup.continuous_mk, fun A ↦ ?_⟩
  refine contMDiffAt_of_eventually_eq_mk
    (F := fun B : SpecialLinearGroup n ℂ ↦ flattenEquiv n ℂ B) ?_
    (.of_forall fun B ↦ ⟨_, toProjectiveSpace_mk B⟩)
  -- Each homogeneous coordinate is an entry of the matrix.
  refine contMDiffAt_pi_module_iff.2 fun k ↦ ?_
  simp only [flattenEquiv_apply]
  exact ((entryLinearMap ℂ ℂ ((entryEquiv n).symm k).1
    ((entryEquiv n).symm k).2).toContinuousLinearMap.contMDiff.comp
      SpecialLinearGroup.contMDiff_subtypeVal).contMDiffAt

end Matrix.ProjectiveSpecialLinearGroup
