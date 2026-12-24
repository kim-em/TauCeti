/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Cayley
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissible almost complex structures on a symplectic suspension

Let $`\varphi` be a diffeomorphism of a finite-dimensional locally compact Hausdorff smooth manifold
$`M` preserving a two-form $`\sigma`, let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its smooth mapping
torus, with suspension vector field $`T = \partial_t`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the form
$`\Omega = ds \land dt + \sigma_v`. At every point the tangent space splits as
$`T X_{\varphi} = V \oplus H` into the vertical space $`V`
({name}`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`) and the horizontal plane
$`H = \operatorname{span}(\partial_s, T)`, and $`V` is a smooth vector bundle of rank $`\dim M`
({name}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_suspensionVerticalSubspace`).

A smooth complex structure $`J` on the vertical bundle, a smooth section of its endomorphism bundle
with $`J^2 = -1`, extends to the _block_ almost complex structure

$`J_X(v + a \partial_s + b T) = J(v) - b \partial_s + a T`,  $`v \in V`,

on $`X_{\varphi}` ({forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure`). It acts as
$`J` on $`V` ({forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_of_mem`) and
sends $`\partial_s` to $`T`
({forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_symm_one_zero`), and it is
the only smooth almost complex structure on $`X_{\varphi}` with these two properties
({forward}`TauCeti.SmoothMappingTorus.eq_blockAlmostComplexStructure_iff`). It is smooth because the
projection $`\xi \mapsto \xi - ds(\xi) \partial_s - dt(\xi) T` of $`T X_{\varphi}` onto $`V` along
$`H` is a smooth bundle map, $`ds` and $`dt` being smooth one-forms and $`\partial_s` and $`T`
smooth vector fields.

In the splitting, $`\Omega(\xi, \eta) = a d - c b + \omega_v(v, w)` for
$`\xi = v + a \partial_s + b T` and $`\eta = w + c \partial_s + d T`, where $`\omega_v` is the fiber
form pulled back to $`X_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`). Hence
$`\Omega(\xi, J_X \xi) = a^2 + b^2 + \omega_v(v, J v)`, and for a nondegenerate $`\sigma` the block
structure is compatible with $`\Omega` exactly when $`J` is compatible with the restriction of
$`\omega_v` to every fibre of $`V`
({forward}`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_iff`).
On $`X_{\varphi}` these play the role of the admissible almost complex structures of Hutchings and
Sullivan on $`\mathbb{R} \times Y_{\varphi}`. Since the vertical bundle of a σ-compact $`M` carries
a compatible smooth complex structure
({name (full := TauCeti.SmoothMappingTorus.exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff)}`exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff`,
in the namespace {name}`TauCeti.SmoothMappingTorus`), $`X_{\varphi}` carries an $`\Omega`-compatible
almost complex structure sending $`\partial_s` to $`T` and preserving $`V`
({forward}`TauCeti.SmoothMappingTorus.exists_compatible_suspensionForm`). No $`\varphi`-invariant
almost complex structure on $`M` and no path of structures across the seam $`t \sim t + 1` is
chosen. Every such structure descends from a smooth periodic vertical family satisfying the seam
identity, by
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Family")}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eq_iff`.

The construction works for arbitrary vertical endomorphisms $`A`. Write $`\iota_V` for the
inclusion, $`\pi_V` for the vertical projection and $`R = ds \otimes T - dt \otimes \partial_s` for
the horizontal rotation. The maps

$`A \mapsto \iota_V \circ A \circ \pi_V + R` and $`B \mapsto \pi_V \circ B \circ \iota_V`

are smooth on total spaces, and the second is a left inverse of the first. Applying these maps to
smooth families gives the equivalence of joint smoothness for a vertical family and its block
structures. Applying them to $`C^n` sections, for any $`n \le \infty`, gives a closed embedding for
the compact derivative topologies of covering frame systems. Its image consists of all sections $`B`
preserving $`V` and sending $`\partial_s` to $`T` and $`T` to $`-\partial_s`. Such a section is the
block section of $`\pi_V \circ B \circ \iota_V`
({forward}`TauCeti.SmoothMappingTorus.exists_eq_blockSection_iff`).

In particular, the Cayley path from a compatible vertical structure $`J_0` to a tame $`J_1` induces
a path of block structures. It is constant for $`t \le 0` and for $`t \ge 1`, and stays compatible
when $`J_1` is compatible. The path is continuous in the $`C^n` topology for $`C^n` endpoints and
jointly smooth in the time and base point for smooth endpoints.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure` applied to φ, $`J` and hJ: the
  block almost complex structure on $`X_{\varphi}` of a smooth complex structure $`J` on the
  vertical bundle.
* {forward}`TauCeti.SmoothMappingTorus.blockSection` applied to φ and $`S`: the $`C^n` block section
  of a $`C^n` section $`S` of the endomorphism bundle of the vertical bundle.
* {forward}`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure` applied to φ, $`J`,
  $`S` and hS: the block $`C^n` almost complex structure on $`X_{\varphi}` of a complex structure
  $`J` on the vertical bundle given by a $`C^n` section $`S`;
  {forward (full := TauCeti.SmoothMappingTorus.blockAlmostComplexStructure)}`blockAlmostComplexStructure`
  is its smooth case.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_of_mem`,
  {forward}`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_symm_one_zero`: the block
  structure acts as $`J` on $`V` and sends $`\partial_s` to $`T`.
* {forward}`TauCeti.SmoothMappingTorus.eq_blockAlmostComplexStructure_iff`: these properties
  characterize it.
* {forward}`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_iff`:
  it is compatible with $`\Omega` exactly when $`J` is compatible with $`\omega_v` on $`V`.
* {forward}`TauCeti.SmoothMappingTorus.exists_compatible_suspensionForm`: for a σ-compact symplectic
  manifold, $`X_{\varphi}` carries an $`\Omega`-compatible almost complex structure sending
  $`\partial_s` to $`T` and preserving $`V`.
* {forward}`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_cayleyPath`:
  the block structures along the Cayley path between two $`\omega_v`-compatible complex structures
  on $`V` are $`\Omega`-compatible.
* {forward}`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family`,
  {forward}`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family_iff`: a family
  of block structures is smooth in the parameter and the base point exactly when its vertical
  structures are.
* {forward}`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_cayleyPath`: the block
  structures along a Cayley path are jointly smooth in the time and the base point.
* {forward}`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology`,
  {forward}`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology_iff`: a
  family of block structures is continuous for the $`C^{\infty}` topology exactly when its vertical
  structures are continuous for the compact derivative topology of sections.
* {forward}`TauCeti.SmoothMappingTorus.eq_blockSection_iff`,
  {forward}`TauCeti.SmoothMappingTorus.blockSection_comp_self`: the characterization of the block
  section, and $`S_X^2 = -1` when $`S^2 = -1`.
* {forward}`TauCeti.SmoothMappingTorus.exists_eq_blockSection_iff`: the block sections are exactly
  the sections sending $`\partial_s` to $`T` and $`T` to $`-\partial_s` and preserving $`V`.
* {forward}`TauCeti.SmoothMappingTorus.blockSection_apply_inj`: two block sections agree at a point
  exactly when their vertical parts do.
* {forward}`TauCeti.SmoothMappingTorus.isClosedEmbedding_blockSection_frameTopology`: for every
  $`n \le \infty`, $`S \mapsto S_X` is a closed embedding for the compact derivative topologies of
  $`C^n` sections.
* {forward}`TauCeti.SmoothMappingTorus.continuous_blockContMDiffAlmostComplexStructure_frameTopology_iff`:
  a family of block $`C^n` structures is continuous for the $`C^n` topology exactly when its
  vertical sections are continuous for the compact derivative topology.
* {forward (full := TauCeti.SmoothMappingTorus.continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology)}`continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology`,
  {forward}`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_cayleyPath_frameTopology`:
  the block $`C^n`, respectively smooth, structures along a Cayley path form a continuous path for
  the $`C^n`, respectively $`C^{\infty}`, topology.

## Implementation notes

The fibre and vector bundle structures of $`V` come from its smooth distribution structure, which
chooses local frames. They are declared once, as the local instances
{forward}`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace` and
{forward}`TauCeti.SmoothMappingTorus.instVectorBundleSuspensionVerticalSubspace`. These are
definitionally the structures in the statement of
{name (full := TauCeti.SmoothMappingTorus.exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff)}`exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff`.
For the topologies on sections, the smooth vector bundle structure of $`V` is the local instance
{forward}`TauCeti.SmoothMappingTorus.instContMDiffVectorBundleSuspensionVerticalSubspace`.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  $`\mathbb{R} \times Y_{\varphi}`).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 2.6 (compatible complex structures on symplectic vector bundles).
-/

public noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

section Splitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The horizontal frame and coframe -/

variable (φ) in
/-- The circle field $`\partial_s` of $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`.
-/
private def circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  Manifold.prodVectorField (AddCircle.timeVectorField 1) (fun _ ↦ 0) q

variable (φ) in
/-- The suspension field $`T` of the mapping torus factor of $`X_{\varphi}`. -/
private def suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  Manifold.prodVectorField (fun _ ↦ 0) (timeVectorField φ) q

private theorem tangentSpaceProdEquiv_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    Manifold.tangentSpaceProdEquiv q (circleField φ q) = ((1 : ℝ), 0) := by
  rw [circleField, Manifold.tangentSpaceProdEquiv_prodVectorField,
    AddCircle.timeVectorField_apply]
  -- The zero of `T_{q.2} Y_φ` is the zero of its model space.
  rfl

private theorem tangentSpaceProdEquiv_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    Manifold.tangentSpaceProdEquiv q (suspensionField φ q) = ((0 : ℝ), timeVectorField φ q.2) := by
  rw [suspensionField, Manifold.tangentSpaceProdEquiv_prodVectorField]
  -- The zero of `T_{q.1} (ℝ / ℤ)` is the real number `0`.
  rfl

private theorem circleField_eq (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleField φ q = (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) :=
  (Manifold.tangentSpaceProdEquiv q).eq_symm_apply.2 (tangentSpaceProdEquiv_circleField q)

private theorem suspensionField_eq (q : UnitAddCircle × SmoothMappingTorus φ) :
    suspensionField φ q =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) :=
  (Manifold.tangentSpaceProdEquiv q).eq_symm_apply.2 (tangentSpaceProdEquiv_suspensionField q)

variable [IsManifold I ∞ M]

variable (φ) in
/-- The circle covector $`ds` of $`X_{\varphi}`. -/
private def circleCovector (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) q

variable (φ) in
/-- The time covector $`dt` of $`X_{\varphi}`, pulled back from the mapping torus factor. -/
private def timeCovector (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) q

private theorem circleCovector_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    circleCovector φ q ξ = (Manifold.tangentSpaceProdEquiv q ξ).1 := by
  rw [circleCovector, SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_fst_apply,
    AddCircle.timeForm_apply]

private theorem timeCovector_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    timeCovector φ q ξ =
      mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2 (Manifold.tangentSpaceProdEquiv q ξ).2 := by
  rw [timeCovector, SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_snd_apply,
    timeForm_apply]

private theorem contMDiff_circleField :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun q ↦ (⟨q, circleField φ q⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
  (AddCircle.contMDiff_totalSpaceMk_tangentSpaceProdEquiv_symm_one_zero 1).congr fun q ↦ by
    rw [circleField_eq]

private theorem contMDiff_suspensionField :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun q ↦ (⟨q, suspensionField φ q⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
  Manifold.contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) (contMDiff_timeVectorField φ)

private theorem contMDiff_circleCovector :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) q (circleCovector φ q)) :=
  (SmoothForm.degreeOneEquiv
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))).contMDiff

private theorem contMDiff_timeCovector :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) q (timeCovector φ q)) :=
  (SmoothForm.degreeOneEquiv
    (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))).contMDiff

private theorem circleCovector_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleCovector φ q (circleField φ q) = 1 := by
  rw [circleCovector_apply, tangentSpaceProdEquiv_circleField]

private theorem timeCovector_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    timeCovector φ q (circleField φ q) = 0 := by
  rw [timeCovector_apply, tangentSpaceProdEquiv_circleField]
  exact map_zero _

private theorem circleCovector_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleCovector φ q (suspensionField φ q) = 0 := by
  rw [circleCovector_apply, tangentSpaceProdEquiv_suspensionField]

private theorem timeCovector_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    timeCovector φ q (suspensionField φ q) = 1 := by
  rw [timeCovector_apply, tangentSpaceProdEquiv_suspensionField, mfderiv_proj_timeVectorField]

private theorem circleCovector_eq_zero {q : UnitAddCircle × SmoothMappingTorus φ}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    circleCovector φ q ξ = 0 := by
  rw [circleCovector_apply]
  exact (mem_suspensionVerticalSubspace_iff.1 hξ).1

private theorem timeCovector_eq_zero {q : UnitAddCircle × SmoothMappingTorus φ}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    timeCovector φ q ξ = 0 := by
  rw [timeCovector_apply]
  exact (mem_suspensionVerticalSubspace_iff.1 hξ).2

/-! ### The vertical projection -/

variable (φ) in
/-- The projection $`\xi \mapsto \xi - ds(\xi) \partial_s - dt(\xi) T` of $`T X_{\varphi}` onto the
vertical space along the horizontal plane, as an endomorphism of the tangent space. -/
private def verticalProj (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  ContinuousLinearMap.id ℝ _ - (circleCovector φ q).smulRight (circleField φ q) -
    (timeCovector φ q).smulRight (suspensionField φ q)

private theorem verticalProj_add_smul_add_smul (q : UnitAddCircle × SmoothMappingTorus φ)
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q)
    (a b : ℝ) :
    verticalProj φ q (v + a • circleField φ q + b • suspensionField φ q) = v := by
  simp only [verticalProj, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, circleCovector_eq_zero hv,
    timeCovector_eq_zero hv, circleCovector_circleField, circleCovector_suspensionField,
    timeCovector_circleField, timeCovector_suspensionField]
  module

private theorem verticalProj_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    verticalProj φ q ξ ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  rwa [← circleField_eq, ← suspensionField_eq, verticalProj_add_smul_add_smul q hv]

/-- The vertical projection is the identity on the vertical bundle. -/
private theorem verticalProj_of_mem {q : UnitAddCircle × SmoothMappingTorus φ}
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q) :
    verticalProj φ q v = v := by
  simpa using verticalProj_add_smul_add_smul q hv 0 0

private theorem contMDiff_verticalProj :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        q (verticalProj φ q)) :=
  (contMDiff_id_endomorphism.sub_section
    fun q ↦ (contMDiff_circleCovector q).clm_bundle_smulRight (contMDiff_circleField q)).sub_section
    fun q ↦ (contMDiff_timeCovector q).clm_bundle_smulRight (contMDiff_suspensionField q)

/-! ### The block endomorphism -/

section Endomorphism

variable (q : UnitAddCircle × SmoothMappingTorus φ)
  (A : suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)

/-- The endomorphism $`\xi \mapsto A \xi_V + ds(\xi) T - dt(\xi) \partial_s` of $`T_q X_{\varphi}`.
-/
private def blockEndomorphism :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  (suspensionVerticalSubspace φ q).subtypeL ∘L A ∘L
      (verticalProj φ q).codRestrict _ (verticalProj_mem q) +
    (circleCovector φ q).smulRight (suspensionField φ q) -
    (timeCovector φ q).smulRight (circleField φ q)

private theorem blockEndomorphism_apply (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    blockEndomorphism q A ξ =
      (A ⟨verticalProj φ q ξ, verticalProj_mem q ξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) +
        circleCovector φ q ξ • suspensionField φ q - timeCovector φ q ξ • circleField φ q := by
  have hP : (verticalProj φ q).codRestrict _ (verticalProj_mem q) ξ =
      ⟨verticalProj φ q ξ, verticalProj_mem q ξ⟩ :=
    Subtype.ext (ContinuousLinearMap.coe_codRestrict_apply _ _ _ ξ)
  simp only [blockEndomorphism, add_apply, sub_apply, ContinuousLinearMap.comp_apply, hP,
    Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply]

private theorem blockEndomorphism_add_smul_add_smul
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q)
    (a b : ℝ) :
    blockEndomorphism q A (v + a • circleField φ q + b • suspensionField φ q) =
      (A ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q := by
  rw [blockEndomorphism_apply]
  simp only [verticalProj_add_smul_add_smul q hv, map_add, map_smul, circleCovector_eq_zero hv,
    timeCovector_eq_zero hv, circleCovector_circleField, circleCovector_suspensionField,
    timeCovector_circleField, timeCovector_suspensionField]
  module

/-- Taking the vertical block recovers the original endomorphism of the vertical space. -/
private theorem verticalBlock_blockEndomorphism :
    (verticalProj φ q).codRestrict _ (verticalProj_mem q) ∘L blockEndomorphism q A ∘L
      (suspensionVerticalSubspace φ q).subtypeL = A := by
  refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
  have hv : blockEndomorphism q A v = (A v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
    simpa only [neg_zero, zero_smul, add_zero] using
      blockEndomorphism_add_smul_add_smul q A v.property 0 0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_codRestrict_apply,
    Submodule.subtypeL_apply, hv, verticalProj_of_mem (A v).property]

private theorem blockEndomorphism_comp_self (hA : A.comp A = -ContinuousLinearMap.id ℝ _) :
    (blockEndomorphism q A).comp (blockEndomorphism q A) = -ContinuousLinearMap.id ℝ _ := by
  ext1 ξ
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  rw [← circleField_eq, ← suspensionField_eq]
  have hAA : (A (A ⟨v, hv⟩) : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) = -v := by
    rw [← ContinuousLinearMap.comp_apply, hA]
    simp
  rw [ContinuousLinearMap.comp_apply, blockEndomorphism_add_smul_add_smul q A hv,
    blockEndomorphism_add_smul_add_smul q A (A ⟨v, hv⟩).property, hAA]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  module

end Endomorphism

end Splitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The vertical bundle structure -/

variable (φ) in
/-- The vertical bundle $`V` of $`X_{\varphi}` as a fibre bundle with fibre $`\mathbb{R}^{\dim M}`,
through its smooth distribution structure ({name}`TauCeti.IsContMDiffDistribution.fiberBundle`). It
chooses local frames, so it is only a local instance, fixed once for the statements of this file. -/
local instance instFiberBundleSuspensionVerticalSubspace :
    FiberBundle (Fin (finrank ℝ E) → ℝ)
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).fiberBundle

variable (φ) in
/-- The vertical bundle $`V` of $`X_{\varphi}` is a vector bundle for
{name}`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace`. -/
local instance instVectorBundleSuspensionVerticalSubspace :
    VectorBundle ℝ (Fin (finrank ℝ E) → ℝ)
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).vectorBundle

variable (φ) in
/-- $`X_{\varphi}` is a $`C^{\infty + 1}` manifold, the smoothness that the smooth distribution API
asks of the base for the $`C^{\infty}` vertical bundle $`V`. -/
local instance instIsManifoldTopAddOne :
    IsManifold (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((∞ : WithTop ℕ∞) + 1)
      (UnitAddCircle × SmoothMappingTorus φ) :=
  .of_le (n := ∞) (by simp)

/-- The vertical projection $`T X_{\varphi} \to V` along the horizontal plane, as a smooth section
of the bundle of linear maps from the tangent bundle to $`V`. -/
private theorem contMDiff_verticalProj_codRestrict :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] suspensionVerticalSubspace φ q)
        q ((verticalProj φ q).codRestrict _ (verticalProj_mem q))) := by
  have hD := isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)
  have hP := (contMDiff_hom_bundle_iff (verticalProj φ)).1 contMDiff_verticalProj
  exact (contMDiff_hom_bundle_iff _).2 fun p ↦
    hD.contMDiffAt_totalSpace_mk (hP p) fun p ↦ verticalProj_mem _ _

/-- The inclusion $`\iota_V : V \to T X_{\varphi}` of the vertical bundle, as a smooth section of
the bundle of linear maps from $`V` to the tangent bundle. -/
private theorem contMDiff_subtypeL_suspensionVerticalSubspace :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          suspensionVerticalSubspace φ q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        q (suspensionVerticalSubspace φ q).subtypeL) := by
  simpa only [IsContMDiffDistribution.inclusionHom_apply] using
    (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).inclusionHom.contMDiff

/-! ### Extending and restricting endomorphisms on total spaces -/

/-- The block endomorphism $`A \mapsto A_X` of the fibres is a smooth map from the total space of
the endomorphism bundle of $`V` to that of the tangent endomorphism bundle of $`X_{\varphi}`. -/
private theorem contMDiff_totalSpace_blockEndomorphism :
    ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun p : TotalSpace ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) ↦
        (⟨p.proj, blockEndomorphism p.proj p.snd⟩ :
          TotalSpace ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
            (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q))) := by
  unfold blockEndomorphism
  refine ContMDiff.sub_sectionAlong (ContMDiff.add_sectionAlong ?_ ?_) ?_
  · -- Compose the projection to the vertical bundle, the given endomorphism and the inclusion.
    refine ContMDiff.clm_bundle_comp (V₂ := fun q ↦ suspensionVerticalSubspace φ q)
      ((contMDiff_subtypeL_suspensionVerticalSubspace (φ := φ)).comp (Bundle.contMDiff_proj _)) ?_
    exact ContMDiff.clm_bundle_comp (V₂ := fun q ↦ suspensionVerticalSubspace φ q)
      contMDiff_id ((contMDiff_verticalProj_codRestrict (φ := φ)).comp (Bundle.contMDiff_proj _))
  · exact fun p ↦ ContMDiffAt.clm_bundle_smulRight
      (contMDiff_circleCovector.comp (Bundle.contMDiff_proj _) p)
      (contMDiff_suspensionField.comp (Bundle.contMDiff_proj _) p)
  · exact fun p ↦ ContMDiffAt.clm_bundle_smulRight
      (contMDiff_timeCovector.comp (Bundle.contMDiff_proj _) p)
      (contMDiff_circleField.comp (Bundle.contMDiff_proj _) p)

/-- The vertical block $`B \mapsto \pi_V \circ B \circ \iota_V` of the fibres is a smooth map from
the total space of the tangent endomorphism bundle of $`X_{\varphi}` to that of the endomorphism
bundle of $`V`. -/
private theorem contMDiff_totalSpace_verticalBlock :
    ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E))))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun p : TotalSpace ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) ↦
        (⟨p.proj, (verticalProj φ p.proj).codRestrict _ (verticalProj_mem p.proj) ∘L p.snd ∘L
            (suspensionVerticalSubspace φ p.proj).subtypeL⟩ :
          TotalSpace ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q))) := by
  refine ContMDiff.clm_bundle_comp (F₂ := ℝ × (ℝ × E))
    (V₁ := fun q ↦ suspensionVerticalSubspace φ q)
    (V₂ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
    (V₃ := fun q ↦ suspensionVerticalSubspace φ q) ?_ ?_
  · exact contMDiff_verticalProj_codRestrict.comp (Bundle.contMDiff_proj _)
  · exact ContMDiff.clm_bundle_comp
      (V₁ := fun q ↦ suspensionVerticalSubspace φ q)
      (V₂ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      (V₃ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      contMDiff_id (contMDiff_subtypeL_suspensionVerticalSubspace.comp (Bundle.contMDiff_proj _))

/-! ### Block sections and their vertical restriction -/

section Sections

variable {n : ℕ∞}

variable (φ) in
/-- *The block section of a $`C^n` section of $`\operatorname{End}(V)`.* For a $`C^n` section
{lean}`S` of the endomorphism bundle of the vertical bundle $`V` of $`X_{\varphi}`, $`n \le \infty`,
this is the $`C^n` section $`q \mapsto S_X q` of the tangent endomorphism bundle of $`X_{\varphi}`
with

$`S_X(q)(v + a \partial_s + b T) = S(q)(v) - b \partial_s + a T`,  $`v \in V`.

When {lean}`S` is a complex structure on $`V`, its block section squares to $`-1`
({forward}`TauCeti.SmoothMappingTorus.blockSection_comp_self`); it is then the endomorphism section
of the block $`C^n` almost complex structure
({forward}`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`) on $`X_{\varphi}`. -/
def blockSection
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) :
    Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯ :=
  ContMDiffSection.map (fun q A ↦ blockEndomorphism q A)
    (contMDiff_totalSpace_blockEndomorphism.of_le (WithTop.coe_le_coe.2 le_top)) S

section BlockSection

variable (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
  (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
  fun q : UnitAddCircle × SmoothMappingTorus φ ↦
    suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
  (q : UnitAddCircle × SmoothMappingTorus φ)

/-- The block section at {lean}`q` is the block endomorphism of {lean}`S q`. -/
private theorem blockSection_apply : blockSection φ S q = blockEndomorphism q (S q) :=
  ContMDiffSection.map_apply _ _ S q

/-- The block section in the splitting $`\xi = v + a \partial_s + b T` of a tangent vector. -/
private theorem blockSection_add_smul_add_smul {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (a b : ℝ) :
    blockSection φ S q (v + a • circleField φ q + b • suspensionField φ q) =
      (S q ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q := by
  rw [blockSection_apply]
  exact blockEndomorphism_add_smul_add_smul q (S q) hv a b

/-- On the horizontal plane every block section is the same quarter turn. -/
private theorem blockSection_horizontal (a b : ℝ) :
    blockSection φ S q (a • circleField φ q + b • suspensionField φ q) =
      (-b) • circleField φ q + a • suspensionField φ q := by
  have h := blockSection_add_smul_add_smul S q (suspensionVerticalSubspace φ q).zero_mem a b
  rw [(Submodule.mk_eq_zero _ _).2 rfl, map_zero, Submodule.coe_zero, zero_add, zero_add] at h
  exact h

/-- *The block section acts as {lean}`S` on the vertical bundle.* -/
@[simp]
theorem blockSection_apply_of_mem {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockSection φ S q ξ = (S q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  simpa using blockSection_add_smul_add_smul S q hξ 0 0

/-- *The block section sends $`\partial_s` to the suspension vector field $`T`.* Both are written in
the product splitting
$`T_q X_{\varphi} = T_{q_1} (\mathbb{R} / \mathbb{Z}) \times T_{q_2} Y_{\varphi}`, the simp normal
form of tangent vectors of $`X_{\varphi}`. -/
@[simp]
theorem blockSection_apply_one_zero :
    blockSection φ S q
        (((1 : ℝ), 0) : TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) =
      (((0 : ℝ), timeVectorField φ q.2) :
        TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) := by
  have h := blockSection_horizontal S q 1 0
  simp only [neg_zero, zero_smul, one_smul, add_zero, zero_add] at h
  simp only [circleField_eq, suspensionField_eq, Manifold.tangentSpaceProdEquiv_symm_apply] at h
  exact h

/-- *The block section sends the suspension vector field $`T` to $`-\partial_s`.* Both are written
in the product splitting
$`T_q X_{\varphi} = T_{q_1} (\mathbb{R} / \mathbb{Z}) \times T_{q_2} Y_{\varphi}`, the simp normal
form of tangent vectors of $`X_{\varphi}`. -/
@[simp]
theorem blockSection_apply_zero_timeVectorField :
    blockSection φ S q
        (((0 : ℝ), timeVectorField φ q.2) :
          TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) =
      -(((1 : ℝ), 0) : TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) := by
  have h := blockSection_horizontal S q 0 1
  simp only [neg_smul, zero_smul, one_smul, add_zero, zero_add] at h
  simp only [circleField_eq, suspensionField_eq, Manifold.tangentSpaceProdEquiv_symm_apply] at h
  exact h

/-- The block section preserves the vertical bundle. -/
theorem blockSection_apply_mem {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockSection φ S q ξ ∈ suspensionVerticalSubspace φ q := by
  rw [blockSection_apply_of_mem S q hξ]
  exact (S q ⟨ξ, hξ⟩).property

/-- *The block section at a point is determined by {lean}`S` at that point.* Two $`C^n` sections of
$`\operatorname{End}(V)` have the same block section at {lean}`q` exactly when they agree at
{lean}`q`. -/
@[simp]
theorem blockSection_apply_inj
    {S' : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯} :
    blockSection φ S q = blockSection φ S' q ↔ S q = S' q := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_, fun h ↦ by
    rw [blockSection_apply, blockSection_apply, h]⟩
  have hv := ContinuousLinearMap.ext_iff.1 h v
  rwa [blockSection_apply_of_mem S q v.property, blockSection_apply_of_mem S' q v.property] at hv

/-- *The block section is determined by {lean}`S`.* A $`C^n` section of the tangent endomorphism
bundle of $`X_{\varphi}` is the block section of {lean}`S` exactly when it sends $`\partial_s` to
the suspension vector field $`T`, sends $`T` to $`-\partial_s`, and acts as {lean}`S` on the
vertical bundle. -/
theorem eq_blockSection_iff
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    B = blockSection φ S ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
          -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (hξ : ξ ∈ suspensionVerticalSubspace φ q),
        B q ξ = (S q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  have hs' (q : UnitAddCircle × SmoothMappingTorus φ) :
      blockSection φ S q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
    simp only [Manifold.tangentSpaceProdEquiv_symm_apply]
    exact blockSection_apply_one_zero S q
  have hT' (q : UnitAddCircle × SmoothMappingTorus φ) :
      blockSection φ S q
          ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
        -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) := by
    simp only [Manifold.tangentSpaceProdEquiv_symm_apply]
    exact blockSection_apply_zero_timeVectorField S q
  constructor
  · rintro rfl
    exact ⟨hs', hT', fun q _ hξ ↦ blockSection_apply_of_mem S q hξ⟩
  · rintro ⟨hs, hT, hV⟩
    refine ContMDiffSection.ext fun q ↦ ContinuousLinearMap.ext fun ξ ↦ ?_
    obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
    simp only [map_add, map_smul, hs, hT, hs', hT', hV q v hv, blockSection_apply_of_mem S q hv]

/-- *The block section of a complex structure squares to $`-1`.* If {lean}`S q` is a complex
structure on the vertical space at {lean}`q`, then so is the block section on the tangent space. -/
theorem blockSection_comp_self (hS : (S q).comp (S q) = -ContinuousLinearMap.id ℝ _) :
    (blockSection φ S q).comp (blockSection φ S q) = -ContinuousLinearMap.id ℝ _ := by
  rw [blockSection_apply]
  exact blockEndomorphism_comp_self q (S q) hS

end BlockSection

variable (φ) in
/-- The vertical block $`B \mapsto \pi_V \circ B \circ \iota_V` of $`C^n` sections of the tangent
endomorphism bundle, a left inverse of {name}`blockSection`. -/
private def verticalBlockSection
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯ :=
  ContMDiffSection.map (fun q B ↦ (verticalProj φ q).codRestrict _ (verticalProj_mem q) ∘L B ∘L
      (suspensionVerticalSubspace φ q).subtypeL)
    (contMDiff_totalSpace_verticalBlock.of_le (WithTop.coe_le_coe.2 le_top)) B

/-- The vertical block of {lean}`B` at a vertical vector is the vertical projection of its image. -/
private theorem verticalBlockSection_apply_coe
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯)
    (q : UnitAddCircle × SmoothMappingTorus φ) (v : suspensionVerticalSubspace φ q) :
    (verticalBlockSection φ B q v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) =
      verticalProj φ q (B q v) := by
  simp only [verticalBlockSection, ContMDiffSection.map_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_codRestrict_apply, Submodule.subtypeL_apply]

/-- The vertical block of the block section of {lean}`S` is {lean}`S`. -/
private theorem verticalBlockSection_blockSection
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) :
    verticalBlockSection φ (blockSection φ S) = S :=
  ContMDiffSection.ext fun q ↦ by
    simp only [verticalBlockSection, ContMDiffSection.map_apply, blockSection_apply,
      verticalBlock_blockEndomorphism]

/-- *The block sections are the sections of block form.* A $`C^n` section {lean}`B` of the tangent
endomorphism bundle of $`X_{\varphi}` is the block section of a $`C^n` section of the endomorphism
bundle of $`V` exactly when it sends $`\partial_s` to the suspension vector field $`T`, sends $`T`
to $`-\partial_s` and preserves the vertical bundle. -/
theorem exists_eq_blockSection_iff
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    (∃ S, B = blockSection φ S) ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
          -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
        ξ ∈ suspensionVerticalSubspace φ q → B q ξ ∈ suspensionVerticalSubspace φ q := by
  refine ⟨?_, fun ⟨hs, hT, hV⟩ ↦ ⟨verticalBlockSection φ B, (eq_blockSection_iff _ B).2
    ⟨hs, hT, fun q ξ hξ ↦ ?_⟩⟩⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨hs, hT, -⟩ := (eq_blockSection_iff S _).1 rfl
    exact ⟨hs, hT, fun q _ hξ ↦ blockSection_apply_mem S q hξ⟩
  · -- The vertical block of `B` at a vertical vector is the vertical projection of its image,
    -- which is that image since `B` preserves `V`.
    rw [verticalBlockSection_apply_coe]
    exact (verticalProj_of_mem (hV q ξ hξ)).symm

variable (φ) in
/-- *The block $`C^n` almost complex structure of a $`C^n` complex structure on $`V`.* For a complex
structure {lean}`J` on the vertical bundle $`V` of $`X_{\varphi}` given by a $`C^n` section
{lean}`S` of its endomorphism bundle, $`n \le \infty`, this is the $`C^n` almost complex structure
on $`X_{\varphi}` whose endomorphism section is the block section $`S_X`: it acts as {lean}`J` on
$`V`, sends $`\partial_s` to the suspension vector field $`T` and $`T` to $`-\partial_s`. -/
def blockContMDiffAlmostComplexStructure
    (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
    (hS : ∀ q, S q = J q) :
    ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ) where
  toEndomorphism := blockSection φ S
  square_neg q := blockSection_comp_self S q (by rw [hS q]; exact J.comp_self q)

/-- The endomorphism section of the block $`C^n` almost complex structure is the block section. -/
@[simp]
theorem blockContMDiffAlmostComplexStructure_toEndomorphism
    (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
    (hS : ∀ q, S q = J q) :
    (blockContMDiffAlmostComplexStructure φ J S hS).toEndomorphism = blockSection φ S :=
  (rfl)

end Sections

/-! ### The block almost complex structure -/

variable {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

section Block

variable (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
  (hJ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J q)))

variable (φ) in
/-- *The block almost complex structure of a complex structure on the vertical bundle.* For a
complex structure {lean}`J` on the vertical bundle $`V` of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` which is a smooth section of its
endomorphism bundle, this is the smooth almost complex structure
$`v + a \partial_s + b T \mapsto J(v) - b \partial_s + a T` on $`X_{\varphi}`, $`v \in V`: it acts
as {lean}`J` on $`V`, sends $`\partial_s` to the suspension vector field $`T` and $`T` to
$`-\partial_s`. It is the block $`C^{\infty}` almost complex structure
{name}`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`, as a smooth structure. -/
def blockAlmostComplexStructure :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ) :=
  (blockContMDiffAlmostComplexStructure φ (n := ⊤) J ⟨fun q ↦ J q, hJ⟩ fun _ ↦ rfl).toSmooth

/-- *The block almost complex structure is the block section.* For a smooth complex structure
{lean}`J` on the vertical bundle, given by the smooth section {lean}`S` of its endomorphism bundle,
the endomorphism section of the block almost complex structure of {lean}`J` is the block section of
{lean}`S`. -/
theorem blockAlmostComplexStructure_toEndomorphism
    {S : Cₛ^∞⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ q, S q = J q) :
    (blockAlmostComplexStructure φ J hJ).toEndomorphism = blockSection φ S := by
  rw [blockAlmostComplexStructure, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism,
    blockContMDiffAlmostComplexStructure_toEndomorphism]
  exact congrArg (blockSection φ) (ContMDiffSection.ext fun q ↦ (hS q).symm)

/-- The block structure acts as the block section of {lean}`J`. -/
private theorem blockAlmostComplexStructure_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    blockAlmostComplexStructure φ J hJ q ξ = blockSection φ ⟨fun q ↦ J q, hJ⟩ q ξ :=
  congrArg (fun B ↦ B q ξ) (blockAlmostComplexStructure_toEndomorphism J hJ fun _ ↦ rfl)

/-- The endomorphism section of the block structure is the block endomorphism of {lean}`J`. -/
private theorem blockAlmostComplexStructure_toEndomorphism_apply
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    (blockAlmostComplexStructure φ J hJ).toEndomorphism q = blockEndomorphism q (J q) := by
  rw [blockAlmostComplexStructure_toEndomorphism J hJ (S := ⟨fun q ↦ J q, hJ⟩) fun _ ↦ rfl]
  exact blockSection_apply _ q

/-- The block structure in the splitting $`\xi = v + a \partial_s + b T` of a tangent vector. -/
private theorem blockAlmostComplexStructure_add_smul_add_smul
    (q : UnitAddCircle × SmoothMappingTorus φ) {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (a b : ℝ) :
    blockAlmostComplexStructure φ J hJ q (v + a • circleField φ q + b • suspensionField φ q) =
      (J q ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q :=
  (blockAlmostComplexStructure_apply J hJ q _).trans (blockSection_add_smul_add_smul _ q hv a b)

/-- *The block structure acts as {lean}`J` on the vertical bundle.* -/
theorem blockAlmostComplexStructure_apply_of_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockAlmostComplexStructure φ J hJ q ξ =
      (J q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  (blockAlmostComplexStructure_apply J hJ q ξ).trans (blockSection_apply_of_mem _ q hξ)

/-- *The block structure sends $`\partial_s` to the suspension vector field $`T`.* -/
theorem blockAlmostComplexStructure_apply_symm_one_zero
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    blockAlmostComplexStructure φ J hJ q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
  rw [blockAlmostComplexStructure_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
    Manifold.tangentSpaceProdEquiv_symm_apply]
  exact blockSection_apply_one_zero _ q

/-- The block structure preserves the vertical bundle. -/
theorem blockAlmostComplexStructure_apply_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockAlmostComplexStructure φ J hJ q ξ ∈ suspensionVerticalSubspace φ q := by
  rw [blockAlmostComplexStructure_apply]
  exact blockSection_apply_mem _ q hξ

/-- *The block structure is determined by {lean}`J`.* A smooth almost complex structure on
$`X_{\varphi}` is the block structure of {lean}`J` exactly when it sends $`\partial_s` to the
suspension vector field $`T` and acts as {lean}`J` on the vertical bundle. -/
theorem eq_blockAlmostComplexStructure_iff
    (J' : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)) :
    J' = blockAlmostComplexStructure φ J hJ ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        J' q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (hξ : ξ ∈ suspensionVerticalSubspace φ q),
        J' q ξ = (J q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  rw [← SmoothAlmostComplexStructure.toEndomorphism_injective.eq_iff,
    blockAlmostComplexStructure_toEndomorphism J hJ (S := ⟨fun q ↦ J q, hJ⟩) fun _ ↦ rfl,
    eq_blockSection_iff]
  -- An almost complex structure with `J' ∂_s = T` sends `T` to `-∂_s`.
  exact ⟨fun ⟨hs, _, hV⟩ ↦ ⟨hs, hV⟩,
    fun ⟨hs, hV⟩ ↦ ⟨hs, fun q ↦ apply_symm_zero_timeVectorField (hs q), hV⟩⟩

/-- *Compatibility of the block structure.* For a nondegenerate {lean}`σ`, the block structure of
{lean}`J` is compatible with $`\Omega = ds \land dt + \sigma_v` exactly when {lean}`J` is
compatible, on every fibre of the vertical bundle, with the restriction of $`\omega_v`, the fiber
form pulled back to $`X_{\varphi}`. -/
theorem compatible_suspensionForm_blockAlmostComplexStructure_iff (hσn : σ.IsNondegenerate) :
    (suspensionForm φ σ hσ).Compatible (blockAlmostComplexStructure φ J hJ) ↔
      ∀ q, (SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
          (J.almostComplexStructureAt q) := by
  simp only [SymplecticForm.compatible_iff, SymplecticForm.invariant_iff, SymplecticForm.Tames,
    SmoothTwoForm.restrictSymplecticForm_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  constructor
  · -- Restrict the invariance and tameness of `Ω` to vertical vectors.
    rintro ⟨hinv, htame⟩ q
    refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
    · have h := SmoothTwoForm.invariant_iff.1 hinv q v w
      rwa [blockAlmostComplexStructure_apply_of_mem J hJ q v.property,
        blockAlmostComplexStructure_apply_of_mem J hJ q w.property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace (J q v).property (J q w).property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property w.property] at h
    · have h := SmoothTwoForm.tames_iff.1 htame q v (by simpa using hv)
      rwa [blockAlmostComplexStructure_apply_of_mem J hJ q v.property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property (J q v).property] at h
  · -- In the splitting `ξ = v + a ∂_s + b T`, `Ω(ξ, J ξ) = a² + b² + ω_v(v, J v)`.
    intro h
    refine ⟨SmoothTwoForm.invariant_iff.2 fun q ξ η ↦ ?_,
      SmoothTwoForm.tames_iff.2 fun q ξ hξ ↦ ?_⟩
    · obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
      obtain ⟨w, hw, c, d, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q η
      rw [← circleField_eq, ← suspensionField_eq,
        blockAlmostComplexStructure_add_smul_add_smul J hJ q hv,
        blockAlmostComplexStructure_add_smul_add_smul J hJ q hw, circleField_eq, suspensionField_eq,
        eval₂_suspensionForm_add_smul_add_smul q (J q ⟨v, hv⟩).property (J q ⟨w, hw⟩).property,
        eval₂_suspensionForm_add_smul_add_smul q hv hw, (h q).1 ⟨v, hv⟩ ⟨w, hw⟩]
      ring
    · exact eval₂_suspensionForm_apply_pos (blockAlmostComplexStructure_apply_symm_one_zero J hJ q)
        (fun _ hv ↦ blockAlmostComplexStructure_apply_mem J hJ q hv)
        (fun v hv hv0 ↦ by
          rw [blockAlmostComplexStructure_apply_of_mem J hJ q hv]
          exact (h q).2 ⟨v, hv⟩ (by simpa using hv0)) hξ

end Block

/-- *Compatible block structures exist.* For a diffeomorphism {lean}`φ` of a σ-compact manifold
preserving a nondegenerate two-form {lean}`σ`, the space
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` carries a smooth almost complex
structure compatible with $`\Omega = ds \land dt + \sigma_v` which sends $`\partial_s` to the
suspension vector field $`T` and preserves the vertical bundle: the block structure of a compatible
complex structure on the vertical bundle. -/
theorem exists_compatible_suspensionForm [SigmaCompactSpace M] (hσn : σ.IsNondegenerate) :
    ∃ J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ),
      (suspensionForm φ σ hσ).Compatible J ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
        ξ ∈ suspensionVerticalSubspace φ q → J q ξ ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨J, hc, hJ⟩ :=
    exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff (φ := φ)
      (hσ := hσ) hσn
  exact ⟨blockAlmostComplexStructure φ J hJ,
    (compatible_suspensionForm_blockAlmostComplexStructure_iff J hJ hσn).2 hc,
    blockAlmostComplexStructure_apply_symm_one_zero J hJ,
    fun q _ hξ ↦ blockAlmostComplexStructure_apply_mem J hJ q hξ⟩

/-! ### Smooth families of block structures -/

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

variable {J : P → Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
  (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}

/-- *Block structures depend smoothly on the vertical structure.* Let $`J(p)` be complex structures
on the vertical bundle $`V` of $`X_{\varphi}` depending smoothly on a parameter $`p` in a manifold
{lean}`P`, in the sense that $`(p, q) \mapsto J p q` is a smooth section of the endomorphism bundle
of $`V` along the projection $`P \times X_{\varphi} \to X_{\varphi}`. Then the block structures of
the $`J(p)` form a smooth section $`(p, q) \mapsto (J_X p)_q` of the tangent endomorphism bundle of
$`X_{\varphi}` along the same projection. -/
theorem contMDiff_blockAlmostComplexStructure_family
    (hJ : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) r.2
            (J r.1 r.2))) :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
          r.2 ((blockAlmostComplexStructure φ (J r.1)
            (hJ.comp (contMDiff_const.prodMk contMDiff_id))).toEndomorphism r.2)) := by
  simp only [blockAlmostComplexStructure_toEndomorphism_apply]
  exact contMDiff_totalSpace_blockEndomorphism.comp hJ

/-- *A family of block structures is smooth exactly when its vertical structures are.* For complex
structures $`J(p)` on the vertical bundle $`V` of $`X_{\varphi}`, each a smooth section of the
endomorphism bundle of $`V`, the block structures $`(p, q) \mapsto (J_X p)_q` form a smooth section
of the tangent endomorphism bundle of $`X_{\varphi}` along the projection
$`P \times X_{\varphi} \to X_{\varphi}` if and only if $`(p, q) \mapsto J p q` is a smooth section
of the endomorphism bundle of $`V` along it. -/
theorem contMDiff_blockAlmostComplexStructure_family_iff
    (hJ : ∀ p, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
          (J p q))) :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
            (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
            r.2 ((blockAlmostComplexStructure φ (J r.1) (hJ r.1)).toEndomorphism r.2)) ↔
      ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) r.2
            (J r.1 r.2)) := by
  refine ⟨fun hB ↦ ?_, contMDiff_blockAlmostComplexStructure_family⟩
  -- Restrict the smooth family back to the vertical bundle.
  refine (contMDiff_totalSpace_verticalBlock.comp hB).congr fun p ↦ ?_
  congr 1
  simp only [blockAlmostComplexStructure_toEndomorphism_apply, verticalBlock_blockEndomorphism]

end Family

/-! ### Continuity in the $`C^n` topologies -/

section Topology

variable (φ) in
/-- The vertical bundle $`V` of $`X_{\varphi}` is a smooth vector bundle for
{name}`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace`, so its smooth sections
and those of its endomorphism bundle carry the compact derivative topologies. -/
local instance instContMDiffVectorBundleSuspensionVerticalSubspace :
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)
      (𝓘(ℝ).prod (𝓘(ℝ).prod I)) :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).contMDiffVectorBundle

variable {n : ℕ∞} {ι κ : Type*}
  (e : ι → Trivialization ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (π ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU : ∀ i, (U i : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e i).baseSet)
  (e' : κ → Trivialization ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
    (π ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU' : ∀ j, (U' j : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e' j).baseSet)

/-- *Block sections depend continuously on $`S` in every $`C^n` topology.* For $`n \le \infty`, a
covering frame system of the endomorphism bundle of the vertical bundle $`V` of $`X_{\varphi}` and
any frame system of the tangent endomorphism bundle, the map $`S \mapsto S_X` from $`C^n` sections
of $`\operatorname{End}(V)` to $`C^n` sections of $`\operatorname{End}(T X_{\varphi})` is continuous
for the compact derivative topologies: on compact subsets of the frame domains $`U'(j)`, the
derivatives of order at most {lean}`n` of the frame coefficients of $`S_X` converge uniformly when
those of $`S` do on the domains $`U(i)`. -/
theorem continuous_blockSection_frameTopology (hcover : ∀ q, ∃ i, q ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
    Continuous (blockSection φ (n := n)) :=
  -- At each point `A ↦ A_X` is a fixed fibre map, smooth on total spaces.
  ContMDiffSection.continuous_map_frameTopology _ _ e U hU e' U' hU' hcover

/-- *The block sections form a closed subspace, with the topology of their vertical parts.* For
$`n \le \infty` and covering frame systems of the endomorphism bundles of $`V` and of
$`T X_{\varphi}`, the map $`S \mapsto S_X` is a closed embedding for the compact derivative
topologies of $`C^n` sections. So a family of block sections converges exactly when its vertical
parts do, and a limit of block sections is a block section. -/
theorem isClosedEmbedding_blockSection_frameTopology (hcover : ∀ q, ∃ i, q ∈ U i)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
    Topology.IsClosedEmbedding (blockSection φ (n := n)) := by
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  have := ContMDiffSection.t2Space_frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n)
    e' U' hU' hcover'
  -- Taking vertical blocks is a fibre map smooth on total spaces, and it inverts `S ↦ S_X`.
  exact Function.LeftInverse.isClosedEmbedding verticalBlockSection_blockSection
    (ContMDiffSection.continuous_map_frameTopology _ _ e' U' hU' e U hU hcover')
    (continuous_blockSection_frameTopology e U hU e' U' hU' hcover)

section Families

variable {Λ : Type*} [TopologicalSpace Λ]
  {J : Λ → Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}

/-- *Block $`C^n` structures converge exactly when their vertical parts do.* For $`n \le \infty`,
complex structures $`J(p)` on the vertical bundle $`V` of $`X_{\varphi}` given by $`C^n` sections
$`S(p)` of its endomorphism bundle, and covering frame systems of the endomorphism bundles of $`V`
and of the tangent bundle of $`X_{\varphi}`, the block $`C^n` almost complex structures of the
$`J(p)` depend continuously on $`p` for the $`C^n` topology exactly when the sections $`S(p)` do for
the compact derivative topology. -/
theorem continuous_blockContMDiffAlmostComplexStructure_frameTopology_iff
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j)
    {S : Λ → Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    (Continuous fun p ↦ blockContMDiffAlmostComplexStructure φ (J p) (S p) (hS p)) ↔
      Continuous S := by
  intro _ _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  exact (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').trans
    (isClosedEmbedding_blockSection_frameTopology e U hU e' U' hU' hcover
      hcover').isEmbedding.continuous_iff.symm

variable (hJ : ∀ p, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
      𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
    (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
      (J p q)))
  {S : Λ → Cₛ^∞⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
    (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
    fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}

/-- *Block structures depend continuously on the vertical structure in the $`C^{\infty}` topology.*
Let $`J(p)` be smooth complex structures on the vertical bundle $`V` of $`X_{\varphi}` depending on
a parameter $`p` in a topological space, whose smooth sections $`S(p)` of the endomorphism bundle of
$`V` depend continuously on $`p` for the compact derivative topology of a covering frame system.
Then their block structures $`J_X p` depend continuously on $`p` for the $`C^{\infty}` topology on
smooth almost complex structures on $`X_{\varphi}`, in any frame system of the tangent endomorphism
bundle: on compact subsets of the frame domains $`U'(j)`, all derivatives of the frame coefficients
of $`J_X p` converge uniformly. -/
theorem continuous_blockAlmostComplexStructure_frameTopology
    (hcover : ∀ q, ∃ i, q ∈ U i) (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e U hU
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    Continuous S → Continuous fun p ↦ blockAlmostComplexStructure φ (J p) (hJ p) := by
  intro _ _ hSc
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  rw [funext fun p ↦ blockAlmostComplexStructure_toEndomorphism (J p) (hJ p) (hS p)]
  exact (continuous_blockSection_frameTopology e U hU e' U' hU' hcover).comp hSc

/-- *The vertical structures converge exactly when their block structures do.* For complex
structures $`J(p)` on the vertical bundle $`V` of $`X_{\varphi}` with smooth sections $`S(p)` of its
endomorphism bundle, and covering frame systems of the endomorphism bundles of $`V` and of the
tangent bundle of $`X_{\varphi}`, the block structures $`J_X p` depend continuously on $`p` for the
$`C^{\infty}` topology exactly when the sections $`S(p)` do for the compact derivative topology. -/
theorem continuous_blockAlmostComplexStructure_frameTopology_iff
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j) (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e U hU
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    (Continuous fun p ↦ blockAlmostComplexStructure φ (J p) (hJ p)) ↔ Continuous S := by
  intro _ _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').trans ?_
  rw [funext fun p ↦ blockAlmostComplexStructure_toEndomorphism (J p) (hJ p) (hS p)]
  exact (isClosedEmbedding_blockSection_frameTopology e U hU e' U' hU' hcover
    hcover').isEmbedding.continuous_iff.symm

end Families

section CayleyContinuity

open Bundle.ContinuousComplexStructure

variable {J₀ J₁ : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}
  {hσn : σ.IsNondegenerate}
  (h₀ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
      (J₀.almostComplexStructureAt q))
  (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Tames
      (J₁.almostComplexStructureAt q))

/-- *Block structures along a Cayley path form a continuous path in every $`C^n` topology.* Let
{lean}`J₀` and {lean}`J₁` be complex structures on the vertical bundle $`V` of $`X_{\varphi}`,
{lean}`J₀` compatible with and {lean}`J₁` tamed by $`\omega_v` on every fibre, given by $`C^n`
sections {lean}`S₀` and {lean}`S₁` of the endomorphism bundle of $`V`, $`n \le \infty`. Then the
block $`C^n` almost complex structures of the Cayley path $`J_t` from {lean}`J₀` to {lean}`J₁`,
given by its $`C^n` sections $`S(t)`, depend continuously on the time $`t` for the $`C^n` topology
on $`C^n` almost complex structures on $`X_{\varphi}`, in any frame system of its tangent
endomorphism bundle. -/
theorem continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology
    {S₀ S₁ : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS₀ : ∀ q, S₀ q = J₀ q) (hS₁ : ∀ q, S₁ q = J₁ q)
    {S : ℝ → Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ t q, S t q = cayleyPath h₀ h₁ t q) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    Continuous fun t ↦
      blockContMDiffAlmostComplexStructure φ (cayleyPath h₀ h₁ t) (S t) (hS t) := by
  intro _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  refine (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  exact (continuous_blockSection_frameTopology e₀ U₀ hU₀ e' U' hU' hcover).comp
    (continuous_cayleyPath_frameTopology h₀ h₁ e₀ U₀ hU₀ hcover hS₀ hS₁ hS)

/-- *Block structures along a Cayley path form a continuous path in the $`C^{\infty}` topology.* For
smooth complex structures {lean}`J₀`, compatible with $`\omega_v`, and {lean}`J₁`, tamed by
$`\omega_v`, on the vertical bundle of $`X_{\varphi}`, the block structures of the Cayley path
$`J_t` from {lean}`J₀` to {lean}`J₁` depend continuously on $`t` for the $`C^{\infty}` topology on
smooth almost complex structures on $`X_{\varphi}`. -/
theorem continuous_blockAlmostComplexStructure_cayleyPath_frameTopology
    (hJ₀ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₀ q)))
    (hJ₁ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₁ q))) :
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    Continuous fun t ↦ blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
      (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) := by
  intro _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  rw [funext fun t ↦ blockAlmostComplexStructure_toEndomorphism _ _
      (S := ⟨fun q ↦ cayleyPath h₀ h₁ t q, contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t⟩)
      fun _ ↦ rfl]
  exact (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').1
    (continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology e' U' hU'
      (hσn := hσn) h₀ h₁ (S₀ := ⟨fun q ↦ J₀ q, hJ₀⟩) (S₁ := ⟨fun q ↦ J₁ q, hJ₁⟩) (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun _ _ ↦ rfl)

end CayleyContinuity

end Topology

/-! ### Cayley paths of compatible block structures -/

section CayleyPath

open Bundle.ContinuousComplexStructure

variable {J₀ J₁ : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}
  (hJ₀ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₀ q)))
  (hJ₁ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₁ q)))
  {hσn : σ.IsNondegenerate}
  (h₀ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
      (J₀.almostComplexStructureAt q))

/-- *Compatible block structures along a Cayley path.* Let {lean}`J₀` and {lean}`J₁` be smooth
complex structures on the vertical bundle of $`X_{\varphi}`, both compatible with $`\omega_v` on
every fibre. Every complex structure $`J_t` on the Cayley path from {lean}`J₀` to {lean}`J₁` is
smooth and compatible with $`\omega_v`, so its block structure is an almost complex structure on
$`X_{\varphi}` compatible with $`\Omega = ds \land dt + \sigma_v`. -/
theorem compatible_suspensionForm_blockAlmostComplexStructure_cayleyPath
    (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
      (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
        (J₁.almostComplexStructureAt q)) (t : ℝ) :
    (suspensionForm φ σ hσ).Compatible (blockAlmostComplexStructure φ
      (cayleyPath h₀ (fun q ↦ (h₁ q).tames) t)
      (contMDiff_cayleyPath_apply h₀ (fun q ↦ (h₁ q).tames) hJ₀ hJ₁ t)) :=
  (compatible_suspensionForm_blockAlmostComplexStructure_iff _ _ hσn).2
    (compatible_cayleyPath h₀ h₁ t)

variable (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Tames
      (J₁.almostComplexStructureAt q))

/-- On the incoming collar $`t \le 0`, the block structures along the Cayley path from {lean}`J₀` to
a tame {lean}`J₁` are the block structure of {lean}`J₀`. -/
theorem blockAlmostComplexStructure_cayleyPath_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
        (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) =
      blockAlmostComplexStructure φ J₀ hJ₀ := by
  congr 1
  exact cayleyPath_of_nonpos h₀ _ ht

/-- On the outgoing collar $`1 \le t`, the block structures along the Cayley path from {lean}`J₀` to
a tame {lean}`J₁` are the block structure of {lean}`J₁`. -/
theorem blockAlmostComplexStructure_cayleyPath_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
        (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) =
      blockAlmostComplexStructure φ J₁ hJ₁ := by
  congr 1
  exact cayleyPath_of_one_le h₀ _ ht

/-- *The block structures along a Cayley path are jointly smooth.* For smooth complex structures
{lean}`J₀` compatible with $`\omega_v` and {lean}`J₁` tamed by $`\omega_v` on the vertical bundle of
$`X_{\varphi}`, the block structures of the Cayley path $`J_t` from {lean}`J₀` to {lean}`J₁` form a
smooth section $`(t, q) \mapsto (J_X t)_q` of the tangent endomorphism bundle of $`X_{\varphi}`
along the projection $`\mathbb{R} \times X_{\varphi} \to X_{\varphi}`. With
{name}`blockAlmostComplexStructure_cayleyPath_of_nonpos` and
{name}`blockAlmostComplexStructure_cayleyPath_of_one_le`, this is a smooth homotopy of almost
complex structures from the block structure of {lean}`J₀` to that of {lean}`J₁`, constant for
$`t \le 0` and for $`t \ge 1`. -/
theorem contMDiff_blockAlmostComplexStructure_cayleyPath :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun r : ℝ × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
          r.2 ((blockAlmostComplexStructure φ (cayleyPath h₀ h₁ r.1)
            (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ r.1)).toEndomorphism r.2)) :=
  contMDiff_blockAlmostComplexStructure_family (contMDiff_cayleyPath h₀ h₁ hJ₀ hJ₁)

end CayleyPath

end TauCeti.SmoothMappingTorus
