/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Graph
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Graph
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Atlas
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs of weak pseudoholomorphic maps

Let $`X` be a Riemann surface with its structure $`j`, $`M` a manifold modelled on a boundaryless
model, $`J` a domain-dependent almost complex structure on $`M` and $`\nu` an inhomogeneous term for
$`(j, J)`. Gromov's graph structure of $`\nu` on $`X \times M` sends $`(\zeta, v)` at
$`(x, y)` to $`(j \zeta, J v - 2 J \nu \zeta)` ({name}`TauCeti.InhomogeneousTerm.graphStructure`);
regard it as a structure on $`X \times M` that does not depend on the domain point. This file proves
Gromov's graph construction for weak solutions on a Riemann surface: a map $`u : X \to M` is weakly
pseudoholomorphic for $`(J, \nu)` on $`s` exactly when its graph $`x \mapsto (x, u x)` is weakly
pseudoholomorphic on $`s` for Gromov's structure, with no inhomogeneous term. The exponent is
arbitrary.

In a holomorphic chart $`\varphi` of $`X` and a chart $`\psi` of $`M`, the graph read in the product
chart $`\varphi \times \psi` is the planar graph $`z \mapsto (z, w z)` of the coordinate expression
$`w` of $`u`, and Gromov's structure read in that chart turns the homogeneous equation for the graph
derivative $`(\operatorname{id}, D)` into the coordinate equation
$`D(1) + J_{\varphi\psi}(D(i)) = \eta_{\varphi\psi}` for $`D`. The planar graph equivalence
{name}`TauCeti.isWeakCauchyRiemannOn_graph_iff` then compares the two coordinate equations. The
product charts are tested against their own first factor, which
{name}`TauCeti.isWeakPseudoholomorphicOn_of_forall_exists_chart` allows.

## Main results

* {forward}`TauCeti.isWeakPseudoholomorphicOn_graph_iff`: the graph equivalence on a set.
* {forward}`TauCeti.isWeakPseudoholomorphic_graph_iff`: the graph equivalence on the whole surface.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. 82 (1985),
  307–347.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 8.1 and Appendix B.4.
-/

public section

open Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

section Chart

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- The preferred chart at {lean}`y`, read in {lean}`E'`, is differentiable at each point {lean}`p`
of its source, its inverse is differentiable at the image of {lean}`p`, and the derivative of the
inverse undoes the derivative of the chart there. This is the extended chart
{lean}`extChartAt I' y`, without boundary. -/
private theorem mfderiv_chartAt_extendTrans (y : N) {p : N} (hp : p ∈ (chartAt H' y).source) :
    MDifferentiableAt I' 𝓘(ℝ, E') ((chartAt H' y).extendTrans I' (Homeomorph.refl E')) p ∧
      MDifferentiableAt 𝓘(ℝ, E') I' ((chartAt H' y).extendTrans I' (Homeomorph.refl E')).symm
        ((chartAt H' y).extendTrans I' (Homeomorph.refl E') p) ∧
      Function.LeftInverse
        (mfderiv 𝓘(ℝ, E') I' ((chartAt H' y).extendTrans I' (Homeomorph.refl E')).symm
          ((chartAt H' y).extendTrans I' (Homeomorph.refl E') p))
        (mfderiv I' 𝓘(ℝ, E') ((chartAt H' y).extendTrans I' (Homeomorph.refl E')) p) := by
  have hp' : p ∈ (extChartAt I' y).source := by rwa [extChartAt_source]
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp'
  rw [I'.range_eq_univ, mfderivWithin_univ] at h
  rw [OpenPartialHomeomorph.coe_extendTrans_refl_symm, OpenPartialHomeomorph.coe_extendTrans_refl]
  exact ⟨mdifferentiableAt_extChartAt hp,
    (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I' y).map_source hp')).mdifferentiableAt
      (by simp [I'.range_eq_univ]),
    fun v ↦ DFunLike.congr_fun h v⟩

/-- On the target of the preferred chart at {lean}`y`, read in {lean}`E'`, the derivative of the
chart undoes the derivative of its inverse. -/
private theorem mfderiv_chartAt_extendTrans_symm (y : N) {w : E'}
    (hw : w ∈ ((chartAt H' y).extendTrans I' (Homeomorph.refl E')).target) (v : E') :
    mfderiv I' 𝓘(ℝ, E') ((chartAt H' y).extendTrans I' (Homeomorph.refl E'))
        (((chartAt H' y).extendTrans I' (Homeomorph.refl E')).symm w)
        (mfderiv 𝓘(ℝ, E') I' ((chartAt H' y).extendTrans I' (Homeomorph.refl E')).symm w v) =
      v := by
  have hw' : w ∈ (extChartAt I' y).target := by
    simpa [extChartAt, OpenPartialHomeomorph.extend_target, I'.range_eq_univ] using hw
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hw'
  rw [I'.range_eq_univ, mfderivWithin_univ] at h
  rw [OpenPartialHomeomorph.coe_extendTrans_refl_symm, OpenPartialHomeomorph.coe_extendTrans_refl]
  exact DFunLike.congr_fun h v

end Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ℓ : ℕ∞}
  {J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
  {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J}
  {p : ENNReal} {u : X → M} {s : Set X}

/-! ### The graph equation in product charts -/

omit [IsManifold 𝓘(ℂ) ∞ X] [IsManifold I ∞ M] in
/-- The preferred chart of $`X \times M` at $`(x_0, y_0)`, read in $`\mathbb{C} \times E`, acts
componentwise. -/
private theorem extendTrans_prod_apply (x₀ : X) (y₀ : M) (q : X × M) :
    (chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I) (Homeomorph.refl (ℂ × E)) q =
      (chartAt ℂ x₀ q.1, (chartAt H y₀).extendTrans I (Homeomorph.refl E) q.2) := by
  rw [OpenPartialHomeomorph.coe_extendTrans_refl, OpenPartialHomeomorph.coe_extendTrans_refl]
  exact (extChartAt_prod_apply (x₀, y₀) q).trans (Prod.ext (by simp) rfl)

/-- The preferred chart of $`X \times M` at $`(x_0, y_0)`, read in $`\mathbb{C} \times E`,
differentiates componentwise on its source. -/
private theorem mfderiv_extendTrans_prod_apply (x₀ : X) (y₀ : M) {q : X × M}
    (hq : q ∈ (chartAt (ModelProd ℂ H) (x₀, y₀)).source) (v : TangentSpace (𝓘(ℝ, ℂ).prod I) q) :
    mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ × E) ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans
        (𝓘(ℝ, ℂ).prod I) (Homeomorph.refl (ℂ × E))) q v =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) q.1 v.1,
        mfderiv I 𝓘(ℝ, E) ((chartAt H y₀).extendTrans I (Homeomorph.refl E)) q.2 v.2) := by
  have hφ : ⇑(chartAt ℂ x₀) = extChartAt 𝓘(ℝ, ℂ) x₀ := by
    funext x
    simp
  rw [OpenPartialHomeomorph.coe_extendTrans_refl, OpenPartialHomeomorph.coe_extendTrans_refl, hφ]
  exact mfderiv_extChartAt_prod_apply (by rwa [extChartAt_source]) v

/-- The coordinate equation read in a chart $`\psi` of {lean}`M`: at $`(z, w)`, for the vectors
$`c = d\psi^{-1}(D(1))`, $`d = d\psi^{-1}(D(i))` and $`a = d\varphi^{-1}(1)`, the equation
$`c + J d = 2 \nu a` at $`(\varphi^{-1} z, \psi^{-1} w)` is the coordinate equation
$`D(1) + J_{\varphi\psi}(D(i)) = \eta_{\varphi\psi}`. -/
private theorem add_tangentEndomorphism_eq_iff (φ : OpenPartialHomeomorph X ℂ) {y₀ : M} {z : ℂ}
    {w : E} (hw : w ∈ ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).target)
    (D : ℂ →L[ℝ] E) :
    mfderiv 𝓘(ℝ, E) I ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w (D 1) +
        J.tangentEndomorphism (φ.symm z, ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w)
          (mfderiv 𝓘(ℝ, E) I ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w
            (D Complex.I)) =
        (2 : ℝ) • ν.val.tangentHom
          (φ.symm z, ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z (1 : ℂ)) ↔
      D 1 + J.chartField φ ((chartAt H y₀).extendTrans I (Homeomorph.refl E)) z w
          (D Complex.I) =
        ν.chartTerm φ ((chartAt H y₀).extendTrans I (Homeomorph.refl E)) z w := by
  set ψ := (chartAt H y₀).extendTrans I (Homeomorph.refl E)
  have hy : ψ.symm w ∈ (chartAt H y₀).source := by
    simpa only [ψ, OpenPartialHomeomorph.extendTrans_source] using ψ.map_target hw
  -- Push the equation forward along `ψ`, whose derivative at `ψ⁻¹ w` is injective.
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) ψ (ψ.symm w)) :=
    (mfderiv_chartAt_extendTrans y₀ hy).2.2.injective
  have hF : J.chartField φ ψ z w (D Complex.I) = mfderiv I 𝓘(ℝ, E) ψ (ψ.symm w)
      (J.tangentEndomorphism (φ.symm z, ψ.symm w) (mfderiv 𝓘(ℝ, E) I ψ.symm w (D Complex.I))) := by
    rw [ContMDiffAlmostComplexStructureFamily.chartField_apply,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_apply]
  have hc : mfderiv I 𝓘(ℝ, E) ψ (ψ.symm w) (mfderiv 𝓘(ℝ, E) I ψ.symm w (D 1)) = D 1 :=
    mfderiv_chartAt_extendTrans_symm y₀ hw _
  rw [← hinj.eq_iff, map_add, map_smul, hc, hF,
    InhomogeneousTerm.chartTerm_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- The two sides differ only in their additions and scalar multiplications: on the left those
  -- of the tangent space `TangentSpace 𝓘(ℝ, E) w`, on the right those of `E`, which are the same
  -- by the definition of `TangentSpace`.
  exact Iff.rfl

/-- *Pulling the graph equation back through a product chart.* In the preferred chart $`\varphi` of
{lean}`X` at {lean}`x₀` and the product chart $`\Psi = \varphi \times \psi` of $`X \times M` at
$`(x_0, y_0)`, the vectors {lean}`(1, D 1)` and $`(i, D(i))` at $`(z, w)` are the images under
$`d\Psi` of the vectors $`(a, d\psi^{-1}(D(1)))` and $`(j a, d\psi^{-1}(D(i)))` at
$`q_0 = (\varphi^{-1} z, \psi^{-1} w)`, where $`a = d\varphi^{-1}(1)`, since the coordinate vector
$`\partial_t = d\varphi^{-1}(i)` of the holomorphic chart $`\varphi` is $`j \partial_s`. As $`d\Psi`
is injective and intertwines the graph structure with its pushforward, the homogeneous equation in
the chart is the homogeneous equation at $`q_0`. -/
private theorem add_chartPushforward_graphStructure_eq_zero_iff_add (x₀ : X) (y₀ : M) {z : ℂ}
    {w : E} (hz : z ∈ (chartAt ℂ x₀).target)
    (hw : w ∈ ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).target) (D : ℂ →L[ℝ] E) :
    ((1 : ℂ), D 1) + ν.graphStructure.chartPushforward
        ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
          (Homeomorph.refl (ℂ × E))) (z, w) (Complex.I, D Complex.I) = 0 ↔
      (Manifold.tangentSpaceProdEquiv
          ((chartAt ℂ x₀).symm z, ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w)).symm
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀).symm z (1 : ℂ),
            mfderiv 𝓘(ℝ, E) I ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w (D 1)) +
        ν.graphStructure
          ((chartAt ℂ x₀).symm z, ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w)
          ((Manifold.tangentSpaceProdEquiv
            ((chartAt ℂ x₀).symm z, ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w)).symm
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ
              ((chartAt ℂ x₀).symm z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀).symm z (1 : ℂ)),
            mfderiv 𝓘(ℝ, E) I ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).symm w
              (D Complex.I))) = 0 := by
  set Ψ := (chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
    (Homeomorph.refl (ℂ × E))
  set ψ := (chartAt H y₀).extendTrans I (Homeomorph.refl E)
  set φ := chartAt ℂ x₀
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas _
  have hφm' := IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero hφm
  have hψw : ψ.symm w ∈ (chartAt H y₀).source := by
    simpa only [ψ, OpenPartialHomeomorph.extendTrans_source] using ψ.map_target hw
  have hq₀ : (φ.symm z, ψ.symm w) ∈ (chartAt (ModelProd ℂ H) (x₀, y₀)).source := by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source]
    exact Set.mk_mem_prod (φ.map_target hz) hψw
  have hq₀' : (φ.symm z, ψ.symm w) ∈ Ψ.source := by
    rwa [OpenPartialHomeomorph.extendTrans_source]
  have hΨq₀ : Ψ (φ.symm z, ψ.symm w) = (z, w) := by
    rw [extendTrans_prod_apply]
    exact Prod.ext (φ.right_inv hz) (ψ.right_inv hw)
  obtain ⟨hΨ, hΨs, hl⟩ := mfderiv_chartAt_extendTrans (I' := 𝓘(ℝ, ℂ).prod I) (x₀, y₀) hq₀
  have hφr := φ.mfderiv_apply_mfderiv_symm_apply hz
    (mdifferentiableAt_of_mem_maximalAtlas hφm' (φ.map_target hz))
    (mdifferentiableAt_symm_of_mem_maximalAtlas hφm' hz)
  have hψr := mfderiv_chartAt_extendTrans_symm y₀ hw
  -- The derivative of `Ψ` intertwines the graph structure with its pushforward.
  have hint := ν.graphStructure.mfderiv_comp_toEndomorphism Ψ hq₀' hΨ hΨs
  rw [hΨq₀] at hint
  have hinj : Function.Injective
      (mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ × E) Ψ (φ.symm z, ψ.symm w)) := hl.injective
  refine Iff.trans ?_ (map_eq_zero_iff _ hinj)
  refine Iff.of_eq (congrArg (· = 0) ?_)
  have hint' : ∀ v, ν.graphStructure.chartPushforward Ψ (z, w)
      (mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ × E) Ψ (φ.symm z, ψ.symm w) v) =
        mfderiv (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ × E) Ψ (φ.symm z, ψ.symm w)
          (ν.graphStructure (φ.symm z, ψ.symm w) v) :=
    fun v ↦ (DFunLike.congr_fun hint v).symm
  rw [map_add, ← hint']
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_) <;>
    rw [Manifold.tangentSpaceProdEquiv_symm_apply] <;>
    refine (Prod.ext ?_ (hψr _).symm).trans (mfderiv_extendTrans_prod_apply x₀ y₀ hq₀ _).symm
  · exact (hφr _).symm
  · exact (hφr _).symm.trans (congrArg _ ((mfderiv_symm_apply_I_of_mem_maximalAtlas hφm hz).trans
      (SmoothAlmostComplexStructure.toContMDiff_apply _ ℓ _ _).symm))

/-- *The graph equation in product charts.* In the preferred chart $`\varphi` of {lean}`X` at
{lean}`x₀` and the product chart $`\varphi \times \psi` of $`X \times M` at $`(x_0, y_0)`, Gromov's
structure turns the homogeneous equation for the graph derivative $`(\operatorname{id}, D)` at
$`(z, w)` into the coordinate equation $`D(1) + J_{\varphi\psi}(D(i)) = \eta_{\varphi\psi}` for
{lean}`D`. -/
private theorem add_chartPushforward_graphStructure_eq_zero_iff (x₀ : X) (y₀ : M) {z : ℂ}
    {w : E} (hz : z ∈ (chartAt ℂ x₀).target)
    (hw : w ∈ ((chartAt H y₀).extendTrans I (Homeomorph.refl E)).target) (D : ℂ →L[ℝ] E) :
    ((1 : ℂ), D 1) + ν.graphStructure.chartPushforward
        ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
          (Homeomorph.refl (ℂ × E))) (z, w) (Complex.I, D Complex.I) = 0 ↔
      D 1 + J.chartField (chartAt ℂ x₀) ((chartAt H y₀).extendTrans I (Homeomorph.refl E)) z w
          (D Complex.I) =
        ν.chartTerm (chartAt ℂ x₀) ((chartAt H y₀).extendTrans I (Homeomorph.refl E)) z w :=
  (add_chartPushforward_graphStructure_eq_zero_iff_add x₀ y₀ hz hw D).trans
    ((InhomogeneousTerm.add_graphStructure_eq_zero_iff ν _ _ _ _).trans
      (add_tangentEndomorphism_eq_iff (chartAt ℂ x₀) hw D))

/-- In the preferred charts, the coordinate equation of the graph in the product chart at
$`(x_0, y_0)` is the coordinate equation of {lean}`u` in the chart at {lean}`y₀`. -/
private theorem isWeakCauchyRiemannOn_chartAt_graph_iff [CompleteSpace E] (x₀ : X) (y₀ : M) :
    IsWeakCauchyRiemannOn p ((chartAt ℂ x₀).target ∩ (chartAt ℂ x₀).symm ⁻¹'
        (s ∩ (fun x ↦ (x, u x)) ⁻¹' (chartAt (ModelProd ℂ H) (x₀, y₀)).source))
      ((ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ, ℂ)) (P := X)
          ν.graphStructure).chartField (chartAt ℂ x₀)
        ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
          (Homeomorph.refl (ℂ × E))))
      ((0 : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ)
          (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ, ℂ)) (P := X)
            ν.graphStructure)).chartTerm (chartAt ℂ x₀)
        ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
          (Homeomorph.refl (ℂ × E))))
      ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
          (Homeomorph.refl (ℂ × E)) ∘ (fun x ↦ (x, u x)) ∘ (chartAt ℂ x₀).symm) ↔
      IsWeakCauchyRiemannOn p
        ((chartAt ℂ x₀).target ∩ (chartAt ℂ x₀).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y₀).source))
        (J.chartField (chartAt ℂ x₀) ((chartAt H y₀).extendTrans I (Homeomorph.refl E)))
        (ν.chartTerm (chartAt ℂ x₀) ((chartAt H y₀).extendTrans I (Homeomorph.refl E)))
        ((chartAt H y₀).extendTrans I (Homeomorph.refl E) ∘ u ∘ (chartAt ℂ x₀).symm) := by
  set φ := chartAt ℂ x₀
  set ψ := (chartAt H y₀).extendTrans I (Homeomorph.refl E)
  have hset : φ.target ∩ φ.symm ⁻¹' (s ∩ (fun x ↦ (x, u x)) ⁻¹'
      (chartAt (ModelProd ℂ H) (x₀, y₀)).source) =
      φ.target ∩ φ.symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y₀).source) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, prodChartedSpace_chartAt,
      OpenPartialHomeomorph.prod_source, mem_prod]
    exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1, φ.map_target h.1, h.2.2⟩⟩
  -- On the chart target, the graph read in the product chart is the planar graph of `ψ ∘ u`.
  have hgraph : EqOn (fun z ↦ ContinuousLinearEquiv.refl ℝ (ℂ × E) (z, (ψ ∘ u ∘ φ.symm) z))
      ((chartAt (ModelProd ℂ H) (x₀, y₀)).extendTrans (𝓘(ℝ, ℂ).prod I)
        (Homeomorph.refl (ℂ × E)) ∘ (fun x ↦ (x, u x)) ∘ φ.symm)
      (φ.target ∩ φ.symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y₀).source)) := fun z hz ↦ by
    simp only [Function.comp_apply, ContinuousLinearEquiv.refl_apply]
    rw [extendTrans_prod_apply]
    exact Prod.ext (φ.right_inv hz.1).symm rfl
  rw [hset, ContMDiffAlmostComplexStructureFamily.chartField_const,
    InhomogeneousTerm.chartTerm_zero, ← isWeakCauchyRiemannOn_congr hgraph]
  refine isWeakCauchyRiemannOn_graph_iff _ fun z hz D ↦ ?_
  exact add_chartPushforward_graphStructure_eq_zero_iff x₀ y₀ hz.1
    (ψ.map_source (by simpa [ψ] using hz.2.2)) D

/-! ### The graph equivalence -/

variable [CompleteSpace E]

/-- *Gromov's graph construction for weak pseudoholomorphic maps.* For any exponent, a map
$`u : X \to M` is weakly pseudoholomorphic on {lean}`s` for $`(J, \nu)` exactly when its graph
$`x \mapsto (x, u x)` is weakly pseudoholomorphic on {lean}`s` for Gromov's graph structure
{name}`TauCeti.InhomogeneousTerm.graphStructure` of {lean}`ν` on $`X \times M`, regarded as
independent of the domain point, with no inhomogeneous term. -/
theorem isWeakPseudoholomorphicOn_graph_iff :
    IsWeakPseudoholomorphicOn (ContMDiffAlmostComplexStructureFamily.const ν.graphStructure) 0 p
        (fun x ↦ (x, u x)) s ↔
      IsWeakPseudoholomorphicOn J ν p u s := by
  constructor
  · intro h
    refine isWeakPseudoholomorphicOn_iff_chartAt.2 ⟨continuousOn_snd.comp h.continuousOn
      (mapsTo_univ _ _), fun x₀ y₀ ↦ ?_⟩
    exact (isWeakCauchyRiemannOn_chartAt_graph_iff x₀ y₀).1
      (h.isWeakCauchyRiemannOn_chart (IsManifold.chart_mem_maximalAtlas x₀)
        (IsManifold.chart_mem_maximalAtlas (x₀, y₀)))
  · intro h
    refine isWeakPseudoholomorphicOn_of_forall_exists_chart (A := range (chartAt ℂ))
      (range_subset_iff.2 IsManifold.chart_mem_maximalAtlas)
      (B := range (chartAt (ModelProd ℂ H)))
      (range_subset_iff.2 IsManifold.chart_mem_maximalAtlas)
      (fun x _ ↦ ⟨_, mem_range_self _, mem_chart_source _ _⟩)
      (continuousOn_id.prodMk h.continuousOn) ?_
    rintro _ ⟨⟨x₀, y₀⟩, rfl⟩ x - hx
    refine ⟨chartAt ℂ x₀, mem_range_self x₀, (by simpa using hx : _ ∧ _).1, ?_⟩
    exact (isWeakCauchyRiemannOn_chartAt_graph_iff x₀ y₀).2
      (h.isWeakCauchyRiemannOn_chart (IsManifold.chart_mem_maximalAtlas x₀)
        (IsManifold.chart_mem_maximalAtlas y₀))

/-- *Gromov's graph construction for weak pseudoholomorphic maps on the whole surface.* For any
exponent, a map $`u : X \to M` is weakly pseudoholomorphic for $`(J, \nu)` exactly when its graph is
weakly pseudoholomorphic for Gromov's graph structure of {lean}`ν` on $`X \times M`, with no
inhomogeneous term. -/
theorem isWeakPseudoholomorphic_graph_iff :
    IsWeakPseudoholomorphic (ContMDiffAlmostComplexStructureFamily.const ν.graphStructure) 0 p
        (fun x ↦ (x, u x)) ↔
      IsWeakPseudoholomorphic J ν p u := by
  rw [← isWeakPseudoholomorphicOn_univ, ← isWeakPseudoholomorphicOn_univ,
    isWeakPseudoholomorphicOn_graph_iff]

end TauCeti
