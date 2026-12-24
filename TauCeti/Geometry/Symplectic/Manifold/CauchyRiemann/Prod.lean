/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Prod
import TauCeti.Geometry.Symplectic.JHolomorphic.Prod.Linearization
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized operator of a curve in a product

Let $`f_1 : S \to P` and $`f_2 : S \to M` be smooth curves from a Riemann surface $`S`, and let $`J`
and $`L` be smooth almost complex structures on the boundaryless manifolds $`P` and $`M`. The curve
$`f = (f_1, f_2) : S \to P \times M` has the product structure $`J \times L`
({name}`TauCeti.SmoothAlmostComplexStructure.prod`) on its target. This file proves that the
linearized operator of $`f` is the direct sum of the linearized operators of its components: for
sections $`\xi_1` along $`f_1` and $`\xi_2` along $`f_2`, differentiable at $`x`,

$`D_f (\xi_1, \xi_2) = (D_{f_1} \xi_1, D_{f_2} \xi_2)` at $`x`.

It is stated for the normalized linearization, read in the real pullback bundles
({forward}`TauCeti.normalizedManifoldCauchyRiemannLinearization_prodMk`), and for the linearized
Cauchy–Riemann operator on the complex bundles $`f^*(T(P \times M), J \times L)`, whose fibres are
the products of the fibres of $`f_1^*(TP, J)` and $`f_2^*(TM, L)` under
{name}`TauCeti.SmoothAlmostComplexStructure.prodFiberEquiv`
({forward}`TauCeti.linearizedCauchyRiemannOperator_prodMk`). No Cauchy–Riemann equation is assumed:
both operators are given by the chart formula at every point.

The proof reads everything in the product chart at $`f(x)`. There the coordinate expression of $`f`
is the pair of the coordinate expressions of $`f_1` and $`f_2`, the coordinates of $`(\xi_1, \xi_2)`
are the pair of the coordinates of $`\xi_1` and $`\xi_2`
({name}`TauCeti.Manifold.sectionCoord_prod_eventuallyEq`), and $`J \times L` is the block field of
$`J` and $`L` read in the charts of the factors
({name}`TauCeti.SmoothAlmostComplexStructure.eqOn_inChart_prod`), so the coordinate linearization
splits ({name}`TauCeti.normalizedCauchyRiemannLinearization_prodMk`).

This splitting reduces the linearized operator of a curve in a product, such as a sphere
$`z \mapsto (g \cdot z, t)` in $`S^2 \times T` for a product structure, to those of its two
components.

## Main results

* {forward}`TauCeti.normalizedManifoldCauchyRiemannLinearization_prodMk`: the normalized
  linearization of a curve in a product is the pair of the normalized linearizations of its
  components.
* {forward}`TauCeti.linearizedCauchyRiemannOperator_prodMk`: the linearized operator of a curve in a
  product is the direct sum of the linearized operators of its components.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized operator $`D_u`).
-/

public noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped Topology Manifold ContDiff

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H P F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  (f₁ : C^∞⟮𝓘(ℝ, ℂ), S; I, P⟯) (f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I', M⟯)
  (J : SmoothAlmostComplexStructure I P) (L : SmoothAlmostComplexStructure I' M)

local notation "V₁" => ((f₁ : S → P) *ᵖ (TangentSpace I))
local notation "V₂" => ((f₂ : S → M) *ᵖ (TangentSpace I'))
local notation "Vf" => (((f₁.prodMk f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯) : S → P × M) *ᵖ
  (TangentSpace (I.prod I')))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- The coordinate data of the linearization of a single curve at {lean}`x`: the chart expression of
{lean}`f₁` sends the chart image of {lean}`x` to that of {lean}`f₁ x`, and {lean}`J` read in the
chart at {lean}`f₁ x`, the chart expression of {lean}`f₁` and the coordinates of a section
differentiable at {lean}`x` are differentiable there. -/
private theorem differentiableAt_coordinates {ξ₁ : ∀ y : S, V₁ y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y (ξ₁ y)) x) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁ (extChartAt 𝓘(ℝ, ℂ) x x) = extChartAt I (f₁ x) (f₁ x) ∧
      DifferentiableAt ℝ (J.inChart (f₁ x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁ (extChartAt 𝓘(ℝ, ℂ) x x)) ∧
      DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁) (extChartAt 𝓘(ℝ, ℂ) x x) ∧
      DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := E) f₁ ξ₁ (f₁ x) ∘
        (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) := by
  have hw := writtenInExtChartAt_apply_extChartAt (I := 𝓘(ℝ, ℂ)) (I' := I) (f := f₁)
    (mem_extChartAt_source x)
  exact ⟨hw, hw ▸ (J.contDiffAt_inChart _ (mem_extChartAt_target _)).differentiableAt (by simp),
    (f₁.contMDiff.mdifferentiable (by simp) x).differentiableAt_writtenInExtChartAt,
    (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f₁.toContinuousMap hξ₁
      ).differentiableAt_comp_extChartAt_symm⟩

/-- *The normalized linearization of a curve in a product.* For smooth curves {lean}`f₁` in
{lean}`P` and {lean}`f₂` in {lean}`M` and sections {lean}`ξ₁` along {lean}`f₁` and {lean}`ξ₂` along
{lean}`f₂` differentiable at {lean}`x`, the normalized linearization of $`(f_1, f_2)` for
$`J \times L` in the direction $`(\xi_1, \xi_2)` is, at {lean}`x`, the pair of the normalized
linearizations of {lean}`f₁` for {lean}`J` in the direction {lean}`ξ₁` and of {lean}`f₂` for
{lean}`L` in the direction {lean}`ξ₂`. -/
theorem normalizedManifoldCauchyRiemannLinearization_prodMk {ξ₁ : ∀ y : S, V₁ y}
    {ξ₂ : ∀ y : S, V₂ y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y (ξ₁ y)) x)
    (hξ₂ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := V₂) y (ξ₂ y)) x) (v : ℂ) :
    Manifold.tangentSpaceProdEquiv (f₁ x, f₂ x)
        (normalizedManifoldCauchyRiemannLinearization (f₁.prodMk f₂) (J.prod L)
          (fun y ↦ (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm (ξ₁ y, ξ₂ y)) x v) =
      (normalizedManifoldCauchyRiemannLinearization f₁ J ξ₁ x v,
        normalizedManifoldCauchyRiemannLinearization f₂ L ξ₂ x v) := by
  obtain ⟨hw₁, hJ₁, hd₁, hη₁⟩ := differentiableAt_coordinates f₁ J hξ₁
  obtain ⟨hw₂, hJ₂, hd₂, hη₂⟩ := differentiableAt_coordinates f₂ L hξ₂
  set f : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯ := f₁.prodMk f₂
  set ξ : ∀ y : S, Vf y := fun y ↦ (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm (ξ₁ y, ξ₂ y)
  set ψ := (extChartAt 𝓘(ℝ, ℂ) x).symm
  set a := extChartAt 𝓘(ℝ, ℂ) x x
  set w₁ := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁
  set w₂ := writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f₂
  set η₁ := Manifold.sectionCoord ℝ (F := E) f₁ ξ₁ (f₁ x) ∘ ψ
  set η₂ := Manifold.sectionCoord ℝ (F := F) f₂ ξ₂ (f₂ x) ∘ ψ
  have hf (y : S) : f y = (f₁ y, f₂ y) := rfl
  -- In the product chart the curve is the pair of its components read in the charts of the factors.
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) (I.prod I') x f = fun z ↦ (w₁ z, w₂ z) := by
    funext z
    simp only [writtenInExtChartAt, extChartAt_prod, PartialEquiv.prod_coe, Function.comp_apply,
      w₁, w₂, hf]
  -- Near the chart image of `x`, the section `ξ = (ξ₁, ξ₂)` has the pair of coordinates of `ξ₁`
  -- and `ξ₂`.
  have hsec : Manifold.sectionCoord ℝ (F := E × F) f ξ (f x) ∘ ψ =ᶠ[𝓝 a]
      fun z ↦ (η₁ z, η₂ z) := by
    have h := Manifold.sectionCoord_prod_eventuallyEq (𝕜 := ℝ) (V := ξ₁) (W := ξ₂) (t := x)
      (s := univ) f₁.contMDiff.continuous.continuousWithinAt
      f₂.contMDiff.continuous.continuousWithinAt
    rw [nhdsWithin_univ] at h
    exact h.comp_tendsto (by simpa only [ψ, a, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto)
  -- The coordinate expressions of the components send the chart image of `x` to the chart images
  -- of `f₁ x` and `f₂ x`, near which `J × L` is the block field of `J` and `L`.
  have hJ : (J.prod L).inChart (f x) =ᶠ[𝓝 (w₁ a, w₂ a)]
      fun q ↦ (J.inChart (f₁ x) q.1).prodMap (L.inChart (f₂ x) q.2) := by
    have hmem : (extChartAt (I.prod I') (f x)).target ∈ 𝓝 (w₁ a, w₂ a) := by
      rw [hw₁, hw₂]
      exact extChartAt_target_mem_nhds (I := I.prod I') (f₁ x, f₂ x)
    exact Filter.eventuallyEq_of_mem hmem (SmoothAlmostComplexStructure.eqOn_inChart_prod J L _)
  have hcoord : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I)
      ((J.prod L).inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) (I.prod I') x f)
      (Manifold.sectionCoord ℝ (F := E × F) f ξ (f x) ∘ ψ) a v =
      (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (f₁ x)) w₁ η₁ a v,
        normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (L.inChart (f₂ x)) w₂ η₂ a
          v) := by
    rw [hw, hsec.normalizedCauchyRiemannLinearization_eq,
      normalizedCauchyRiemannLinearization_prodMk hJ hJ₁ hJ₂ hd₁ hd₂ hη₁ hη₂,
      ContinuousLinearMap.prod_apply]
  -- Each linearization is its coordinate formula in the preferred charts at `x` and its image.
  refine (Manifold.tangentSpaceProdEquiv_apply (f x) _).trans
    ((normalizedManifoldCauchyRiemannLinearization_apply f (J.prod L) ξ x v).trans
      (hcoord.trans ?_))
  rw [normalizedManifoldCauchyRiemannLinearization_apply f₁ J ξ₁ x v,
    normalizedManifoldCauchyRiemannLinearization_apply f₂ L ξ₂ x v]
  -- The two sides differ only by the abbreviations introduced above.
  rfl

omit [I.Boundaryless] [I'.Boundaryless] in
open Bundle.ContinuousComplexStructure in
/-- The section $`(v_1, v_2)` of $`f^*(T(P \times M), J \times L)` at {lean}`y`, read in the real
bundle $`f^{*} T(P \times M)`, is the pair of the real readings of {lean}`v₁` and {lean}`v₂`. -/
private theorem fiberEquiv_prodFiberEquiv (y : S) (v₁ : (J.pullbackComplexStructure f₁).Fiber y)
    (v₂ : (L.pullbackComplexStructure f₂).Fiber y) :
    ((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).fiberEquiv y
        (J.prodFiberEquiv L (f₁ y) (f₂ y) (v₁, v₂)) =
      (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm
        ((J.pullbackComplexStructure f₁).fiberEquiv y v₁,
          (L.pullbackComplexStructure f₂).fiberEquiv y v₂) :=
  -- Every identification of fibres here is the identity of the underlying tangent vectors. The
  -- vector `v₁` of `f₁^*(TP, J)` at `y` is a vector of `(TP, J)` at `f₁ y` only by the definition
  -- of `pullbackComplexStructure`, which `simp` and `rw` do not unfold, so the steps on the
  -- left-hand side are applied as terms.
  (fiberEquiv_apply _ y _).trans <| (J.prodFiberEquiv_apply L _ _ _).trans <|
    (fiberEquiv_symm_apply _ _ _).trans <| by
      simp only [fiberEquiv_apply]
      exact (Prod.ext (fiberEquiv_apply _ (f₁ y) v₁) (fiberEquiv_apply _ (f₂ y) v₂)).trans
        (Manifold.tangentSpaceProdEquiv_symm_apply _ _).symm

open Bundle.ContinuousComplexStructure in
/-- *The linearized operator of a curve in a product is the direct sum of the linearized operators
of its components.* For smooth curves {lean}`f₁` in {lean}`P` and {lean}`f₂` in {lean}`M` and
sections {lean}`ξ₁` of $`f_1^*(TP, J)` and {lean}`ξ₂` of $`f_2^*(TM, L)` differentiable at
{lean}`x`, the operator $`D_f` of $`f = (f_1, f_2)` for $`J \times L`, applied at {lean}`x` to the
section $`(\xi_1, \xi_2)` of $`f^*(T(P \times M), J \times L)`, is the pair
$`(D_{f_1} \xi_1, D_{f_2} \xi_2)`, the fibres of $`f^*(T(P \times M), J \times L)` being the
products of those of $`f_1^*(TP, J)` and $`f_2^*(TM, L)`
({name}`TauCeti.SmoothAlmostComplexStructure.prodFiberEquiv`). -/
theorem linearizedCauchyRiemannOperator_prodMk
    {ξ₁ : ∀ y : S, (J.pullbackComplexStructure f₁).Fiber y}
    {ξ₂ : ∀ y : S, (L.pullbackComplexStructure f₂).Fiber y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y ((J.pullbackComplexStructure f₁).fiberEquiv y (ξ₁ y)))
      x)
    (hξ₂ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := V₂) y ((L.pullbackComplexStructure f₂).fiberEquiv y (ξ₂ y)))
      x)
    (v : ℂ) :
    (J.prodFiberEquiv L (f₁ x) (f₂ x)).symm
        (linearizedCauchyRiemannOperator (f₁.prodMk f₂) (J.prod L)
          (fun y ↦ J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ₁ y, ξ₂ y)) x v) =
      (linearizedCauchyRiemannOperator f₁ J ξ₁ x v,
        linearizedCauchyRiemannOperator f₂ L ξ₂ x v) := by
  -- Compare both sides in the real bundle `f *ᵖ T(P × M)`, where the section `(ξ₁, ξ₂)` and the
  -- pair `(D_{f₁} ξ₁, D_{f₂} ξ₂)` are pairs of real readings (`fiberEquiv_prodFiberEquiv`), so the
  -- claim becomes the splitting of the normalized linearization.
  refine (ContinuousLinearEquiv.symm_apply_eq _).2
    (((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).fiberEquiv x |>.injective ?_)
  refine (fiberEquiv_linearizedCauchyRiemannOperator_apply _ _ _ x v).trans
    (Eq.trans ?_ (fiberEquiv_prodFiberEquiv f₁ f₂ J L x _ _).symm)
  rw [funext fun y ↦ fiberEquiv_prodFiberEquiv f₁ f₂ J L y (ξ₁ y) (ξ₂ y)]
  -- The pairs here put vectors of the pullback bundles in the tangent spaces of `P` and `M`, which
  -- `rw` rejects as ill-typed, so the remaining steps are applied as terms.
  exact ((Manifold.tangentSpaceProdEquiv (f₁ x, f₂ x)).symm_apply_apply _).symm.trans <|
    congrArg _ <| (normalizedManifoldCauchyRiemannLinearization_prodMk f₁ f₂ J L hξ₁ hξ₂ v).trans <|
      Prod.ext (fiberEquiv_linearizedCauchyRiemannOperator_apply f₁ J ξ₁ x v).symm
        (fiberEquiv_linearizedCauchyRiemannOperator_apply f₂ L ξ₂ x v).symm

end TauCeti
