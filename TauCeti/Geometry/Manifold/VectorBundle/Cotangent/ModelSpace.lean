/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens

import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cotangent bundle of a normed space

The cotangent bundle of a normed space $`E`, regarded as a manifold modelled on itself, is the
product of $`E` with its dual:

$`T\cdot E \simeq E \times E^*`, with $`E^*` the space of continuous $`\mathbb{k}`-linear maps from
$`E` to $`\mathbb{k}`, $`p \in T\cdot_q E \mapsto (q, p)`

({forward}`TauCeti.CotangentBundle.modelSpaceDiffeomorph`). A tangent space of $`E` is $`E` itself,
so a covector at $`q` is an element of the dual $`E^*` of continuous $`\mathbb{k}`-linear maps from
$`E` to $`\mathbb{k}`; the content of the statement is that this identification is a smooth
diffeomorphism for the manifold structure of the cotangent bundle, whose canonical trivializations
over the model space read a covector as itself.

This is the cotangent analogue of Mathlib's
{name (scope := "Mathlib.Geometry.Manifold.MFDeriv.Tangent")}`tangentBundleModelSpaceDiffeomorph`.
It gives global coordinates $`(q, p)` on $`T\cdot E`; it is the preferred chart of $`T\cdot E` at
every covector ({forward}`TauCeti.CotangentBundle.coe_modelSpaceDiffeomorph_eq_extChartAt`), so its
differential is the identity ({forward}`TauCeti.CotangentBundle.mfderiv_modelSpaceDiffeomorph`,
{forward}`TauCeti.CotangentBundle.mfderiv_modelSpaceDiffeomorph_apply`). For the line, reading a
covector $`p` through its value $`p(1)` gives the global coordinates
$`T\cdot\mathbb{k} \simeq \mathbb{k} \times \mathbb{k}`, $`(q, p) \mapsto (q, p 1)`
({forward}`TauCeti.CotangentBundle.lineDiffeomorph`). In these coordinates the canonical symplectic
form of the cotangent bundle is a constant linear form
({module -checked}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.ModelSpace`).

Over an open subset $`U` of $`E`, a covector is likewise an element of the dual of $`E`: the
cotangent inclusion $`T\cdot U \to T\cdot E` reads in these coordinates as $`(q, p) \mapsto (q, p)`
({forward}`TauCeti.CotangentBundle.modelSpaceDiffeomorph_openInclusion`), and a map into $`T\cdot U`
is continuous as soon as its base point and its covector depend continuously on the parameter
({forward}`TauCeti.CotangentBundle.continuous_totalSpaceMk_opens`). Through a chart $`c` of a
manifold $`M` modelled on $`E`, the covector $`p \circ Dc(c^{-1}(y))` of $`M` pulled back from a
point $`y` of the chart target and a covector $`p` of $`E` depends continuously on $`(y, p)`
({forward}`TauCeti.CotangentBundle.continuousAt_mk_symm_comp_mfderiv`), so a neighbourhood of a
covector of $`M` pulls back to a neighbourhood of its reading in $`c`
({forward}`TauCeti.CotangentBundle.eventually_mk_symm_comp_mfderiv_of_eventually`).

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace TauCeti.CotangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Over the model space, the canonical trivialization at any point reads a covector as itself. -/
private theorem trivializationAt_snd_modelSpace (q : E) (z : CotangentBundle 𝓘(𝕜, E) E) :
    (trivializationAt (E →L[𝕜] 𝕜) (fun x : E ↦ TangentSpace 𝓘(𝕜, E) x →L[𝕜] 𝕜) q z).2 = z.snd := by
  rw [dual_trivializationAt_apply_snd, TangentBundle.symmL_model_space]
  -- The covector `z.2` precomposed with the identity of `E`.
  exact ContinuousLinearMap.comp_id _

/-- *The cotangent bundle of a normed space is the product with its dual.* The smooth diffeomorphism
$`T\cdot E \simeq E \times E^*`, with $`E^*` the space of continuous $`\mathbb{k}`-linear maps from
$`E` to $`\mathbb{k}` sending a covector $`p` at $`q` to $`(q, p)`. -/
def modelSpaceDiffeomorph :
    CotangentBundle 𝓘(𝕜, E) E ≃ₘ⟮𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜), 𝓘(𝕜, E × (E →L[𝕜] 𝕜))⟯
      E × (E →L[𝕜] 𝕜) where
  toFun z := (z.proj, z.snd)
  invFun w := TotalSpace.mk' (E →L[𝕜] 𝕜) w.1 w.2
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun z := by
    -- The two components are the projection and the fibre coordinate of the trivialization.
    refine ContMDiffAt.prodMk_space
      ((contMDiff_proj (IB := 𝓘(𝕜, E)) (fun x : E ↦ TangentSpace 𝓘(𝕜, E) x →L[𝕜] 𝕜)) z) ?_
    have h := (contMDiffAt_totalSpace_iff (IM := 𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (IB := 𝓘(𝕜, E))
      (n := ∞) (f := id) (x₀ := z)).1 contMDiffAt_id
    simpa only [id, trivializationAt_snd_modelSpace] using h.2
  contMDiff_invFun w := by
    refine contMDiffAt_totalSpace_iff.2 ⟨contDiff_fst.contMDiff.contMDiffAt, ?_⟩
    simp only [trivializationAt_snd_modelSpace]
    exact contDiff_snd.contMDiff.contMDiffAt

/-- {name}`modelSpaceDiffeomorph` sends a covector to its base point and its value in the dual. -/
@[simp]
theorem modelSpaceDiffeomorph_apply (z : CotangentBundle 𝓘(𝕜, E) E) :
    modelSpaceDiffeomorph E z = (z.proj, z.snd) :=
  (rfl)

/-- The first coordinate of {name}`modelSpaceDiffeomorph` is the base point. Unlike
{name}`modelSpaceDiffeomorph_apply`, this rewrites a single coordinate, without turning $`(q, p)`
into a pair whose covector is typed in the tangent space at $`q`. -/
theorem fst_modelSpaceDiffeomorph (z : CotangentBundle 𝓘(𝕜, E) E) :
    (modelSpaceDiffeomorph E z).1 = z.proj :=
  (rfl)

/-- The second coordinate of {name}`modelSpaceDiffeomorph` is the covector, read in the dual of
{lean}`E`. -/
theorem snd_modelSpaceDiffeomorph (z : CotangentBundle 𝓘(𝕜, E) E) :
    (modelSpaceDiffeomorph E z).2 = z.snd :=
  (rfl)

/-- The inverse of {name}`modelSpaceDiffeomorph` reads $`(q, p)` as the covector $`p` at $`q`. -/
@[simp]
theorem modelSpaceDiffeomorph_symm_apply (w : E × (E →L[𝕜] 𝕜)) :
    (modelSpaceDiffeomorph E).symm w = TotalSpace.mk' (E →L[𝕜] 𝕜) w.1 w.2 :=
  (rfl)

/-- {name}`modelSpaceDiffeomorph` is the preferred chart of the cotangent bundle at every covector:
over the model space all these charts are the same global chart. -/
theorem coe_modelSpaceDiffeomorph_eq_extChartAt (z₀ : CotangentBundle 𝓘(𝕜, E) E) :
    ⇑(modelSpaceDiffeomorph E) = extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ := by
  funext z
  rw [extChartAt_apply, TangentBundle.symmL_model_space, modelSpaceDiffeomorph_apply]
  -- The base chart of the model space is the identity, and so is the tangent trivialization.
  exact Prod.ext rfl (ContinuousLinearMap.comp_id _).symm

/-- The differential of {name}`modelSpaceDiffeomorph` is the identity: a tangent vector of
$`T\cdot E` at a covector is its own coordinate vector $`(\delta q, \delta p)`. -/
@[simp]
theorem mfderiv_modelSpaceDiffeomorph (z : CotangentBundle 𝓘(𝕜, E) E) :
    mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, E × (E →L[𝕜] 𝕜)) (modelSpaceDiffeomorph E) z =
      ContinuousLinearMap.id 𝕜 (E × (E →L[𝕜] 𝕜)) := by
  rw [coe_modelSpaceDiffeomorph_eq_extChartAt E z]
  exact mfderiv_extChartAt_self

/-- The differential of {name}`modelSpaceDiffeomorph` sends a tangent vector $`(\delta q, \delta p)`
of $`T\cdot E` at a covector to itself, read as a coordinate vector of {lean}`E × (E →L[𝕜] 𝕜)`. -/
theorem mfderiv_modelSpaceDiffeomorph_apply (z : CotangentBundle 𝓘(𝕜, E) E)
    (w : TangentSpace (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z) :
    mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, E × (E →L[𝕜] 𝕜)) (modelSpaceDiffeomorph E) z w =
      w := by
  rw [mfderiv_modelSpaceDiffeomorph]
  -- The identity of `E × (E →L[𝕜] 𝕜)`, which is both tangent spaces by definition.
  rfl

variable (𝕜) in
/-- The linear coordinates $`(q, p) \mapsto (q, p 1)` of {lean}`𝕜 × (𝕜 →L[𝕜] 𝕜)`. -/
private def lineEquiv : (𝕜 × (𝕜 →L[𝕜] 𝕜)) ≃L[𝕜] 𝕜 × 𝕜 :=
  (ContinuousLinearEquiv.refl 𝕜 𝕜).prodCongr
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).toContinuousLinearEquiv.symm

variable (𝕜) in
/-- {name}`lineEquiv` reads a covector $`p` as its value $`p(1)`. -/
private theorem lineEquiv_apply (v : 𝕜 × (𝕜 →L[𝕜] 𝕜)) : lineEquiv 𝕜 v = (v.1, v.2 1) := by
  simp [lineEquiv]

variable (𝕜) in
/-- *The cotangent bundle of the line is the plane.* The smooth diffeomorphism
$`T\cdot\mathbb{k} \simeq \mathbb{k} \times \mathbb{k}` sending a covector $`p` at $`q` to
$`(q, p(1))`: the covector $`p` is multiplication by its value $`p(1)` on the unit tangent vector.
-/
def lineDiffeomorph :
    CotangentBundle 𝓘(𝕜) 𝕜 ≃ₘ⟮𝓘(𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜), 𝓘(𝕜, 𝕜 × 𝕜)⟯ 𝕜 × 𝕜 :=
  (modelSpaceDiffeomorph 𝕜).trans (lineEquiv 𝕜).toDiffeomorph

variable (𝕜) in
/-- {name}`lineDiffeomorph` sends a covector $`p` at $`q` to $`(q, p(1))`. -/
@[simp]
theorem lineDiffeomorph_apply (z : CotangentBundle 𝓘(𝕜) 𝕜) :
    lineDiffeomorph 𝕜 z = (z.proj, z.snd (1 : 𝕜)) :=
  (rfl)

variable (𝕜) in
/-- The inverse of {name}`lineDiffeomorph` reads $`(q, a)` as the covector $`v \mapsto v a` at $`q`.
-/
@[simp]
theorem lineDiffeomorph_symm_apply (w : 𝕜 × 𝕜) :
    (lineDiffeomorph 𝕜).symm w =
      TotalSpace.mk' (𝕜 →L[𝕜] 𝕜) w.1 (ContinuousLinearMap.toSpanSingleton 𝕜 w.2) :=
  (rfl)

variable (𝕜) in
/-- The differential of {name}`lineDiffeomorph` reads a tangent vector $`(\delta q, \delta p)` of
$`T\cdot\mathbb{k}` as $`(\delta q, \delta p(1))`. -/
@[simp]
theorem mfderiv_lineDiffeomorph_apply (z : CotangentBundle 𝓘(𝕜) 𝕜) (v : 𝕜 × (𝕜 →L[𝕜] 𝕜)) :
    mfderiv (𝓘(𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) 𝓘(𝕜, 𝕜 × 𝕜) (lineDiffeomorph 𝕜) z v = (v.1, v.2 1) := by
  have he : mfderiv 𝓘(𝕜, 𝕜 × (𝕜 →L[𝕜] 𝕜)) 𝓘(𝕜, 𝕜 × 𝕜) (lineEquiv 𝕜) (modelSpaceDiffeomorph 𝕜 z) =
      (lineEquiv 𝕜 : 𝕜 × (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜 × 𝕜) :=
    (mfderiv_eq_fderiv).trans (lineEquiv 𝕜).fderiv
  have hcomp := mfderiv_comp_apply (I' := 𝓘(𝕜, 𝕜 × (𝕜 →L[𝕜] 𝕜))) z
    ((lineEquiv 𝕜).toDiffeomorph.mdifferentiable (by simp) _)
    ((modelSpaceDiffeomorph 𝕜).mdifferentiable (by simp) z) v
  rw [mfderiv_modelSpaceDiffeomorph] at hcomp
  -- The identity of the tangent space followed by `lineEquiv`, which reads `p` as `p 1`.
  rw [lineDiffeomorph, Diffeomorph.coe_trans, hcomp, ContinuousLinearEquiv.coe_toDiffeomorph, he]
  exact lineEquiv_apply 𝕜 v

variable (𝕜) in
/-- The differential of the inverse of {name}`lineDiffeomorph` reads a tangent vector
$`(\delta q, \delta a)` of $`\mathbb{k} \times \mathbb{k}` as
$`(\delta q, v \mapsto v \, \delta a)`. -/
@[simp]
theorem mfderiv_lineDiffeomorph_symm_apply (w v : 𝕜 × 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) (𝓘(𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) (lineDiffeomorph 𝕜).symm w v =
      ((v.1, ContinuousLinearMap.toSpanSingleton 𝕜 v.2) : 𝕜 × (𝕜 →L[𝕜] 𝕜)) := by
  obtain ⟨z, rfl⟩ := (lineDiffeomorph 𝕜).surjective w
  have h := (mfderiv_lineDiffeomorph_apply 𝕜 z (mfderiv 𝓘(𝕜, 𝕜 × 𝕜)
    (𝓘(𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) (lineDiffeomorph 𝕜).symm (lineDiffeomorph 𝕜 z) v)).symm.trans
      ((lineDiffeomorph 𝕜).mfderiv_apply_mfderiv_symm_apply (by simp) z v)
  -- `h` says that the image `(δq, δp)` of `v` satisfies `(δq, δp 1) = v`.
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (ContinuousLinearMap.ext_ring (by simpa using h₂))

variable {E} in
/-- In the coordinates $`E \times E^*` of $`T\cdot E`, the cotangent inclusion of an open subset
{lean}`U` of {lean}`E` keeps the base point and the covector. -/
theorem modelSpaceDiffeomorph_openInclusion (U : TopologicalSpace.Opens E)
    (z : CotangentBundle 𝓘(𝕜, E) U) :
    modelSpaceDiffeomorph E (openInclusion U z) = ((z.proj : E), z.snd) := by
  rw [modelSpaceDiffeomorph_apply]
  exact Prod.ext (proj_openInclusion U z) (ContinuousLinearMap.ext fun v ↦
    (openInclusion_snd_apply U z v).trans
      (congrArg z.snd (Manifold.tangentSpaceOpenEquiv_symm_apply _ v)))

variable {E} in
/-- *Continuous covector fields over an open subset of a normed space.* Let {lean}`U` be an open
subset of a normed space {lean}`E`. A map into the cotangent bundle of {lean}`U`, sending $`x` to
the covector $`\varphi x` of {lean}`E` at the point $`\beta x` of {lean}`U`, is continuous when
{lean}`β` and {lean}`φ` are. -/
theorem continuous_totalSpaceMk_opens {U : TopologicalSpace.Opens E} {X : Type*}
    [TopologicalSpace X] {β : X → U} (hβ : Continuous β) {φ : X → E →L[𝕜] 𝕜}
    (hφ : Continuous φ) :
    Continuous fun x ↦ (TotalSpace.mk' (E →L[𝕜] 𝕜) (β x) (φ x) : CotangentBundle 𝓘(𝕜, E) U) := by
  -- Through the open embedding `T*U → T*E`, this is the map `x ↦ (β x, φ x)` into `E × E*`.
  refine (isOpenEmbedding_openInclusion U).isInducing.continuous_iff.2 ?_
  have h : (openInclusion U ∘ fun x ↦
      (TotalSpace.mk' (E →L[𝕜] 𝕜) (β x) (φ x) : CotangentBundle 𝓘(𝕜, E) U)) =
      (modelSpaceDiffeomorph E).symm ∘ fun x ↦ ((β x : E), φ x) := by
    funext x
    exact ((modelSpaceDiffeomorph E).symm_apply_apply _).symm.trans
      (congrArg (modelSpaceDiffeomorph E).symm (modelSpaceDiffeomorph_openInclusion U _))
  rw [h]
  exact (modelSpaceDiffeomorph E).symm.continuous.comp
    ((continuous_subtypeVal.comp hβ).prodMk hφ)

section Chart

variable {E} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- *Covectors of the model space pulled back through a chart.* Let {lean}`c` be an open partial
homeomorphism of {lean}`M` into its model space {lean}`E`, $`C^1` at $`c^{-1} y_0` for a point
$`y_0` of its target. The covector $`p \circ Dc(c^{-1}(y))` at $`c^{-1} y`, pulled back from a
covector $`p` of {lean}`E`, depends continuously on $`(y, p) \in E \times E^*` at $`(y_0, p_0)`. -/
theorem continuousAt_mk_symm_comp_mfderiv {c : OpenPartialHomeomorph M E}
    {w₀ : E × (E →L[𝕜] 𝕜)} (hw₀ : w₀.1 ∈ c.target)
    (hc : ContMDiffAt I 𝓘(𝕜, E) 1 c (c.symm w₀.1)) :
    ContinuousAt (fun w : E × (E →L[𝕜] 𝕜) ↦ (TotalSpace.mk' (E →L[𝕜] 𝕜) (c.symm w.1)
      (w.2 ∘L mfderiv I 𝓘(𝕜, E) c (c.symm w.1)) : CotangentBundle I M)) w₀ := by
  have hg : ContinuousAt (fun w : E × (E →L[𝕜] 𝕜) ↦ c.symm w.1) w₀ :=
    ContinuousAt.comp (g := c.symm) (f := Prod.fst) (c.continuousAt_symm hw₀)
      continuous_fst.continuousAt
  -- The covector `p` of `E` at `c (c⁻¹ y)`, continuous through the global coordinates
  -- `T*E ≃ E × E*`.
  have hΨ : ContinuousAt (fun w : E × (E →L[𝕜] 𝕜) ↦
      (TotalSpace.mk' (E →L[𝕜] 𝕜) (c (c.symm w.1)) w.2 : CotangentBundle 𝓘(𝕜, E) E)) w₀ := by
    simpa only [Function.comp_def, modelSpaceDiffeomorph_symm_apply] using
      (modelSpaceDiffeomorph E).symm.continuous.continuousAt.comp
        ((ContinuousAt.comp (g := c) (f := fun w : E × (E →L[𝕜] 𝕜) ↦ c.symm w.1)
          (c.continuousAt (c.map_target hw₀)) hg).prodMk continuous_snd.continuousAt)
  exact continuousAt_mk_comp_mfderiv (f := c) (fun _ ↦ rfl) hΨ hg hc

/-- *Neighbourhoods of covectors read through a chart.* Let {lean}`c` be an open partial
homeomorphism of {lean}`M` into its model space {lean}`E`, differentiable with its inverse and
$`C^1` at {lean}`x ∈ c.source`. A property of covectors of {lean}`M` holding near the covector
{lean}`ξ` at {lean}`x` holds, read in {lean}`c`, near the reading $`(c x, \xi \circ D(c^{-1})(c x))`
of {lean}`ξ`: for $`(y, p)` near it, $`y` lies in the chart target and the property holds at the
covector $`p \circ Dc(c^{-1}(y))` at $`c^{-1} y`, whose reading in {lean}`c` is $`p`
({name}`OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_comp_mfderiv_symm`). -/
theorem eventually_mk_symm_comp_mfderiv_of_eventually {c : OpenPartialHomeomorph M E}
    (hc : c.MDifferentiable I 𝓘(𝕜, E)) {x : M} (hx : x ∈ c.source)
    (hcx : ContMDiffAt I 𝓘(𝕜, E) 1 c x) {ξ : TangentSpace I x →L[𝕜] 𝕜}
    {Q : CotangentBundle I M → Prop}
    (h : ∀ᶠ p in 𝓝 (TotalSpace.mk' (E →L[𝕜] 𝕜) x ξ : CotangentBundle I M), Q p) :
    ∀ᶠ w : E × (E →L[𝕜] 𝕜) in 𝓝 (c x, ξ ∘L mfderiv 𝓘(𝕜, E) I c.symm (c x)),
      w.1 ∈ c.target ∧ Q (TotalSpace.mk' (E →L[𝕜] 𝕜) (c.symm w.1)
        (w.2 ∘L mfderiv I 𝓘(𝕜, E) c (c.symm w.1))) := by
  have hy₀ : c x ∈ c.target := c.map_source hx
  -- Pulling the reading of `ξ` back through `c` gives `ξ`.
  have hw₀ : (TotalSpace.mk' (E →L[𝕜] 𝕜) (c.symm (c x))
      ((ξ ∘L mfderiv 𝓘(𝕜, E) I c.symm (c x)) ∘L mfderiv I 𝓘(𝕜, E) c (c.symm (c x))) :
        CotangentBundle I M) = TotalSpace.mk' (E →L[𝕜] 𝕜) x ξ := by
    rw [c.left_inv hx]
    congr 1
    ext v
    exact congr_arg ξ congr($(hc.symm_comp_deriv hx) v)
  have hcont := continuousAt_mk_symm_comp_mfderiv
    (w₀ := (c x, ξ ∘L mfderiv 𝓘(𝕜, E) I c.symm (c x))) hy₀ (by rwa [c.left_inv hx])
  filter_upwards [hcont.eventually (hw₀ ▸ h),
    continuous_fst.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hy₀)] with w hw hwt
  exact ⟨hwt, hw⟩

end Chart

end TauCeti.CotangentBundle
