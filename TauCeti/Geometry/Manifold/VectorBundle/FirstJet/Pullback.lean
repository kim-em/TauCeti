/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Topology.VectorBundle.Coordinates
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback and restriction of first-jet bundles

Let $`V \to M` be a $`C^1` vector bundle with model fibre $`F` and $`f : N \to M` a $`C^1` map. The
first jet of the pulled-back section $`s \circ f` of $`f\cdot V` at $`x` only depends on the first
jet of $`s` at $`f(x)`: its value is $`s(f(x))`, and by the chain rule its derivative is the
derivative of $`s` composed with the differential $`df_x`. This file constructs the resulting map of
first jets

$`f^* : J^1V_{f(x)} \to J^1(f^*V)_x`,  $`(v, A) \mapsto (v, A \circ df_x)`,

in the charts and trivializations at $`f(x)` and $`x` (the trivialization of $`f\cdot V` at $`x` is
the pullback of the trivialization of $`V` at $`f(x)`), and proves that it is the pullback of first
jets.

The pullback of first jets is functorial, and it is a $`C^n` section of the bundle
$`\operatorname{Hom}(f^*J^1V, J^1(f^*V))` when $`f` is $`C^{n+1}`. Read in the first-jet charts at
$`f x_0` and $`x_0`, it is $`(v, A) \mapsto (v, A \circ D)`, where $`D` is the derivative of $`f`
written in the charts of $`M` and $`N` at $`f x_0` and $`x_0`; no derivative of the transition maps
of $`V` enters, since both charts use the trivialization of $`V` at $`f x_0`. So the pullback of a
$`C^n` section of $`J^1V` is a $`C^n` section of $`J^1(f\cdot V)`. For a diffeomorphism
$`\Phi : N \simeq M`, this is the pullback $`J^1V \to J^1(\Phi^*V)` of first-jet bundles by a base
diffeomorphism.

## Main definitions and results

* {forward}`TauCeti.FirstJetBundle.pullbackMap` applied to $`f` and $`x`: the continuous linear map
  (over $`\Bbbk`) from $`J^1V_{f(x)}` to $`J^1(f^*V)_x`.
* {forward}`TauCeti.FirstJetBundle.pullbackMap_jet`: it sends $`j^1s(f x)` to $`j^1(s \circ f)(x)`
  for a section $`s` differentiable at $`f(x)`.
* {forward}`TauCeti.FirstJetBundle.value_pullbackMap` and
  {forward}`TauCeti.FirstJetBundle.pullbackMap_ofDeriv`: it lies over the identity of
  $`V_{f x} = (f\cdot V)_x` on values and is precomposition with $`df_x` on
  $`\operatorname{Hom}(T_{f x}M, V_{f x})`, so it is a morphism of the first-jet exact sequences
  $`0 \to \operatorname{Hom}(TM, V) \to J^1V \to V \to 0`.
* {forward}`TauCeti.FirstJetBundle.pullbackEquiv`: along a local diffeomorphism at $`x`, for
  instance a diffeomorphism $`\Phi : N \simeq M`, the pullback of first jets is a continuous linear
  equivalence (over $`\Bbbk`) between $`J^1V_{f(x)}` and $`J^1(f^*V)_x`, since $`df_x` is
  invertible.
* {forward}`TauCeti.FirstJetBundle.pullbackMap_snd_of_coe_eq_subtype_val`: for an open set
  $`U \subseteq M`, the pullback along the inclusion $`U \to M` is the identity in coordinates,
  since the differential of the inclusion is the identity. This is the restriction
  $`J^1V_x \simeq J^1(V|_U)_x` of first jets to $`U`; by
  {forward (full := TauCeti.FirstJetBundle.pullbackMap_jet)}`pullbackMap_jet` it sends the first jet
  of a section to the first jet of its restriction.
* {forward}`TauCeti.FirstJetBundle.pullbackMap_id` and
  {forward}`TauCeti.FirstJetBundle.pullbackMap_comp`: functoriality,
  $`\operatorname{id}^* = \operatorname{id}` and $`(f \circ g)^* = g^* \circ f^*`.
* {forward}`TauCeti.FirstJetBundle.inCoordinates_pullbackMap`: in the first-jet charts at $`f x_0`
  and $`x_0`, the pullback is $`(v, A) \mapsto (v, A \circ D)` with $`D` the chart derivative of
  $`f`.
* {forward}`TauCeti.FirstJetBundle.contMDiffAt_pullbackMap` and
  {forward}`TauCeti.FirstJetBundle.contMDiff_pullbackMap`: the pullback along a $`C^{n+1}` map is a
  $`C^n` section of $`\operatorname{Hom}(f^*J^1V, J^1(f^*V))`.
* {forward}`TauCeti.FirstJetBundle.contMDiffAt_pullbackMap_apply` and
  {forward}`TauCeti.FirstJetBundle.contMDiff_pullbackMap_apply`: the pullback of a $`C^n` section of
  $`J^1V` along a $`C^{n+1}` map is a $`C^n` section of $`J^1(f\cdot V)`.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_,
  §§12.16–12.17.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners 𝕜 E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I 1 M] [IsManifold J 1 N]

section

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]

section Pullback

variable (f : C^1⟮J, N; I, M⟯)

/-- *The pullback of first jets* $`J^1V_{f(x)} \to J^1(f^*V)_x` along a $`C^1` map {lean}`f`: in the
charts and trivializations at {lean}`f x` and {lean}`x`, it keeps the value coordinate and
precomposes the derivative coordinate with the differential $`df_x`. It is the first-jet
transformation {name}`ContinuousLinearMap.firstJetPullback` with identity fibre map and base
derivative $`df_x`. -/
def pullbackMap (x : N) :
    FirstJetBundle I F V (f x) →L[𝕜] FirstJetBundle J F ((f : N → M) *ᵖ V) x :=
  (ContinuousLinearMap.id 𝕜 F).firstJetPullback 0 (mfderiv J I f x)

variable {I J F}

/-- The pullback of first jets keeps the value coordinate. -/
@[simp]
theorem pullbackMap_fst (x : N) (j : FirstJetBundle I F V (f x)) :
    (pullbackMap I J F f x j).1 = j.1 :=
  congrArg Prod.fst (ContinuousLinearMap.firstJetPullback_apply _ _ _ j)

/-- The pullback of first jets precomposes the derivative coordinate with the differential of
{lean}`f`. -/
@[simp]
theorem pullbackMap_snd (x : N) (j : FirstJetBundle I F V (f x)) :
    (pullbackMap I J F f x j).2 = j.2.comp (mfderiv J I f x) :=
  (congrArg Prod.snd (ContinuousLinearMap.firstJetPullback_apply _ _ _ j)).trans (by
    -- What remains is `j.2.comp (mfderiv J I f x)`, with the tangent spaces read as model spaces.
    simp only [ContinuousLinearMap.flip_zero, zero_apply, zero_add, ContinuousLinearMap.id_comp]
    exact (rfl))

/-- *First jets pull back by the chain rule.* The pullback of the first jet of a section {lean}`s`
differentiable at {lean}`f x` is the first jet at {lean}`x` of the pulled-back section $`s \circ f`.
-/
theorem pullbackMap_jet {s : ∀ y, V y} {x : N}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (f x)) :
    pullbackMap I J F f x (jet I F s (f x)) =
      jet (V := (f : N → M) *ᵖ V) J F (fun y ↦ s (f y)) x := by
  -- The section `s` read in the trivialization at `f x`.
  set g : M → F := fun y ↦ (trivializationAt F V (f x) ⟨y, s y⟩).2
  have hg : MDifferentiableAt I 𝓘(𝕜, F) g (f x) :=
    ((trivializationAt F V (f x)).mdifferentiableAt_section_iff I s
      (mem_baseSet_trivializationAt F V (f x))).1 hs
  -- The trivialization of `f*V` at `x` is the pullback of the trivialization of `V` at `f x`, so
  -- the pulled-back section reads as `g ∘ f` in it, with value `g (f x)` at `x`.
  have hgf : (fun y ↦ (trivializationAt F ((f : N → M) *ᵖ V) x ⟨y, s (f y)⟩).2) = g ∘ f := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
    rfl
  refine Prod.ext ((pullbackMap_fst f x _).trans ((jet_fst I F s (f x)).trans
    ((congrFun hgf x).symm.trans (jet_fst (V := (f : N → M) *ᵖ V) J F (fun y ↦ s (f y)) x).symm)))
    ((pullbackMap_snd f x _).trans ?_)
  -- By the chain rule, the derivative of `g ∘ f` at `x` is `dg_{f x} ∘ df_x`.
  have hd := mfderiv_comp x hg (f.contMDiff.mdifferentiableAt one_ne_zero)
  rw [← hgf] at hd
  exact (congrArg (fun A : E →L[𝕜] F ↦ A.comp (mfderiv J I f x))
    (jet_snd_eq_mfderiv I F s (f x))).trans
    (hd.symm.trans (jet_snd_eq_mfderiv (V := (f : N → M) *ᵖ V) J F (fun y ↦ s (f y)) x).symm)

/-- The pullback of first jets lies over the identity of $`V_{f x} = (f\cdot V)_x` on values. -/
@[simp]
theorem value_pullbackMap (x : N) (j : FirstJetBundle I F V (f x)) :
    value J F x (pullbackMap I J F f x j) = value I F (f x) j := by
  rw [value_apply, value_apply, pullbackMap_fst]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
  exact (trivializationAt F V (f x)).symm_pullback f (mem_baseSet_trivializationAt F V (f x)) j.1

end Pullback

section LocalDiffeomorph

variable (f : C^1⟮J, N; I, M⟯) {x : N} (hf : IsLocalDiffeomorphAt J I 1 f x)

/-- *The pullback of first jets along a local diffeomorphism* {lean}`f` at {lean}`x` is a continuous
linear equivalence (over $`\Bbbk`) between $`J^1V_{f(x)}` and $`J^1(f^*V)_x`: the differential
$`df_x` is invertible, so precomposition with it is invertible on the derivative coordinate. This
covers diffeomorphisms and the inclusions of open subsets, along which it is the restriction of
first jets. -/
def pullbackEquiv : FirstJetBundle I F V (f x) ≃L[𝕜] FirstJetBundle J F ((f : N → M) *ᵖ V) x :=
  (ContinuousLinearEquiv.refl 𝕜 F).firstJetPullback 0
    (hf.mfderivToContinuousLinearEquiv one_ne_zero)

variable {I J F}

/-- The pullback of first jets along a local diffeomorphism is the pullback of first jets along
the underlying $`C^1` map. -/
@[simp]
theorem pullbackEquiv_apply (j : FirstJetBundle I F V (f x)) :
    pullbackEquiv I J F f hf j = pullbackMap I J F f x j :=
  -- The underlying map of `firstJetPullback` of equivalences is `firstJetPullback` of their
  -- underlying maps, here the identity and the differential `df_x`.
  DFunLike.congr_fun (ContinuousLinearEquiv.coe_firstJetPullback (E := E) (E' := E')
    (ContinuousLinearEquiv.refl 𝕜 F) 0 (hf.mfderivToContinuousLinearEquiv one_ne_zero)) j

/-- The inverse of the pullback of first jets along a local diffeomorphism keeps the value
coordinate. -/
@[simp]
theorem pullbackEquiv_symm_apply_fst (j : FirstJetBundle J F ((f : N → M) *ᵖ V) x) :
    ((pullbackEquiv I J F f hf).symm j).1 = j.1 :=
  congrArg Prod.fst (ContinuousLinearEquiv.firstJetPullback_symm_apply _ _ _ j)

/-- The inverse of the pullback of first jets along a local diffeomorphism precomposes the
derivative coordinate with the inverse of the differential of {lean}`f`. -/
@[simp]
theorem pullbackEquiv_symm_apply_snd (j : FirstJetBundle J F ((f : N → M) *ᵖ V) x) :
    ((pullbackEquiv I J F f hf).symm j).2 =
      j.2.comp ((hf.mfderivToContinuousLinearEquiv one_ne_zero).symm :
        TangentSpace I (f x) →L[𝕜] TangentSpace J x) := by
  refine (congrArg Prod.snd (ContinuousLinearEquiv.firstJetPullback_symm_apply _ _ _ j)).trans ?_
  simp only [ContinuousLinearMap.flip_zero, zero_apply, sub_zero, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp]
  -- What remains is the same composite, with the tangent spaces read as model spaces.
  exact (rfl)

end LocalDiffeomorph

/-! ### Functoriality -/

/-- *The pullback of first jets along the identity is the identity.* -/
theorem pullbackMap_id (x : M) (j : FirstJetBundle I F V x) :
    pullbackMap I I F ContMDiffMap.id x j = j :=
  Prod.ext (pullbackMap_fst ContMDiffMap.id x j) ((pullbackMap_snd ContMDiffMap.id x j).trans
    (congrArg (fun A : TangentSpace I x →L[𝕜] TangentSpace I x ↦ j.2.comp A) (mfderiv_id (I := I))))

/-- *The pullback of first jets is functorial*: pulling back along $`f \circ g` is pulling back
along {lean}`f` and then along {lean}`g`, since $`d(f \circ g)_z = df_{g z} \circ dg_z`. The first
jets of $`(f \circ g)\cdot V = g\cdot(f\cdot V)` are compared in the same coordinates. -/
theorem pullbackMap_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
    [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H'' P] [IsManifold K 1 P] (f : C^1⟮J, N; I, M⟯) (g : C^1⟮K, P; J, N⟯) (z : P)
    (j : FirstJetBundle I F V (f (g z))) :
    pullbackMap I K F (f.comp g) z j = pullbackMap J K F g z (pullbackMap I J F f (g z) j) := by
  -- The point `(f.comp g) z` is `f (g z)` only by `ContMDiffMap.comp_apply`, so the coordinate
  -- lemmas are applied to the jet `j` as terms rather than rewritten.
  have hfg : (f.comp g : P → M) = f ∘ g := funext (ContMDiffMap.comp_apply f g)
  refine Prod.ext ((pullbackMap_fst (f.comp g) z j).trans
    ((pullbackMap_fst g z _).trans (pullbackMap_fst f (g z) j)).symm)
    ((pullbackMap_snd (f.comp g) z j).trans ?_)
  have hd : mfderiv K I (f.comp g) z = (mfderiv J I f (g z)).comp (mfderiv K J g z) := by
    rw [hfg]
    exact mfderiv_comp z (f.contMDiff.mdifferentiableAt one_ne_zero)
      (g.contMDiff.mdifferentiableAt one_ne_zero)
  rw [pullbackMap_snd g z, pullbackMap_snd f (g z)]
  exact (congrArg (fun A : TangentSpace K z →L[𝕜] TangentSpace I (f (g z)) ↦ j.2.comp A) hd).trans
    (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- *Restriction of first jets to an open set* $`U \subseteq M` is the identity in coordinates: the
pullback of first jets along the inclusion $`U \to M` (any $`C^1` map {lean}`ι` with underlying
function {name}`Subtype.val`), whose differential is the identity, keeps the derivative coordinate.
With {name}`pullbackMap_fst` this identifies the first jets of $`V|_U` at {lean}`x` with those of
{lean}`V`, and {name}`pullbackMap_jet` makes this identification send the first jet of a section to
the first jet of its restriction. -/
theorem pullbackMap_snd_of_coe_eq_subtype_val (U : Opens M) {ι : C^1⟮I, U; I, M⟯}
    (hι : (ι : U → M) = Subtype.val) (x : U) (j : FirstJetBundle I F V (ι x)) :
    (pullbackMap I I F ι x j).2 = j.2 := by
  rw [pullbackMap_snd, hι, Manifold.mfderiv_subtype_val]
  -- The canonical identification of the tangent spaces of `U` and `M` is the identity on vectors.
  exact ContinuousLinearMap.ext fun v ↦
    congrArg j.2 (Manifold.tangentSpaceOpenEquiv_apply (I := I) x v)

/-! ### The pullback in first-jet charts -/

section Coordinates

variable {I J F} (f : C^1⟮J, N; I, M⟯)

omit [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I] in
/-- The chart derivative of the pullback $`s \circ f` of the affine section $`s` with coordinates
{lean}`p` at {lean}`f y` in the first-jet chart at {lean}`f x₀`: near {lean}`f y` the section $`s`
reads as the affine map $`w \mapsto p_1 + p_2(\varphi(w) - \varphi(f(y)))` in the chart $`\varphi`
at {lean}`f x₀`, so $`s \circ f` reads as this map after {lean}`f` written in charts, whose
derivative is $`p_2 \circ D`. -/
private theorem fderivWithin_localRep_pullback_affineSection {x₀ y : N}
    (hy : y ∈ (chartAt H' x₀).source) (hfy : f y ∈ baseSet (H := H) F V (f x₀))
    (p : F × (E →L[𝕜] F)) :
    fderivWithin 𝕜 (localRep J F (V := (f : N → M) *ᵖ V)
        (fun z ↦ affineSection I F (V := V) (f x₀) (f y) p.1 p.2 (f z)) x₀) (range J)
        (extChartAt J x₀ y) =
      p.2.comp (fderivWithin 𝕜 (writtenInExtChartAt J I x₀ f) (range J) (extChartAt J x₀ y)) := by
  have hy' : y ∈ (extChartAt J x₀).source := by rwa [extChartAt_source]
  have hmem : extChartAt J x₀ y ∈ range J :=
    extChartAt_target_subset_range x₀ ((extChartAt J x₀).map_source hy')
  have ht : Tendsto (fun z ↦ f ((extChartAt J x₀).symm z)) (𝓝[range J] extChartAt J x₀ y)
      (𝓝 (f y)) :=
    (f.contMDiff.continuous.tendsto y).comp (map_extChartAt_symm_nhdsWithin_range' hy').le
  have hrep : localRep J F (V := (f : N → M) *ᵖ V)
      (fun z ↦ affineSection I F (V := V) (f x₀) (f y) p.1 p.2 (f z)) x₀ =ᶠ[𝓝[range J]
      extChartAt J x₀ y] fun z ↦ p.1 + p.2 (writtenInExtChartAt J I x₀ f z -
        extChartAt I (f x₀) (f y)) := by
    filter_upwards [ht.eventually (eventually_trivializationAt_affineSection I F hfy (f y) p.1 p.2)]
      with z hz
    rw [localRep_pullback, hz]
    simp only [writtenInExtChartAt, Function.comp_apply]
  -- The chart derivative of `f` at `y` exists since `f` is differentiable there.
  have hD : DifferentiableWithinAt 𝕜 (writtenInExtChartAt J I x₀ f) (range J)
      (extChartAt J x₀ y) := by
    exact ((mdifferentiableAt_iff_of_mem_source hy ((mem_baseSet_iff F V).1 hfy).2).1
      (f.contMDiff.mdifferentiableAt one_ne_zero)).2
  rw [hrep.fderivWithin_eq_of_mem hmem]
  exact ((p.2.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt J x₀ y)
    (hD.hasFDerivWithinAt.sub_const (extChartAt I (f x₀) (f y)))).const_add p.1).fderivWithin
    (J.uniqueDiffOn _ hmem)

/-- *The pullback of first jets in first-jet charts.* Read in the first-jet chart of {lean}`V` at
{lean}`f x₀` and the first-jet chart of $`f\cdot V` at {lean}`x₀`, the pullback of first jets at a
point {lean}`y` of their domains keeps the value coordinate and precomposes the derivative
coordinate with the derivative $`D` of {lean}`f` written in the charts at {lean}`x₀` and
{lean}`f x₀`: $`(v, A) \mapsto (v, A \circ D)`. -/
theorem inCoordinates_pullbackMap {x₀ y : N} (hy : y ∈ (chartAt H' x₀).source)
    (hfy : f y ∈ baseSet (H := H) F V (f x₀)) :
    ContinuousLinearMap.inCoordinates (F × (E →L[𝕜] F)) ((f : N → M) *ᵖ (FirstJetBundle I F V))
        (F × (E' →L[𝕜] F)) (FirstJetBundle J F ((f : N → M) *ᵖ V)) x₀ y x₀ y
        (pullbackMap I J F f y) =
      (ContinuousLinearMap.id 𝕜 F).firstJetPullback 0
        (fderivWithin 𝕜 (writtenInExtChartAt J I x₀ f) (range J) (extChartAt J x₀ y)) := by
  have hfy' := (mem_baseSet_iff F V).1 hfy
  have hyV : y ∈ baseSet (H := H') F ((f : N → M) *ᵖ V) x₀ :=
    (mem_baseSet_iff _ _).2 ⟨by
      simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
        Trivialization.pullback_baseSet, mem_preimage] using hfy'.1, hy⟩
  have hyJ : f y ∈ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) (f x₀)).baseSet := by
    rwa [baseSet_trivializationAt]
  refine ContinuousLinearMap.ext fun p ↦ ?_
  -- The jet over `f y` with coordinates `p` in the first-jet chart at `f x₀` is the first jet of
  -- the affine section `s` with these coordinates, and its pullback is the first jet of `s ∘ f`.
  set s := affineSection I F (V := V) (f x₀) (f y) p.1 p.2
  have hs :=
    (contMDiffAt_affineSection (n := 1) I F hfy (f y) p.1 p.2).mdifferentiableAt one_ne_zero
  have hsym : (trivializationAt (F × (E →L[𝕜] F)) ((f : N → M) *ᵖ (FirstJetBundle I F V)) x₀).symmL
      𝕜 y p = jet I F s (f y) := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_symmL_apply]
    rw [Trivialization.symmL_apply _ hyJ]
    have h := jet_affineSection I F hfy
      ((trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) (f x₀)).symm (f y) p)
    rw [Trivialization.apply_mk_symm _ hyJ] at h
    exact h.symm
  have hsf : MDifferentiableAt J (J.prod 𝓘(𝕜, F))
      (fun z ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) z (s (f z))) y :=
    ((Pullback.contMDiffAt_iff (n := 1) f f.contMDiff.contMDiffAt).2
      ⟨contMDiffAt_id, (contMDiffAt_affineSection (n := 1) I F hfy (f y) p.1 p.2).comp y
        f.contMDiff.contMDiffAt⟩).mdifferentiableAt one_ne_zero
  have hcoord : ContinuousLinearMap.inCoordinates (F × (E →L[𝕜] F))
      ((f : N → M) *ᵖ (FirstJetBundle I F V)) (F × (E' →L[𝕜] F))
      (FirstJetBundle J F ((f : N → M) *ᵖ V)) x₀ y x₀ y (pullbackMap I J F f y) p =
      (trivializationAt (F × (E' →L[𝕜] F)) (FirstJetBundle J F ((f : N → M) *ᵖ V)) x₀
        ).continuousLinearMapAt 𝕜 y (pullbackMap I J F f y (jet I F s (f y))) := by
    rw [← hsym]
    -- `inCoordinates` is by definition the composite of the two charts with the map; the fibres
    -- of `f*J¹V` and `J¹V` over `y` and `f y` agree only after unfolding the pullback, so the
    -- composite cannot be split by `ContinuousLinearMap.comp_apply`.
    rfl
  -- The pulled-back section `s ∘ f` is a section of `f*V` only after unfolding the pullback, so
  -- the chart lemmas for its jet are applied as terms rather than rewritten.
  rw [hcoord, pullbackMap_jet f hs]
  have hyJ' : y ∈ (trivializationAt (F × (E' →L[𝕜] F))
      (FirstJetBundle J F ((f : N → M) *ᵖ V)) x₀).baseSet := by
    rwa [baseSet_trivializationAt]
  refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hyJ' _).trans
    ((trivializationAt_jet J F hsf hyV).trans ?_)
  -- The value of `s` at `f y` is `p.1`, and the chart derivative of `s ∘ f` is `p.2 ∘ D`.
  rw [ContinuousLinearMap.firstJetPullback_apply, fderivWithin_localRep_pullback_affineSection f hy
    hfy, Pullback.trivializationAt_snd, Pullback.lift_mk,
    (eventually_trivializationAt_affineSection I F hfy (f y) p.1 p.2).self_of_nhds]
  simp

/-- *The pullback of first jets along a $`C^{n+1}` map is a $`C^n` bundle morphism*: if {lean}`f` is
$`C^{n+1}` at {lean}`x₀`, then $`y \mapsto f^*_y` is a $`C^n` section at {lean}`x₀` of
$`\operatorname{Hom}(f^*J^1V, J^1(f^*V))`. In the first-jet charts it is
$`(v, A) \mapsto (v, A \circ D)` with $`D` the chart derivative of {lean}`f`
({name}`TauCeti.FirstJetBundle.inCoordinates_pullbackMap`), which is $`C^n`. -/
theorem contMDiffAt_pullbackMap {n : ℕ∞ω} {x₀ : N} (hf : ContMDiffAt J I (n + 1) f x₀) :
    ContMDiffAt J (J.prod 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] F × (E' →L[𝕜] F))) n
      (fun y ↦ TotalSpace.mk' ((F × (E →L[𝕜] F)) →L[𝕜] F × (E' →L[𝕜] F))
        (E := fun y ↦ ((f : N → M) *ᵖ (FirstJetBundle I F V)) y →L[𝕜]
          FirstJetBundle J F ((f : N → M) *ᵖ V) y) y (pullbackMap I J F f y)) x₀ := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  have hx₀ : extChartAt J x₀ x₀ ∈ range J :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  -- The chart derivative `D` of `f` is `C^n` within `range J`, so `(v, A) ↦ (v, A ∘ D)` is too.
  have hg : ContDiffWithinAt 𝕜 (n + 1) (writtenInExtChartAt J I x₀ f) (range J)
      (extChartAt J x₀ x₀) := (contMDiffAt_iff.1 hf).2
  have hQ := (contDiffWithinAt_const (c := ContinuousLinearMap.id 𝕜 F)).firstJetPullback
    (contDiffWithinAt_const (c := (0 : E' →L[𝕜] F →L[𝕜] F)))
    (hg.fderivWithin_right J.uniqueDiffOn le_rfl hx₀)
  have hQ' : ContMDiffAt J 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] F × (E' →L[𝕜] F)) n
      (fun y ↦ (ContinuousLinearMap.id 𝕜 F).firstJetPullback 0
        (fderivWithin 𝕜 (writtenInExtChartAt J I x₀ f) (range J) (extChartAt J x₀ y))) x₀ := by
    rw [← contMDiffWithinAt_univ]
    exact (contMDiffWithinAt_iff_contDiffWithinAt.2 hQ).comp x₀
      contMDiffAt_extChartAt.contMDiffWithinAt fun y _ ↦ by
        rw [extChartAt_coe]; exact mem_range_self _
  refine hQ'.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H' x₀).open_source.mem_nhds (mem_chart_source H' x₀),
    hf.continuousAt.preimage_mem_nhds
      ((isOpen_baseSet (H := H) F V (f x₀)).mem_nhds (mem_baseSet_self F V (f x₀)))] with y hy hfy
  exact inCoordinates_pullbackMap f hy hfy

/-- *The pullback of first jets along a $`C^{n+1}` map is a $`C^n` bundle morphism*: if {lean}`f` is
$`C^{n+1}`, then $`y \mapsto f^*_y` is a $`C^n` section of
$`\operatorname{Hom}(f^*J^1V, J^1(f^*V))`. -/
theorem contMDiff_pullbackMap {n : ℕ∞ω} (hf : ContMDiff J I (n + 1) f) :
    ContMDiff J (J.prod 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] F × (E' →L[𝕜] F))) n
      fun y ↦ TotalSpace.mk' ((F × (E →L[𝕜] F)) →L[𝕜] F × (E' →L[𝕜] F))
        (E := fun y ↦ ((f : N → M) *ᵖ (FirstJetBundle I F V)) y →L[𝕜]
          FirstJetBundle J F ((f : N → M) *ᵖ V) y) y (pullbackMap I J F f y) :=
  fun x₀ ↦ contMDiffAt_pullbackMap f (hf x₀)

/-- *Pullback of $`C^n` sections of first-jet bundles.* If {lean}`σ` is a section of $`J^1V` which
is $`C^n` at {lean}`f x₀`, and {lean}`f` is $`C^{n+1}` at {lean}`x₀`, then its pullback
$`y \mapsto f^*_y(\sigma(f(y)))` is a section of $`J^1(f\cdot V)` which is $`C^n` at {lean}`x₀`. -/
theorem contMDiffAt_pullbackMap_apply {n : ℕ∞ω} {σ : ∀ x, FirstJetBundle I F V x} {x₀ : N}
    (hf : ContMDiffAt J I (n + 1) f x₀)
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) x (σ x)) (f x₀)) :
    ContMDiffAt J (J.prod 𝓘(𝕜, F × (E' →L[𝕜] F))) n
      (fun y ↦ TotalSpace.mk' (F × (E' →L[𝕜] F)) (E := FirstJetBundle J F ((f : N → M) *ᵖ V)) y
        (pullbackMap I J F f y (σ (f y)))) x₀ := by
  have hf' : ContMDiffAt J I n f x₀ := hf.of_le le_self_add
  -- `y ↦ σ (f y)` is a `C^n` section of `f*J¹V`, to which the `C^n` bundle morphism applies.
  have hσf : ContMDiffAt J (J.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F))
        (E := (f : N → M) *ᵖ (FirstJetBundle I F V)) y (σ (f y))) x₀ :=
    (Pullback.contMDiffAt_iff f hf').2 ⟨contMDiffAt_id, hσ.comp x₀ hf'⟩
  exact ContMDiffAt.clm_bundle_apply (E₁ := (f : N → M) *ᵖ (FirstJetBundle I F V))
    (E₂ := FirstJetBundle J F ((f : N → M) *ᵖ V)) (contMDiffAt_pullbackMap f hf) hσf

/-- *Pullback of $`C^n` sections of first-jet bundles.* If {lean}`σ` is a $`C^n` section of $`J^1V`
and {lean}`f` is $`C^{n+1}`, then its pullback $`y \mapsto f^*_y(\sigma(f(y)))` is a $`C^n` section
of $`J^1(f\cdot V)`. -/
theorem contMDiff_pullbackMap_apply {n : ℕ∞ω} {σ : ∀ x, FirstJetBundle I F V x}
    (hf : ContMDiff J I (n + 1) f)
    (hσ : ContMDiff I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) x (σ x))) :
    ContMDiff J (J.prod 𝓘(𝕜, F × (E' →L[𝕜] F))) n
      fun y ↦ TotalSpace.mk' (F × (E' →L[𝕜] F)) (E := FirstJetBundle J F ((f : N → M) *ᵖ V)) y
        (pullbackMap I J F f y (σ (f y))) :=
  fun x₀ ↦ contMDiffAt_pullbackMap_apply f (hf x₀) (hσ (f x₀))

end Coordinates

end

section Kernel

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

variable {I J F}

/-- On the kernel $`\operatorname{Hom}(T_{f x}M, V_{f x})` of the first-jet sequence, the pullback
of first jets is precomposition with the differential $`df_x`. -/
@[simp]
theorem pullbackMap_ofDeriv (f : C^1⟮J, N; I, M⟯) (x : N)
    (L : TangentSpace I (f x) →L[𝕜] V (f x)) :
    pullbackMap I J F f x (ofDeriv I F (f x) L) =
      ofDeriv (V := (f : N → M) *ᵖ V) J F x (L.comp (mfderiv J I f x)) := by
  -- The trivialization of `f*V` at `x` reads `V_{f x}` as the trivialization of `V` at `f x` does.
  have h := ((trivializationAt F V (f x)).continuousLinearMapAt_pullback (𝕜 := 𝕜) f x).symm
  refine Prod.ext ((pullbackMap_fst f x _).trans
    ((ofDeriv_fst I F (f x) L).trans (ofDeriv_fst J F x _).symm)) ((pullbackMap_snd f x _).trans ?_)
  exact ((congrArg (fun A : E →L[𝕜] F ↦ A.comp (mfderiv J I f x)) (ofDeriv_snd I F (f x) L)).trans
    ((congrArg (fun A : V (f x) →L[𝕜] F ↦ (A.comp L).comp (mfderiv J I f x)) h).trans
      (ContinuousLinearMap.comp_assoc _ _ _))).trans
    (ofDeriv_snd (V := (f : N → M) *ᵖ V) J F x (L.comp (mfderiv J I f x))).symm

end Kernel

end FirstJetBundle

end TauCeti
