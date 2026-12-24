/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol
public import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The bundle of $`1`-jets is the first-jet bundle

A vector bundle $`V \to M` with model fibre $`F`, over a boundaryless manifold modelled on $`E`, has
two constructions of its jets of order one. The first-jet bundle {name}`TauCeti.FirstJetBundle` has
fibre $`F \times (E \to_{L[\Bbbk]} F)`, the value and the chart derivative of a local representative
of a section, with the first-order chain and product rules as coordinate changes. The bundle of
$`r`-jets {name}`TauCeti.JetBundle` at $`r = 1` has fibre the symmetric $`1`-jets
{name}`TauCeti.SymmetricJet` over 𝕜 from $`E` to $`F` of order $`1`, the components of order zero
and one of a local representative, with the coordinate changes of symmetric jets. This file shows
that they agree. Below, $`J_1V` denotes the bundle of $`1`-jets {name}`TauCeti.JetBundle` of $`I`,
$`F`, $`V` at order $`1` and $`J^1V` the first-jet bundle {name}`TauCeti.FirstJetBundle` of $`I`,
$`F`, $`V`.

The fibres are identified by {name}`TauCeti.SymmetricJet.oneEquiv`, which reads the component of
order zero as a vector and the component of order one as a continuous linear map. It intertwines the
two coordinate changes on every chart overlap
({forward}`TauCeti.FirstJetBundle.coordChange_oneEquiv`), since the coordinate change of a symmetric
$`1`-jet is the first-jet transformation of the derivatives of the coordinate maps
({name}`TauCeti.SymmetricJet.oneEquiv_symmetricJetCoordChange`). Both bundles are indexed by the
points of $`M` with the same chart domains, so the fibrewise equivalences
{forward}`TauCeti.JetBundle.firstJetBundleEquiv` form a vector bundle isomorphism: in the preferred
trivializations of the two bundles it is the constant
{name (full := TauCeti.SymmetricJet.oneEquiv)}`oneEquiv`. It is a $`C^n` bundle morphism in both
directions for every $`n`, with no regularity beyond the order one that both bundles need
({forward}`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv`,
{forward}`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv_symm`).

The isomorphism is compatible with the structure of both bundles: it sends the $`1`-jet $`j^1s(x)`
of any section to its first jet ({forward}`TauCeti.JetBundle.firstJetBundleEquiv_jet`), it commutes
with the projections to $`V` ({forward}`TauCeti.JetBundle.value_firstJetBundleEquiv`), and it sends
the top-order jet of a linear map $`L : T_xM \to V_x` to {name}`TauCeti.FirstJetBundle.ofDeriv` of
$`L`, the first jet with value zero and derivative $`L`
({forward}`TauCeti.JetBundle.firstJetBundleEquiv_ofTop`). So it matches the two inclusions of
$`\operatorname{Hom}(T_xM, V_x)`, whose images are the kernel of the truncation to order zero
({name}`TauCeti.JetBundle.range_ofTop`) and the kernel of the projection to $`V`
({name}`TauCeti.FirstJetBundle.range_ofDeriv`), and it identifies the exact sequences
$`0 \to \operatorname{Hom}(TM, V) \to J_1V \to V \to 0` and
$`0 \to \operatorname{Hom}(TM, V) \to J^1V \to V \to 0` of the two constructions. The inverse forms
are {forward}`TauCeti.JetBundle.firstJetBundleEquiv_symm_jet`,
{forward}`TauCeti.JetBundle.value_firstJetBundleEquiv_symm` and
{forward}`TauCeti.JetBundle.firstJetBundleEquiv_symm_ofDeriv`.

## References

* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

open SymmetricJet

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-! The bundle of $`1`-jets {name}`TauCeti.JetBundle` of $`I`, $`F`, $`V` at order $`1` asks for the
smoothness of $`M` and $`V` at the cast {lean}`((1 : ℕ) : ℕ∞ω)` of its order, while the first-jet
bundle asks for it at {lean}`1 : ℕ∞ω`. These local instances supply the former from the latter. -/

local instance instIsManifoldNatCastOne [IsManifold I 1 M] : IsManifold I ((1 : ℕ) : ℕ∞ω) M := by
  rwa [Nat.cast_one]

local instance instContMDiffVectorBundleNatCastOne [ContMDiffVectorBundle 1 F V I] :
    ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F V I := by
  rwa [Nat.cast_one]

/-- *The two coordinate changes of jets of order one agree.* On a chart overlap, the
first-jet coordinate change of the pair read from a symmetric $`1`-jet is the pair read from its
coordinate change of $`1`-jets. -/
theorem FirstJetBundle.coordChange_oneEquiv [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {i j y : M} (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j)
    (A : SymmetricJet 𝕜 E F 1) :
    coordChange I F V i j y (oneEquiv 𝕜 E F A) =
      oneEquiv 𝕜 E F (JetBundle.coordChange I F V 1 i j y A) := by
  rw [coordChange_apply, JetBundle.coordChange_def, oneEquiv_symmetricJetCoordChange
    ((contDiffAt_ext_coord_change_of_mem_baseSet I hi hj).differentiableAt one_ne_zero)
    ((contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hi).1 hj).differentiableAt
      one_ne_zero),
    ContinuousLinearMap.firstJetPullback_apply,
    fiberCoordChange_extChartAt ((mem_baseSet_iff F V).1 hj).2, tangentCoordChange_def,
    I.range_eq_univ, fderivWithin_univ, fderivWithin_univ, ContinuousLinearEquiv.coe_coe]

/-- The coordinate change of $`1`-jets of the symmetric $`1`-jet of a pair is the symmetric $`1`-jet
of its first-jet coordinate change. -/
theorem JetBundle.coordChange_oneEquiv_symm [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {i j y : M} (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j) (p : F × (E →L[𝕜] F)) :
    coordChange I F V 1 i j y ((oneEquiv 𝕜 E F).symm p) =
      (oneEquiv 𝕜 E F).symm (FirstJetBundle.coordChange I F V i j y p) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, ← FirstJetBundle.coordChange_oneEquiv hi hj,
    ContinuousLinearEquiv.apply_symm_apply]

namespace JetBundle

section Equiv

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

variable (I F V) in
/-- *The bundle of $`1`-jets is the first-jet bundle.* At each point, the fibre of $`J_1V` is
identified with that of $`J^1V` by reading the component of order zero of a symmetric $`1`-jet as a
value and its component of order one as a derivative. These fibre maps intertwine the coordinate
changes ({name}`TauCeti.FirstJetBundle.coordChange_oneEquiv`), so they form a vector bundle
isomorphism ({forward}`TauCeti.JetBundle.contMDiff_firstJetBundleEquiv`), and they send $`1`-jets of
sections to their first jets ({forward}`TauCeti.JetBundle.firstJetBundleEquiv_jet`). -/
def firstJetBundleEquiv (x : M) : JetBundle I F V 1 x ≃L[𝕜] FirstJetBundle I F V x :=
  oneEquiv 𝕜 E F

/-- The fibre map of {name}`firstJetBundleEquiv` is {name}`SymmetricJet.oneEquiv`. -/
theorem firstJetBundleEquiv_apply (x : M) (A : JetBundle I F V 1 x) :
    firstJetBundleEquiv I F V x A = oneEquiv 𝕜 E F A :=
  (rfl)

/-- The value coordinate of the image of a $`1`-jet under {name}`firstJetBundleEquiv` is its
component of order zero. -/
@[simp]
theorem firstJetBundleEquiv_apply_fst (x : M) (A : JetBundle I F V 1 x) :
    (firstJetBundleEquiv I F V x A).1 = toJets 𝕜 E F 1 A 0 0 :=
  oneEquiv_apply_fst A

/-- The derivative coordinate of the image of a $`1`-jet under {name}`firstJetBundleEquiv` is its
component of order one. -/
@[simp]
theorem firstJetBundleEquiv_apply_snd (x : M) (A : JetBundle I F V 1 x) :
    (firstJetBundleEquiv I F V x A).2 = continuousMultilinearCurryFin1 𝕜 E F (toJets 𝕜 E F 1 A 1) :=
  oneEquiv_apply_snd A

/-- The inverse fibre map of {name}`firstJetBundleEquiv` is the inverse of
{name}`SymmetricJet.oneEquiv`. -/
theorem firstJetBundleEquiv_symm_apply (x : M) (p : FirstJetBundle I F V x) :
    (firstJetBundleEquiv I F V x).symm p = (oneEquiv 𝕜 E F).symm p :=
  (rfl)

/-- *{name}`firstJetBundleEquiv` sends $`1`-jets of sections to first jets.* For every section
{lean}`s`, with no regularity assumption, the $`1`-jet $`j^1s(x)` of the bundle of $`1`-jets
corresponds to the first jet of {lean}`s` at {lean}`x`: both are the value and the derivative at
{lean}`x` of the local representative of {lean}`s` in the chart and trivialization at {lean}`x`. -/
@[simp]
theorem firstJetBundleEquiv_jet (s : ∀ x, V x) (x : M) :
    firstJetBundleEquiv I F V x (jet I F 1 s x) = FirstJetBundle.jet I F s x := by
  rw [firstJetBundleEquiv_apply, jet_eq_symmetrizeJets_of_eventuallyEq EventuallyEq.rfl,
    oneEquiv_symmetrizeJets_iteratedFDeriv]
  refine Prod.ext ?_ ?_
  · rw [FirstJetBundle.jet_fst, FirstJetBundle.localRep_extChartAt I F s (mem_chart_source H x)]
  · rw [FirstJetBundle.jet_snd, I.range_eq_univ, fderivWithin_univ]

/-- *The inverse of {name}`firstJetBundleEquiv` sends first jets to $`1`-jets.* For every section
{lean}`s`, the first jet of {lean}`s` at {lean}`x` corresponds to its $`1`-jet $`j^1s(x)`. -/
@[simp]
theorem firstJetBundleEquiv_symm_jet (s : ∀ x, V x) (x : M) :
    (firstJetBundleEquiv I F V x).symm (FirstJetBundle.jet I F s x) = jet I F 1 s x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, firstJetBundleEquiv_jet]

/-- {name}`firstJetBundleEquiv` commutes with the projections of the two bundles to {lean}`V`. -/
@[simp]
theorem value_firstJetBundleEquiv (x : M) (A : JetBundle I F V 1 x) :
    FirstJetBundle.value I F x (firstJetBundleEquiv I F V x A) = value x A := by
  rw [FirstJetBundle.value_apply, value_apply, firstJetBundleEquiv_apply_fst]

/-- The inverse of {name}`firstJetBundleEquiv` commutes with the projections of the two bundles to
{lean}`V`. -/
@[simp]
theorem value_firstJetBundleEquiv_symm (x : M) (p : FirstJetBundle I F V x) :
    value x ((firstJetBundleEquiv I F V x).symm p) = FirstJetBundle.value I F x p := by
  rw [← value_firstJetBundleEquiv, ContinuousLinearEquiv.apply_symm_apply]

/-- *{name}`firstJetBundleEquiv` matches the two inclusions of $`\operatorname{Hom}(T_xM, V_x)`.*
The $`1`-jet with only a top component, the continuous linear map $`L : T_xM \to V_x` read as a
multilinear map of one variable, is sent to {lean}`FirstJetBundle.ofDeriv I F x L`, the first jet
with value zero and derivative {lean}`L`. Together with {name}`JetBundle.range_ofTop` (the kernel of
the truncation to order zero) and {name}`FirstJetBundle.range_ofDeriv` (the kernel of the projection
to {lean}`V`), this identifies the two kernels. -/
@[simp]
theorem firstJetBundleEquiv_ofTop [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    firstJetBundleEquiv I F V x
        (ofTop I F V 1 x
          (ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L)) =
      FirstJetBundle.ofDeriv I F x L := by
  set A := ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L
  set B : E [×1]→L[𝕜] F :=
    ((trivializationAt F V x).continuousLinearMapAt 𝕜 x).compContinuousMultilinearMap A
  -- A multilinear map of one variable is symmetric, so the top component of `ofTop A` is `B`.
  have hB : toJets 𝕜 E F 1 (ofTop I F V 1 x A) 1 = B :=
    (toJets_ofTop_last x A).trans (ContinuousMultilinearMap.symmetrize_eq_self_of_subsingleton B)
  refine Prod.ext ?_ ?_
  · rw [firstJetBundleEquiv_apply_fst, FirstJetBundle.ofDeriv_fst,
      toJets_ofTop_of_ne_last x A (by decide), zero_apply]
  · rw [firstJetBundleEquiv_apply_snd, FirstJetBundle.ofDeriv_snd, hB]
    ext v
    -- Both sides are `L v` read in the trivialization at `x`: `ofSubsingleton` evaluates `L` at
    -- the only argument and `compContinuousMultilinearMap` composes with the trivialization, both
    -- by definition. The simp lemmas for these do not fire, as `TangentSpace I x` is `E` only up to
    -- unfolding.
    rfl

/-- The inverse of {name}`firstJetBundleEquiv` sends {lean}`FirstJetBundle.ofDeriv I F x L`, the
first jet with value zero and derivative $`L : T_xM \to V_x`, to the $`1`-jet with only a top
component {lean}`L`, read as a multilinear map of one variable. -/
@[simp]
theorem firstJetBundleEquiv_symm_ofDeriv [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    (firstJetBundleEquiv I F V x).symm (FirstJetBundle.ofDeriv I F x L) =
      ofTop I F V 1 x
        (ContinuousMultilinearMap.ofSubsingleton 𝕜 (TangentSpace I x) (V x) (0 : Fin 1) L) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, firstJetBundleEquiv_ofTop]

end Equiv

/-! ### Smoothness -/

/-- *{name}`firstJetBundleEquiv` is a $`C^n` bundle morphism.* For every {lean}`n`, the fibre maps
$`J_1V \to J^1V` form a $`C^n` section of $`\operatorname{Hom}(J_1V, J^1V)`: in the preferred
trivializations at any point they are the constant map {name}`SymmetricJet.oneEquiv`. -/
theorem contMDiff_firstJetBundleEquiv {n : ℕ∞ω} [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 F V I] :
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F 1 →L[𝕜] F × (E →L[𝕜] F))) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F 1 →L[𝕜] F × (E →L[𝕜] F))
        (E := fun x ↦ JetBundle I F V 1 x →L[𝕜] FirstJetBundle I F V x) x
        (firstJetBundleEquiv I F V x : JetBundle I F V 1 x →L[𝕜] FirstJetBundle I F V x)) := by
  refine (jetBundleCore I F V 1).contMDiff_hom_const_of_coordChange (I := I)
    (firstJetBundleCore I F V)
    (funext fun x ↦ by rw [firstJetBundleCore_indexAt, jetBundleCore_indexAt])
    (by rw [jetBundleCore_baseSet, firstJetBundleCore_baseSet]) (oneEquiv 𝕜 E F : _ →L[𝕜] _)
    fun A hi hj ↦ ?_
  rw [jetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, firstJetBundleCore_coordChange]
  exact FirstJetBundle.coordChange_oneEquiv hi hj A

/-- *The inverse of {name}`firstJetBundleEquiv` is a $`C^n` bundle morphism.* For every {lean}`n`,
the fibre maps $`J^1V \to J_1V` form a $`C^n` section of $`\operatorname{Hom}(J^1V, J_1V)`. -/
theorem contMDiff_firstJetBundleEquiv_symm {n : ℕ∞ω} [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 F V I] :
    ContMDiff I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F) →L[𝕜] SymmetricJet 𝕜 E F 1)) n
      (fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F) →L[𝕜] SymmetricJet 𝕜 E F 1)
        (E := fun x ↦ FirstJetBundle I F V x →L[𝕜] JetBundle I F V 1 x) x
        ((firstJetBundleEquiv I F V x).symm :
          FirstJetBundle I F V x →L[𝕜] JetBundle I F V 1 x)) := by
  refine (firstJetBundleCore I F V).contMDiff_hom_const_of_coordChange (I := I)
    (jetBundleCore I F V 1)
    (funext fun x ↦ by rw [firstJetBundleCore_indexAt, jetBundleCore_indexAt])
    (by rw [jetBundleCore_baseSet, firstJetBundleCore_baseSet])
    ((oneEquiv 𝕜 E F).symm : _ →L[𝕜] _) fun p hi hj ↦ ?_
  rw [firstJetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, firstJetBundleCore_coordChange]
  exact coordChange_oneEquiv_symm hi hj p

end JetBundle

end TauCeti
