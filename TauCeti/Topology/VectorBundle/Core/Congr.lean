/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Model transport and index reparametrization for vector-bundle cores

Given a Mathlib coordinate core $`Z`, a {name}`VectorBundleCore` with scalar field $`R`, base $`B`,
model fibre $`F` and chart index type $`\iota`, this file transports its model fibre along a
continuous linear equivalence $`e` from $`F` to $`G` over $`R`
({forward}`VectorBundleCore.congrModel`) and reparametrizes its chart index type along an
equivalence $`e : \iota' \simeq \iota` ({forward}`VectorBundleCore.reindex`). More generally
{forward (full := VectorBundleCore.reindexWith)}`reindexWith` permits any chart map that retains a
preferred chart at each point.

{forward}`VectorBundleCore.congrModelHomeomorph` and {forward}`VectorBundleCore.reindexHomeomorph`
identify the reconstructed total spaces with {name}`VectorBundleCore.TotalSpace` of $`Z` over the
identity of $`B`, acting on each fibre by $`e` and by the identity respectively, and intertwining
all core trivializations. The resulting continuity characterizations
({forward}`VectorBundleCore.continuous_mk_congrModel_iff` and
{forward}`VectorBundleCore.continuous_mk_reindex_iff`) reduce continuity into the transported or
reindexed total space directly to continuity into {name}`VectorBundleCore.TotalSpace` of $`Z`. No
completeness, separation, or finite-dimensionality assumption is needed.
-/

public section

open Bundle

namespace VectorBundleCore

variable {R B F ι : Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F]

section CongrModel

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace R G]

/-- Transport the model fibre of a {name}`VectorBundleCore` along a continuous linear equivalence
{lean}`e : F ≃L[R] G` by conjugating every transition operator by {lean}`e`. -/
def congrModel (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) : VectorBundleCore R B G ι where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := e.arrowCongr e (Z.coordChange i j x)
  coordChange_self i x hx v := by
    simp [Z.coordChange_self i x hx (e.symm v)]
  continuousOn_coordChange i j :=
    (e.arrowCongr e).continuous.comp_continuousOn (Z.continuousOn_coordChange i j)
  coordChange_comp i j k x hx v := by
    simp [Z.coordChange_comp i j k x hx (e.symm v)]

/-- Transporting the model fibre leaves every chart domain unchanged. -/
theorem baseSet_congrModel (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) (i : ι) :
    (Z.congrModel e).baseSet i = Z.baseSet i := (rfl)

/-- Transporting the model fibre preserves the base set of each local trivialization. -/
@[simp]
theorem localTriv_baseSet_congrModel (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) (i : ι) :
    ((Z.congrModel e).localTriv i).baseSet = (Z.localTriv i).baseSet := (rfl)

/-- Transporting the model fibre preserves the preferred chart index at each base point. -/
@[simp]
theorem indexAt_congrModel (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) (x : B) :
    (Z.congrModel e).indexAt x = Z.indexAt x := (rfl)

/-- Transition operators of {lean}`Z.congrModel e` conjugate those of {lean}`Z` by {lean}`e`. -/
@[simp]
theorem coordChange_congrModel (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G)
    (i j : ι) (x : B) :
    (Z.congrModel e).coordChange i j x = e.arrowCongr e (Z.coordChange i j x) := (rfl)

/-- Pointwise evaluation of a transition operator in {lean}`Z.congrModel e`. -/
theorem coordChange_congrModel_apply (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G)
    (i j : ι) (x : B) (v : G) :
    (Z.congrModel e).coordChange i j x v = e (Z.coordChange i j x (e.symm v)) := (rfl)

/-- Transporting the model fibre along the identity continuous linear equivalence is the
identity. -/
@[simp]
theorem congrModel_refl (Z : VectorBundleCore R B F ι) :
    Z.congrModel (.refl R F) = Z := by
  cases Z
  rfl

/-- Successive model transports compose via {name}`ContinuousLinearEquiv.trans`. -/
theorem congrModel_trans {H : Type*} [NormedAddCommGroup H] [NormedSpace R H]
    (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) (e' : G ≃L[R] H) :
    (Z.congrModel e).congrModel e' = Z.congrModel (e.trans e') := (rfl)

private theorem continuous_mk_congrModel {Y : Type*} [TopologicalSpace Y]
    (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) {b : Y → B} {s : Y → F}
    (hs : Continuous fun y => (⟨b y, s y⟩ : Z.TotalSpace)) :
    Continuous fun y => (⟨b y, e (s y)⟩ : (Z.congrModel e).TotalSpace) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  have hs₀ := (FiberBundle.continuousAt_totalSpace _ _).1 (hs.continuousAt (x := y₀))
  refine ⟨hs₀.1, ?_⟩
  convert e.continuous.continuousAt.comp hs₀.2 using 1
  funext y
  simp [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def]

/-- Transporting the model fibre of {lean}`Z` along {lean}`e : F ≃L[R] G` induces a homeomorphism of
reconstructed total spaces covering the identity on {lean}`B` and acting by {lean}`e` on every
fibre. -/
def congrModelHomeomorph (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) :
    Z.TotalSpace ≃ₜ (Z.congrModel e).TotalSpace where
  toFun p := ⟨p.proj, e p.snd⟩
  invFun p := ⟨p.proj, e.symm p.snd⟩
  left_inv p := congrArg (TotalSpace.mk' F p.proj) (e.symm_apply_apply p.snd)
  right_inv p := congrArg (TotalSpace.mk' G p.proj) (e.apply_symm_apply p.snd)
  continuous_toFun := Z.continuous_mk_congrModel e continuous_id
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    have hp₀ := (FiberBundle.continuousAt_totalSpace _ _).1
      ((continuous_id (X := (Z.congrModel e).TotalSpace)).continuousAt (x := p₀))
    refine ⟨hp₀.1, ?_⟩
    convert e.symm.continuous.continuousAt.comp hp₀.2 using 1
    funext p
    simp only [Function.comp_apply, VectorBundleCore.trivializationAt,
      ← VectorBundleCore.localTrivAt_def, localTriv_apply, indexAt_congrModel,
      coordChange_congrModel]
    exact (e.symm_apply_apply _).symm

/-- Forward evaluation of {name}`congrModelHomeomorph`. -/
@[simp]
theorem congrModelHomeomorph_apply (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G)
    (p : Z.TotalSpace) :
    Z.congrModelHomeomorph e p = ⟨p.proj, e p.snd⟩ := (rfl)

/-- Inverse evaluation of {name}`congrModelHomeomorph`. -/
@[simp]
theorem congrModelHomeomorph_symm_apply (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G)
    (p : (Z.congrModel e).TotalSpace) :
    (Z.congrModelHomeomorph e).symm p = ⟨p.proj, e.symm p.snd⟩ := (rfl)

/-- Every local trivialization of {lean}`Z.congrModel e` is intertwined with the corresponding local
trivialization of {lean}`Z` by {lean}`e` on the model fibre. -/
theorem localTriv_congrModel_congrModelHomeomorph (Z : VectorBundleCore R B F ι)
    (e : F ≃L[R] G) (i : ι) (p : Z.TotalSpace) :
    (Z.congrModel e).localTriv i (Z.congrModelHomeomorph e p) =
      (p.proj, e ((Z.localTriv i p).2)) := by
  simp only [congrModelHomeomorph_apply, localTriv_apply, indexAt_congrModel,
    coordChange_congrModel, ContinuousLinearEquiv.arrowCongr_apply]
  rw [e.symm_apply_apply p.snd]

/-- A map into {lean}`(Z.congrModel e).TotalSpace` is continuous if and only if the map obtained by
applying {lean}`e.symm` fibrewise into {lean}`Z.TotalSpace` is continuous. -/
theorem continuous_mk_congrModel_iff {Y : Type*} [TopologicalSpace Y]
    (Z : VectorBundleCore R B F ι) (e : F ≃L[R] G) {b : Y → B} {s : Y → G} :
    Continuous (fun y => (⟨b y, s y⟩ : (Z.congrModel e).TotalSpace)) ↔
      Continuous (fun y => (⟨b y, e.symm (s y)⟩ : Z.TotalSpace)) := by
  refine ⟨fun h => (Z.congrModelHomeomorph e).symm.continuous.comp h, fun h => ?_⟩
  convert (Z.congrModelHomeomorph e).continuous.comp h using 1
  funext y
  exact congrArg (TotalSpace.mk' G (b y)) (e.apply_symm_apply (s y)).symm

end CongrModel

section Reindex

variable {ι' : Type*}

/-- Use a family of charts indexed by {lean}`ι'`, retaining the preferred chart at each point. -/
def reindexWith (Z : VectorBundleCore R B F ι) (r : ι' → ι) (i : B → ι')
    (h : ∀ x, r (i x) = Z.indexAt x) : VectorBundleCore R B F ι' where
  baseSet j := Z.baseSet (r j)
  isOpen_baseSet j := Z.isOpen_baseSet (r j)
  indexAt := i
  mem_baseSet_at x := by rw [h]; exact Z.mem_baseSet_at x
  coordChange j k := Z.coordChange (r j) (r k)
  coordChange_self j := Z.coordChange_self (r j)
  continuousOn_coordChange j k := Z.continuousOn_coordChange (r j) (r k)
  coordChange_comp j k l := Z.coordChange_comp (r j) (r k) (r l)

section

variable (Z : VectorBundleCore R B F ι) (r : ι' → ι) (i : B → ι')
  (h : ∀ x, r (i x) = Z.indexAt x)

@[simp] theorem reindexWith_indexAt (x : B) : (Z.reindexWith r i h).indexAt x = i x := (rfl)

theorem reindexWith_baseSet (j : ι') :
    (Z.reindexWith r i h).baseSet j = Z.baseSet (r j) := (rfl)

@[simp] theorem reindexWith_coordChange (j k : ι') (x : B) :
    (Z.reindexWith r i h).coordChange j k x = Z.coordChange (r j) (r k) x := (rfl)

/-- Retaining all preferred charts induces the identity-on-fibres
homeomorphism of reconstructed total spaces over {lean}`B`. -/
def reindexWithHomeomorph :
    Z.TotalSpace ≃ₜ (Z.reindexWith r i h).TotalSpace where
  toFun p := ⟨p.proj, p.snd⟩
  invFun p := ⟨p.proj, p.snd⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    have hp₀ := (FiberBundle.continuousAt_totalSpace _ _).1
      ((continuous_id (X := Z.TotalSpace)).continuousAt (x := p₀))
    refine ⟨hp₀.1, ?_⟩
    convert hp₀.2 using 1
    funext p
    simp [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def, h]
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    have hp₀ := (FiberBundle.continuousAt_totalSpace _ _).1
      ((continuous_id (X := (Z.reindexWith r i h).TotalSpace)).continuousAt (x := p₀))
    refine ⟨hp₀.1, ?_⟩
    convert hp₀.2 using 1
    funext p
    simp [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def, h]

@[simp] theorem reindexWithHomeomorph_apply (p : Z.TotalSpace) :
    Z.reindexWithHomeomorph r i h p = ⟨p.proj, p.snd⟩ := (rfl)

@[simp] theorem reindexWithHomeomorph_symm_apply (p : (Z.reindexWith r i h).TotalSpace) :
    (Z.reindexWithHomeomorph r i h).symm p = ⟨p.proj, p.snd⟩ := (rfl)

end

/-- Reparametrize the chart index type of a {name}`VectorBundleCore` along
$`e : \iota' \simeq \iota`. -/
def reindex (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) : VectorBundleCore R B F ι' :=
  Z.reindexWith e (fun x ↦ e.symm (Z.indexAt x)) (fun _ ↦ e.apply_symm_apply _)

/-- Chart domain of {lean}`Z.reindex e` at an index $`i : \iota'`. -/
theorem baseSet_reindex (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) (i : ι') :
    (Z.reindex e).baseSet i = Z.baseSet (e i) := (rfl)

/-- Base set of a local trivialization of {lean}`Z.reindex e`. -/
@[simp]
theorem localTriv_baseSet_reindex (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) (i : ι') :
    ((Z.reindex e).localTriv i).baseSet = (Z.localTriv (e i)).baseSet := (rfl)

/-- Preferred chart index of {lean}`Z.reindex e` at a base point $`x : B`. -/
@[simp]
theorem indexAt_reindex (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) (x : B) :
    (Z.reindex e).indexAt x = e.symm (Z.indexAt x) := (rfl)

/-- Transition operator of {lean}`Z.reindex e` between indices {lean}`i` and {lean}`j`. -/
@[simp]
theorem coordChange_reindex (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι)
    (i j : ι') (x : B) :
    (Z.reindex e).coordChange i j x = Z.coordChange (e i) (e j) x := (rfl)

/-- Reindexing along the identity equivalence is the identity. -/
@[simp]
theorem reindex_refl (Z : VectorBundleCore R B F ι) :
    Z.reindex (.refl ι) = Z := by
  cases Z
  rfl

/-- Successive chart reindexings compose contravariantly via {name}`Equiv.trans`. -/
theorem reindex_trans {ι'' : Type*} (Z : VectorBundleCore R B F ι)
    (e : ι' ≃ ι) (e' : ι'' ≃ ι') :
    (Z.reindex e).reindex e' = Z.reindex (e'.trans e) := by
  cases Z
  rfl

/-- Reparametrizing the chart index type of {lean}`Z` along $`e : \iota' \simeq \iota` induces the
identity-on-fibres homeomorphism of reconstructed total spaces over {lean}`B`. -/
def reindexHomeomorph (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) :
    Z.TotalSpace ≃ₜ (Z.reindex e).TotalSpace :=
  Z.reindexWithHomeomorph e (fun x ↦ e.symm (Z.indexAt x)) (fun _ ↦ e.apply_symm_apply _)

/-- Forward evaluation of {name}`reindexHomeomorph`. -/
@[simp]
theorem reindexHomeomorph_apply (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι)
    (p : Z.TotalSpace) :
    Z.reindexHomeomorph e p = ⟨p.proj, p.snd⟩ := (rfl)

/-- Inverse evaluation of {name}`reindexHomeomorph`. -/
@[simp]
theorem reindexHomeomorph_symm_apply (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι)
    (p : (Z.reindex e).TotalSpace) :
    (Z.reindexHomeomorph e).symm p = ⟨p.proj, p.snd⟩ := (rfl)

/-- Each chart {lean}`i` of {lean}`Z.reindex e` coincides under {name}`reindexHomeomorph` with chart
{lean}`e i` of {lean}`Z`. -/
theorem localTriv_reindex_reindexHomeomorph (Z : VectorBundleCore R B F ι)
    (e : ι' ≃ ι) (i : ι') (p : Z.TotalSpace) :
    (Z.reindex e).localTriv i (Z.reindexHomeomorph e p) = Z.localTriv (e i) p := by
  simp [localTriv_apply]

/-- Continuity into {lean}`(Z.reindex e).TotalSpace` is equivalent to continuity of the same section
data into {lean}`Z.TotalSpace`. -/
theorem continuous_mk_reindex_iff {Y : Type*} [TopologicalSpace Y]
    (Z : VectorBundleCore R B F ι) (e : ι' ≃ ι) {b : Y → B} {s : Y → F} :
    Continuous (fun y => (⟨b y, s y⟩ : (Z.reindex e).TotalSpace)) ↔
      Continuous (fun y => (⟨b y, s y⟩ : Z.TotalSpace)) :=
  ⟨fun h => (Z.reindexHomeomorph e).symm.continuous.comp h,
    fun h => (Z.reindexHomeomorph e).continuous.comp h⟩

end Reindex

end VectorBundleCore
