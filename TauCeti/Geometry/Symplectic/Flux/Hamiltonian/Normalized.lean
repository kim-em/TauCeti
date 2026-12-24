/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.ConnectedComponent
import TauCeti.Geometry.Manifold.Topology
import TauCeti.MeasureTheory.Integral.ConnectedComponent
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# Componentwise normalized Hamiltonians

Let $`\sigma` be a two-form on a compact manifold $`M`, for instance a symplectic form, and let
$`\mu` be a finite measure on $`M` charging every nonempty open set, for instance the Liouville
measure of $`\sigma`. A Hamiltonian $`F` of a diffeotopy $`\varphi_t`, read along the motion
({name}`TauCeti.Diffeotopy.HasHamiltonian`), is not determined by $`\varphi_t`: at every time $`t`
it may be changed by a function which is locally constant on $`M`, a constant on each connected
component $`M_j` ({name}`TauCeti.Diffeotopy.HasHamiltonian.isLocallyConstant_sub`,
{name}`TauCeti.Diffeotopy.HasHamiltonian.sub_of_isLocallyConstant`). This file removes that
ambiguity. Call $`F` *normalized* ({forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian`) when it
has integral zero over every connected component at every time,

$`\int_{M_j} F(\cdot, t)\, d\mu = 0`.

* *Existence.* Subtracting from any Hamiltonian $`F` its average over the connected component of
  each point, $`(x, t) \mapsto F(x, t) - \mathop{⨍}_{M_x} F(\cdot, t)\, d\mu`, gives a normalized
  Hamiltonian
  ({forward}`TauCeti.Diffeotopy.HasHamiltonian.hasNormalizedHamiltonian_sub_setAverage`). It is
  jointly smooth in space and time, because averages over connected components depend smoothly on a
  parameter ({name}`ContMDiff.setAverage_connectedComponent`).
* *Uniqueness.* Two Hamiltonians of the same diffeotopy with the same integrals over every component
  at every time are equal
  ({forward}`TauCeti.Diffeotopy.HasHamiltonian.eq_of_setIntegral_connectedComponent_eq`), so a
  diffeotopy has at most one normalized Hamiltonian
  ({forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.unique`). A diffeotopy has a Hamiltonian
  exactly when it has a unique normalized one
  ({forward}`TauCeti.Diffeotopy.exists_hasHamiltonian_iff_existsUnique_hasNormalizedHamiltonian`).
  In particular every Hamiltonian diffeotopy has a unique normalized Hamiltonian
  ({forward}`TauCeti.Diffeotopy.IsHamiltonian.existsUnique_hasNormalizedHamiltonian`), and the
  Hamiltonian group $`\operatorname{Ham}(M, \sigma)` consists of the final maps of diffeotopies
  preserving $`\sigma` with normalized Hamiltonians
  ({forward}`TauCeti.SmoothForm.mem_hamiltonianGroup_iff_exists_hasNormalizedHamiltonian`).

The normalization is stated for $`F`, read along the motion. In terms of the time-dependent
Hamiltonian $`H_t = F_t \circ \varphi_t^{-1}`, for which $`\iota_{X_t} \sigma = dH_t`, it is the
same condition as soon as every $`\varphi_t` preserves $`\mu`, as symplectomorphisms preserve the
Liouville measure
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure")}`Homeomorph.measurePreserving_liouvilleMeasure`):
each $`\varphi_t` maps every connected component onto itself
({name}`TauCeti.Diffeotopy.preimage_timeSlice_connectedComponent`), so
$`\int_{M_j} H_t\, d\mu = \int_{M_j} F_t\, d\mu`
({forward}`TauCeti.Diffeotopy.setIntegral_connectedComponent_comp_timeSlice`,
{forward}`TauCeti.Diffeotopy.hasNormalizedHamiltonian_iff_setIntegral_connectedComponent_symm`).
Under the same condition normalized Hamiltonians compose as Hamiltonians do: for the composite
$`\psi_t \circ \varphi_t` and for the inverse $`\varphi_t^{-1}` the formulas of
{name}`TauCeti.Diffeotopy.HasHamiltonian.trans` and {name}`TauCeti.Diffeotopy.HasHamiltonian.symm`
give normalized Hamiltonians ({forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.trans`,
{forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.symm`). Conjugating by a diffeomorphism $`f`
which carries $`\mu` to $`\nu` turns a normalized Hamiltonian $`F` for $`f^* \sigma` and $`\mu` into
the normalized Hamiltonian $`(y, t) \mapsto F(f^{-1}(y), t)` of $`f \circ \varphi_t \circ f^{-1}`
for $`\sigma` and $`\nu` ({forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.transDiffeomorph`).
The flow of the Hamiltonian vector field of a function with integral zero over every component, run
for duration $`a`, has the normalized Hamiltonian $`(x, t) \mapsto a f(x)`
({forward}`TauCeti.Diffeotopy.hasNormalizedHamiltonian_globalFlowDiffeotopy`).

On a disconnected manifold the normalization is componentwise: a single condition
$`\int_M F(\cdot, t)\, d\mu = 0` would leave the constants on the components free up to one linear
relation.

## Main definitions

* {forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian` μ σ Φ F: $`F` is a Hamiltonian of $`\Phi`
  for $`\sigma` with integral zero for $`\mu` over every connected component at every time.

## Main results

* {forward}`TauCeti.Diffeotopy.HasHamiltonian.hasNormalizedHamiltonian_sub_setAverage`: normalizing
  a Hamiltonian by its componentwise averages.
* {forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.unique`: normalized Hamiltonians are unique.
* {forward}`TauCeti.Diffeotopy.exists_hasHamiltonian_iff_existsUnique_hasNormalizedHamiltonian`,
  {forward}`TauCeti.Diffeotopy.IsHamiltonian.existsUnique_hasNormalizedHamiltonian`: existence and
  uniqueness of normalized Hamiltonians.
* {forward}`TauCeti.SmoothForm.mem_hamiltonianGroup_iff_exists_hasNormalizedHamiltonian`: the
  Hamiltonian group through normalized Hamiltonians.
* {forward}`TauCeti.Diffeotopy.hasNormalizedHamiltonian_iff_setIntegral_connectedComponent_symm`:
  for measure-preserving diffeotopies, the normalization of $`H_t = F_t \circ \varphi_t^{-1}`.
* {forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.trans`,
  {forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.symm`,
  {forward}`TauCeti.Diffeotopy.HasNormalizedHamiltonian.transDiffeomorph`: normalized Hamiltonians
  of composites, inverses and conjugates.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (Hamiltonian
  functions normalized to have mean zero).
* Augustin Banyaga, _The Structure of Classical Diffeomorphism Groups_, Kluwer, 1997,
  Section 3.1 (normalized Hamiltonians and the flux homomorphism).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [MeasurableSpace M] {μ : Measure M} {σ : SmoothForm J M ℝ 2}
  {Φ Ψ : Diffeotopy J ∞ M} {F G : M × unitInterval → ℝ}

/-- {lean}`F` is a *normalized Hamiltonian* of the diffeotopy $`\varphi_t` for the two-form
{lean}`σ` and the measure {lean}`μ` when it is a Hamiltonian of $`\varphi_t` read along the motion
({name}`TauCeti.Diffeotopy.HasHamiltonian`) whose integral over every connected component $`M_j` of
{lean}`M` vanishes at every time: $`\int_{M_j} F(\cdot, t)\, d\mu = 0`. -/
def HasNormalizedHamiltonian (μ : Measure M) (σ : SmoothForm J M ℝ 2) (Φ : Diffeotopy J ∞ M)
    (F : M × unitInterval → ℝ) : Prop :=
  Φ.HasHamiltonian σ F ∧ ∀ (x : M) (t : unitInterval), ∫ y in connectedComponent x, F (y, t) ∂μ = 0

/-- Unfolding {name}`TauCeti.Diffeotopy.HasNormalizedHamiltonian`. -/
theorem hasNormalizedHamiltonian_iff : Φ.HasNormalizedHamiltonian μ σ F ↔
    Φ.HasHamiltonian σ F ∧ ∀ x t, ∫ y in connectedComponent x, F (y, t) ∂μ = 0 :=
  Iff.rfl

/-- A normalized Hamiltonian is a Hamiltonian. -/
theorem HasNormalizedHamiltonian.hasHamiltonian (h : Φ.HasNormalizedHamiltonian μ σ F) :
    Φ.HasHamiltonian σ F :=
  h.1

/-- A normalized Hamiltonian has integral zero over every connected component at every time. -/
theorem HasNormalizedHamiltonian.setIntegral_connectedComponent
    (h : Φ.HasNormalizedHamiltonian μ σ F) (x : M) (t : unitInterval) :
    ∫ y in connectedComponent x, F (y, t) ∂μ = 0 :=
  h.2 x t

/-- The constant diffeotopy has zero as a normalized Hamiltonian. -/
theorem hasNormalizedHamiltonian_refl : (refl J ∞ M).HasNormalizedHamiltonian μ σ 0 :=
  ⟨hasHamiltonian_refl, fun _ _ ↦ by simp⟩

/-! ### Existence and uniqueness -/

section Compact

variable [OpensMeasurableSpace M] [CompactSpace M] [IsFiniteMeasure μ]

/-- The time-{lean}`t` slice $`F (\cdot, t)` of a Hamiltonian is integrable: it is continuous on the
compact space {lean}`M`. -/
theorem HasHamiltonian.integrable_slice (hF : Φ.HasHamiltonian σ F) (t : unitInterval) :
    Integrable (fun y ↦ F (y, t)) μ :=
  (hF.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace

/-- *Normalizing a Hamiltonian.* If {lean}`F` is a Hamiltonian of $`\varphi_t`, then subtracting
from it its average over the connected component of each point,
$`(x, t) \mapsto F(x, t) - \mathop{⨍}_{M_x} F(\cdot, t)\, d\mu`, gives a normalized Hamiltonian of
$`\varphi_t`. -/
theorem HasHamiltonian.hasNormalizedHamiltonian_sub_setAverage [T2Space M]
    (hF : Φ.HasHamiltonian σ F) :
    Φ.HasNormalizedHamiltonian μ σ
      fun p ↦ F p - ⨍ y in connectedComponent p.1, F (y, p.2) ∂μ := by
  have := J.locallyPathConnectedSpace_of_chartedSpace M
  exact ⟨hF.sub_of_isLocallyConstant hF.contMDiff.setAverage_connectedComponent
      fun t ↦ isLocallyConstant_setAverage_connectedComponent fun y ↦ F (y, t),
    fun x t ↦ setIntegral_connectedComponent_sub_setAverage (measure_ne_top μ _) fun y ↦ F (y, t)⟩

variable [μ.IsOpenPosMeasure]

/-- *A Hamiltonian is determined by its componentwise integrals.* Two Hamiltonians of the same
diffeotopy which have the same integral over every connected component at every time are equal. -/
theorem HasHamiltonian.eq_of_setIntegral_connectedComponent_eq (hF : Φ.HasHamiltonian σ F)
    (hG : Φ.HasHamiltonian σ G)
    (h : ∀ x t, ∫ y in connectedComponent x, F (y, t) ∂μ =
      ∫ y in connectedComponent x, G (y, t) ∂μ) : F = G := by
  have := J.locallyPathConnectedSpace_of_chartedSpace M
  funext ⟨x, t⟩
  refine sub_eq_zero.1 ((hF.isLocallyConstant_sub hG t)
    |>.apply_eq_zero_of_setIntegral_connectedComponent_eq_zero (measure_ne_top μ _) ?_)
  rw [integral_sub (hF.integrable_slice t).integrableOn (hG.integrable_slice t).integrableOn, h x t,
    sub_self]

/-- *Normalized Hamiltonians are unique.* A diffeotopy has at most one normalized
Hamiltonian. -/
theorem HasNormalizedHamiltonian.unique (hF : Φ.HasNormalizedHamiltonian μ σ F)
    (hG : Φ.HasNormalizedHamiltonian μ σ G) : F = G :=
  hF.1.eq_of_setIntegral_connectedComponent_eq hG.1 fun x t ↦ by rw [hF.2 x t, hG.2 x t]

/-- The normalized Hamiltonian of a diffeotopy is obtained from any of its Hamiltonians {lean}`G` by
subtracting the averages over the connected components:
$`F(x, t) = G(x, t) - \mathop{⨍}_{M_x} G(\cdot, t)\, d\mu`. -/
theorem HasNormalizedHamiltonian.eq_sub_setAverage [T2Space M]
    (hF : Φ.HasNormalizedHamiltonian μ σ F) (hG : Φ.HasHamiltonian σ G) :
    F = fun p ↦ G p - ⨍ y in connectedComponent p.1, G (y, p.2) ∂μ :=
  hF.unique hG.hasNormalizedHamiltonian_sub_setAverage

/-- *Existence and uniqueness of normalized Hamiltonians.* A diffeotopy has a Hamiltonian, read
along the motion, exactly when it has a unique normalized one. -/
theorem exists_hasHamiltonian_iff_existsUnique_hasNormalizedHamiltonian [T2Space M] :
    (∃ F, Φ.HasHamiltonian σ F) ↔ ∃! F, Φ.HasNormalizedHamiltonian μ σ F := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨F, hF, _⟩ ↦ ⟨F, hF.1⟩⟩
  exact ⟨_, hF.hasNormalizedHamiltonian_sub_setAverage, fun G hG ↦
    hG.unique hF.hasNormalizedHamiltonian_sub_setAverage⟩

/-- *Hamiltonian diffeotopies have unique normalized Hamiltonians.* Every Hamiltonian diffeotopy
has exactly one Hamiltonian with integral zero over every connected component at every time, and
it is jointly smooth in space and time. -/
theorem IsHamiltonian.existsUnique_hasNormalizedHamiltonian [T2Space M] (hΦ : Φ.IsHamiltonian σ) :
    ∃! F, Φ.HasNormalizedHamiltonian μ σ F :=
  exists_hasHamiltonian_iff_existsUnique_hasNormalizedHamiltonian.1 hΦ.exists_hasHamiltonian

/-- A diffeotopy is Hamiltonian exactly when it preserves {lean}`σ` at every time and has a
normalized Hamiltonian. -/
theorem isHamiltonian_iff_exists_hasNormalizedHamiltonian [T2Space M] : Φ.IsHamiltonian σ ↔
    (∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) ∧
      ∃ F, Φ.HasNormalizedHamiltonian μ σ F :=
  isHamiltonian_iff.trans <| and_congr_right fun _ ↦
    ⟨fun h ↦ (exists_hasHamiltonian_iff_existsUnique_hasNormalizedHamiltonian (μ := μ)).1 h
      |>.exists, fun ⟨F, hF⟩ ↦ ⟨F, hF.1⟩⟩

end Compact

/-! ### Normalization of the time-dependent Hamiltonian -/

section MeasurePreserving

variable [BorelSpace M]

omit [IsManifold J ∞ M] in
/-- *Integrals over components are invariant under measure-preserving time slices.* If the
time-{lean}`t` map $`\varphi_t` of a diffeotopy preserves {lean}`μ`, then for every function
{lean}`f` the integral of $`f \circ \varphi_t` over a connected component is that of {lean}`f`,
since $`\varphi_t` maps every component onto itself. -/
theorem setIntegral_connectedComponent_comp_timeSlice {n : ℕ∞ω} {Φ : Diffeotopy J n M}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {t : unitInterval}
    (hμ : MeasurePreserving (Φ.timeSlice t) μ μ) (f : M → V) (x : M) :
    ∫ y in connectedComponent x, f (Φ.timeSlice t y) ∂μ = ∫ y in connectedComponent x, f y ∂μ := by
  rw [← hμ.setIntegral_preimage_emb (Φ.timeSlice t).toHomeomorph.measurableEmbedding f,
    preimage_timeSlice_connectedComponent]

/-- *The normalization of the time-dependent Hamiltonian.* If every map $`\varphi_t` preserves
{lean}`μ`, then {lean}`F` is a normalized Hamiltonian of $`\varphi_t` exactly when it is a
Hamiltonian and the time-dependent Hamiltonian $`H_t = F_t \circ \varphi_t^{-1}`, with
$`\iota_{X_t} \sigma = dH_t`, has integral zero over every connected component at every time. -/
theorem hasNormalizedHamiltonian_iff_setIntegral_connectedComponent_symm
    (hμ : ∀ t, MeasurePreserving (Φ.timeSlice t) μ μ) :
    Φ.HasNormalizedHamiltonian μ σ F ↔ Φ.HasHamiltonian σ F ∧
      ∀ x t, ∫ y in connectedComponent x, F ((Φ.timeSlice t).symm y, t) ∂μ = 0 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x t ↦ ?_
  have h := setIntegral_connectedComponent_comp_timeSlice (hμ t)
    (fun y ↦ F ((Φ.timeSlice t).symm y, t)) x
  simp only [Diffeomorph.symm_apply_apply] at h
  rw [h]

/-- *Normalized Hamiltonians of the inverse.* If {lean}`F` is a normalized Hamiltonian of
$`\varphi_t` and every $`\varphi_t` preserves both {lean}`σ` and {lean}`μ`, then
$`(x, t) \mapsto -F(\varphi_t^{-1}(x), t)` is a normalized Hamiltonian of the inverse diffeotopy
$`\varphi_t^{-1}`.
-/
theorem HasNormalizedHamiltonian.symm (hF : Φ.HasNormalizedHamiltonian μ σ F)
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ)
    (hμ : ∀ t, MeasurePreserving (Φ.timeSlice t) μ μ) :
    Φ.symm.HasNormalizedHamiltonian μ σ (fun p ↦ -F (Φ.symm.cylinderMap p, p.2)) := by
  refine ⟨hF.1.symm hΦ, fun x t ↦ ?_⟩
  simp only [cylinderMap_apply, ← timeSlice_apply, timeSlice_symm]
  rw [integral_neg, ((hasNormalizedHamiltonian_iff_setIntegral_connectedComponent_symm hμ).1 hF).2,
    neg_zero]

/-- *Normalized Hamiltonians of conjugates.* If {lean}`F` is a normalized Hamiltonian of
$`\varphi_t` for the pullback $`f^* \sigma` of {lean}`σ` along a diffeomorphism $`f : M \to P` and
for {lean}`μ`, and {lean}`f` carries {lean}`μ` to {lean}`ν`, then $`(y, t) \mapsto F(f^{-1}(y), t)`
is a normalized Hamiltonian of the conjugated diffeotopy $`f \circ \varphi_t \circ f^{-1}` for
{lean}`σ` and {lean}`ν`. -/
theorem HasNormalizedHamiltonian.transDiffeomorph {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold J ∞ P] [MeasurableSpace P] [BorelSpace P] {ν : Measure P}
    {σ : SmoothForm J P ℝ 2} (f : M ≃ₘ⟮J, J⟯ P) (hf : MeasurePreserving f μ ν)
    (hF : Φ.HasNormalizedHamiltonian μ (SmoothForm.mpullback f f.contMDiff σ) F) :
    (Φ.transDiffeomorph f).HasNormalizedHamiltonian ν σ (fun p ↦ F (f.symm p.1, p.2)) := by
  refine ⟨hF.1.transDiffeomorph f, fun y t ↦ ?_⟩
  have h := hf.setIntegral_image_emb f.toHomeomorph.measurableEmbedding
    (fun z ↦ F (f.symm z, t)) (connectedComponent (f.symm y))
  have hC : f '' connectedComponent (f.symm y) = connectedComponent y := by
    simpa using f.toHomeomorph.image_connectedComponent (f.symm y)
  simp only [hC, Diffeomorph.symm_apply_apply] at h
  rw [h, hF.2]

variable [OpensMeasurableSpace M] [CompactSpace M] [IsFiniteMeasure μ]

/-- *Normalized Hamiltonians of a composite.* If {lean}`F` and {lean}`G` are normalized Hamiltonians
of $`\varphi_t` and $`\psi_t`, every $`\psi_t` preserves {lean}`σ` and every $`\varphi_t` preserves
{lean}`μ`, then $`(x, t) \mapsto G(\varphi_t(x), t) + F(x, t)` is a normalized Hamiltonian of the
composite $`\psi_t \circ \varphi_t`. -/
theorem HasNormalizedHamiltonian.trans (hF : Φ.HasNormalizedHamiltonian μ σ F)
    (hG : Ψ.HasNormalizedHamiltonian μ σ G)
    (hΨ : ∀ t, Ψ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ)
    (hμ : ∀ t, MeasurePreserving (Φ.timeSlice t) μ μ) :
    (Φ.trans Ψ).HasNormalizedHamiltonian μ σ (fun p ↦ G (Φ.cylinderMap p, p.2) + F p) := by
  refine ⟨hF.1.trans hG.1 hΨ, fun x t ↦ ?_⟩
  simp only [cylinderMap_apply, ← timeSlice_apply]
  have hG' : Integrable (fun y ↦ G (Φ.timeSlice t y, t)) μ :=
    ((hμ t).integrable_comp_emb (Φ.timeSlice t).toHomeomorph.measurableEmbedding).2
      (hG.1.integrable_slice t)
  rw [integral_add hG'.integrableOn (hF.1.integrable_slice t).integrableOn,
    setIntegral_connectedComponent_comp_timeSlice (hμ t) (fun y ↦ G (y, t)), hG.2 x t, hF.2 x t,
    add_zero]

end MeasurePreserving

/-! ### Autonomous Hamiltonian flows -/

section Flow

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space M] {σ : SmoothTwoForm J M}
  {X : Cₛ^∞⟮J; E, TangentSpace J (M := M)⟯} {f : M → ℝ}

/-- *Normalized Hamiltonians of autonomous flows.* For a complete Hamiltonian vector field {lean}`X`
of a smooth function {lean}`f` with integral zero over every connected component, the diffeotopy
which runs the flow of {lean}`X` for duration {lean}`a` has $`(x, t) \mapsto a f(x)` as a normalized
Hamiltonian. -/
theorem hasNormalizedHamiltonian_globalFlowDiffeotopy (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hX : σ.IsHamiltonianVectorField f X) (hc : IsCompleteVectorField X) (a : ℝ)
    (hf₀ : ∀ x, ∫ y in connectedComponent x, f y ∂μ = 0) :
    (globalFlowDiffeotopy le_top X.contMDiff hc a).HasNormalizedHamiltonian μ σ
      (fun p ↦ a * f p.1) :=
  ⟨hasHamiltonian_globalFlowDiffeotopy hf hX hc a, fun x _ ↦ by
    rw [integral_const_mul, hf₀ x, mul_zero]⟩

end Flow

end Diffeotopy

namespace SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {σ : SmoothForm J M ℝ 2}

/-- *The Hamiltonian group through normalized Hamiltonians.* A diffeomorphism lies in the
Hamiltonian group $`\operatorname{Ham}(M, \sigma)` exactly when it is the final map of a diffeotopy
preserving {lean}`σ` at every time which has a normalized Hamiltonian for {lean}`μ`. -/
theorem mem_hamiltonianGroup_iff_exists_hasNormalizedHamiltonian {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ hamiltonianGroup σ ↔ ∃ Φ : Diffeotopy J ∞ M,
      (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧
        (∃ F, Φ.HasNormalizedHamiltonian μ σ F) ∧ Φ.final = φ := by
  simp only [mem_hamiltonianGroup, Diffeotopy.isHamiltonian_iff_exists_hasNormalizedHamiltonian
    (μ := μ), and_assoc]

end SmoothForm

end TauCeti
