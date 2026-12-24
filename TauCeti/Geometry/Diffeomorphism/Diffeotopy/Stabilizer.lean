/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Prod
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import TauCeti.Topology.Algebra.Group.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms isotopic to the identity through form-preserving diffeomorphisms

Let $`\sigma` be a smooth differential form on a manifold $`M`. Its stabilizer
$`\operatorname{diffeomorphStabilizer}(\sigma)` is the group of smooth diffeomorphisms $`\varphi`
with $`\varphi^* \sigma = \sigma`; for a symplectic form $`\omega` it is
$`\operatorname{Symp}(M, \omega)`. This file defines the subgroup

$`\operatorname{isotopyStabilizer}(\sigma) \le \operatorname{diffeomorphStabilizer}(\sigma)`

of the final diffeomorphisms $`\varphi_1` of the smooth diffeotopies $`\varphi_t`, $`t \in [0, 1]`,
starting at the identity, all of whose time slices preserve $`\sigma`. For a symplectic form these
are the symplectomorphisms joined to the identity by a smooth symplectic isotopy. The diffeotopies
are those of {name}`TauCeti.Diffeotopy`; they are not required to be constant near the ends of the
time interval.

It is a subgroup because the constant diffeotopy, pointwise composites $`\psi_t \circ \varphi_t` and
pointwise inverses $`\varphi_t^{-1}` of $`\sigma`-preserving diffeotopies preserve $`\sigma`.
Conjugating a $`\sigma`-preserving diffeotopy by an element $`f` of the stabilizer gives the
$`\sigma`-preserving diffeotopy $`f \circ \varphi_t \circ f^{-1}`
({name}`TauCeti.Diffeotopy.transDiffeomorph`), so the subgroup is normal in the stabilizer
({forward}`TauCeti.SmoothForm.normal_isotopyStabilizer_subgroupOf`).

The subgroup
$`\operatorname{compactIsotopyStabilizer}(\sigma) \le \operatorname{isotopyStabilizer}(\sigma)` is
defined in the same way from the diffeotopies which moreover are the identity outside one common
compact set, for all times; for a symplectic form on a noncompact manifold it is
$`\operatorname{Symp}_{c,0}(M, \omega)`. The support conditions pass to pointwise composites,
inverses and conjugates ({name}`TauCeti.Diffeotopy.eqOn_id_trans`,
{name}`TauCeti.Diffeotopy.eqOn_id_symm`, {name}`TauCeti.Diffeotopy.eqOn_id_transDiffeomorph`), so it
is again a subgroup, normal in the stabilizer of $`\sigma`
({forward}`TauCeti.SmoothForm.normal_compactIsotopyStabilizer_subgroupOf`).

On a compact manifold the diffeomorphism group with its weak Whitney $`C^{\infty}` topology is a
topological group ({name}`Diffeomorph.isTopologicalGroup`), and so is the stabilizer of $`\sigma`.
The path component of the identity in the stabilizer, viewed in $`\operatorname{Diff}(M)`, is the
subgroup $`\operatorname{stabilizerPathComponentOne}(\sigma)` of diffeomorphisms joined to the
identity by a continuous path of $`\sigma`-preserving diffeomorphisms; for a symplectic form it is
$`\operatorname{Symp}_0(M, \omega)`. A smooth diffeotopy traces such a path
({name}`TauCeti.Diffeotopy.toPath`), so the endpoints of $`\sigma`-preserving isotopies lie in it
({forward}`TauCeti.SmoothForm.isotopyStabilizer_le_stabilizerPathComponentOne`). Conversely, as soon
as these endpoints form a neighbourhood of the identity in the stabilizer, they are an open, hence
clopen, subgroup of it, which then contains its whole identity component: the two subgroups coincide
({forward}`TauCeti.SmoothForm.stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds`). For a
symplectic form on a compact manifold the neighbourhood statement is the local input that the
Weinstein chart of the diagonal provides
({name (scope := "TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney")}`TauCeti.SmoothTwoForm.IsSymplectic.isotopyStabilizer_subgroupOf_mem_nhds_one`,
in {module -checked}`TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney`).

Stabilizers are natural under intertwining maps: if a smooth map $`g : M' \to M` satisfies
$`g \circ f' = f \circ g` and $`f` preserves $`\sigma`, then $`f'` preserves $`g^* \sigma`
({name}`TauCeti.SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj`, in
{module}`TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth`). Applied to the two
projections of a product, this shows that products $`f \times f'` of diffeomorphisms preserving
$`\sigma` on $`M` and $`\tau` on $`N` preserve the form
$`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau` on $`M \times N`, and products of
diffeomorphisms in the isotopy stabilizers lie in the isotopy stabilizer of
$`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau`, through the product diffeotopy
{name}`TauCeti.Diffeotopy.prodCongr`.

## Main definitions

* $`\operatorname{isotopyStabilizer}(\sigma)`: the final diffeomorphisms of the diffeotopies
  preserving $`\sigma` at every time.
* $`\operatorname{compactIsotopyStabilizer}(\sigma)`: the final diffeomorphisms of the diffeotopies
  preserving $`\sigma` at every time and equal to the identity outside a common compact set.
* $`\operatorname{stabilizerPathComponentOne}(\sigma)`: on a compact manifold, the identity path
  component of the stabilizer of $`\sigma` for the weak Whitney topology.

## Main results

* {forward}`TauCeti.SmoothForm.timeSlice_trans_mem_diffeomorphStabilizer`,
  {forward}`TauCeti.SmoothForm.timeSlice_symm_mem_diffeomorphStabilizer`,
  {forward}`TauCeti.SmoothForm.timeSlice_transDiffeomorph_mem_diffeomorphStabilizer`: pointwise
  composites, inverses and conjugates of $`\sigma`-preserving diffeotopies preserve $`\sigma`.
* {forward}`TauCeti.SmoothForm.mpullback_comp_eq_self_of_mem_diffeomorphStabilizer`: a smooth map
  preserving $`\sigma`, composed with a diffeomorphism preserving $`\sigma`, preserves $`\sigma`.
* {forward}`TauCeti.SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer`: these preserve
  $`\sigma`.
* {forward}`TauCeti.SmoothForm.mul_mul_inv_mem_isotopyStabilizer`: conjugation by an element of the
  stabilizer preserves the subgroup.
* {forward}`TauCeti.SmoothForm.normal_isotopyStabilizer_subgroupOf`: the subgroup is normal in the
  stabilizer of $`\sigma` (an instance).
* {forward}`TauCeti.SmoothForm.compactIsotopyStabilizer_le_isotopyStabilizer`,
  {forward}`TauCeti.SmoothForm.normal_compactIsotopyStabilizer_subgroupOf`: the compactly supported
  version is a smaller subgroup, also normal in the stabilizer.
* {forward}`TauCeti.SmoothForm.prodCongr_mem_diffeomorphStabilizer`,
  {forward}`TauCeti.SmoothForm.timeSlice_prodCongr_mem_diffeomorphStabilizer`,
  {forward}`TauCeti.SmoothForm.prodCongr_mem_isotopyStabilizer`: products of form-preserving
  diffeomorphisms and diffeotopies preserve the sum of the pulled-back forms.
* {forward}`TauCeti.SmoothForm.mem_stabilizerPathComponentOne_iff`: on a compact manifold, the
  identity path component of the stabilizer consists of the diffeomorphisms joined to the identity
  by a continuous path of $`\sigma`-preserving diffeomorphisms.
* {forward}`TauCeti.SmoothForm.isotopyStabilizer_le_stabilizerPathComponentOne`: the endpoints of
  smooth $`\sigma`-preserving isotopies lie in the identity path component of the stabilizer.
* {forward}`TauCeti.SmoothForm.normal_stabilizerPathComponentOne_subgroupOf`: the identity path
  component is normal in the stabilizer of $`\sigma` (an instance).
* {forward}`TauCeti.SmoothForm.stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds`: the
  identity path component equals the isotopy stabilizer when the latter is a neighbourhood of the
  identity in the stabilizer.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {σ : SmoothForm J M F k}

/-- The time slices of the constant diffeotopy preserve {lean}`σ`. -/
theorem timeSlice_refl_mem_diffeomorphStabilizer (t : unitInterval) :
    (Diffeotopy.refl J ∞ M).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_refl]
  exact (diffeomorphStabilizer σ).one_mem

/-- If two diffeotopies preserve {lean}`σ` at every time, so does their pointwise composite. -/
theorem timeSlice_trans_mem_diffeomorphStabilizer {Φ Ψ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ)
    (hΨ : ∀ t, Ψ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    (Φ.trans Ψ).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_trans, ← Diffeomorph.mul_def]
  exact (diffeomorphStabilizer σ).mul_mem (hΨ t) (hΦ t)

/-- If a diffeotopy preserves {lean}`σ` at every time, so does its pointwise inverse. -/
theorem timeSlice_symm_mem_diffeomorphStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    Φ.symm.timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_symm, ← Diffeomorph.inv_def]
  exact (diffeomorphStabilizer σ).inv_mem (hΦ t)

/-- If a diffeotopy $`\varphi_t` preserves {lean}`σ` at every time and {lean}`f` preserves
{lean}`σ`, then the conjugated diffeotopy $`f \circ \varphi_t \circ f^{-1}` preserves {lean}`σ` at
every time. -/
theorem timeSlice_transDiffeomorph_mem_diffeomorphStabilizer {f : M ≃ₘ⟮J, J⟯ M}
    {Φ : Diffeotopy J ∞ M} (hf : f ∈ diffeomorphStabilizer σ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    (Φ.transDiffeomorph f).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_transDiffeomorph_eq_mul_mul_inv]
  exact (diffeomorphStabilizer σ).mul_mem ((diffeomorphStabilizer σ).mul_mem hf (hΦ t))
    ((diffeomorphStabilizer σ).inv_mem hf)

/-- A smooth map {lean}`g` preserving {lean}`σ`, composed with a diffeomorphism {lean}`Φ` preserving
{lean}`σ`, preserves {lean}`σ`: $`(g \circ \Phi)^* \sigma = \Phi^* (g^* \sigma) = \sigma`. -/
theorem mpullback_comp_eq_self_of_mem_diffeomorphStabilizer {g : M → M}
    (hg : ContMDiff J J ∞ g) (hgσ : mpullback g hg σ = σ) {Φ : M ≃ₘ⟮J, J⟯ M}
    (hΦ : Φ ∈ diffeomorphStabilizer σ) : mpullback (g ∘ Φ) (hg.comp Φ.contMDiff) σ = σ := by
  rw [mpullback_comp Φ g Φ.contMDiff hg, LinearMap.comp_apply, hgσ, mem_diffeomorphStabilizer.1 hΦ]

/-- The *isotopy stabilizer* of a smooth form {lean}`σ`: the final diffeomorphisms $`\varphi_1` of
the smooth diffeotopies $`\varphi_t` all of whose time slices preserve {lean}`σ`. For a symplectic
form these are the symplectomorphisms joined to the identity by a smooth symplectic isotopy. -/
def isotopyStabilizer (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy J ∞ M,
    (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl J ∞ M, timeSlice_refl_mem_diffeomorphStabilizer,
    Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, hΦ, rfl⟩ ⟨Ψ, hΨ, rfl⟩
    exact ⟨Ψ.trans Φ, timeSlice_trans_mem_diffeomorphStabilizer hΨ hΦ, by
      rw [Diffeotopy.final_trans, Diffeomorph.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.symm, timeSlice_symm_mem_diffeomorphStabilizer hΦ, by
      rw [Diffeotopy.final_symm, Diffeomorph.inv_def]⟩

/-- A diffeomorphism lies in the isotopy stabilizer of {lean}`σ` exactly when it is the final
diffeomorphism of a diffeotopy all of whose time slices preserve {lean}`σ`. -/
theorem mem_isotopyStabilizer {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ isotopyStabilizer σ ↔
      ∃ Φ : Diffeotopy J ∞ M, (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ :=
  Iff.rfl

/-- The final diffeomorphism of a diffeotopy preserving {lean}`σ` at every time lies in the isotopy
stabilizer of {lean}`σ`. -/
theorem final_mem_isotopyStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) : Φ.final ∈ isotopyStabilizer σ :=
  ⟨Φ, hΦ, rfl⟩

/-- The final diffeomorphism of a diffeotopy preserving {lean}`σ` at every time preserves {lean}`σ`.
-/
theorem final_mem_diffeomorphStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) : Φ.final ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.final_def]
  exact hΦ 1

/-- Diffeomorphisms isotopic to the identity through {lean}`σ`-preserving diffeomorphisms preserve
{lean}`σ`. -/
theorem isotopyStabilizer_le_diffeomorphStabilizer :
    isotopyStabilizer σ ≤ diffeomorphStabilizer σ := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact final_mem_diffeomorphStabilizer hΦ

/-- Conjugating an element of the isotopy stabilizer of {lean}`σ` by an element {lean}`f` of the
stabilizer of {lean}`σ` gives an element of the isotopy stabilizer: if $`\varphi_t` preserves
{lean}`σ` at every time, so does $`f \circ \varphi_t \circ f^{-1}`. -/
theorem mul_mul_inv_mem_isotopyStabilizer {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ isotopyStabilizer σ) :
    f * φ * f⁻¹ ∈ isotopyStabilizer σ := by
  obtain ⟨Φ, hΦ, rfl⟩ := hφ
  refine ⟨Φ.transDiffeomorph f, timeSlice_transDiffeomorph_mem_diffeomorphStabilizer hf hΦ, ?_⟩
  rw [Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv]

/-- The isotopy stabilizer of {lean}`σ` is a normal subgroup of the stabilizer of {lean}`σ`. For a
symplectic form, the symplectomorphisms joined to the identity by a smooth symplectic isotopy form
a normal subgroup of $`\operatorname{Symp}(M, \omega)`. -/
instance normal_isotopyStabilizer_subgroupOf :
    ((isotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff isotopyStabilizer_le_diffeomorphStabilizer).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_isotopyStabilizer hf hφ

/-! ### Compactly supported isotopies -/

/-- The *compactly supported isotopy stabilizer* of a smooth form {lean}`σ`: the final
diffeomorphisms $`\varphi_1` of the smooth diffeotopies $`\varphi_t` all of whose time slices
preserve {lean}`σ` and which are the identity outside one common compact set at every time. For a
symplectic form on a noncompact manifold this is the group $`\operatorname{Symp}_{c,0}(M, \omega)`
of endpoints of compactly supported symplectic isotopies. -/
def compactIsotopyStabilizer (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy J ∞ M,
    (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
      (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl J ∞ M, ⟨∅, isCompact_empty, fun _ _ _ ↦ by simp⟩,
    timeSlice_refl_mem_diffeomorphStabilizer, Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩ ⟨Ψ, ⟨L, hL, hΨL⟩, hΨ, rfl⟩
    exact ⟨Ψ.trans Φ, ⟨L ∪ K, hL.union hK, Diffeotopy.eqOn_id_trans hΨL hΦK⟩,
      timeSlice_trans_mem_diffeomorphStabilizer hΨ hΦ, by
        rw [Diffeotopy.final_trans, Diffeomorph.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩
    exact ⟨Φ.symm, ⟨K, hK, Diffeotopy.eqOn_id_symm hΦK⟩,
      timeSlice_symm_mem_diffeomorphStabilizer hΦ, by
        rw [Diffeotopy.final_symm, Diffeomorph.inv_def]⟩

/-- A diffeomorphism lies in the compactly supported isotopy stabilizer of {lean}`σ` exactly when it
is the final diffeomorphism of a diffeotopy which is the identity outside a compact set and all of
whose time slices preserve {lean}`σ`. -/
theorem mem_compactIsotopyStabilizer {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ compactIsotopyStabilizer σ ↔
      ∃ Φ : Diffeotopy J ∞ M, (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
        (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ :=
  Iff.rfl

/-- The final diffeomorphism of a diffeotopy which is the identity outside a compact set and
preserves {lean}`σ` at every time lies in the compactly supported isotopy stabilizer of {lean}`σ`.
-/
theorem final_mem_compactIsotopyStabilizer {Φ : Diffeotopy J ∞ M} {K : Set M}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) :
    Φ.final ∈ compactIsotopyStabilizer σ :=
  ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩

/-- Endpoints of compactly supported {lean}`σ`-preserving isotopies are endpoints of
{lean}`σ`-preserving isotopies. -/
theorem compactIsotopyStabilizer_le_isotopyStabilizer :
    compactIsotopyStabilizer σ ≤ isotopyStabilizer σ := by
  rintro _ ⟨Φ, -, hΦ, rfl⟩
  exact final_mem_isotopyStabilizer hΦ

/-- Conjugating an element of the compactly supported isotopy stabilizer of {lean}`σ` by an element
{lean}`f` of the stabilizer of {lean}`σ` gives an element of the compactly supported isotopy
stabilizer: if $`\varphi_t` is the identity outside a compact set $`K`, then
$`f \circ \varphi_t \circ f^{-1}` is the identity outside the compact set $`f '' K`. -/
theorem mul_mul_inv_mem_compactIsotopyStabilizer {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ compactIsotopyStabilizer σ) :
    f * φ * f⁻¹ ∈ compactIsotopyStabilizer σ := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩ := hφ
  refine ⟨Φ.transDiffeomorph f, ⟨f '' K, hK.image f.continuous,
    Diffeotopy.eqOn_id_transDiffeomorph f hΦK⟩,
    timeSlice_transDiffeomorph_mem_diffeomorphStabilizer hf hΦ, ?_⟩
  rw [Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv]

/-- The compactly supported isotopy stabilizer of {lean}`σ` is a normal subgroup of the stabilizer
of {lean}`σ`. For a symplectic form, $`\operatorname{Symp}_{c,0}(M, \omega)` is normal in
$`\operatorname{Symp}(M, \omega)`. -/
instance normal_compactIsotopyStabilizer_subgroupOf :
    ((compactIsotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff (compactIsotopyStabilizer_le_isotopyStabilizer.trans
    isotopyStabilizer_le_diffeomorphStabilizer)).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_compactIsotopyStabilizer hf hφ

/-! ### The identity path component of the stabilizer -/

section PathComponent

open scoped Topology TauCeti.DiffeomorphWeakWhitney

variable [IsManifold J ∞ M] [CompactSpace M] [T2Space M] [LocallyCompactSpace E]

/-- The *identity path component* of the stabilizer of a smooth form {lean}`σ` on a compact
manifold: the path component of the identity in the topological group
{lean}`diffeomorphStabilizer σ`, for the weak Whitney $`C^{\infty}` topology, viewed as a subgroup
of $`\operatorname{Diff}(M)`. Its elements are the diffeomorphisms joined to the identity by a
continuous path of {lean}`σ`-preserving diffeomorphisms
({forward}`TauCeti.SmoothForm.mem_stabilizerPathComponentOne_iff`). For a symplectic form $`\omega`
this is the group $`\operatorname{Symp}_0(M, \omega)`. -/
def stabilizerPathComponentOne (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) :=
  (Subgroup.pathComponentOne (diffeomorphStabilizer σ)).map (diffeomorphStabilizer σ).subtype

/-- A diffeomorphism lies in the identity path component of the stabilizer of {lean}`σ` exactly when
it is joined to the identity by a path of {lean}`σ`-preserving diffeomorphisms, continuous for the
weak Whitney topology. -/
theorem mem_stabilizerPathComponentOne_iff {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ stabilizerPathComponentOne σ ↔
      JoinedIn (diffeomorphStabilizer σ : Set (M ≃ₘ⟮J, J⟯ M)) 1 φ := by
  refine ⟨?_, fun h ↦ ⟨⟨φ, h.mem.2⟩, ?_, rfl⟩⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff] at hψ
    exact (joinedIn_iff_joined (one_mem _) ψ.property).2 hψ
  · rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
    exact (joinedIn_iff_joined (one_mem _) h.mem.2).1 h

/-- The identity path component of the stabilizer of {lean}`σ` consists of diffeomorphisms
preserving {lean}`σ`. -/
theorem stabilizerPathComponentOne_le_diffeomorphStabilizer :
    stabilizerPathComponentOne σ ≤ diffeomorphStabilizer σ :=
  Subgroup.map_subtype_le _

/-- The identity path component of the stabilizer of {lean}`σ` lies in the identity path component
of the diffeomorphism group. -/
theorem stabilizerPathComponentOne_le_pathComponentOne :
    stabilizerPathComponentOne σ ≤ Subgroup.pathComponentOne (M ≃ₘ⟮J, J⟯ M) := fun _ hφ ↦ by
  rw [← SetLike.mem_coe, Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
  exact (mem_stabilizerPathComponentOne_iff.1 hφ).joined

/-- The endpoints of smooth {lean}`σ`-preserving isotopies lie in the identity path component of the
stabilizer of {lean}`σ`. For a symplectic form, the endpoints of smooth symplectic isotopies lie in
$`\operatorname{Symp}_0(M, \omega)`. -/
theorem isotopyStabilizer_le_stabilizerPathComponentOne :
    isotopyStabilizer σ ≤ stabilizerPathComponentOne σ := by
  -- A diffeotopy traces a continuous path from the identity to its final map.
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact mem_stabilizerPathComponentOne_iff.2
    ⟨Φ.toPath, fun t ↦ by simpa only [Diffeotopy.toPath_apply, SetLike.mem_coe] using hΦ t⟩

/-- The identity path component of the stabilizer of {lean}`σ` is a normal subgroup of the
stabilizer. For a symplectic form, $`\operatorname{Symp}_0(M, \omega)` is normal in
$`\operatorname{Symp}(M, \omega)`. -/
instance normal_stabilizerPathComponentOne_subgroupOf :
    ((stabilizerPathComponentOne σ).subgroupOf (diffeomorphStabilizer σ)).Normal := by
  rw [stabilizerPathComponentOne, ← Subgroup.comap_subtype,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  infer_instance

/-- Conjugating an element of the identity path component of the stabilizer of {lean}`σ` by an
element {lean}`f` of the stabilizer stays in the identity path component. -/
theorem mul_mul_inv_mem_stabilizerPathComponentOne {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ stabilizerPathComponentOne σ) :
    f * φ * f⁻¹ ∈ stabilizerPathComponentOne σ :=
  (Subgroup.normal_subgroupOf_iff stabilizerPathComponentOne_le_diffeomorphStabilizer).1
    normal_stabilizerPathComponentOne_subgroupOf _ _ hφ hf

/-- If the endpoints of smooth {lean}`σ`-preserving isotopies form a neighbourhood of the identity
in the stabilizer of {lean}`σ`, they are exactly the identity path component of the stabilizer. For
a symplectic form this identifies $`\operatorname{Symp}_0(M, \omega)` with the endpoints of smooth
symplectic isotopies once these are known to be a weak Whitney neighbourhood of the identity in
$`\operatorname{Symp}(M, \omega)`. -/
theorem stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds
    (h : ((isotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ) :
      Set (diffeomorphStabilizer σ)) ∈ 𝓝 1) :
    stabilizerPathComponentOne σ = isotopyStabilizer σ := by
  refine le_antisymm ?_ isotopyStabilizer_le_stabilizerPathComponentOne
  -- A subgroup which is a neighbourhood of the identity contains the identity component.
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [Subgroup.coe_pathComponentOne] at hψ
  exact Subgroup.mem_subgroupOf.1 (Subgroup.connectedComponentOfOne_le_of_mem_nhds_one h
    (pathComponent_subset_component 1 hψ))

end PathComponent

/-! ### Naturality and products -/

section Naturality

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J' 1 M']

/-- The product $`f \times f'` of a diffeomorphism {lean}`f` of {lean}`M` preserving {lean}`σ` and a
diffeomorphism {lean}`f'` of {lean}`M'` preserving {lean}`τ` preserves the form
$`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau` on $`M \times M'`. -/
theorem prodCongr_mem_diffeomorphStabilizer {τ : SmoothForm J' M' F k} {f : M ≃ₘ⟮J, J⟯ M}
    {f' : M' ≃ₘ⟮J', J'⟯ M'} (hf : f ∈ diffeomorphStabilizer σ)
    (hf' : f' ∈ diffeomorphStabilizer τ) :
    f.prodCongr f' ∈ diffeomorphStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  have hfst := mem_diffeomorphStabilizer_mpullback_of_semiconj contMDiff_fst
    (f' := f.prodCongr f') (fun _ ↦ by rw [Diffeomorph.coe_prodCongr, Prod.map_fst]) hf
  have hsnd := mem_diffeomorphStabilizer_mpullback_of_semiconj contMDiff_snd
    (f' := f.prodCongr f') (fun _ ↦ by rw [Diffeomorph.coe_prodCongr, Prod.map_snd]) hf'
  rw [mem_diffeomorphStabilizer] at hfst hsnd ⊢
  rw [map_add, hfst, hsnd]

/-- If diffeotopies $`\varphi_t` of {lean}`M` and $`\psi_t` of {lean}`M'` preserve {lean}`σ` and
{lean}`τ` at every time, their product $`\varphi_t \times \psi_t` preserves
$`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau` at every time. -/
theorem timeSlice_prodCongr_mem_diffeomorphStabilizer {τ : SmoothForm J' M' F k}
    {Φ : Diffeotopy J ∞ M} {Ψ : Diffeotopy J' ∞ M'}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ)
    (hΨ : ∀ t, Ψ.timeSlice t ∈ diffeomorphStabilizer τ) (t : unitInterval) :
    (Φ.prodCongr Ψ).timeSlice t ∈ diffeomorphStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  rw [Diffeotopy.timeSlice_prodCongr]
  exact prodCongr_mem_diffeomorphStabilizer (hΦ t) (hΨ t)

/-- The product $`f \times f'` of a diffeomorphism {lean}`f` in the isotopy stabilizer of {lean}`σ`
and a diffeomorphism {lean}`f'` in the isotopy stabilizer of {lean}`τ` lies in the isotopy
stabilizer of $`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau`: the product of the two
isotopies preserves this form at every time. -/
theorem prodCongr_mem_isotopyStabilizer {τ : SmoothForm J' M' F k} {f : M ≃ₘ⟮J, J⟯ M}
    {f' : M' ≃ₘ⟮J', J'⟯ M'} (hf : f ∈ isotopyStabilizer σ) (hf' : f' ∈ isotopyStabilizer τ) :
    f.prodCongr f' ∈ isotopyStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf
  obtain ⟨Ψ, hΨ, rfl⟩ := hf'
  exact ⟨Φ.prodCongr Ψ, timeSlice_prodCongr_mem_diffeomorphStabilizer hΦ hΨ,
    Diffeotopy.final_prodCongr Φ Ψ⟩

end Naturality

end SmoothForm

end TauCeti
