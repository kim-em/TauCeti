/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a line bundle along a zero-charge limit of its sections

Let $`L \to Y` be a complex line bundle and let $`s_k` be continuous sections of $`L` along a filter
$`l` which form a section zero-charge limit with support $`Z`
({name}`TauCeti.IsSectionZeroChargeLimit`): on every compact set missing $`Z` they eventually vanish
nowhere, and the zero charges of discs stabilize. For the framing sections $`\alpha` of
Seiberg–Witten solutions at large parameter on a closed symplectic four-manifold, $`L` is the
twisting line $`E` of the $`\mathrm{Spin}^c` structure and $`Z` is the limit of the zero sets of the
$`\alpha`, the support of the pseudoholomorphic cycle the limit charges reconstruct. This file
relates the first Chern class $`c_1(L) \in H^2(Y; \mathbb{Z})` ({name}`TauCeti.lineFirstChernClass`)
to such a limit. Fix a set $`S \supseteq Z` with compact complement, for instance any open
neighbourhood of $`Z` in a compact $`Y`.

* *Vacuum off $`S`.* The sections eventually vanish nowhere off $`S`
  ({name}`TauCeti.IsSectionZeroChargeLimit.eventually_forall_ne_zero`, in
  {module}`TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge`).
* *The first Chern class is supported near $`Z`.* Hence $`c_1(L)` is the image of a class of
  $`H^2(Y, Y \setminus S; \mathbb{Z})`, the relative Euler class $`s_k^* U` of one of the sections,
  the pull-back of the Thom class $`U` of $`L`
  ({forward}`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_mem_range_singularCohomologyπ`).
* *A limit with empty support forces the line to be trivial.* On a compact space, if $`Z` is empty,
  the sections eventually vanish nowhere, so $`L` has a linear trivialization over all of $`Y`
  ({forward}`TauCeti.IsSectionZeroChargeLimit.exists_trivialization_baseSet_eq_univ`) and
  $`c_1(L) = 0` ({forward}`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_zero`). Every
  class is kept, torsion included: if $`c_1(L) \ne 0`, for instance if it is a nonzero torsion
  class, the support of every such limit is nonempty
  ({forward}`TauCeti.IsSectionZeroChargeLimit.nonempty_of_lineFirstChernClass_ne_zero`), although
  every real characteristic number of $`L` may vanish.
* *Limit charges are charges of lifts of $`c_1(L)`.* Eventually along $`l`, the zero charges of the
  section $`s_k` on all discs $`\sigma` with compact $`\sigma^{-1}(S)` are the charges
  ({name}`TauCeti.relativeCharge`) of one class of $`H^2(Y, Y \setminus S; \mathbb{Z})` lifting
  $`c_1(L)`, its relative Euler class
  ({forward}`TauCeti.IsSectionZeroChargeLimit.eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq`).
  So the limit zero charge of a disc is the charge of a lift of $`c_1(L)` to
  $`H^2(Y, Y \setminus S; \mathbb{Z})`
  ({forward}`TauCeti.IsSectionZeroChargeLimit.exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`):
  the integers from which the limiting cycle is reconstructed are pairings with a relative class of
  $`c_1(L)` supported near that cycle.

Only the vacuum half of the definition of a zero-charge limit enters the first three items.

## Main results

* {forward}`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_mem_range_singularCohomologyπ`:
  $`c_1(L)` lifts to $`H^2(Y, Y \setminus S; \mathbb{Z})`.
* {forward}`TauCeti.IsSectionZeroChargeLimit.exists_trivialization_baseSet_eq_univ`,
  {forward}`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_zero`: with empty support on a
  compact space, $`L` is trivial.
* {forward}`TauCeti.IsSectionZeroChargeLimit.exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`:
  the limit zero charges are charges of lifts of $`c_1(L)`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

open Bundle Filter Module Set TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace TauCeti

namespace IsSectionZeroChargeLimit

variable {ι : Type*} {l : Filter ι}

section

variable {Y : Type*} [TopologicalSpace Y]
  {L : Y → Type*} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)}

/-- *A limit with empty support forces the line to be trivial.* On a compact space, if the
sections $`s_k` form a section zero-charge limit with empty support, then {lean}`L` has a linear
trivialization over the whole space: eventually the sections vanish nowhere. -/
theorem exists_trivialization_baseSet_eq_univ [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) ∅) :
    ∃ e : Trivialization ℂ (π ℂ L), e.IsLinear ℂ ∧ e.baseSet = univ := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero_of_eq_empty rfl).exists
  exact VectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_continuous_forall_ne_zero.2
    ⟨s k, hs k, hk⟩

end

/-! The cohomological results below live in universe $`0`, where singular cohomology is taken. -/

variable {Y : Type} [TopologicalSpace Y]
  {L : Y → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)} {Z S : Set Y}

local instance : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L

/-- *The first Chern class of the line is supported near the support of the limit.* If the sections
$`s_k` form a section zero-charge limit with support {lean}`Z`, and $`S \supseteq Z` has compact
complement, then $`c_1(L)` is the image in $`H^2(Y; \mathbb{Z})` of a class of
$`H^2(Y, Y \setminus S; \mathbb{Z})`: the relative Euler class of a section vanishing nowhere off
{lean}`S`. -/
theorem lineFirstChernClass_mem_range_singularCohomologyπ [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) :
    lineFirstChernClass ℂ L (finrank_self ℂ) ∈ range
      ((TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero hS hZS).exists
  rw [lineFirstChernClass_def]
  exact complexEulerClass_mem_range_singularCohomologyπ ℂ L (finrank_self ℂ) (hs k) hk

/-- *A limit with empty support forces $`c_1(L) = 0`.* On a compact space, if the sections $`s_k`
form a section zero-charge limit with empty support, the first Chern class of {lean}`L` vanishes, as
an integral class, torsion included. -/
theorem lineFirstChernClass_eq_zero [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) ∅) :
    lineFirstChernClass ℂ L (finrank_self ℂ) = 0 := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero_of_eq_empty rfl).exists
  rw [lineFirstChernClass_def]
  exact complexEulerClass_eq_zero_of_forall_ne_zero ℂ L (finrank_self ℂ) (hs k) hk

/-- *A line with nonzero first Chern class gives limits with nonempty support.* On a compact
space, if $`c_1(L) \ne 0`, for instance if $`c_1(L)` is a nonzero torsion class, every section
zero-charge limit of sections of {lean}`L` has nonempty support. -/
theorem nonempty_of_lineFirstChernClass_ne_zero [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hL : lineFirstChernClass ℂ L (finrank_self ℂ) ≠ 0) : Z.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact hL h.lineFirstChernClass_eq_zero

/-- *Zero charges along the limit are charges of lifts of $`c_1(L)`.* If the sections $`s_k` form a
section zero-charge limit with support {lean}`Z`, and $`S \supseteq Z` has compact complement, then
eventually along {lean}`l` there is a class $`c \in H^2(Y, Y \setminus S; \mathbb{Z})` with image
$`c_1(L)` in $`H^2(Y; \mathbb{Z})` whose charge on every disc $`\sigma` with compact
$`\sigma^{-1}(S)` is the zero charge of $`\sigma` for $`s_k`: the relative Euler class of $`s_k`. -/
theorem eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) :
    ∀ᶠ k in l, ∃ c : (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 c =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' S)),
        (⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ : C(Y, TotalSpace ℂ L)).sectionZeroCharge σ =
          relativeCharge c σ hσ := by
  filter_upwards [h.eventually_forall_ne_zero hS hZS] with k hk
  refine ⟨_, ?_, fun σ hσ ↦ ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero
    ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ hk hσ⟩
  rw [lineFirstChernClass_def, complexEulerClass_def]
  exact (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _
    (hs k) hk).symm

/-- *Limit zero charges are charges of lifts of $`c_1(L)`.* Let the sections $`s_k` form a section
zero-charge limit with support {lean}`Z`, and let $`S \supseteq Z` have compact complement. Let
{lean}`σ` be a disc sending no point of norm at least $`\rho_0 < \rho < 1` into {lean}`Z`, cut off
at radius {lean}`ρ` by the radial retraction $`D_{\rho}` so that $`(\sigma \circ D_{\rho})^{-1}(S)`
is compact. Then the limit zero charge of {lean}`σ` is the charge on $`\sigma \circ D_{\rho}` of a
class of $`H^2(Y, Y \setminus S; \mathbb{Z})` with image $`c_1(L)` in $`H^2(Y; \mathbb{Z})`. -/
theorem exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) {σ : C(𝔻, Y)} {ρ₀ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hρ₀ : ρ₀ < ρ) (hσ : ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < ρ₀)
    (hσS : IsCompact ((σ.comp (discRetraction ρ hρ hρ₁)) ⁻¹' S)) :
    ∃ c : (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 c =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
        relativeCharge c (σ.comp (discRetraction ρ hρ hρ₁)) hσS := by
  obtain ⟨k, ⟨c, hc, hcharge⟩, hk⟩ :=
    ((h.eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq hS hZS).and
      (h.eventually_sectionZeroCharge_eq_limitSectionZeroCharge hρ hρ₁ hρ₀ hσ)).exists
  exact ⟨c, hc, hk.symm.trans (hcharge _ hσS)⟩

end IsSectionZeroChargeLimit

end TauCeti
