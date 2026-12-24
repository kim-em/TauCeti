/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Gluing
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Connected.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting a regular Lagrangian torus fibration to an open subset of the base

Let $`\sigma` be a nondegenerate two-form on a boundaryless manifold $`M` and let $`\pi : M \to B`
be a regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`). Over an open subset $`V`
of the base, the restriction $`\pi^{-1}(V) \to V` of $`\pi`, with the restriction of $`\sigma` to
the open set $`\pi^{-1}(V)`, is again a regular Lagrangian torus fibration
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.restrictPreimage)}`IsLagrangianTorusFibration.restrictPreimage`):
it is a proper submersion, with the same Lagrangian fibres. Its fibrewise action of the cotangent
spaces is the restriction of that of $`\pi`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage)}`IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`),
since the inclusion of $`\pi^{-1}(V)` is a symplectic map over the inclusion of $`V`, whose
differential is the identity; so the two fibrations have the same period lattices
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_restrictPreimage)}`IsLagrangianTorusFibration.periodLattice_restrictPreimage`).

Sections of $`\pi` over $`V` are sections of the restricted fibration
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.restrictSection)}`IsLagrangianTorusFibration.restrictSection`),
which carries the whole theory of sections of regular Lagrangian torus fibrations: section maps,
moving a section by a one-form, local primitives. Applied over a neighbourhood on which $`\pi` has a
smooth section, this gives *local Lagrangian sections without a global section*: every point $`b_0`
of $`B` has an open neighbourhood $`W` over which $`\pi` has a smooth section $`s` with
$`s^* \sigma = 0` on $`W`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero)}`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`).
A smooth local section $`s_0` exists near $`b_0` because $`\pi` is a surjective submersion; over its
domain, $`s_0` moved by a local primitive of the closed form $`s_0^* \sigma` is Lagrangian near
$`b_0`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero)}`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`,
for the restricted fibration). These local Lagrangian sections $`s_i` over the members of an open
cover are the data of Duistermaat's torsor cocycle $`s_j = s_i + t_{ij}`, whose class is the
Lagrangian class of a fibration that need not have any global section.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.restrictPreimage)}`IsLagrangianTorusFibration.restrictPreimage`:
  the restriction $`\pi^{-1}(V) \to V` is a regular Lagrangian torus fibration.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage)}`IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_restrictPreimage)}`IsLagrangianTorusFibration.periodLattice_restrictPreimage`:
  it has the fibre action and the period lattices of $`\pi`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero)}`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`:
  $`\pi` has smooth Lagrangian sections over a neighbourhood of every point of the base.

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (local Lagrangian sections and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π)

/-- *Restriction to an open subset of the base.* Over an open set {lean}`V` of the base of a regular
Lagrangian torus fibration {lean}`π`, the restriction $`\pi^{-1}(V) \to V` of {lean}`π` is a regular
Lagrangian torus fibration for the restriction of {lean}`σ` to the open set $`\pi^{-1}(V)`. -/
theorem restrictPreimage (V : Opens B) :
    (hσ.mpullback_subtype_val (V.comap ⟨π, h.contMDiff.continuous⟩)).IsLagrangianTorusFibration J
      (fun x : V.comap ⟨π, h.contMDiff.continuous⟩ ↦ (⟨π x, x.property⟩ : V)) := by
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  set πV : W → V := fun x ↦ ⟨π x, x.property⟩
  have hπs : ContMDiff I J ∞ πV := ContMDiff.restrictPreimage h.contMDiff V
  have hdπ (x : W) (v : TangentSpace I x) : mfderiv I J πV x v = mfderiv I J π x v :=
    Manifold.mfderiv_restrictPreimage_apply h.contMDiff.continuous V v
  have hsurj (x : W) : Surjective (mfderiv I J πV x) := fun w ↦ by
    obtain ⟨v, hv⟩ := h.surjective_mfderiv x w
    exact ⟨v, (hdπ x v).trans hv⟩
  refine
    { isSubmersion :=
        (hπs.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hsurj).isSubmersion
      isLagrangian_ker_mfderiv := fun x ↦ ?_
      isProperMap := h.isProperMap.restrictPreimage (V : Set B)
      isConnected_preimage_singleton := fun b ↦ ?_ }
  · have hω : (hσ.mpullback_subtype_val W).symplecticFormAt x = hσ.symplecticFormAt (x : M) :=
      SymplecticForm.toBilinForm_injective <| by
        rw [toBilinForm_symplecticFormAt, toBilinForm_symplecticFormAt,
          SmoothTwoForm.bilinFormAt_mpullback_subtype_val]
    have hker : (mfderiv I J πV x).ker = (mfderiv I J π x).ker := by
      ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdπ]
      -- The tangent spaces at `πV x` in `V` and at `π x` in `B` are both the model space `F`, so
      -- the two vanishing conditions are the same statement.
      exact Iff.rfl
    rw [hω, hker]
    exact h.isLagrangian_ker_mfderiv x
  · have himage : Subtype.val '' (πV ⁻¹' {b}) = π ⁻¹' {(b : B)} :=
      (image_val_preimage_restrictPreimage (t := (V : Set B)) (f := π) (u := {b})).trans
        (by rw [image_singleton])
    exact Topology.IsInducing.subtypeVal.isConnected_image.1
      (himage ▸ h.isConnected_preimage_singleton b)

/-! ### Sections over an open subset of the base -/

section RestrictSection

variable {V : Opens B} {s : B → M}

/-- *A section of {lean}`π` over {lean}`V` as a section of the restriction.* A map {lean}`s` with
{lean}`π (s b) = b` for $`b \in V`, read as a map $`V \to \pi^{-1}(V)`, a section of the restriction
$`\pi^{-1}(V) \to V` of {lean}`π` ({name}`IsLagrangianTorusFibration.restrictPreimage`). -/
def restrictSection (hs : ∀ b ∈ V, π (s b) = b) (b : V) :
    V.comap ⟨π, h.contMDiff.continuous⟩ :=
  ⟨s b, Opens.mem_comap.2 (by rw [ContinuousMap.coe_mk, hs b b.property]; exact b.property)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold J ∞ B] in
/-- The point {lean}`h.restrictSection hs b` of $`\pi^{-1}(V)` is {lean}`s b`. -/
@[simp]
theorem coe_restrictSection (hs : ∀ b ∈ V, π (s b) = b) (b : V) :
    (h.restrictSection hs b : M) = s b :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold J ∞ B] in
/-- {lean}`h.restrictSection hs` is a section of the restriction $`\pi^{-1}(V) \to V` of {lean}`π`.
-/
theorem proj_restrictSection (hs : ∀ b ∈ V, π (s b) = b) (b : V) :
    (⟨π (h.restrictSection hs b), (h.restrictSection hs b).property⟩ : V) = b :=
  Subtype.ext (hs b b.property)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold J ∞ B] in
/-- A section of {lean}`π` smooth on {lean}`V` gives a smooth section of the restriction over
{lean}`V`. -/
theorem contMDiff_restrictSection (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) :
    ContMDiff J I ∞ (h.restrictSection hs) := fun b ↦
  (ContMDiffAt.subtypeVal_comp_iff _ _ b).1 <| contMDiffAt_subtype_iff.2 <|
    hsm.contMDiffAt (V.isOpen.mem_nhds b.property)

end RestrictSection

variable [T2Space M] [BoundarylessManifold I M] [T2Space B] (hσc : σ.IsClosed) (V : Opens B)

/-- *The fibre action of the restriction.* Over an open set {lean}`V` of the base, the action of a
covector {lean}`α` at $`b \in V` on the fibre of the restriction $`\pi^{-1}(V) \to V` is the action
of {lean}`α` on the fibre of {lean}`π` over {lean}`b`. -/
@[simp]
theorem coe_fiberAction_restrictPreimage (b : V) (α : F →L[ℝ] ℝ)
    (x : (fun x : V.comap ⟨π, h.contMDiff.continuous⟩ ↦ (⟨π x, x.property⟩ : V)) ⁻¹' {b}) :
    (((h.restrictPreimage V).fiberAction (hσc.mpullback _ _) b α x :
        V.comap ⟨π, h.contMDiff.continuous⟩) : M) =
      h.fiberAction hσc b α ⟨x, congrArg Subtype.val x.property⟩ := by
  have := (h.restrictPreimage V).apply_fiberAction_comp_mfderiv (hσc.mpullback _ _) hσc
    contMDiff_subtypeVal rfl (fun z ↦ (bijective_mfderiv_subtype_val z).surjective) rfl h b α x
    ⟨x, congrArg Subtype.val x.property⟩ rfl
  have hα : (α.comp (mfderiv J J (Subtype.val : V → B) b) : F →L[ℝ] ℝ) = α :=
    α.comp_mfderiv_subtype_val
  rwa [hα] at this

/-- *The period lattice of the restriction.* Over an open set {lean}`V` of the base, the restriction
$`\pi^{-1}(V) \to V` has the period lattices of {lean}`π`. -/
@[simp]
theorem periodLattice_restrictPreimage (b : V) :
    (h.restrictPreimage V).periodLattice (hσc.mpullback _ _) b = h.periodLattice hσc b := by
  have := (h.restrictPreimage V).periodLattice_eq_comap (hσc.mpullback _ _) hσc
    contMDiff_subtypeVal rfl (fun z ↦ (bijective_mfderiv_subtype_val z).surjective)
    (g := (Subtype.val : V → B)) rfl h (b := b) Subtype.val_injective.injOn
  rw [this]
  ext α
  rw [AddSubgroup.mem_comap]
  exact iff_of_eq (congrArg (· ∈ _) (α.comp_mfderiv_subtype_val (J := J) (x := b)).symm)

include h hσc in
/-- *Local Lagrangian sections exist.* Every point {lean}`b₀` of the base of a regular Lagrangian
torus fibration {lean}`π` has an open neighbourhood $`W` over which {lean}`π` has a smooth section
$`s` pulling {lean}`σ` back to zero. No global section of {lean}`π` is needed. -/
theorem exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero [BoundarylessManifold J B]
    (b₀ : B) :
    ∃ W : Set B, IsOpen W ∧ b₀ ∈ W ∧ ∃ s : B → M, ContMDiffOn J I ∞ s W ∧
      (∀ b ∈ W, π (s b) = b) ∧ ∀ b ∈ W, ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0 := by
  -- A smooth local section `s₀` of the submersion `π` over an open neighbourhood `U` of `b₀`.
  obtain ⟨U, hU, hb₀U, s₀, hs₀m, hs₀⟩ :=
    h.isSubmersion.exists_contMDiffOn_section_of_surjective h.surjective b₀
  set V : Opens B := ⟨U, hU⟩
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  -- `s₀` is a global smooth section of the restriction of `π` over `U`.
  have hsV := h.proj_restrictSection (V := V) hs₀
  have hsVm := h.contMDiff_restrictSection (V := V) hs₀m hs₀
  -- Moving `s₀` by a primitive of `s₀^* σ` gives a section `s'` over `U`, Lagrangian near `b₀`.
  obtain ⟨α, hα⟩ := h'.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero
    (hσc.mpullback _ _) hsV hsVm (⟨b₀, hb₀U⟩ : V)
  set s' := h'.sectionMapGraph (hσc.mpullback _ _) hsV α
  -- Its extension to `B` by `s₀`.
  set s : B → M := Subtype.val.extend (fun b : V ↦ (s' b : M)) s₀
  have hss' : Subtype.val ∘ s' = s ∘ Subtype.val :=
    funext fun b ↦ (Subtype.val_injective.extend_apply _ _ b).symm
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hα
  obtain ⟨O, hO, hOo, hb₀O⟩ := eventually_nhds_iff.1
    (Filter.Eventually.and (hU.mem_nhds hb₀U : ∀ᶠ b in 𝓝 b₀, b ∈ U) hα)
  have hsb (b : B) (hb : b ∈ U) : s b = (s' ⟨b, hb⟩ : M) :=
    Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : V)
  refine ⟨O, hOo, hb₀O, s, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb v w ↦ ?_⟩
  · have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ s') (⟨b, (hO b hb).1⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff W s' _).2
        (h'.contMDiff_sectionMapGraph (hσc.mpullback _ _) hsV hsVm α _)
    rw [hss'] at h1
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · rw [hsb b (hO b hb).1]
    exact congrArg Subtype.val
      (h'.proj_sectionMapGraph (hσc.mpullback _ _) hsV α ⟨b, (hO b hb).1⟩)
  · have key (u : TangentSpace J b) :
        mfderiv J I s b u = mfderiv J I s' (⟨b, (hO b hb).1⟩ : V) u :=
      (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := (⟨b, (hO b hb).1⟩ : V)) hss' u).symm
    rw [key, key, hsb b (hO b hb).1, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact (hO b hb).2 ⟨b, (hO b hb).1⟩ rfl v w

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
