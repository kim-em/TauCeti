/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Relation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back sets of covectors

For a $`C^n` map $`f : X \to Y`, the pullback of a subset of $`T\cdot Y` consists of all covectors
$`(x, \eta \circ D f(x))` with $`(f x, \eta)` in the subset. This is the inverse image under the
cotangent relation {name}`TauCeti.CotangentBundle.cotangentRel` of $`f`. In particular, a nonzero
covector can pull back to zero.

At points where $`f` is not differentiable, {name}`mfderiv` is zero. For $`n \ne 0`, the chain rule
gives {forward}`ContMDiffMap.covectorPullback_comp`. If every covector of a set $`\Gamma` over the
image of $`g \circ f` pulls back nontrivially, then every covector of
$`\operatorname{covectorPullback}(g, \Gamma)` over the image of $`f` pulls back nontrivially along
$`f` ({forward}`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`). Precomposing with a map whose
differential is surjective preserves nonvanishing of pullbacks
({forward}`ContMDiffMap.comp_mfderiv_comp_ne_zero_of_surjective`).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace ContMDiffMap

open TauCeti (CotangentBundle)
open TauCeti.CotangentBundle (cotangentRel cotangentRel_iff cotangentRel_id_iff
  cotangentRel_comp_iff)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace Z]
  [ChartedSpace H'' Z]

variable {n : ℕ∞ω} (f : C^n⟮I, X; J, Y⟯)

/-- The *pullback of a set {lean}`Γ` of covectors* along {lean}`f`: the covectors
$`\eta \circ D f(x)` at the points $`x` of {lean}`X`, for the covectors $`\eta \in \Gamma` at
$`f(x)`. This set may contain zero covectors. -/
def covectorPullback (Γ : Set (CotangentBundle J Y)) : Set (CotangentBundle I X) :=
  SetRel.preimage (Set.ofPred (uncurry (cotangentRel I J f))) Γ

/-- Pulling back a set of covectors takes its preimage under the cotangent relation. -/
theorem covectorPullback_def (Γ : Set (CotangentBundle J Y)) :
    f.covectorPullback Γ = SetRel.preimage (Set.ofPred (uncurry (cotangentRel I J f))) Γ :=
  (rfl)

variable {f}

@[simp]
theorem mem_covectorPullback {Γ : Set (CotangentBundle J Y)} {p : CotangentBundle I X} :
    p ∈ f.covectorPullback Γ ↔ ∃ η : TangentSpace J (f p.proj) →L[𝕜] 𝕜,
      TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd := by
  rw [covectorPullback_def, SetRel.mem_preimage]
  simp only [Set.mem_ofPred_eq, uncurry_apply_pair, cotangentRel_iff]
  constructor
  · rintro ⟨⟨y, η⟩, hη, rfl, h⟩
    exact ⟨η, hη, h.symm⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨⟨_, η⟩, hη, rfl, h.symm⟩

/-- Pulling covectors back is monotone. -/
theorem covectorPullback_mono {Γ Γ' : Set (CotangentBundle J Y)} (h : Γ ⊆ Γ') :
    f.covectorPullback Γ ⊆ f.covectorPullback Γ' := by
  simp only [covectorPullback_def]
  exact SetRel.preimage_mono h

/-- Pulling covectors back along the identity does not change them. -/
@[simp]
theorem covectorPullback_id (Γ : Set (CotangentBundle J Y)) :
    (ContMDiffMap.id : C^n⟮J, Y; J, Y⟯).covectorPullback Γ = Γ := by
  rw [covectorPullback_def, ContMDiffMap.coe_id]
  refine Eq.trans ?_ (SetRel.preimage_id Γ)
  congr 1
  ext ⟨p, q⟩
  rw [SetRel.mem_id, Set.mem_ofPred_eq, uncurry_apply_pair, cotangentRel_id_iff]

/-- *Pulling covectors back is functorial*: pulling back along $`g \circ f` is pulling back along
{lean}`g` and then along {lean}`f`, since
$`\eta \circ D (g \circ f)(x) = (\eta \circ D g(f x)) \circ D f(x)`. -/
theorem covectorPullback_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (Γ : Set (CotangentBundle K Z)) :
    (g.comp f).covectorPullback Γ = f.covectorPullback (g.covectorPullback Γ) := by
  simp only [covectorPullback_def]
  rw [← SetRel.preimage_comp, ContMDiffMap.coe_comp]
  congr 1
  ext ⟨p, q⟩
  simp only [SetRel.mem_comp, Set.mem_ofPred_eq, uncurry_apply_pair, Relation.Comp,
    cotangentRel_comp_iff I J K p q (f.contMDiff.mdifferentiableAt hn)
      (g.contMDiff.mdifferentiableAt hn)]

/-- If every covector in {lean}`Γ` over {lean}`g (f x)` pulls back nontrivially along $`g \circ f`
at {lean}`x`, then every covector in {lean}`g.covectorPullback Γ` over {lean}`f x` pulls back
nontrivially along {lean}`f` at {lean}`x`. -/
theorem comp_mfderiv_ne_zero_of_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    {Γ : Set (CotangentBundle K Z)}
    (hgf : ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    ∀ p ∈ g.covectorPullback Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := by
  rintro ⟨y, ζ⟩ hp x rfl h0
  -- `(x, ζ ∘ D f(x))` lies in `f^* (g^* Γ) = (g ∘ f)^* Γ`.
  have hmem : (TotalSpace.mk x (ζ ∘L mfderiv I J f x) : CotangentBundle I X) ∈
      (g.comp f).covectorPullback Γ := by
    rw [covectorPullback_comp hn, mem_covectorPullback]
    exact ⟨ζ, hp, rfl⟩
  -- Its witness `η` is a covector of `Γ` with `η ∘ D (g ∘ f)(x) = 0`.
  obtain ⟨η, hη, hηp⟩ := mem_covectorPullback.mp hmem
  exact hgf _ hη x rfl (hηp.trans h0)

/-- If every covector in {lean}`Γ` over $`g(y)` pulls back nontrivially along {lean}`g` at $`y` and
{lean}`f` has surjective differential everywhere, then every covector in {lean}`Γ` over
{lean}`g (f x)` pulls back nontrivially along $`g \circ f` at {lean}`x`. This holds even for
$`n = 0` because the nonzero pullbacks force differentiability at the points in question. -/
theorem comp_mfderiv_comp_ne_zero_of_surjective (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {Γ : Set (CotangentBundle K Z)}
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0 := by
  rintro ⟨z, η⟩ hp x hx
  rw [ContMDiffMap.comp_apply] at hx
  obtain rfl : g (f x) = z := hx
  have hη := hg _ hp (f x) rfl
  have hηf := (hfsurj x).clm_comp_ne_zero hη
  have hdf : MDifferentiableAt I J f x := by
    by_contra h
    exact hηf (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  have hdg : MDifferentiableAt J K g (f x) := by
    by_contra h
    exact hη (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  rw [ContMDiffMap.coe_comp, _root_.mfderiv_comp x hdg hdf,
    ← ContinuousLinearMap.comp_assoc]
  exact hηf

end ContMDiffMap
