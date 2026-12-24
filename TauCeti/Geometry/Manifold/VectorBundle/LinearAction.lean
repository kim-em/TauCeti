/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Topology.VectorBundle.LinearAction.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiable linear actions on vector bundles

Let a group $`G` act on a manifold $`B`, and on a vector bundle $`E \to B` by fibrewise linear
isomorphisms $`\Phi g y : E (g^{-1} \cdot y) \simeq L E y` covering this action
({name}`TauCeti.LinearBundleAction`), so that $`g` moves a section $`\sigma` to
$`y \mapsto \Phi g y (\sigma (g^{-1} \cdot y))`. This file records how differentiability of the
action on the total space passes to the base and to sections: if $`g` acts differentiably on the
total space, it acts differentiably on the base and moves sections differentiable at
$`g^{-1} \cdot y` to sections differentiable at $`y`. If the action is $`C^n` on
{forward_lean (ns := TauCeti)}`G × Bundle.TotalSpace F E`, then each element acts differentiably
(for $`n \ne 0`) and $`(y, g) \mapsto g^{-1} \cdot y` is $`C^n` on the base; if moreover $`G` is a
Lie group, the action on the total space ({name}`TauCeti.LinearBundleAction.totalSpaceMulAction`) is
$`C^n`.

## Main results

* {forward}`TauCeti.LinearBundleAction.mdifferentiable_inv_smul`: an element acting differentiably
  on the total space acts differentiably on the base.
* {forward}`TauCeti.LinearBundleAction.mdifferentiable_symm_of_contMDiff`,
  {forward}`TauCeti.LinearBundleAction.contMDiff_inv_smul_of_contMDiff`: consequences of a $`C^n`
  action on {forward_lean (ns := TauCeti)}`G × Bundle.TotalSpace F E`.
* {forward}`TauCeti.LinearBundleAction.contMDiffSMul_totalSpaceMulAction`: the action on the total
  space of a Lie group acting $`C^n` on {forward_lean (ns := TauCeti)}`G × Bundle.TotalSpace F E` is
  $`C^n`.
* {forward}`TauCeti.LinearBundleAction.mdifferentiableAt_smul_section`: the action moves sections
  differentiable at $`g^{-1} \cdot y` to sections differentiable at $`y`.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B F : Type*}
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] {G : Type*} [Group G] [TopologicalSpace G]
  [MulAction G B]
  (Φ : LinearBundleAction 𝕜 F E G)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The action of {lean}`g` on the base is differentiable when it is differentiable on the total
space. -/
theorem mdifferentiable_inv_smul {g : G}
    (hΦ : MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)) :
    MDifferentiable IB IB fun y : B ↦ g⁻¹ • y := fun y ↦
  (mdifferentiable_proj (F := F) (E := E) _).comp y
    ((hΦ _).comp y (mdifferentiable_zeroSection 𝕜 E y))

section ContMDiff

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG} [ChartedSpace HG G]

omit [VectorBundle 𝕜 F E] in
/-- Each element acts differentiably on the total space when the action is $`C^n`, $`n \ne 0`, on
{lean}`G × TotalSpace F E`. -/
theorem mdifferentiable_symm_of_contMDiff {n : ℕ∞ω}
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(𝕜, F))) (IB.prod 𝓘(𝕜, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) (hn : n ≠ 0)
    (g : G) :
    MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) :=
  (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable hn

/-- The map $`(y, g) \mapsto g^{-1} \cdot y` on the base is $`C^n` when the action is $`C^n` on
{lean}`G × TotalSpace F E`. -/
theorem contMDiff_inv_smul_of_contMDiff {n : ℕ∞ω}
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(𝕜, F))) (IB.prod 𝓘(𝕜, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ContMDiff (IB.prod IG) IB n fun p : B × G ↦ p.2⁻¹ • p.1 :=
  (contMDiff_proj (E := E)).comp
    (hΦ.comp (contMDiff_snd.prodMk ((contMDiff_zeroSection 𝕜 E).comp contMDiff_fst)))

omit [VectorBundle 𝕜 F E] in
/-- *The action on the total space is $`C^n`* when {lean}`G` is a Lie group and the action is $`C^n`
on {lean}`G × TotalSpace F E`, in the form $`(g, v) \mapsto g^{-1} \cdot v`: compose with inversion
on {lean}`G`. This is the smooth counterpart of
{name}`TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`. -/
theorem contMDiffSMul_totalSpaceMulAction {n : ℕ∞ω} [LieGroup IG n G]
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(𝕜, F))) (IB.prod 𝓘(𝕜, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    letI := Φ.totalSpaceMulAction
    ContMDiffSMul IG (IB.prod 𝓘(𝕜, F)) n G (TotalSpace F E) :=
  letI := Φ.totalSpaceMulAction
  ⟨hΦ.comp (((contMDiff_inv IG n).comp contMDiff_fst).prodMk contMDiff_snd)⟩

end ContMDiff

variable (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
  fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))

include hΦ

/-- *The action moves differentiable sections to differentiable sections.* If the group acts
differentiably on the total space and {lean}`σ` is differentiable at $`g^{-1} \cdot y`, then the
section $`z \mapsto \Phi g z (\sigma (g^{-1} \cdot z))` is differentiable at {lean}`y`. -/
theorem mdifferentiableAt_smul_section (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) (g⁻¹ • y)) :
    MDiffAt (T% fun z ↦ Φ g z (σ (g⁻¹ • z))) y := by
  -- As a point of the total space, `Φ g z (σ (g⁻¹ • z))` is `σ (g⁻¹ • z)` moved back by `g⁻¹`.
  refine ((hΦ g⁻¹ _).comp y (hσ.comp y (Φ.mdifferentiable_inv_smul (hΦ g) y))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)
  exact Φ.totalSpaceMk_apply g z (σ (g⁻¹ • z))

/-- The section {lean}`σ` moved back by {lean}`g` is differentiable at $`g^{-1} \cdot y` when
{lean}`σ` is differentiable at {lean}`y`. -/
theorem mdifferentiableAt_inv_smul_section (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) :
    MDiffAt (T% fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) (g⁻¹ • y) := by
  refine Φ.mdifferentiableAt_smul_section hΦ g⁻¹ ?_
  rwa [inv_inv, smul_inv_smul]

end LinearBundleAction

end TauCeti
