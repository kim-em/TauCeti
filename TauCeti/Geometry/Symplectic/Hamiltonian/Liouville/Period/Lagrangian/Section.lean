/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Section
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of a regular Lagrangian torus fibration and one-forms on its base

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` and let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_b \subseteq T^*_b B`. Fix a smooth section $`s` of $`\pi` and its section map
$`\Phi_s : T\cdot B \to M`, $`\Phi_s(\xi) = (-\xi) \cdot s(b)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap)}`IsLagrangianTorusFibration.sectionMap`).
This file describes the other sections of $`\pi` through $`\Phi_s`: the sections of the form
$`\Phi_s \circ \alpha` are the one-forms $`\alpha` on $`B` modulo $`\Lambda`, the Lagrangian ones
being those with $`d\alpha = s^* \sigma`. Every section of $`\pi` has this form locally, with lifts
unique up to $`\Lambda`; a global section need not have a global lift.

A one-form $`\alpha` on $`B` moves $`s` to the section

$`s_{\alpha} = \Phi_s \circ \alpha : b \mapsto (-\alpha_b) \cdot s(b)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph)}`IsLagrangianTorusFibration.sectionMapGraph`),

the image under $`\Phi_s` of the graph of $`\alpha`. Then:

* $`s_0 = s`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph_zero)}`IsLagrangianTorusFibration.sectionMapGraph_zero`),
  and $`s_{\alpha} = s_{\beta}` exactly when $`\alpha_b - \beta_b \in \Lambda_b` at every $`b`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph_eq_sectionMapGraph_iff)}`IsLagrangianTorusFibration.sectionMapGraph_eq_sectionMapGraph_iff`).
* Moving the reference section translates the section map:
  $`\Phi_{s_{\alpha}}(\xi) = \Phi_s(\xi + \alpha_b)` for a covector $`\xi` at $`b`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap_sectionMapGraph)}`IsLagrangianTorusFibration.sectionMap_sectionMapGraph`).
  Hence moving first by $`\alpha` and then by $`\beta` is moving by $`\beta + \alpha`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph)}`IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph`):
  the one-forms on $`B` act on the sections of $`\pi`, and two of them act alike exactly when they
  differ by periods.
* *The pullback formula.* $`s_{\alpha}^* \sigma = s^* \sigma - d\alpha`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionMapGraph)}`IsLagrangianTorusFibration.mpullback_sectionMapGraph`).
  So $`s_{\alpha}` is a Lagrangian section exactly when $`d\alpha = s^* \sigma`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff)}`IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff`),
  and if $`s` is Lagrangian, exactly when $`\alpha` is closed
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff_isClosed)}`IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff_isClosed`).
* *Every section is locally of this form.* A smooth section $`s'` of $`\pi` over an open set $`V`
  lifts near each point of $`V` along the local diffeomorphism $`\Phi_s` to a smooth local section
  $`a` of $`T\cdot B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_contMDiffOn_sectionMap_eq)}`IsLagrangianTorusFibration.exists_contMDiffOn_sectionMap_eq`),
  and then $`s'^* \sigma = a^* \omega + s^* \sigma` pointwise, $`\omega = -d\lambda` being the
  canonical form of $`T\cdot B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq)}`IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq`).
  The lift is unique up to the period lattice
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap_mk_eq_sectionMap_mk_iff)}`IsLagrangianTorusFibration.sectionMap_mk_eq_sectionMap_mk_iff`).
  Extending the lift by a bump function, a smooth section $`s'` of $`\pi` is near every point the
  section $`s` moved by a one-form $`a` on $`B` with $`da = s^* \sigma - s'^* \sigma` there
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq)}`IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq`).

So, relative to a Lagrangian section $`s`, a local smooth section $`s'` of $`\pi` is Lagrangian near
a point exactly when its local lifts $`a` pull $`\omega` back to zero there, and these lifts are
determined up to $`\Lambda`; for global one-forms this condition says that the one-form is closed.
This is the description of the Lagrangian sections through the sheaf $`Z^1/\Lambda` of closed
one-forms modulo the period lattice, by which Duistermaat defines the Lagrangian class of the
fibration, its obstruction to having a global Lagrangian section.

The fact that a section of a Lagrangian fibration is a Lagrangian map as soon as it is isotropic is
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.isLagrangianMap_iff_isIsotropicMap`.

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph)}`IsLagrangianTorusFibration.sectionMapGraph`:
  the section $`\Phi_s \circ \alpha` moved by a one-form $`\alpha`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph_eq_sectionMapGraph_iff)}`IsLagrangianTorusFibration.sectionMapGraph_eq_sectionMapGraph_iff`:
  two one-forms move $`s` to the same section exactly when they differ by periods.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMap_sectionMapGraph)}`IsLagrangianTorusFibration.sectionMap_sectionMapGraph`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph)}`IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph`:
  change of the reference section.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.mpullback_sectionMapGraph)}`IsLagrangianTorusFibration.mpullback_sectionMapGraph`:
  $`(\Phi_s \circ \alpha)^* \sigma = s^* \sigma - d\alpha`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff_isClosed)}`IsLagrangianTorusFibration.isLagrangianMap_sectionMapGraph_iff_isClosed`:
  relative to a Lagrangian section, $`\Phi_s \circ \alpha` is Lagrangian exactly when $`\alpha` is
  closed.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_contMDiffOn_sectionMap_eq)}`IsLagrangianTorusFibration.exists_contMDiffOn_sectionMap_eq`:
  local sections lift through $`\Phi_s`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq)}`IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq`:
  a smooth section is locally the section $`s` moved by a one-form.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq)}`IsLagrangianTorusFibration.eval₂_mfderiv_of_sectionMap_eventuallyEq`:
  the pointwise pullback formula for such a lift.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq)}`IsLagrangianTorusFibration.eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq`:
  such a lift $`\Phi_s \circ a` is isotropic at $`b` exactly when $`a^* \omega = -s^* \sigma` at
  $`b`.

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (Lagrangian sections, the sheaf of closed one-forms modulo the period
  lattice and the Lagrangian class).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

namespace IsLagrangianTorusFibration

variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b)

/-! ### Moving a section by a one-form -/

/-- *The section moved by a one-form.* For a section {lean}`s` of {lean}`π` and a smooth one-form
{lean}`α` on {lean}`B`, the section $`b \mapsto \Phi_s(\alpha_b) = (-\alpha_b) \cdot s(b)`, the
image of the graph of {lean}`α` under the section map $`\Phi_s`. -/
def sectionMapGraph (α : SmoothForm J B ℝ 1) (b : B) : M :=
  h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (SmoothForm.degreeOneEquiv α b))

/-- The section moved by {lean}`α` is the section map on the graph of {lean}`α`. -/
theorem sectionMapGraph_apply (α : SmoothForm J B ℝ 1) (b : B) :
    h.sectionMapGraph hσc hs α b =
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b (SmoothForm.degreeOneEquiv α b)) :=
  (rfl)

/-- *The section moved by a one-form is a section.* -/
theorem proj_sectionMapGraph (α : SmoothForm J B ℝ 1) (b : B) :
    π (h.sectionMapGraph hσc hs α b) = b :=
  h.proj_sectionMap hσc hs _

/-- *Moving by the zero form does not move the section.* -/
@[simp]
theorem sectionMapGraph_zero : h.sectionMapGraph hσc hs 0 = s :=
  funext fun b ↦ by rw [sectionMapGraph_apply, map_zero]; exact h.sectionMap_mk_zero hσc hs b

/-- *Two one-forms move a section to the same section exactly when they differ by periods*:
$`\Phi_s \circ \alpha = \Phi_s \circ \beta` if and only if $`\alpha_b - \beta_b` lies in the period
lattice $`\Lambda_b` for every $`b`. -/
theorem sectionMapGraph_eq_sectionMapGraph_iff (α β : SmoothForm J B ℝ 1) :
    h.sectionMapGraph hσc hs α = h.sectionMapGraph hσc hs β ↔
      ∀ b, SmoothForm.degreeOneEquiv (α - β) b ∈ h.periodLattice hσc b := by
  simp only [funext_iff, sectionMapGraph_apply]
  refine forall_congr' fun b ↦ (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs b _ _).trans ?_
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  -- The two sides subtract in `F →L[ℝ] ℝ` and in `TangentSpace J b →L[ℝ] ℝ`, the same space.
  exact Iff.rfl

/-- *Changing the reference section translates the section map.* The section map of the section
$`\Phi_s \circ \alpha` moved by {lean}`α` sends a covector {lean}`ξ` at {lean}`b` to
$`\Phi_s(\xi + \alpha_b)`. -/
theorem sectionMap_sectionMapGraph (α : SmoothForm J B ℝ 1) (b : B)
    (ξ : TangentSpace J b →L[ℝ] ℝ) :
    h.sectionMap hσc (h.proj_sectionMapGraph hσc hs α) (TotalSpace.mk' (F →L[ℝ] ℝ) b ξ) =
      h.sectionMap hσc hs
        (TotalSpace.mk' (F →L[ℝ] ℝ) b (ξ + SmoothForm.degreeOneEquiv α b)) := by
  refine Eq.trans ?_ (h.sectionMap_mk_add hσc hs b ξ (SmoothForm.degreeOneEquiv α b)).symm
  -- The point `Φ_s ∘ α` at `b` is by definition `Φ_s(α_b)`.
  exact h.sectionMap_mk hσc (h.proj_sectionMapGraph hσc hs α) b ξ

/-- *Moving by {lean}`α` and then by {lean}`β` is moving by $`\beta + \alpha`.* The smooth one-forms
on {lean}`B` act on the sections of {lean}`π` through the section maps. -/
theorem sectionMapGraph_sectionMapGraph (α β : SmoothForm J B ℝ 1) :
    h.sectionMapGraph hσc (h.proj_sectionMapGraph hσc hs α) β =
      h.sectionMapGraph hσc hs (β + α) :=
  funext fun b ↦ (h.sectionMap_sectionMapGraph hσc hs α b _).trans <| by
    rw [sectionMapGraph_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply]

variable [BoundarylessManifold J B]

/-- *The section moved by a smooth one-form is smooth* when {lean}`s` is. -/
theorem contMDiff_sectionMapGraph (hsm : ContMDiff J I ∞ s) (α : SmoothForm J B ℝ 1) :
    ContMDiff J I ∞ (h.sectionMapGraph hσc hs α) :=
  (h.contMDiff_sectionMap hσc hs hsm).comp (SmoothForm.degreeOneEquiv α).contMDiff

/-! ### The pullback of the symplectic form -/

/-- *The pullback formula for a section lifted through the section map.* Let {lean}`a` be a local
section of $`T\cdot B \to B` near {lean}`b`, differentiable at {lean}`b`, and let {lean}`s'` agree
with $`\Phi_s \circ a` near {lean}`b`. Then on tangent vectors {lean}`v` and {lean}`w` at {lean}`b`,

$`\sigma(ds' v, ds' w) = \omega(da v, da w) + \sigma(ds v, ds w)`,

where $`\omega = -d\lambda` is the canonical symplectic form of $`T\cdot B`. -/
theorem eval₂_mfderiv_of_sectionMap_eventuallyEq (hsm : ContMDiff J I ∞ s)
    {a : B → CotangentBundle J B} {s' : B → M} {b : B}
    (ha : MDifferentiableAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b)
    (hproj : ∀ᶠ b' in 𝓝 b, (a b').proj = b')
    (heq : h.sectionMap hσc hs ∘ a =ᶠ[𝓝 b] s') (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) =
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B) (a b)
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b v)
          (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b w) +
        SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) := by
  have hΦ : MDifferentiableAt (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (h.sectionMap hσc hs) (a b) :=
    (h.contMDiff_sectionMap hσc hs hsm (a b)).mdifferentiableAt (by simp)
  -- The projection after `a` is the identity near `b`, so `dπ ∘ da = id` at `b`.
  have hπa (u : TangentSpace J b) :
      mfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) J TotalSpace.proj (a b)
        (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b u) = u := by
    rw [← mfderiv_comp_apply b ((Bundle.contMDiff_proj
      (fun x : B ↦ TangentSpace J x →L[ℝ] ℝ) _).mdifferentiableAt one_ne_zero) ha,
      (show TotalSpace.proj ∘ a =ᶠ[𝓝 b] id from hproj).mfderiv_eq, mfderiv_id]
    -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identification of the
    -- tangent spaces at `(a b).proj` and `b`, which is the identity map.
    rfl
  have hab : (a b).proj = b := hproj.self_of_nhds
  have hs'b : h.sectionMap hσc hs (a b) = s' b := heq.self_of_nhds
  have hds' (u : TangentSpace J b) : mfderiv J I s' b u =
      mfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (h.sectionMap hσc hs) (a b)
        (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b u) := by
    rw [← mfderiv_comp_apply b hΦ ha, heq.mfderiv_eq]
    -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identification of the
    -- tangent spaces at `s' b` and `Φ_s (a b)`, which is the identity map.
    rfl
  rw [hds', hds', ← hs'b, h.eval₂_mfderiv_sectionMap hσc hs hsm, hπa, hπa]
  -- The base point of `a b` is `b`; `v` and `w` are tangent vectors at `b`, so generalize them
  -- before rewriting the base point.
  revert v w
  rw [hab]
  exact fun _ _ ↦ rfl

/-- *A lifted section is isotropic at {lean}`b` exactly when $`a^* \omega = -s^* \sigma` at
{lean}`b`.* Let {lean}`a` be a local section of $`T\cdot B \to B` near {lean}`b`, differentiable at
{lean}`b`, and let {lean}`s'` agree with $`\Phi_s \circ a` near {lean}`b`. Then {lean}`s'` pulls
{lean}`σ` back to zero at {lean}`b` if and only if {lean}`a` pulls the canonical symplectic form
$`\omega` of $`T\cdot B` back to $`-s^* \sigma` at {lean}`b`. -/
theorem eval₂_mfderiv_eq_zero_iff_of_sectionMap_eventuallyEq (hsm : ContMDiff J I ∞ s)
    {a : B → CotangentBundle J B} {s' : B → M} {b : B}
    (ha : MDifferentiableAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b)
    (hproj : ∀ᶠ b' in 𝓝 b, (a b').proj = b')
    (heq : h.sectionMap hσc hs ∘ a =ᶠ[𝓝 b] s') :
    (∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) = 0) ↔
      ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm J B) (a b)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b v)
            (mfderiv J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) a b w) =
          -SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) := by
  simp only [h.eval₂_mfderiv_of_sectionMap_eventuallyEq hσc hs hsm ha hproj heq,
    add_eq_zero_iff_eq_neg]

/-- *The pullback formula*: moving a smooth section {lean}`s` by a smooth one-form {lean}`α` changes
the pullback of {lean}`σ` by $`-d\alpha`,

$`(\Phi_s \circ \alpha)^* \sigma = s^* \sigma - d\alpha`. -/
theorem mpullback_sectionMapGraph (hsm : ContMDiff J I ∞ s) (α : SmoothForm J B ℝ 1) :
    SmoothForm.mpullback (h.sectionMapGraph hσc hs α) (h.contMDiff_sectionMapGraph hσc hs hsm α)
        σ =
      SmoothForm.mpullback s hsm σ - mextDerivₗ J 1 α := by
  -- `Φ_s` pulls `σ` back to the twisted form `ω + π^*(s^* σ)`, which the graph of `α` pulls
  -- back to `s^* σ - dα`.
  have hpull := SmoothForm.mpullback_mpullback
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) b (SmoothForm.degreeOneEquiv α b))
    (h.sectionMap hσc hs) (SmoothForm.degreeOneEquiv α).contMDiff
    (h.contMDiff_sectionMap hσc hs hsm) σ
  rw [h.mpullback_sectionMap hσc hs hsm, ← CotangentBundle.twistedSymplecticForm_def,
    CotangentBundle.mpullback_section_twistedSymplecticForm] at hpull
  exact hpull.symm

/-- *The moved section pulls {lean}`σ` back to zero exactly when $`d\alpha = s^* \sigma`.* -/
theorem mpullback_sectionMapGraph_eq_zero_iff (hsm : ContMDiff J I ∞ s)
    (α : SmoothForm J B ℝ 1) :
    SmoothForm.mpullback (h.sectionMapGraph hσc hs α) (h.contMDiff_sectionMapGraph hσc hs hsm α)
        σ = 0 ↔
      mextDerivₗ J 1 α = SmoothForm.mpullback s hsm σ := by
  rw [h.mpullback_sectionMapGraph hσc hs hsm, sub_eq_zero, eq_comm]

/-- *The moved section pulls {lean}`σ` back to zero at a point where $`d\alpha = s^* \sigma`.* This
is the pointwise form of {name}`mpullback_sectionMapGraph_eq_zero_iff`: moving {lean}`s` by a local
primitive of $`s^* \sigma` on an open set gives a section pulling {lean}`σ` back to zero there. -/
theorem eval₂_mfderiv_sectionMapGraph_eq_zero (hsm : ContMDiff J I ∞ s) (α : SmoothForm J B ℝ 1)
    {b : B} (hα : (mextDerivₗ J 1 α).val b = (SmoothForm.mpullback s hsm σ).val b)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂ σ (h.sectionMapGraph hσc hs α b)
      (mfderiv J I (h.sectionMapGraph hσc hs α) b v)
      (mfderiv J I (h.sectionMapGraph hσc hs α) b w) = 0 := by
  rw [← SmoothForm.eval₂_mpullback _ (h.contMDiff_sectionMapGraph hσc hs hsm α),
    h.mpullback_sectionMapGraph hσc hs hsm, SmoothBundleForm.eval₂_apply,
    AddSubgroupClass.coe_sub, Pi.sub_apply, hα, sub_self, FunLike.coe_zero,
    Pi.zero_apply]

/-- *The moved section is Lagrangian exactly when $`d\alpha = s^* \sigma`.* -/
theorem isLagrangianMap_sectionMapGraph_iff (hsm : ContMDiff J I ∞ s) (α : SmoothForm J B ℝ 1) :
    hσ.IsLagrangianMap J (h.sectionMapGraph hσc hs α) ↔
      mextDerivₗ J 1 α = SmoothForm.mpullback s hsm σ := by
  rw [h.isLagrangianMap_iff_isIsotropicMap (h.proj_sectionMapGraph hσc hs α)
      ((h.contMDiff_sectionMapGraph hσc hs hsm α).mdifferentiable (by simp)),
    isIsotropicMap_iff_mpullback_eq_zero (h.contMDiff_sectionMapGraph hσc hs hsm α),
    h.mpullback_sectionMapGraph_eq_zero_iff hσc hs hsm]

/-- *Relative to a Lagrangian section, the Lagrangian sections are the closed one-forms.* If the
smooth section {lean}`s` pulls {lean}`σ` back to zero, then $`\Phi_s \circ \alpha` is a Lagrangian
map exactly when {lean}`α` is closed. -/
theorem isLagrangianMap_sectionMapGraph_iff_isClosed (hsm : ContMDiff J I ∞ s)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) (α : SmoothForm J B ℝ 1) :
    hσ.IsLagrangianMap J (h.sectionMapGraph hσc hs α) ↔ α.IsClosed := by
  rw [h.isLagrangianMap_sectionMapGraph_iff hσc hs hsm, hsσ,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]

/-! ### Every section is locally moved from $`s` -/

/-- *Local sections lift through the section map.* Let {lean}`s'` be a smooth section of {lean}`π`
over an open set {lean}`V`. Near every point of {lean}`V` there is a smooth local section $`a` of
$`T\cdot B \to B` with $`\Phi_s \circ a = s'`. -/
theorem exists_contMDiffOn_sectionMap_eq (hsm : ContMDiff J I ∞ s) {s' : B → M} {V : Set B}
    (hV : IsOpen V) (hs'm : ContMDiffOn J I ∞ s' V) (hs' : ∀ b ∈ V, π (s' b) = b) {b₀ : B}
    (hb₀ : b₀ ∈ V) :
    ∃ U ⊆ V, IsOpen U ∧ b₀ ∈ U ∧ ∃ a : B → CotangentBundle J B,
      ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ a U ∧
        ∀ b ∈ U, (a b).proj = b ∧ h.sectionMap hσc hs (a b) = s' b := by
  obtain ⟨ξ₀, hξ₀⟩ := h.surjective_sectionMap hσc hs (s' b₀)
  -- A local inverse `ψ` of `Φ_s` near `ξ₀`, defined on an open neighbourhood of `s' b₀`.
  have hΦ := h.isLocalDiffeomorph_sectionMap hσc hs hsm ξ₀
  set ψ := hΦ.localInverse
  refine ⟨V ∩ s' ⁻¹' ψ.source, inter_subset_left,
    hs'm.continuousOn.isOpen_inter_preimage hV ψ.open_source,
    ⟨hb₀, mem_preimage.2 (hξ₀ ▸ hΦ.localInverse_mem_source)⟩, ψ ∘ s', ?_, fun b hb ↦ ?_⟩
  · exact hΦ.contMDiffOn_localInverse.comp (hs'm.mono inter_subset_left)
      fun b hb ↦ hb.2
  · have hΦψ : h.sectionMap hσc hs (ψ (s' b)) = s' b := hΦ.localInverse_right_inv hb.2
    refine ⟨?_, hΦψ⟩
    rw [comp_apply, ← h.proj_sectionMap hσc hs (ψ (s' b)), hΦψ, hs' b hb.1]

/-- Near a point where a smooth map {lean}`s'` is the section moved by a one-form {lean}`a`, it
pulls {lean}`σ` back to $`s^* \sigma - da` there. -/
private theorem mpullback_apply_of_eventuallyEq_sectionMapGraph (hsm : ContMDiff J I ∞ s)
    {s' : B → M} (hs'm : ContMDiff J I ∞ s') {a : SmoothForm J B ℝ 1} {y : B}
    (hy : s' =ᶠ[𝓝 y] h.sectionMapGraph hσc hs a) :
    (SmoothForm.mpullback s' hs'm σ).val y =
      (SmoothForm.mpullback s hsm σ).val y - (mextDerivₗ J 1 a).val y := by
  rw [SmoothForm.coe_mpullback, hy.mpullback_eq, ← SmoothForm.coe_mpullback _
    (h.contMDiff_sectionMapGraph hσc hs hsm a), h.mpullback_sectionMapGraph hσc hs hsm,
    AddSubgroupClass.coe_sub, Pi.sub_apply]

/-- *A smooth section is locally the section moved by a one-form $`a`*: near every point {lean}`b`,
a smooth section {lean}`s'` is $`\Phi_s \circ a` for a smooth one-form $`a` on {lean}`B` whose
exterior derivative is $`s^* \sigma - s'^* \sigma` near {lean}`b`. -/
theorem exists_eventually_sectionMapGraph_eq (hsm : ContMDiff J I ∞ s) {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b) (b : B) :
    ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y ∧
      (mextDerivₗ J 1 a).val y =
        (SmoothForm.mpullback s hsm σ).val y - (SmoothForm.mpullback s' hs'm σ).val y := by
  -- Lift `s'` near `b` through the local diffeomorphism `Φ_s`, and extend the lift by a bump.
  obtain ⟨W, -, hWo, hbW, c, hc, hcW⟩ := h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ
    hs'm.contMDiffOn (fun y _ ↦ hs' y) (mem_univ b)
  have hcmk : ∀ y ∈ W, TotalSpace.mk' (F →L[ℝ] ℝ) y ((c y).snd : TangentSpace J y →L[ℝ] ℝ) = c y :=
    fun y hy ↦ TotalSpace.ext (hcW y hy).1.symm HEq.rfl
  obtain ⟨t, ha, -, -⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    (V := fun y : B ↦ TangentSpace J y →L[ℝ] ℝ) (s := fun y ↦ (c y).snd) isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hWo.mem_nhds hbW) (hc.congr hcmk)
  rw [nhdsSet_singleton] at ha
  obtain ⟨a, rfl⟩ := SmoothForm.degreeOneEquiv.surjective t
  -- Near `b`, the section moved by `a` is `s'`.
  have hga : ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y :=
    (ha.and (hWo.mem_nhds hbW)).mono fun y hy ↦ by
      rw [sectionMapGraph_apply, hy.1, hcmk y hy.2, (hcW y hy.2).2]
  refine ⟨a, (eventually_eventually_nhds.2 hga).mono
    fun y (hy : h.sectionMapGraph hσc hs a =ᶠ[𝓝 y] s') ↦ ⟨hy.self_of_nhds, ?_⟩⟩
  -- Like the moved section, `s'` pulls `σ` back to `s^* σ - da` at `y`.
  rw [h.mpullback_apply_of_eventuallyEq_sectionMapGraph hσc hs hsm hs'm hy.symm, sub_sub_cancel]

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
