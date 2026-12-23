/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Invertible
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The automorphy line bundle

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be discrete, let
$`\Gamma' \le \operatorname{SL}(2, \mathbb{R})` have image $`\Gamma`, and let $`k` be even or
$`-1 \notin \Gamma'`, so that the ineffective stabilizer acts trivially. This file constructs the
weight-$`k` automorphy line bundle on the compactified quotient $`X(\Gamma)`
({forward}`Subgroup.CompactifiedQuotient.automorphyBundleCore`), a holomorphic line bundle whose
sheaf of holomorphic sections is the automorphy sheaf of local weight-$`k` automorphic forms
({forward}`Subgroup.CompactifiedQuotient.automorphyBundleSheafIso`). When $`-1 \in \Gamma'` and $`k`
is odd the automorphy sheaf is zero, and no line bundle is attached to it.

The bundle is glued from local frames of the automorphy sheaf
({name}`Subgroup.CompactifiedQuotient.IsAutomorphyFrame`). About each point $`x` of $`X(\Gamma)`,
the frame {forward}`Subgroup.CompactifiedQuotient.automorphyFrameAt` hΓ hk $`x` over the open set
{forward}`Subgroup.CompactifiedQuotient.automorphyFrameDomain` hΓ hk $`x` is an arbitrary choice
among the local frames about $`x`, which exist by
{name}`Subgroup.CompactifiedQuotient.exists_isAutomorphyFrame`. That existence proof exhibits
examples, the automorphic extension of $`(\tau - \operatorname{conj}(z))^{-k} \cdot u^r` in the disc
coordinate $`u` near the orbit of $`z \in \mathbb{H}` and of
$`\operatorname{denom}(s, \tau)^{-k} \cdot q_2^r` in the width parameter $`q_2` near a cusp, but the
chosen frames need not be these: the construction uses only that they are local frames. Write
$`\pi \tau` for the image of $`\tau \in \mathbb{H}` in $`X(\Gamma)`. The fibres of a vector bundle
core are $`\mathbb{C}` by definition, and {forward_lean}`show ℂ from v` reads a vector $`v` of a
fibre as a complex number.

* *Coefficients.* On the preimage of
  $`U \sqcap \operatorname{automorphyFrameDomain}(h_\Gamma, h_k, y)`, a local section $`G` over $`U`
  is a unique holomorphic function {forward}`Subgroup.CompactifiedQuotient.automorphyCoeff` hΓ hk hG
  $`y` times the frame at $`y`; off that overlap the function vanishes. It is the coefficient
  {name}`Subgroup.CompactifiedQuotient.IsAutomorphyFrame.coeff` of $`G` in the chosen frame.
* *Transitions.* On the overlap of the domains of the frames at $`x` and $`y`, the frame at $`x` is
  the frame at $`y` times the holomorphic function
  {forward}`Subgroup.CompactifiedQuotient.automorphyTransition` hΓ hk $`x` $`y`, the coefficient of
  the frame at $`x` in the frame at $`y`. By the change of frame law for coefficients
  ({name}`Subgroup.CompactifiedQuotient.IsAutomorphyFrame.coeff_mul_coeff`) the transitions satisfy
  the cocycle law
  $`\operatorname{automorphyTransition}(y, z) \cdot \operatorname{automorphyTransition}(x, y) = \operatorname{automorphyTransition}(x, z)`
  over the domain of the frame at $`y`.
* *The bundle.* {forward}`Subgroup.CompactifiedQuotient.automorphyBundleCore` hΓ hk is the vector
  bundle core indexed by the points of $`X(\Gamma)` whose chart at $`x` has as base set the domain
  of the frame at $`x`, with coordinate changes the multiplications by the transitions. It is
  holomorphic. A vector $`v` of the fibre over $`z` stands for $`v` times the frame at $`z`.
* *Sections.* A holomorphic section $`s` over $`U` gives the local automorphic form
  $`\tau \mapsto s(\pi \tau) \cdot \operatorname{automorphyFrameAt}(h_\Gamma, h_k, \pi \tau)(\tau)`,
  and every local automorphic form over $`U` comes from exactly one holomorphic section, whose value
  at $`y` is the coefficient at $`y` of the form in the frame at $`y`
  ({forward}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv`). In the chart at $`y`,
  the section reads as the coefficient of the form in the frame at $`y`
  ({forward}`Subgroup.CompactifiedQuotient.trivializationAt_extendSectionByZero_eq_automorphyCoeff`).

## Main definitions

* {forward}`Subgroup.CompactifiedQuotient.automorphyTransition`: the transition functions.
* {forward}`Subgroup.CompactifiedQuotient.automorphyBundleCore`: the automorphy line bundle.
* {forward}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv`: its holomorphic sections
  over an open set are the local automorphic forms over the open set.
* {forward}`Subgroup.CompactifiedQuotient.automorphyBundleSheafIso`: its sheaf of holomorphic
  sections is the automorphy sheaf.

## Main results

* {forward}`Subgroup.CompactifiedQuotient.automorphyTransition_mul_automorphyTransition`: the
  cocycle law of the transition functions.
* {forward}`Subgroup.CompactifiedQuotient.automorphyBundleCore.isContMDiff`: the automorphy line
  bundle is holomorphic.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §§3.1–3.6, with the corrected irregular-cusp order convention
  of the errata to pp. 74–75.
-/

public noncomputable section

open Bundle CategoryTheory Filter MulAction Opposite Set TopologicalSpace Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups
open TauCeti (extendSectionByZero holomorphicSectionSheaf)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}

/-! ### The chosen local frames -/

variable (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k)

/-- The domain of the local frame of the automorphy sheaf chosen about {lean}`x`
({name}`Subgroup.CompactifiedQuotient.exists_isAutomorphyFrame`), an open neighbourhood of
{lean}`x`. -/
def automorphyFrameDomain (x : Γ.CompactifiedQuotient) : Opens Γ.CompactifiedQuotient :=
  (exists_isAutomorphyFrame hΓ hk x).choose

/-- The local frame of the automorphy sheaf chosen about {lean}`x`, a local frame over
{lean}`Subgroup.CompactifiedQuotient.automorphyFrameDomain hΓ hk x`. -/
def automorphyFrameAt (x : Γ.CompactifiedQuotient) : ℍ → ℂ :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose

/-- The domain of the local frame chosen about {lean}`x` contains {lean}`x`. -/
@[simp]
theorem mem_automorphyFrameDomain (x : Γ.CompactifiedQuotient) :
    x ∈ automorphyFrameDomain hΓ hk x :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose_spec.1

/-- The local frame chosen about {lean}`x` is a local frame over its domain. -/
theorem isAutomorphyFrame_automorphyFrameAt (x : Γ.CompactifiedQuotient) :
    IsAutomorphyFrame Γ' k (automorphyFrameDomain hΓ hk x) (automorphyFrameAt hΓ hk x) :=
  (exists_isAutomorphyFrame hΓ hk x).choose_spec.choose_spec.2

variable {U : Opens Γ.CompactifiedQuotient} {G : ℍ → ℂ}

/-- The coefficient of a local section {lean}`G` over {lean}`U` in the local frame chosen about
{lean}`y` ({name}`Subgroup.CompactifiedQuotient.IsAutomorphyFrame.coeff`): holomorphic on the
overlap of {lean}`U` with the domain of the frame, with product {lean}`G` with the frame on the
preimage of the overlap, and zero off the overlap. -/
def automorphyCoeff (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    (y : Γ.CompactifiedQuotient) : Γ.CompactifiedQuotient → ℂ :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).coeff hΓ.le hG

/-- The chosen coefficient is the coefficient in the frame at its centre. -/
theorem automorphyCoeff_def (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    (y : Γ.CompactifiedQuotient) :
    automorphyCoeff hΓ hk hG y = (isAutomorphyFrame_automorphyFrameAt hΓ hk y).coeff hΓ.le hG :=
  (rfl)

/-- The coefficient of a local section in the frame chosen about {lean}`y` is holomorphic on the
overlap of its domain with the domain of the frame. -/
theorem mdifferentiableAt_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y p : Γ.CompactifiedQuotient} (hpU : p ∈ U) (hpy : p ∈ automorphyFrameDomain hΓ hk y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (automorphyCoeff hΓ hk hG y) p :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).mdifferentiableAt_coeff hΓ.le hG ⟨hpU, hpy⟩

/-- The coefficient of a local section in the frame chosen about {lean}`y` vanishes off the overlap
of its domain with the domain of the frame. -/
theorem automorphyCoeff_of_notMem
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y p : Γ.CompactifiedQuotient} (hp : p ∉ U ⊓ automorphyFrameDomain hΓ hk y) :
    automorphyCoeff hΓ hk hG y p = 0 :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).coeff_of_notMem hΓ.le hG hp

/-- On the preimage of the domain of the frame chosen about {lean}`y`, a local section is its
coefficient times that frame. -/
theorem eq_automorphyCoeff_mul
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y : Γ.CompactifiedQuotient} {τ : ℍ}
    (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk y) :
    G τ = automorphyCoeff hΓ hk hG y (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) *
      automorphyFrameAt hΓ hk y τ :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).eq_coeff_mul hΓ.le hG hτ

/-- *Uniqueness of coefficients.* A function continuous on an open {lean}`W` inside the overlap,
whose product with the frame chosen about {lean}`y` is the local section {lean}`G` on the preimage
of {lean}`W`, is the coefficient of {lean}`G` on {lean}`W`. -/
theorem eqOn_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {y : Γ.CompactifiedQuotient} {W : Opens Γ.CompactifiedQuotient} (hWU : W ≤ U)
    (hWy : W ≤ automorphyFrameDomain hΓ hk y) {c : Γ.CompactifiedQuotient → ℂ}
    (hc : ∀ p ∈ W, ContinuousAt c p)
    (h : ∀ τ : ℍ, ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ W →
      G τ = c (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) * automorphyFrameAt hΓ hk y τ) :
    EqOn (automorphyCoeff hΓ hk hG y) c W :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk y).eqOn_coeff hΓ.le hG (le_inf hWU hWy) hc h

/-! ### The transition functions -/

/-- *The transition functions of the automorphy line bundle.* On the overlap of the domains of the
frames chosen about {lean}`x` and {lean}`y`, {lean}`automorphyTransition hΓ hk x y` is the
coefficient of the frame at {lean}`x` in the frame at {lean}`y`, a holomorphic function; off the
overlap it vanishes. -/
def automorphyTransition (x y : Γ.CompactifiedQuotient) : Γ.CompactifiedQuotient → ℂ :=
  automorphyCoeff hΓ hk (isAutomorphyFrame_automorphyFrameAt hΓ hk x).isAutomorphySection y

/-- On the preimage of the domain of the frame chosen about {lean}`y`, the frame chosen about
{lean}`x` is the frame chosen about {lean}`y` times the transition function. -/
theorem automorphyFrameAt_eq_automorphyTransition_mul {x y : Γ.CompactifiedQuotient} {τ : ℍ}
    (hy : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk y) :
    automorphyFrameAt hΓ hk x τ = automorphyTransition hΓ hk x y
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) * automorphyFrameAt hΓ hk y τ :=
  eq_automorphyCoeff_mul hΓ hk _ hy

/-- The transition functions are holomorphic on the overlaps. -/
theorem mdifferentiableAt_automorphyTransition {x y p : Γ.CompactifiedQuotient}
    (hx : p ∈ automorphyFrameDomain hΓ hk x) (hy : p ∈ automorphyFrameDomain hΓ hk y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (automorphyTransition hΓ hk x y) p :=
  mdifferentiableAt_automorphyCoeff hΓ hk _ hx hy

/-- The transition functions are analytic on the overlaps. -/
theorem contMDiffOn_automorphyTransition (x y : Γ.CompactifiedQuotient) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (automorphyTransition hΓ hk x y)
      (automorphyFrameDomain hΓ hk x ∩ automorphyFrameDomain hΓ hk y) :=
  MDifferentiableOn.contMDiffOn (fun _ hp ↦
    (mdifferentiableAt_automorphyTransition hΓ hk hp.1 hp.2).mdifferentiableWithinAt)
    ((automorphyFrameDomain hΓ hk x).isOpen.inter (automorphyFrameDomain hΓ hk y).isOpen)

/-- The transition function from a chart to itself is $`1` on the domain of the frame. -/
@[simp]
theorem automorphyTransition_self {x p : Γ.CompactifiedQuotient}
    (hp : p ∈ automorphyFrameDomain hΓ hk x) : automorphyTransition hΓ hk x x p = 1 :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk x).coeff_self hΓ.le hp

/-- *Change of frame.* Over the domain of the frame chosen about {lean}`x`, the coefficient of a
local section in the frame chosen about {lean}`y` is the transition from {lean}`x` to {lean}`y`
times its coefficient in the frame chosen about {lean}`x`. -/
theorem automorphyTransition_mul_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {x y p : Γ.CompactifiedQuotient} (hx : p ∈ automorphyFrameDomain hΓ hk x) :
    automorphyTransition hΓ hk x y p * automorphyCoeff hΓ hk hG x p =
      automorphyCoeff hΓ hk hG y p :=
  (isAutomorphyFrame_automorphyFrameAt hΓ hk x).coeff_mul_coeff hΓ.le
    (isAutomorphyFrame_automorphyFrameAt hΓ hk y) hG hx

/-- *The cocycle law.* Over the domain of the frame chosen about {lean}`y`, the transition from
{lean}`x` to {lean}`z` is the transition from {lean}`x` to {lean}`y` followed by the transition from
{lean}`y` to {lean}`z`. -/
theorem automorphyTransition_mul_automorphyTransition {x y z p : Γ.CompactifiedQuotient}
    (hy : p ∈ automorphyFrameDomain hΓ hk y) :
    automorphyTransition hΓ hk y z p * automorphyTransition hΓ hk x y p =
      automorphyTransition hΓ hk x z p :=
  automorphyTransition_mul_automorphyCoeff hΓ hk _ hy

/-! ### The line bundle -/

/-- *The weight-{lean}`k` automorphy line bundle* on the compactified quotient, as a vector bundle
core indexed by the points of $`X(\Gamma)`. Its chart at $`x` has as base set the domain of the
frame chosen about $`x`, and a vector $`v` of the fibre over $`z` stands for $`v` times the frame
chosen about $`z`, so that the coordinate change from the chart at $`x` to the chart at $`y` is
multiplication by {forward}`Subgroup.CompactifiedQuotient.automorphyTransition` hΓ hk $`x` $`y`. -/
def automorphyBundleCore :
    VectorBundleCore ℂ Γ.CompactifiedQuotient ℂ Γ.CompactifiedQuotient where
  baseSet x := automorphyFrameDomain hΓ hk x
  isOpen_baseSet x := (automorphyFrameDomain hΓ hk x).isOpen
  indexAt := id
  mem_baseSet_at := mem_automorphyFrameDomain hΓ hk
  coordChange x y p := automorphyTransition hΓ hk x y p • ContinuousLinearMap.id ℂ ℂ
  coordChange_self x p hp v := by
    simp only [ContinuousLinearMap.id_apply, automorphyTransition_self hΓ hk hp, one_smul]
  continuousOn_coordChange x y :=
    (contMDiffOn_automorphyTransition hΓ hk x y).continuousOn.smul continuousOn_const
  coordChange_comp x y z p hp v := by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [automorphyTransition_mul_automorphyTransition hΓ hk hp.1.2]

/-- *The automorphy line bundle is holomorphic*: its coordinate changes are analytic. -/
instance automorphyBundleCore.isContMDiff :
    (automorphyBundleCore hΓ hk).IsContMDiff 𝓘(ℂ) ω where
  contMDiffOn_coordChange x y :=
    (contMDiffOn_automorphyTransition hΓ hk x y).smul contMDiffOn_const

/-- The base set of the automorphy line bundle at the index {lean}`x` is the domain of the frame
chosen about {lean}`x`. -/
theorem automorphyBundleCore_baseSet (x : Γ.CompactifiedQuotient) :
    (automorphyBundleCore hΓ hk).baseSet x = automorphyFrameDomain hΓ hk x :=
  (rfl)

/-- The base set of the local trivialization at the index {lean}`x` is the domain of the frame
chosen about {lean}`x`. This is the simp normal form of {name}`automorphyBundleCore_baseSet`:
Mathlib's simp lemma {name}`VectorBundleCore.baseSet_at` rewrites the base sets of a core to those
of its local trivializations. -/
@[simp]
theorem automorphyBundleCore_localTriv_baseSet (x : Γ.CompactifiedQuotient) :
    ((automorphyBundleCore hΓ hk).localTriv x).baseSet = automorphyFrameDomain hΓ hk x :=
  (rfl)

/-- The automorphy line bundle is indexed by the points of $`X(\Gamma)`: the index at {lean}`p` is
{lean}`p`. -/
@[simp]
theorem automorphyBundleCore_indexAt (p : Γ.CompactifiedQuotient) :
    (automorphyBundleCore hΓ hk).indexAt p = p :=
  (rfl)

/-- The coordinate change of the automorphy line bundle from the index {lean}`x` to the index
{lean}`y` at {lean}`p` is multiplication by {lean}`automorphyTransition hΓ hk x y p`. -/
@[simp]
theorem automorphyBundleCore_coordChange (x y p : Γ.CompactifiedQuotient) (v : ℂ) :
    (automorphyBundleCore hΓ hk).coordChange x y p v = automorphyTransition hΓ hk x y p * v :=
  (rfl)

/-- The base set of the chart at {lean}`x` is the domain of the frame chosen about {lean}`x`. -/
@[simp]
theorem automorphyBundleCore_trivializationAt_baseSet (x : Γ.CompactifiedQuotient) :
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x).baseSet =
      automorphyFrameDomain hΓ hk x := by
  rw [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
    automorphyBundleCore_indexAt, automorphyBundleCore_localTriv_baseSet]

/-- On the overlap of the domains of the frames chosen about {lean}`x` and {lean}`y`, the change of
coordinates from the chart at {lean}`x` to the chart at {lean}`y` is multiplication by
{lean}`automorphyTransition hΓ hk x y`. -/
theorem automorphyBundleCore_trivializationAt_coordChangeL {x y p : Γ.CompactifiedQuotient}
    (hx : p ∈ automorphyFrameDomain hΓ hk x) (hy : p ∈ automorphyFrameDomain hΓ hk y) (v : ℂ) :
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x).coordChangeL ℂ
      (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber y) p v =
        automorphyTransition hΓ hk x y p * v := by
  rw [VectorBundleCore.trivializationAt_coordChange_eq _ (by simp [hx, hy])]
  exact automorphyBundleCore_coordChange hΓ hk x y p v

/-- In the chart at {lean}`x`, a vector {lean}`v` of the fibre over {lean}`z` reads as the
transition from {lean}`z` to {lean}`x` at {lean}`z` times {lean}`v`. When {lean}`z` lies in the base
set of the chart, this is the coordinate of {lean}`v` in the chart; otherwise the transition, and so
the reading, vanishes. -/
@[simp]
theorem automorphyBundleCore_trivializationAt_apply_snd (x z : Γ.CompactifiedQuotient)
    (v : (automorphyBundleCore hΓ hk).Fiber z) :
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x ⟨z, v⟩).2 =
      automorphyTransition hΓ hk z x z * (show ℂ from v) := by
  rw [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
    VectorBundleCore.localTriv_apply]
  exact automorphyBundleCore_coordChange hΓ hk z x z v

/-! ### Holomorphic sections -/

/-- The reading in the chart at {lean}`x` of a holomorphic section over {lean}`U` is holomorphic on
the overlap of {lean}`U` with the base set of the chart. -/
private theorem mdifferentiableAt_reading
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {x p : Γ.CompactifiedQuotient} (hpU : p ∈ U) (hpx : p ∈ automorphyFrameDomain hΓ hk x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z ↦ automorphyTransition hΓ hk z x z * (show ℂ from extendSectionByZero ⇑s z)) p := by
  have h := (TauCeti.contMDiffAt_mk_subtype_iff_extendSectionByZero ⇑s ⟨p, hpU⟩).1
    (TauCeti.holomorphicSectionSheaf.contMDiff s ⟨p, hpU⟩)
  rw [Trivialization.contMDiffAt_section_iff
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber x) (by simpa using hpx)] at h
  simp only [automorphyBundleCore_trivializationAt_apply_snd] at h
  exact h.mdifferentiableAt (by simp)

/-- The section of the automorphy line bundle whose value at each point of {lean}`U` is the
coefficient there of a local section in the frame chosen about the point is holomorphic: in the
chart at $`p` it reads as the coefficient in the frame at $`p`. -/
private theorem contMDiff_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω fun y : U ↦
      TotalSpace.mk' ℂ (E := (automorphyBundleCore hΓ hk).Fiber) (y : Γ.CompactifiedQuotient)
        (automorphyCoeff hΓ hk hG y y) := by
  refine (TauCeti.holomorphicSectionSheaf.contMDiff_mk_iff_extendSection _).2 fun p ↦ ?_
  have hp : (p : Γ.CompactifiedQuotient) ∈ U ⊓ automorphyFrameDomain hΓ hk p :=
    ⟨p.property, mem_automorphyFrameDomain hΓ hk p⟩
  rw [Bundle.contMDiffAt_section_iff]
  simp only [automorphyBundleCore_trivializationAt_apply_snd]
  refine ContMDiffAt.congr_of_eventuallyEq (f := automorphyCoeff hΓ hk hG p)
    ((TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 ?_) ?_
  · filter_upwards [(U ⊓ automorphyFrameDomain hΓ hk p).isOpen.mem_nhds hp] with z hz
    exact mdifferentiableAt_automorphyCoeff hΓ hk hG hz.1 hz.2
  · filter_upwards [(U ⊓ automorphyFrameDomain hΓ hk p).isOpen.mem_nhds hp] with z hz
    rw [TauCeti.extendSectionByZero_of_mem (V := (automorphyBundleCore hΓ hk).Fiber)
      (fun y : U ↦ automorphyCoeff hΓ hk hG y y) hz.1]
    exact automorphyTransition_mul_automorphyCoeff hΓ hk hG (mem_automorphyFrameDomain hΓ hk z)

variable (U) in
open scoped Classical in
/-- The local automorphic form of a holomorphic section over {lean}`U`, as a linear map to the
functions on $`\mathbb{H}`: at $`\tau` over a point of {lean}`U` it evaluates the section there and
multiplies by the frame chosen about the point, and elsewhere it is zero. -/
private def toAutomorphySection :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U) →ₗ[ℂ]
      (ℍ → ℂ) :=
  LinearMap.pi fun τ ↦ if h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U then
    LinearMap.mulRight ℂ (automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ) ∘ₗ
      TauCeti.holomorphicSectionSheaf.sectionEval 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber U _ h
  else 0

/-- At {lean}`τ` over a point of {lean}`U`, the local automorphic form of {lean}`s` is the value of
{lean}`s` there times the frame chosen about the point. -/
private theorem toAutomorphySection_apply_of_mem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    toAutomorphySection hΓ hk U s τ =
      (show ℂ from s ⟨_, h⟩) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ := by
  rw [toAutomorphySection, LinearMap.pi_apply, dite_eq_left h]
  exact congrArg (fun v : ℂ ↦ v * _) (TauCeti.holomorphicSectionSheaf.sectionEval_apply _ _ h s)

/-- Off the preimage of {lean}`U`, the local automorphic form of {lean}`s` vanishes. -/
private theorem toAutomorphySection_apply_of_notMem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∉ U) :
    toAutomorphySection hΓ hk U s τ = 0 := by
  rw [toAutomorphySection, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

/-- On the preimage of the domain of the frame chosen about {lean}`x`, the local automorphic form of
{lean}`s` is its reading in the chart at {lean}`x` times that frame. -/
private theorem toAutomorphySection_apply_eq_reading_mul
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {x : Γ.CompactifiedQuotient} {τ : ℍ}
    (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ automorphyFrameDomain hΓ hk x) :
    toAutomorphySection hΓ hk U s τ =
      automorphyTransition hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) x
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) *
        (show ℂ from extendSectionByZero ⇑s (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        automorphyFrameAt hΓ hk x τ := by
  by_cases h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
  · rw [toAutomorphySection_apply_of_mem hΓ hk s h,
      automorphyFrameAt_eq_automorphyTransition_mul hΓ hk
        (x := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) hτ,
      TauCeti.extendSectionByZero_of_mem (⇑s) h]
    ring
  · rw [toAutomorphySection_apply_of_notMem hΓ hk s h, TauCeti.extendSectionByZero_of_notMem (⇑s) h]
    exact (mul_eq_zero_of_left (mul_zero _) _).symm

/-- The local automorphic form of a holomorphic section over {lean}`U` is a local section of the
automorphy sheaf over {lean}`U`: near each point it is a holomorphic function times a frame. -/
private theorem isAutomorphySection_toAutomorphySection
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U)) :
    IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient)
      (toAutomorphySection hΓ hk U s) := by
  refine IsAutomorphySection.of_forall_exists hΓ.le
    (fun τ hτ ↦ toAutomorphySection_apply_of_notMem hΓ hk s hτ) fun x hx ↦ ?_
  refine ⟨_, (U ⊓ automorphyFrameDomain hΓ hk x).isOpen.mem_nhds
    ⟨hx, mem_automorphyFrameDomain hΓ hk x⟩, _,
    ((isAutomorphyFrame_automorphyFrameAt hΓ hk x).isAutomorphySection.indicator hΓ.le
      (U ⊓ automorphyFrameDomain hΓ hk x).isOpen inter_subset_right).comp_mul hΓ.le
        (fun p hp ↦ mdifferentiableAt_reading hΓ hk s hp.1 hp.2), fun τ hτ ↦ ?_⟩
  rw [indicator_of_mem (mem_preimage.2 hτ : τ ∈ _)]
  exact toAutomorphySection_apply_eq_reading_mul hΓ hk s hτ.2

variable (U) in
/-- The local automorphic form of a holomorphic section over {lean}`U`, as a linear map to the local
sections over {lean}`U`. -/
private def toAutomorphySections :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U) →ₗ[ℂ]
      automorphySections Γ' k (U : Set Γ.CompactifiedQuotient) :=
  LinearMap.codRestrict _ (toAutomorphySection hΓ hk U) fun s ↦
    mem_automorphySections_iff.mpr (isAutomorphySection_toAutomorphySection hΓ hk s)

variable (U) in
/-- *The holomorphic sections of the automorphy line bundle are the local automorphic forms.* A
holomorphic section $`s` over an open set {lean}`U` gives the local weight-{lean}`k` automorphic
form
$`\tau \mapsto s(\pi \tau) \cdot \operatorname{automorphyFrameAt}(h_\Gamma, h_k, \pi \tau)(\tau)`
over {lean}`U`
({forward}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv_apply_of_mem`), and every
local automorphic form $`G` over {lean}`U` comes from exactly one holomorphic section, whose value
at $`y` is the coefficient of $`G` at $`y` in the frame chosen about $`y`
({forward}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv_symm_apply`). -/
def automorphyBundleSectionsEquiv :
    (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U) ≃ₗ[ℂ]
      automorphySections Γ' k (U : Set Γ.CompactifiedQuotient) :=
  { toAutomorphySections hΓ hk U with
    invFun G := TauCeti.holomorphicSectionSheaf.ofContMDiff _
      (contMDiff_automorphyCoeff hΓ hk (mem_automorphySections_iff.mp G.property))
    left_inv s := TauCeti.holomorphicSectionSheaf.ext fun y ↦ by
      -- the coefficient of the form in the frame at `y` is the reading of `s` in the chart at `y`
      have hy : (y : Γ.CompactifiedQuotient) ∈ U ⊓ automorphyFrameDomain hΓ hk y :=
        ⟨y.property, mem_automorphyFrameDomain hΓ hk y⟩
      have h := eqOn_automorphyCoeff hΓ hk (mem_automorphySections_iff.mp
          (toAutomorphySections hΓ hk U s).property)
        (W := U ⊓ automorphyFrameDomain hΓ hk y) inf_le_left inf_le_right
        (c := fun z ↦ automorphyTransition hΓ hk z y z * (show ℂ from extendSectionByZero ⇑s z))
        (fun p hp ↦ (mdifferentiableAt_reading hΓ hk s hp.1 hp.2).continuousAt)
        (fun τ hτ ↦ toAutomorphySection_apply_eq_reading_mul hΓ hk s hτ.2) hy
      simp only [TauCeti.extendSectionByZero_apply_coe, automorphyTransition_self hΓ hk hy.2] at h
      exact (TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ y).trans (h.trans (one_mul _))
    right_inv G := Subtype.ext <| funext fun τ ↦ by
      by_cases h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U
      · refine (toAutomorphySection_apply_of_mem hΓ hk _ h).trans ((congrArg (fun v : ℂ ↦ v * _)
          (TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _)).trans ?_)
        exact (eq_automorphyCoeff_mul hΓ hk (mem_automorphySections_iff.mp G.property)
          (mem_automorphyFrameDomain hΓ hk _)).symm
      · exact (toAutomorphySection_apply_of_notMem hΓ hk _ h).trans
          ((mem_automorphySections_iff.mp G.property).eq_zero_of_notMem τ h).symm }

/-- The local automorphic form of a holomorphic section {lean}`s` takes at {lean}`τ` over a point of
{lean}`U` the value of {lean}`s` there times the frame chosen about that point. -/
theorem automorphyBundleSectionsEquiv_apply_of_mem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) τ =
      (show ℂ from s ⟨_, h⟩) *
        automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) τ :=
  toAutomorphySection_apply_of_mem hΓ hk s h

/-- The local automorphic form of a holomorphic section over {lean}`U` vanishes off the preimage of
{lean}`U`. -/
theorem automorphyBundleSectionsEquiv_apply_of_notMem
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (h : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∉ U) :
    (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) τ = 0 :=
  toAutomorphySection_apply_of_notMem hΓ hk s h

/-- The holomorphic section of a local automorphic form takes at {lean}`y` the coefficient of the
form at {lean}`y` in the frame chosen about {lean}`y`. -/
@[simp]
theorem automorphyBundleSectionsEquiv_symm_apply
    (G : automorphySections Γ' k (U : Set Γ.CompactifiedQuotient)) (y : U) :
    (automorphyBundleSectionsEquiv hΓ hk U).symm G y =
      automorphyCoeff hΓ hk (mem_automorphySections_iff.mp G.property) y y :=
  TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ y

/-- In the chart at {lean}`y`, a holomorphic section {lean}`s` of the automorphy line bundle over
{lean}`U` reads as the coefficient of its local automorphic form in the frame chosen about
{lean}`y`; both vanish off the overlap of {lean}`U` with the domain of the frame. -/
theorem trivializationAt_extendSectionByZero_eq_automorphyCoeff
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    (y z : Γ.CompactifiedQuotient) :
    (trivializationAt ℂ (automorphyBundleCore hΓ hk).Fiber y ⟨z, extendSectionByZero ⇑s z⟩).2 =
      automorphyCoeff hΓ hk
        (mem_automorphySections_iff.mp (automorphyBundleSectionsEquiv hΓ hk U s).property) y z := by
  obtain ⟨G, rfl⟩ := (automorphyBundleSectionsEquiv hΓ hk U).symm.surjective s
  rw [automorphyBundleCore_trivializationAt_apply_snd, LinearEquiv.apply_symm_apply]
  by_cases hz : z ∈ U
  · -- at `z` the section is the coefficient of `G` in the frame chosen about `z`
    rw [TauCeti.extendSectionByZero_of_mem _ hz, automorphyBundleSectionsEquiv_symm_apply]
    exact automorphyTransition_mul_automorphyCoeff hΓ hk _ (mem_automorphyFrameDomain hΓ hk z)
  · rw [TauCeti.extendSectionByZero_of_notMem _ hz]
    exact (mul_zero _).trans (automorphyCoeff_of_notMem hΓ hk _ fun h ↦ hz h.1).symm

/-- *Restriction.* The local automorphic form of the restriction of a holomorphic section over
{lean}`U` to an open $`W \le U` is the local automorphic form of the section times the indicator
function of the preimage of {lean}`W`, its restriction in the automorphy sheaf
({name}`Subgroup.CompactifiedQuotient.automorphySheafSectionsEquiv_map`). -/
theorem automorphyBundleSectionsEquiv_map {W : Opens Γ.CompactifiedQuotient} (h : W ⟶ U)
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U)) :
    (automorphyBundleSectionsEquiv hΓ hk W
        ((holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.map h.op s) :
          ℍ → ℂ) =
      ((fun τ : ℍ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) ⁻¹' W).indicator
        (automorphyBundleSectionsEquiv hΓ hk U s) := by
  funext τ
  by_cases hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ W
  · rw [indicator_of_mem (mem_preimage.2 hτ : τ ∈ _),
      automorphyBundleSectionsEquiv_apply_of_mem hΓ hk _ hτ,
      automorphyBundleSectionsEquiv_apply_of_mem hΓ hk _ (leOfHom h hτ),
      TauCeti.holomorphicSectionSheaf.map_apply]
  · rw [indicator_of_notMem (mem_preimage.not.2 hτ : τ ∉ _),
      automorphyBundleSectionsEquiv_apply_of_notMem hΓ hk _ hτ]

/-- *The sheaf of holomorphic sections of the automorphy line bundle is the automorphy sheaf*, by
{name}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv` on each open set. The sections
equivalences are assembled into a sheaf isomorphism as in
{name}`TauCeti.holomorphicSectionSheaf.trivialIso`, with naturality from
{name}`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv_map`. -/
def automorphyBundleSheafIso :
    holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber ≅
      automorphySheaf hΓ.le k :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U ↦ ((automorphyBundleSectionsEquiv hΓ hk U.unop).trans
      (automorphySheafSectionsEquiv hΓ.le k U.unop).symm).toModuleIso) fun {U W} h ↦ by
      induction U using Opposite.rec
      induction W using Opposite.rec
      ext s : 2
      apply (automorphySheafSectionsEquiv hΓ.le k _).injective
      apply Subtype.ext
      simp only [ModuleCat.comp_apply, LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom,
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        ObjectProperty.ι_obj]
      rw [← Quiver.Hom.op_unop h, automorphySheafSectionsEquiv_map, LinearEquiv.apply_symm_apply,
        automorphyBundleSectionsEquiv_map]

/-- The isomorphism with the automorphy sheaf sends a holomorphic section to its local automorphic
form. -/
@[simp]
theorem automorphyBundleSheafIso_hom_app_apply
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U)) :
    automorphySheafSectionsEquiv hΓ.le k U
        (ConcreteCategory.hom ((automorphyBundleSheafIso hΓ hk).hom.hom.app (op U)) s) =
      automorphyBundleSectionsEquiv hΓ hk U s :=
  LinearEquiv.apply_symm_apply _ _

/-- The inverse of the isomorphism with the automorphy sheaf sends a local automorphic form to its
holomorphic section. -/
@[simp]
theorem automorphyBundleSheafIso_inv_app_apply
    (G : (automorphySheaf hΓ.le k).obj.obj (op U)) :
    ConcreteCategory.hom ((automorphyBundleSheafIso hΓ hk).inv.hom.app (op U)) G =
      (automorphyBundleSectionsEquiv hΓ hk U).symm (automorphySheafSectionsEquiv hΓ.le k U G) :=
  (rfl)

end Subgroup.CompactifiedQuotient
