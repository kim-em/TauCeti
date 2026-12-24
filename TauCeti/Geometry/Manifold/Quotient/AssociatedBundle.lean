/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.VectorBundle.Core.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
public import TauCeti.Topology.Covering.AssociatedBundle
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth and holomorphic bundles associated with representations of a deck group

Let $`p : E \to X` be a quotient covering map for a group $`G`
($`\operatorname{IsQuotientCoveringMap}(p, G)`), and let $`\rho`, a monoid homomorphism from $`G` to
the group of units of continuous $`\Bbbk`-linear endomorphisms of $`F`, be a representation of $`G`.
The transitions of the associated vector bundle $`\operatorname{associatedCore}(\rho)` over $`X` are
locally constant, so for every model and every regularity they are $`C^n`: the associated bundle is
a $`C^n` vector bundle over any charted space $`X`
({forward}`IsQuotientCoveringMap.isContMDiff_associatedCore`), including analytic regularity. Over a
complex manifold, modelled on $`\mathcal{I}(\mathbb{C}, EB)` with $`n = \infty`, it is a holomorphic
vector bundle, and for a character $`\chi`, a monoid homomorphism from $`G` to $`\mathbb{C}^\times`,
the core $`\operatorname{characterCore}(\chi)` is a holomorphic line bundle. Likewise, the
point-indexed finite-rank core $`\operatorname{associatedFiniteRankCore}(\rho)` and its character
specialization $`\operatorname{characterFiniteRankCore}(\chi)` have locally constant transitions and
hence are $`C^n`
({forward (full := IsQuotientCoveringMap.isContMDiff_associatedFiniteRankCore)}`isContMDiff_associatedFiniteRankCore`,
{forward (full := IsQuotientCoveringMap.isContMDiff_characterFiniteRankCore)}`isContMDiff_characterFiniteRankCore`);
for a character $`\chi`,
{forward (full := IsQuotientCoveringMap.characterFiniteRankCoreDiffeomorph)}`characterFiniteRankCoreDiffeomorph`
identifies the total space of $`\operatorname{characterFiniteRankCore}(\chi)` with that of
$`\operatorname{characterCore}(\chi)` via a $`C^n` diffeomorphism over $`X`, yielding the
equivalence of nowhere-vanishing $`C^n` sections
({forward (full := IsQuotientCoveringMap.exists_section_ne_zero_characterFiniteRankCore_iff)}`exists_section_ne_zero_characterFiniteRankCore_iff`).

When $`p` is moreover a $`C^n` local diffeomorphism, as the orbit projection of a free properly
discontinuous action by $`C^n` maps is
({name (scope := "TauCeti.Geometry.Manifold.Instances.Quotient")}`TauCeti.isLocalDiffeomorph_quotientMk`),
the regularity of a section can be read upstairs. A section of the associated bundle is $`C^m`, for
$`m \le n`, exactly when the corresponding $`\rho`-equivariant function on $`E`
({name}`IsQuotientCoveringMap.associatedSectionEquiv`) is $`C^m`
({forward}`IsQuotientCoveringMap.contMDiff_section_associatedCore_iff`). Holomorphic sections of the
holomorphic bundle associated with $`\rho` are thus the holomorphic functions $`f : E \to F` with
$`f(g \cdot y) = \rho(g)(f(y))`.

For a line bundle this decides triviality. The bundle associated with a representation on a line has
a global trivialization in its maximal $`C^n` atlas exactly when there is a nowhere-vanishing $`C^n`
equivariant function upstairs
({forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_associatedCore_iff`). For a
character $`\chi`, the holomorphic line bundle $`\operatorname{characterCore}(\chi)` is
holomorphically trivial exactly when there is a nowhere-vanishing holomorphic
$`f : E \to \mathbb{C}` with $`f(g \cdot y) = \chi(g) \cdot f(y)`
({forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_characterCore_iff`). The line
bundle of the trivial character is trivial for every quotient covering
({forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_characterCore_one`).

When $`p` is differentiable and its covering space $`E` is a compact connected complex manifold,
every holomorphic function on $`E` is constant
({name}`MDifferentiable.exists_eq_const_of_compactSpace`, the maximum principle). Hence the
holomorphic sections of the bundle associated with $`\rho` correspond to the $`\rho`-invariant
vectors of $`F`
({forward}`IsQuotientCoveringMap.mdifferentiable_section_associatedCore_iff_exists_eq_const`), the
line bundle of a nontrivial character has no nonzero holomorphic section
({forward}`IsQuotientCoveringMap.eq_zero_of_contMDiff_section_characterCore`), and the line bundle
of $`\chi` is holomorphically trivial exactly when $`\chi = 1`
({forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_characterCore_iff_eq_one`).

## Main results

* {forward}`IsQuotientCoveringMap.isContMDiff_associatedCore`,
  {forward}`IsQuotientCoveringMap.isContMDiff_associatedFiniteRankCore`: the associated bundle (and
  its point-indexed finite-rank core) is $`C^n`.
* {forward}`IsQuotientCoveringMap.characterFiniteRankCoreDiffeomorph`,
  {forward}`IsQuotientCoveringMap.exists_section_ne_zero_characterFiniteRankCore_iff`: total-space
  $`C^n` diffeomorphism and nowhere-vanishing section equivalence between
  $`\operatorname{characterFiniteRankCore}(\chi)` and $`\operatorname{characterCore}(\chi)`.
* {forward}`IsQuotientCoveringMap.contMDiffAt_section_associatedCore_iff`,
  {forward}`IsQuotientCoveringMap.contMDiff_section_associatedCore_iff`: a section is $`C^m` at
  $`p(y)`, or globally, exactly when the corresponding equivariant function is $`C^m` at $`y`, or
  globally.
* {forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_associatedCore_iff`,
  {forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_characterCore_iff`: an
  associated line bundle is trivial exactly when there is a nowhere-vanishing equivariant function
  upstairs.
* {forward}`IsQuotientCoveringMap.mdifferentiable_section_associatedCore_iff_exists_eq_const`,
  {forward}`IsQuotientCoveringMap.contMDiff_section_associatedCore_iff_exists_eq_const`: if $`p` is
  differentiable with compact preconnected complex covering manifold $`E`, holomorphic sections
  over $`X` have constant equivariant functions upstairs with $`\rho`-invariant values.
* {forward}`IsQuotientCoveringMap.eq_zero_of_mdifferentiable_section_characterCore`,
  {forward}`IsQuotientCoveringMap.eq_zero_of_contMDiff_section_characterCore`,
  {forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_characterCore_iff_eq_one`:
  if $`p` is differentiable with compact connected complex covering manifold $`E`, the line bundle
  of a nontrivial character over $`X` has no nonzero holomorphic section and is not holomorphically
  trivial. The analogous vanishing results for rank-one representations and the triviality criterion
  for arbitrary representations are
  {forward}`IsQuotientCoveringMap.eq_zero_of_mdifferentiable_section_associatedCore`,
  {forward}`IsQuotientCoveringMap.eq_zero_of_contMDiff_section_associatedCore`, and
  {forward}`IsQuotientCoveringMap.exists_trivialization_baseSet_eq_univ_associatedCore_iff_eq_one`.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.2.
* Otto Forster, _Lectures on Riemann Surfaces_, Springer, 1981, §§4–5 (holomorphic descent along
  coverings).
-/

public section

open Bundle Filter Module Set Topology
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X G : Type*} [TopologicalSpace E] [ChartedSpace HM E] [TopologicalSpace X]
  [ChartedSpace HB X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (ρ : G →* (F →L[𝕜] F)ˣ) {n m : ℕ∞ω}

/-- The bundle associated with a representation of the deck group has locally constant
transitions, so it is a $`C^n` vector bundle for every model of the base and every regularity. -/
instance isContMDiff_associatedCore : (hp.associatedCore ρ).IsContMDiff IB n where
  contMDiffOn_coordChange _ _ _ hx :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (hp.eventually_associatedCore_coordChange_eq ρ hx)).contMDiffWithinAt

/-- The line bundle of a deck character is $`C^n` for every model and regularity. -/
instance isContMDiff_characterCore (χ : G →* 𝕜ˣ) :
    (hp.characterCore χ).IsContMDiff IB n := by
  rw [characterCore_def]
  infer_instance

/-- The point-indexed finite-rank core associated with a representation of the deck group has
locally constant transitions, so it is a $`C^n` vector bundle for every model of the base and every
regularity. -/
instance isContMDiff_associatedFiniteRankCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) :
    (hp.associatedFiniteRankCore ρ).core.IsContMDiff IB n where
  contMDiffOn_coordChange _ _ _ hx :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (hp.eventually_associatedFiniteRankCore_coordChange_eq ρ hx)).contMDiffWithinAt

/-- The point-indexed finite-rank core of a character is $`C^n` for every model and regularity. -/
instance isContMDiff_characterFiniteRankCore (χ : G →* 𝕜ˣ) :
    (hp.characterFiniteRankCore χ).core.IsContMDiff IB n := by
  rw [characterFiniteRankCore_def]
  infer_instance

section FiniteRankComparison

variable (IB n)

/-- Total-space $`C^n` diffeomorphism identifying
{lean}`(hp.characterFiniteRankCore χ).core.TotalSpace` with {lean}`(hp.characterCore χ).TotalSpace`
over {lean}`X`. -/
noncomputable def characterFiniteRankCoreDiffeomorph (χ : G →* 𝕜ˣ) :
    (hp.characterFiniteRankCore χ).core.TotalSpace ≃ₘ^n⟮IB.prod
      𝓘(𝕜, Fin (hp.characterFiniteRankCore χ).rank → 𝕜), IB.prod 𝓘(𝕜)⟯
      (hp.characterCore χ).TotalSpace where
  toEquiv := (hp.characterFiniteRankCoreHomeomorph χ).toEquiv
  contMDiff_toFun :=
    (hp.characterFiniteRankCore χ).contMDiff_of_localTriv_snd
      (hp.characterFiniteRankCoreHomeomorph χ)
      (fun p₀ ↦ by simp [characterFiniteRankCoreHomeomorph_apply])
      (ContinuousLinearMap.proj (⟨0, by simp⟩ : Fin (hp.characterFiniteRankCore χ).rank))
      fun b p₀ ↦ by
        rw [← (hp.characterFiniteRankCore χ).trivializationAt_core,
          characterFiniteRankCoreHomeomorph_apply]
        exact hp.trivializationAt_characterCore_snd χ b p₀
  contMDiff_invFun :=
    (hp.characterFiniteRankCore χ).contMDiff_of_trivializationAt_snd
      (hp.characterFiniteRankCoreHomeomorph χ).symm
      (fun q ↦ by simp [characterFiniteRankCoreHomeomorph_symm_apply])
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜) fun b q ↦ by
        ext k
        rw [← (hp.characterFiniteRankCore χ).trivializationAt_core,
          characterFiniteRankCoreHomeomorph_symm_apply]
        exact hp.trivializationAt_characterFiniteRankCore_snd χ b q k

@[simp] theorem characterFiniteRankCoreDiffeomorph_apply (χ : G →* 𝕜ˣ)
    (p₀ : (hp.characterFiniteRankCore χ).core.TotalSpace) :
    hp.characterFiniteRankCoreDiffeomorph IB n χ p₀ =
      ⟨p₀.proj, (p₀.snd : Fin (hp.characterFiniteRankCore χ).rank → 𝕜) ⟨0, by simp⟩⟩ :=
  hp.characterFiniteRankCoreHomeomorph_apply χ p₀

@[simp] theorem characterFiniteRankCoreDiffeomorph_symm_apply (χ : G →* 𝕜ˣ)
    (q : (hp.characterCore χ).TotalSpace) :
    (hp.characterFiniteRankCoreDiffeomorph IB n χ).symm q =
      ⟨q.proj, (fun _ ↦ (q.snd : 𝕜) : Fin (hp.characterFiniteRankCore χ).rank → 𝕜)⟩ :=
  hp.characterFiniteRankCoreHomeomorph_symm_apply χ q

/-- {lean}`hp.characterFiniteRankCore χ` admits a nowhere-vanishing $`C^n` section if and only if
{lean}`hp.characterCore χ` does. -/
theorem exists_section_ne_zero_characterFiniteRankCore_iff (χ : G →* 𝕜ˣ) :
    (∃ σ : ∀ x, (hp.characterFiniteRankCore χ).core.Fiber x,
      ContMDiff IB (IB.prod 𝓘(𝕜, Fin (hp.characterFiniteRankCore χ).rank → 𝕜)) n
        (fun x ↦ TotalSpace.mk' (Fin (hp.characterFiniteRankCore χ).rank → 𝕜) x (σ x)) ∧
      ∀ x, σ x ≠ 0) ↔
    ∃ τ : ∀ x, (hp.characterCore χ).Fiber x,
      ContMDiff IB (IB.prod 𝓘(𝕜)) n (fun x ↦ TotalSpace.mk' 𝕜 x (τ x)) ∧
      ∀ x, τ x ≠ 0 := by
  let k₀ : Fin (hp.characterFiniteRankCore χ).rank := ⟨0, by simp⟩
  constructor
  · rintro ⟨σ, hσ, hσ₀⟩
    refine ⟨fun x ↦ (σ x : Fin (hp.characterFiniteRankCore χ).rank → 𝕜) k₀,
      ((hp.characterFiniteRankCoreDiffeomorph IB n χ).contMDiff.comp hσ).congr fun x ↦
        (hp.characterFiniteRankCoreDiffeomorph_apply IB n χ ⟨x, σ x⟩).symm,
      fun x h0 ↦ hσ₀ x ?_⟩
    exact funext fun k ↦ by
      obtain rfl : k = k₀ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      exact h0
  · rintro ⟨τ, hτ, hτ₀⟩
    exact ⟨fun x _ ↦ (τ x : 𝕜),
      ((hp.characterFiniteRankCoreDiffeomorph IB n χ).symm.contMDiff.comp hτ).congr fun x ↦
        (hp.characterFiniteRankCoreDiffeomorph_symm_apply IB n χ ⟨x, τ x⟩).symm,
      fun x h0 ↦ hτ₀ x (congrFun h0 k₀)⟩

end FiniteRankComparison

/-- A section whose equivariant function upstairs is constant is $`C^m`, for every model of the
base and every regularity {lean}`m`, without any regularity hypothesis on {lean}`p`. -/
theorem contMDiff_section_associatedCore_of_eq_const
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} {v : F}
    (hv : (hp.associatedSectionEquiv ρ σ : E → F) = Function.const E v) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) := by
  intro x
  set y := (hp.associatedCore ρ).indexAt x
  have : MemTrivializationAtlas ((hp.associatedCore ρ).localTriv y) := ⟨⟨y, rfl⟩⟩
  rw [Trivialization.contMDiffAt_section_iff ((hp.associatedCore ρ).localTriv y)
    ((hp.associatedCore ρ).mem_baseSet_at x)]
  refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
  filter_upwards [((hp.associatedCore ρ).isOpen_baseSet y).mem_nhds
    ((hp.associatedCore ρ).mem_baseSet_at x)] with x' hx'
  rw [associatedCore_baseSet] at hx'
  rw [localTriv_associatedCore_apply_snd _ _ _ hx', hv, Function.const_apply]

/-- The vector bundle associated with the trivial representation has a global trivialization
in its maximal $`C^n` atlas, for every quotient covering and normed fibre. -/
theorem exists_trivialization_baseSet_eq_univ_associatedCore_one :
    ∃ (e : Trivialization F (π F (hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).Fiber))
      (_ : e.IsLinear 𝕜),
      e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F IB n).maximalAtlas
        (TotalSpace F (hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)).Fiber) ∧
        e.baseSet = univ := by
  let Z := hp.associatedCore (1 : G →* (F →L[𝕜] F)ˣ)
  have hcoord (i j : E) (x : X) (_ : x ∈ Z.baseSet i ∩ Z.baseSet j) (v : F) :
      Z.coordChange i j x v = v := by
    simp [Z]
  exact ⟨Z.globalTrivializationOfCoordChangeEqId hcoord, inferInstance,
    Z.globalTrivializationOfCoordChangeEqId_mem_maximalAtlas hcoord,
    Z.globalTrivializationOfCoordChangeEqId_baseSet hcoord⟩

/-- The line bundle of the trivial character has a global trivialization in its maximal $`C^n`
atlas, for every quotient covering. -/
theorem exists_trivialization_baseSet_eq_univ_characterCore_one :
    ∃ (e : Trivialization 𝕜 (π 𝕜 (hp.characterCore (1 : G →* 𝕜ˣ)).Fiber)) (_ : e.IsLinear 𝕜),
      e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X 𝕜 IB n).maximalAtlas
        (TotalSpace 𝕜 (hp.characterCore (1 : G →* 𝕜ˣ)).Fiber) ∧ e.baseSet = univ := by
  rw [characterCore_def, MonoidHom.comp_one]
  exact hp.exists_trivialization_baseSet_eq_univ_associatedCore_one

/-- If {lean}`p` is a $`C^n` local diffeomorphism at {lean}`y` and $`m \le n`, a section of the
associated bundle is $`C^m` at {lean}`p y` exactly when the corresponding equivariant function is
$`C^m` at {lean}`y`. -/
theorem contMDiffAt_section_associatedCore_iff {y : E}
    (hpd : IsLocalDiffeomorphAt I IB n p y) (hm : m ≤ n)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) (p y) ↔
      ContMDiffAt I 𝓘(𝕜, F) m (hp.associatedSectionEquiv ρ σ : E → F) y := by
  -- The associated core is opaque outside its defining module. Transport the smoothness
  -- instance first so the total space in the automorphy criterion has a manifold structure.
  have hcore := hp.isContMDiff_associatedCore (IB := IB) (n := m) ρ
  rw [hp.associatedCore_eq_automorphyCore ρ] at hcore
  rw [hp.associatedSectionEquiv_coe ρ σ]
  refine Iff.trans ?_ (hp.contMDiffAt_section_automorphyCore_iff (AutomorphyFactor.ofMonoidHom ρ)
    (fun _ ↦ by simp [continuous_const]) hpd hm (hcore := hcore) (σ := σ))
  exact iff_of_eq (congrArg (fun c : VectorBundleCore 𝕜 X F E ↦
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ (⟨x, σ x⟩ : c.TotalSpace)) (p y))
      (hp.associatedCore_eq_automorphyCore ρ))

/-- If {lean}`p` is a $`C^n` local diffeomorphism and $`m \le n`, a section of the associated bundle
is $`C^m` exactly when the corresponding equivariant function is $`C^m`. -/
theorem contMDiff_section_associatedCore_iff (hpd : IsLocalDiffeomorph I IB n p)
    (hm : m ≤ n)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) ↔
      ContMDiff I 𝓘(𝕜, F) m (hp.associatedSectionEquiv ρ σ : E → F) := by
  refine ⟨fun h y ↦ (hp.contMDiffAt_section_associatedCore_iff ρ (hpd y) hm).1 (h (p y)),
    fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hp.surjective x
  exact (hp.contMDiffAt_section_associatedCore_iff ρ (hpd y) hm).2 (h y)

/-- If {lean}`p` is a $`C^n` local diffeomorphism at {lean}`y` with $`n \ne 0`, a section of the
associated bundle is differentiable at {lean}`p y` exactly when its equivariant function is
differentiable at {lean}`y`. -/
theorem mdifferentiableAt_section_associatedCore_iff {y : E}
    (hpd : IsLocalDiffeomorphAt I IB n p y) (hn : n ≠ 0)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) (p y) ↔
      MDifferentiableAt I 𝓘(𝕜, F) (hp.associatedSectionEquiv ρ σ : E → F) y := by
  have : MemTrivializationAtlas ((hp.associatedCore ρ).localTriv y) := ⟨⟨y, rfl⟩⟩
  rw [Trivialization.mdifferentiableAt_section_iff IB
      ((hp.associatedCore ρ).localTriv y) σ (hp.mem_associatedCore_baseSet_self ρ y),
    ← hpd.mdifferentiableAt_comp_iff hn]
  exact (hp.eventuallyEq_localTriv_associatedSectionEquiv ρ σ y).mdifferentiableAt_iff

/-- If {lean}`p` is differentiable at {lean}`y`, differentiability of a section at {lean}`p y`
implies differentiability of its equivariant function upstairs at {lean}`y`. -/
theorem mdifferentiableAt_associatedSectionEquiv {y : E}
    (hpd : MDifferentiableAt I IB p y) {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F))
      (fun x ↦ TotalSpace.mk' F x (σ x)) (p y)) :
    MDifferentiableAt I 𝓘(𝕜, F) (hp.associatedSectionEquiv ρ σ : E → F) y := by
  have : MemTrivializationAtlas ((hp.associatedCore ρ).localTriv y) := ⟨⟨y, rfl⟩⟩
  have hc := ((Trivialization.mdifferentiableAt_section_iff IB
    ((hp.associatedCore ρ).localTriv y) σ
    (hp.mem_associatedCore_baseSet_self ρ y)).1 hσ).comp y hpd
  exact hc.congr_of_eventuallyEq
    (hp.eventuallyEq_localTriv_associatedSectionEquiv ρ σ y).symm

/-- If {lean}`p` is a $`C^n` local diffeomorphism with $`n \ne 0`, a section of the associated
bundle is differentiable exactly when its equivariant function is differentiable. -/
theorem mdifferentiable_section_associatedCore_iff (hpd : IsLocalDiffeomorph I IB n p)
    (hn : n ≠ 0)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    MDifferentiable IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) ↔
      MDifferentiable I 𝓘(𝕜, F) (hp.associatedSectionEquiv ρ σ : E → F) := by
  refine ⟨fun h y ↦ (hp.mdifferentiableAt_section_associatedCore_iff ρ (hpd y) hn).1 (h (p y)),
    fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hp.surjective x
  exact (hp.mdifferentiableAt_section_associatedCore_iff ρ (hpd y) hn).2 (h y)

variable [CompleteSpace 𝕜] (hpd : IsLocalDiffeomorph I IB n p)
include hpd

/-- If {lean}`p` is a $`C^n` local diffeomorphism, the bundle associated with a representation on a
line has a global trivialization in its maximal $`C^n` atlas exactly when there is a
nowhere-vanishing $`C^n` equivariant function on {lean}`E`. -/
theorem exists_trivialization_baseSet_eq_univ_associatedCore_iff (hF : finrank 𝕜 F = 1) :
    (∃ (e : Trivialization F (π F (hp.associatedCore ρ).Fiber)) (_ : e.IsLinear 𝕜),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F IB n).maximalAtlas
          (TotalSpace F (hp.associatedCore ρ).Fiber) ∧ e.baseSet = univ) ↔
      ∃ f : E → F, ContMDiff I 𝓘(𝕜, F) n f ∧ (∀ y, f y ≠ 0) ∧
        ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y) := by
  rw [ContMDiffVectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_ne_zero hF]
  constructor
  · rintro ⟨σ, hσ, hσ₀⟩
    refine ⟨hp.associatedSectionEquiv ρ σ,
      (hp.contMDiff_section_associatedCore_iff ρ hpd le_rfl).1 hσ, fun y ↦ ?_,
      (hp.associatedSectionEquiv ρ σ).property⟩
    rw [Ne, associatedSectionEquiv_apply_eq_zero_iff]
    exact hσ₀ _
  · rintro ⟨f, hf, hf₀, hfG⟩
    set σ := (hp.associatedSectionEquiv ρ).symm ⟨f, hfG⟩
    have hσ : (hp.associatedSectionEquiv ρ σ : E → F) = f := by
      simp only [σ, Equiv.apply_symm_apply]
    refine ⟨σ, (hp.contMDiff_section_associatedCore_iff ρ hpd le_rfl).2 (hσ ▸ hf), fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hp.surjective x
    rw [Ne, ← associatedSectionEquiv_apply_eq_zero_iff, hσ]
    exact hf₀ y

/-- If {lean}`p` is a $`C^n` local diffeomorphism, the line bundle of a character {lean}`χ` of the
deck group has a global trivialization in its maximal $`C^n` atlas exactly when there is a
nowhere-vanishing $`C^n` function $`f` on {lean}`E` with $`f(g \cdot y) = \chi(g) \cdot f(y)`. Over
a complex manifold with $`n = \infty`, the holomorphic line bundle of {lean}`χ` is holomorphically
trivial exactly when such a holomorphic $`f` exists. -/
theorem exists_trivialization_baseSet_eq_univ_characterCore_iff (χ : G →* 𝕜ˣ) :
    (∃ (e : Trivialization 𝕜 (π 𝕜 (hp.characterCore χ).Fiber)) (_ : e.IsLinear 𝕜),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X 𝕜 IB n).maximalAtlas
          (TotalSpace 𝕜 (hp.characterCore χ).Fiber) ∧ e.baseSet = univ) ↔
      ∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
        ∀ (g : G) (y : E), f (g • y) = χ g * f y := by
  rw [characterCore_def,
    hp.exists_trivialization_baseSet_eq_univ_associatedCore_iff _ hpd (finrank_self 𝕜)]
  simp

end IsQuotientCoveringMap

/-! ### Holomorphic sections over a compact connected covering space -/

namespace IsQuotientCoveringMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℂ EM HM} [I.Boundaryless]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℂ EB HB}
  {E X G : Type*} [TopologicalSpace E] [ChartedSpace HM E] [IsManifold I 1 E] [CompactSpace E]
  [TopologicalSpace X] [ChartedSpace HB X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (ρ : G →* (F →L[ℂ] F)ˣ) {n m : ℕ∞ω}
  (hpd : MDifferentiable I IB p)
include hpd

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`, a
section of the bundle associated with {lean}`ρ` over {lean}`X` is differentiable exactly when its
equivariant function upstairs is constant with a {lean}`ρ`-invariant value. -/
theorem mdifferentiable_section_associatedCore_iff_exists_eq_const [PreconnectedSpace E]
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    MDifferentiable IB (IB.prod 𝓘(ℂ, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) ↔
      ∃ v : F, (∀ g : G, (ρ g : F →L[ℂ] F) v = v) ∧
        (hp.associatedSectionEquiv ρ σ : E → F) = Function.const E v := by
  refine ⟨fun hσ ↦ ?_, fun ⟨v, _, hv⟩ ↦
    (hp.contMDiff_section_associatedCore_of_eq_const (m := 1) ρ hv).mdifferentiable one_ne_zero⟩
  have hf : MDifferentiable I 𝓘(ℂ, F) (hp.associatedSectionEquiv ρ σ : E → F) :=
    fun y ↦ hp.mdifferentiableAt_associatedSectionEquiv ρ (hpd y) (hσ (p y))
  cases isEmpty_or_nonempty E with
  | inl hE => exact ⟨0, fun g ↦ map_zero _, funext fun y ↦ isEmptyElim y⟩
  | inr hE =>
    -- A holomorphic function on a compact connected complex manifold is constant.
    obtain ⟨v, hv⟩ := hf.exists_eq_const_of_compactSpace
    refine ⟨v, fun g ↦ ?_, hv⟩
    obtain ⟨y⟩ : Nonempty E := inferInstance
    have h := (hp.associatedSectionEquiv ρ σ).property g y
    rw [hv, Function.const_apply, Function.const_apply] at h
    exact h.symm

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`, a
section of the bundle associated with {lean}`ρ` over {lean}`X` is $`C^m`, for $`m \ne 0`, exactly
when its equivariant function upstairs is constant with a {lean}`ρ`-invariant value. -/
theorem contMDiff_section_associatedCore_iff_exists_eq_const [PreconnectedSpace E]
    (hm₀ : m ≠ 0) {σ : ∀ x, (hp.associatedCore ρ).Fiber x} :
    ContMDiff IB (IB.prod 𝓘(ℂ, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) ↔
      ∃ v : F, (∀ g : G, (ρ g : F →L[ℂ] F) v = v) ∧
        (hp.associatedSectionEquiv ρ σ : E → F) = Function.const E v := by
  refine ⟨fun hσ ↦
    (hp.mdifferentiable_section_associatedCore_iff_exists_eq_const ρ hpd).1
      (hσ.mdifferentiable hm₀), fun ⟨_, _, hv⟩ ↦ ?_⟩
  exact hp.contMDiff_section_associatedCore_of_eq_const ρ hv

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`,
the line bundle over {lean}`X` associated with a nontrivial representation has no nonzero
differentiable section. -/
theorem eq_zero_of_mdifferentiable_section_associatedCore [PreconnectedSpace E]
    (hF : finrank ℂ F = 1) (hρ : ρ ≠ 1) {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiable IB (IB.prod 𝓘(ℂ, F)) (fun x ↦ TotalSpace.mk' F x (σ x))) :
    σ = 0 := by
  obtain ⟨v, hvG, hv⟩ :=
    (hp.mdifferentiable_section_associatedCore_iff_exists_eq_const ρ hpd).1 hσ
  have hv₀ : v = 0 := by
    by_contra hv₀
    apply hρ
    ext g w
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hF hv₀ w
    simp [hvG g]
  funext x
  obtain ⟨y, rfl⟩ := hp.surjective x
  refine (hp.associatedSectionEquiv_apply_eq_zero_iff ρ σ y).1 ?_
  rw [hv, Function.const_apply, hv₀]

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`,
the line bundle over {lean}`X` associated with a nontrivial representation has no nonzero $`C^m`
section when $`m \ne 0`. -/
theorem eq_zero_of_contMDiff_section_associatedCore [PreconnectedSpace E]
    (hF : finrank ℂ F = 1) (hρ : ρ ≠ 1) (hm₀ : m ≠ 0)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℂ, F)) m (fun x ↦ TotalSpace.mk' F x (σ x))) : σ = 0 :=
  hp.eq_zero_of_mdifferentiable_section_associatedCore ρ hpd hF hρ (hσ.mdifferentiable hm₀)

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`,
the line bundle of a nontrivial character {lean}`χ` over {lean}`X` has no nonzero differentiable
section. -/
theorem eq_zero_of_mdifferentiable_section_characterCore [PreconnectedSpace E] {χ : G →* ℂˣ}
    (hχ : χ ≠ 1) {σ : ∀ x, (hp.characterCore χ).Fiber x}
    (hσ : MDifferentiable IB (IB.prod 𝓘(ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (σ x))) : σ = 0 := by
  revert σ
  rw [characterCore_def]
  intro σ hσ
  refine hp.eq_zero_of_mdifferentiable_section_associatedCore _ hpd (finrank_self ℂ) ?_ hσ
  exact fun hρ ↦ hχ ((MonoidHom.comp_eq_one_iff (Units.map_injective
    (FaithfulSMul.algebraMap_injective ℂ (ℂ →L[ℂ] ℂ)))).1 hρ)

/-- If {lean}`p` is differentiable with compact preconnected complex covering manifold {lean}`E`,
the line bundle of a nontrivial character over {lean}`X` has no nonzero $`C^m` section when
$`m \ne 0`. -/
theorem eq_zero_of_contMDiff_section_characterCore [PreconnectedSpace E] {χ : G →* ℂˣ}
    (hχ : χ ≠ 1) (hm₀ : m ≠ 0) {σ : ∀ x, (hp.characterCore χ).Fiber x}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℂ)) m (fun x ↦ TotalSpace.mk' ℂ x (σ x))) : σ = 0 :=
  hp.eq_zero_of_mdifferentiable_section_characterCore hpd hχ (hσ.mdifferentiable hm₀)

/-- If {lean}`p` is differentiable with compact connected complex covering manifold {lean}`E`, the
vector bundle over {lean}`X` associated with {lean}`ρ` has a global trivialization in its maximal
$`C^n` atlas, for $`n \ne 0`, exactly when {lean}`ρ` is trivial. -/
theorem exists_trivialization_baseSet_eq_univ_associatedCore_iff_eq_one [ConnectedSpace E]
    (hn : n ≠ 0) :
    (∃ (e : Trivialization F (π F (hp.associatedCore ρ).Fiber)) (_ : e.IsLinear ℂ),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F IB n).maximalAtlas
          (TotalSpace F (hp.associatedCore ρ).Fiber) ∧ e.baseSet = univ) ↔ ρ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸
    hp.exists_trivialization_baseSet_eq_univ_associatedCore_one⟩
  obtain ⟨e, -, he, hbase⟩ := h
  obtain ⟨y₀⟩ : Nonempty E := inferInstance
  ext g v
  let e₀ := (hp.associatedCore ρ).localTriv y₀
  have hy₀ := hp.mem_associatedCore_baseSet_self ρ y₀
  let w := (e ⟨p y₀, e₀.symm (p y₀) v⟩).2
  let σ : ∀ x, (hp.associatedCore ρ).Fiber x := fun x ↦ e.symm x w
  have hx (x : X) : x ∈ e.baseSet := hbase ▸ mem_univ x
  have hσ : ContMDiff IB (IB.prod 𝓘(ℂ, F)) n (fun x ↦ TotalSpace.mk' F x (σ x)) := by
    rw [← contMDiffOn_univ]
    apply (e.contMDiffOn_section_iff_of_mem_maximalAtlas he (by simp [hbase])).2
    simpa only [σ, e.apply_mk_symm (hx _)] using
      (contMDiffOn_const : ContMDiffOn IB 𝓘(ℂ, F) n (fun _ : X ↦ w) univ)
  obtain ⟨v', hv'G, hv'⟩ :=
    (hp.contMDiff_section_associatedCore_iff_exists_eq_const ρ hpd hn).1 hσ
  have hv : v' = v := by
    simpa only [associatedSectionEquiv_apply_coe, Function.const_apply, σ, w,
      e.symm_apply_apply_mk (hx _), e₀,
      ((hp.associatedCore ρ).localTriv y₀).apply_mk_symm hy₀] using
      (congrFun hv' y₀).symm
  simpa only [hv, MonoidHom.one_apply, Units.val_one, one_apply_eq_self] using hv'G g

/-- If {lean}`p` is differentiable with compact connected complex covering manifold {lean}`E`, the
line bundle of a character {lean}`χ` over {lean}`X` has a global trivialization in its maximal
$`C^n` atlas, for $`n \ne 0`, exactly when {lean}`χ` is trivial. In particular, the holomorphic line
bundle of a nontrivial character is not holomorphically trivial. -/
theorem exists_trivialization_baseSet_eq_univ_characterCore_iff_eq_one [ConnectedSpace E]
    (hn : n ≠ 0) (χ : G →* ℂˣ) :
    (∃ (e : Trivialization ℂ (π ℂ (hp.characterCore χ).Fiber)) (_ : e.IsLinear ℂ),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X ℂ IB n).maximalAtlas
          (TotalSpace ℂ (hp.characterCore χ).Fiber) ∧ e.baseSet = univ) ↔ χ = 1 := by
  rw [characterCore_def,
    hp.exists_trivialization_baseSet_eq_univ_associatedCore_iff_eq_one _ hpd hn]
  exact MonoidHom.comp_eq_one_iff (Units.map_injective
    (FaithfulSMul.algebraMap_injective ℂ (ℂ →L[ℂ] ℂ)))

end IsQuotientCoveringMap
