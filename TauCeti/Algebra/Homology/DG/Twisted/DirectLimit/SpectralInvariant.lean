/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Naturality
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralInvariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral invariants of the direct limit of a continuation system

Let $`S` be a continuation system over a preorder $`\iota` ({name}`TauCeti.ContinuationSystem`):
twisting cocycles $`m(i)` on finite sets $`P(i)` of generators, with continuation cocycles
$`\nu : m i \to m j` for $`i \le j`, and let $`\operatorname{act}(i) : P(i) \to \mathbb{R}` be
actions on the generators. Each twisted complex has the action filtration of its cohomology
({name}`TauCeti.TwistingCocycle.actionHomologyFiltration`): the classes represented by a cycle
supported on the generators of action $`< a`. For a cocone $`c` over the cohomology functor of $`S`
in degree $`n`, such as the direct limit, the *action filtration of the direct limit*
({forward}`TauCeti.ContinuationSystem.actionHomologyFiltration`) at level $`a` is the sum of the
images of these filtrations under the legs of $`c`, and the spectral invariant of a class $`\sigma`
of the direct limit is
$`\rho(\sigma) = \operatorname{spectralInvariant}(\operatorname{actionHomologyFiltration}(S, hM, \operatorname{act}, c), \sigma)`
(see {name}`TauCeti.spectralInvariant`). For the Floer complexes of Hamiltonians of increasing
slopes on a Liouville domain, with coefficients in a DG local system, the direct limit is symplectic
homology with DG coefficients and these are its spectral invariants.

* *Passing to the limit.* The leg of $`c` at $`i` does not raise spectral invariants:
  $`\rho(c_i \tau) \le \rho_i(\tau)`
  ({forward}`TauCeti.ContinuationSystem.spectralInvariant_ι_app_le`).
* *Through representatives.* Suppose that the actions are not raised by the differentials and
  continuation cocycles ({name}`TauCeti.ContinuationSystem.IsActionNonincreasing`), as for monotone
  homotopies of Hamiltonians, and that $`\iota` is directed. Then a class of the limit has level
  $`a` exactly when it is the image of a class of level $`a` at a single index
  ({forward}`TauCeti.ContinuationSystem.IsActionNonincreasing.mem_actionHomologyFiltration_iff`),
  and its spectral invariant is the infimum of the spectral invariants of the classes representing
  it ({forward}`TauCeti.ContinuationSystem.IsActionNonincreasing.spectralInvariant_eq_iInf`).
* *Finiteness from above.* The action filtration of a direct limit is exhaustive
  ({forward}`TauCeti.ContinuationSystem.iSup_actionHomologyFiltration_eq_top`), so every class has
  spectral invariant $`< \infty` ({forward}`TauCeti.ContinuationSystem.spectralInvariant_lt_top`),
  with no hypothesis on the actions or on $`\iota`.
* *Through the sublevel limit.* The generators of action $`< a` form a subsystem
  ({name}`TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel`), whose direct limit is the
  part $`SH^{<a}` of action below $`a`. For actions which are not raised, the level $`a` of the
  action filtration is the image of $`SH^{<a} \to SH`
  ({forward}`TauCeti.ContinuationSystem.IsActionNonincreasing.range_desc_eq_actionHomologyFiltration`),
  so $`\rho(\sigma) = \inf \{a \mid \sigma \in \operatorname{im}(SH^{<a} \to SH)\}`. No directedness
  is needed here.
* *Morphisms.* A morphism of continuation systems which does not raise the actions
  ({name}`TauCeti.ContinuationSystem.Hom.IsActionNonincreasing`), as for monotone homotopies of
  Hamiltonians, induces a map of direct limits which does not raise spectral invariants
  ({forward}`TauCeti.ContinuationSystem.Hom.IsActionNonincreasing.spectralInvariant_desc_le`).
* *Spectrality.* If every action of every generator lies in a closed set $`\operatorname{Spec}`, a
  finite spectral invariant of a class of the limit lies in $`\operatorname{Spec}`
  ({forward (full := TauCeti.ContinuationSystem.mem_of_spectralInvariant_actionHomologyFiltration_eq_coe_of_isClosed)}`ContinuationSystem.mem_of_spectralInvariant_actionHomologyFiltration_eq_coe_of_isClosed`).
  The limit involves generators at every index, so the closedness of the set of all actions replaces
  the finiteness of the generators that gives spectrality at a single index
  ({name}`TauCeti.TwistingCocycle.exists_spectralInvariant_actionHomologyFiltration_eq`). For
  symplectic homology $`\operatorname{Spec}` is the action spectrum, the set of periods of the
  closed Reeb orbits of the boundary together with $`0`.

## Main definitions

* {forward}`TauCeti.ContinuationSystem.actionHomologyFiltration`: the action filtration of a cocone
  over the cohomology functor of a continuation system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.1, Proposition 5.8.
* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  §3, the direct limit over slopes and its action filtration.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

namespace ContinuationSystem

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {h : IsDGAlgebra 𝒜 d} {ι : Type w} [Preorder ι]
  (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (hM : IsDGRightModule h ℳ dM)
  (act : ∀ i, S.P i → ℝ) {n : ℤ}

/-! ### The action filtration of a cocone -/

-- The legs `c.ι.app i` are typed out of `(S.homologyFunctor hM n).obj i`, which is the cohomology
-- of the twisted complex of `m i` only after unfolding `homologyFunctor`; naming their source and
-- target lets them act on the action filtrations at `i`.

/-- The *action filtration* of a cocone {lean}`c` over the cohomology of a continuation system in
degree {lean}`n`: at level {lean}`a`, the sum over the indices $`i` of the images under the leg
$`c_i` of the classes of the twisted complex of $`m(i)` represented by a cycle supported on the
generators of action $`< a`. For the direct limit of the Floer complexes of Hamiltonians of
increasing slopes, this is the action filtration of symplectic homology. -/
noncomputable def actionHomologyFiltration (c : Cocone (S.homologyFunctor hM n)) (a : ℝ) :
    Submodule R c.pt :=
  ⨆ i, ((S.m i).actionHomologyFiltration hM (act i) n a).map
    (ModuleCat.Hom.hom (A := ((S.m i).twistedCochainComplex dM hM).homology n) (B := c.pt)
      (c.ι.app i))

theorem actionHomologyFiltration_def (c : Cocone (S.homologyFunctor hM n)) (a : ℝ) :
    S.actionHomologyFiltration hM act c a =
      ⨆ i, ((S.m i).actionHomologyFiltration hM (act i) n a).map
        (ModuleCat.Hom.hom (A := ((S.m i).twistedCochainComplex dM hM).homology n) (B := c.pt)
          (c.ι.app i)) := by
  rw [actionHomologyFiltration]

/-- The image under the leg of a cocone of a class of level {lean}`a` has level {lean}`a`. -/
theorem ι_app_mem_actionHomologyFiltration (c : Cocone (S.homologyFunctor hM n)) {i : ι} {a : ℝ}
    {τ : ((S.m i).twistedCochainComplex dM hM).homology n}
    (hτ : τ ∈ (S.m i).actionHomologyFiltration hM (act i) n a) :
    (c.ι.app i).hom τ ∈ S.actionHomologyFiltration hM act c a := by
  rw [actionHomologyFiltration_def]
  exact Submodule.mem_iSup_of_mem i ⟨τ, hτ, rfl⟩

/-- The action filtration of a cocone is increasing. -/
theorem actionHomologyFiltration_mono (c : Cocone (S.homologyFunctor hM n)) :
    Monotone (S.actionHomologyFiltration hM act c) := fun _ _ hab ↦ by
  simp only [actionHomologyFiltration_def]
  exact iSup_mono fun i ↦
    Submodule.map_mono ((S.m i).actionHomologyFiltration_mono hM (act i) n hab)

/-- *Passing to the limit does not raise spectral invariants.* The spectral invariant of the image
of a class {lean}`τ` under the leg of a cocone at {lean}`i` is at most the spectral invariant of
{lean}`τ` for the action filtration at {lean}`i`. -/
theorem spectralInvariant_ι_app_le (c : Cocone (S.homologyFunctor hM n)) (i : ι)
    (τ : ((S.m i).twistedCochainComplex dM hM).homology n) :
    spectralInvariant (S.actionHomologyFiltration hM act c) ((c.ι.app i).hom τ) ≤
      spectralInvariant ((S.m i).actionHomologyFiltration hM (act i) n) τ :=
  spectralInvariant_le_of_imp fun _ hτ ↦ S.ι_app_mem_actionHomologyFiltration hM act c hτ

/-- *Spectrality of the direct limit.* If the actions of all generators at all indices lie in a
closed set {lean}`Spec`, then a finite spectral invariant of a class of a cocone lies in
{lean}`Spec`. For symplectic homology {lean}`Spec` is the action spectrum. -/
theorem mem_of_spectralInvariant_actionHomologyFiltration_eq_coe_of_isClosed {Spec : Set ℝ}
    (hSpec : IsClosed Spec) (hact : ∀ i x, act i x ∈ Spec) (c : Cocone (S.homologyFunctor hM n))
    {σ : c.pt} {r : ℝ} (hr : spectralInvariant (S.actionHomologyFiltration hM act c) σ = r) :
    r ∈ Spec := by
  refine mem_of_spectralInvariant_eq_coe_of_isClosed hSpec (fun a b _ hdisj ↦ ?_) hr
  simp only [actionHomologyFiltration_def, TwistingCocycle.actionHomologyFiltration_def]
  refine iSup_mono fun i ↦
    Submodule.map_mono (HomologicalComplex.moduleCatHomologyImage_mono _ n ?_)
  -- A generator of action `< b` has action `< a`, since no action lies in `[a, b]`.
  refine (actionFiltration_le_iff _ _).2 fun x hx ↦ le_actionFiltration _ _ ?_
  by_contra hxa
  exact Set.disjoint_left.1 hdisj (hact i x) ⟨not_lt.1 hxa, hx.le⟩

/-- *The action filtration of a direct limit is exhaustive.* Every class of a colimit lies in
some level of the action filtration. -/
theorem iSup_actionHomologyFiltration_eq_top {c : Cocone (S.homologyFunctor hM n)}
    (hc : IsColimit c) : ⨆ a, S.actionHomologyFiltration hM act c a = ⊤ := by
  -- The ranges of the legs span the colimit.
  rw [eq_top_iff, ← ModuleCat.iSup_range_eq_top_of_isColimit hc]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨τ, rfl⟩
  -- At a level above every action at `i`, every class at `i` is represented.
  obtain ⟨B, hB⟩ := (Set.finite_range (act i)).bddAbove
  have hτ := eq_top_iff.1 ((S.m i).actionHomologyFiltration_eq_top (hM := hM) (n := n)
    fun x ↦ (hB ⟨x, rfl⟩).trans_lt (lt_add_one B)) (Submodule.mem_top (x := τ))
  exact Submodule.mem_iSup_of_mem (B + 1) (S.ι_app_mem_actionHomologyFiltration hM act c hτ)

/-- *Spectral invariants of a direct limit are finite from above.* -/
theorem spectralInvariant_lt_top {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c)
    (σ : c.pt) : spectralInvariant (S.actionHomologyFiltration hM act c) σ < ⊤ := by
  have hσ := eq_top_iff.1 (S.iSup_actionHomologyFiltration_eq_top hM act hc)
    (Submodule.mem_top (x := σ))
  exact spectralInvariant_lt_top_iff.2 ((Submodule.mem_iSup_of_directed _
    (S.actionHomologyFiltration_mono hM act c).directed_le).1 hσ)

/-! ### Actions which are not raised -/

namespace IsActionNonincreasing

variable {S hM act} (hS : S.IsActionNonincreasing act)
include hS

/-- Along $`i \le j`, the image of the classes of level {lean}`a` at {lean}`i` under the leg of a
cocone lies in the image of those at {lean}`j`, since the continuation cocycles do not raise the
actions. -/
theorem map_ι_app_actionHomologyFiltration_le_of_le (c : Cocone (S.homologyFunctor hM n))
    {i j : ι} (hij : i ≤ j) (a : ℝ) :
    ((S.m i).actionHomologyFiltration hM (act i) n a).map
        (ModuleCat.Hom.hom (A := ((S.m i).twistedCochainComplex dM hM).homology n) (B := c.pt)
          (c.ι.app i)) ≤
      ((S.m j).actionHomologyFiltration hM (act j) n a).map
        (ModuleCat.Hom.hom (A := ((S.m j).twistedCochainComplex dM hM).homology n) (B := c.pt)
          (c.ι.app j)) := by
  rintro _ ⟨τ, hτ, rfl⟩
  have hν := (S.ν hij).map_actionHomologyFiltration_le_of_nonincreasing hM (hS.ν_eq_zero hij) n a
    ⟨τ, hτ, rfl⟩
  -- The leg at `i` is the transition map to `j` followed by the leg at `j`, and that transition
  -- map is the homology map of the continuation cocycle.
  have hw := ConcreteCategory.congr_hom (c.w (homOfLE hij)) τ
  simp only [homologyFunctor_map] at hw
  exact ⟨_, hν, hw⟩

variable [IsDirectedOrder ι] [Nonempty ι]

/-- *The action filtration through representatives.* Over a directed index set, a class of a cocone
has level {lean}`a` exactly when it is the image under a single leg of a class of level {lean}`a`.
-/
theorem mem_actionHomologyFiltration_iff {c : Cocone (S.homologyFunctor hM n)} {a : ℝ}
    {σ : c.pt} :
    σ ∈ S.actionHomologyFiltration hM act c a ↔
      ∃ i, ∃ τ ∈ (S.m i).actionHomologyFiltration hM (act i) n a, (c.ι.app i).hom τ = σ := by
  rw [actionHomologyFiltration_def, Submodule.mem_iSup_of_directed]
  -- Both sides read `∃ i τ, τ ∈ _ ∧ c_i τ = σ`, with the source of the leg written differently.
  · exact Iff.rfl
  · intro i j
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, hS.map_ι_app_actionHomologyFiltration_le_of_le c hik a,
      hS.map_ι_app_actionHomologyFiltration_le_of_le c hjk a⟩

/-- *The spectral invariant through representatives.* Over a directed index set, the spectral
invariant of a class of a cocone is the infimum of the spectral invariants of the classes $`\tau` at
the indices $`i` with $`c_i \tau = \sigma`. -/
theorem spectralInvariant_eq_iInf (c : Cocone (S.homologyFunctor hM n)) (σ : c.pt) :
    spectralInvariant (S.actionHomologyFiltration hM act c) σ =
      ⨅ (i) (τ : ((S.m i).twistedCochainComplex dM hM).homology n) (_ : (c.ι.app i).hom τ = σ),
        spectralInvariant ((S.m i).actionHomologyFiltration hM (act i) n) τ := by
  refine le_antisymm (le_iInf₂ fun i τ ↦ le_iInf fun hτ ↦
    hτ ▸ S.spectralInvariant_ι_app_le hM act c i τ) (le_spectralInvariant_iff.2 fun a ha ↦ ?_)
  obtain ⟨i, τ, hτ, rfl⟩ := hS.mem_actionHomologyFiltration_iff.1 ha
  exact ((iInf₂_le i τ).trans (iInf_le _ rfl)).trans (spectralInvariant_le_of_mem hτ)

end IsActionNonincreasing

/-! ### The image of the sublevel direct limit -/

/-- *The sublevel cohomology at an index.* When the actions are not raised, the image of the
cohomology of the subcomplex of the generators of action $`< a` at {lean}`i` is the level {lean}`a`
of the action filtration at {lean}`i`. -/
theorem IsActionNonincreasing.range_sublevel_homologyι_app
    {act : ∀ i, S.P i → ℝ} (hS : S.IsActionNonincreasing act) (a : ℝ) (i : ι) :
    LinearMap.range (((hS.sublevel a).homologyι hM n).app i).hom =
      (S.m i).actionHomologyFiltration hM (act i) n a := by
  rw [Subsystem.homologyι_app]
  -- The carrier of the sublevel subsystem is `{x | act i x < a}`, up to its decidability.
  let dec : DecidablePred (· ∈ {x | act i x < a}) := inferInstance
  have key : ∀ (s : Set (S.P i)) [DecidablePred (· ∈ s)], s = {x | act i x < a} →
      ∀ (h0 : ∀ x y, x ∈ s → y ∉ s → (S.m i).m x y = 0),
      LinearMap.range (HomologicalComplex.homologyMap
        ((ContinuationCocycle.ofRestrict (S.m i) h.map_one_eq_zero s h0).continuationHom hM)
          n).hom = (S.m i).actionHomologyFiltration hM (act i) n a := by
    rintro s inst rfl h0
    obtain rfl : inst = dec := Subsingleton.elim _ _
    exact (TwistingCocycle.actionHomologyFiltration_eq_range_homologyMap (m := S.m i)
      (hM := hM) (hS.m_eq_zero i) n a).symm
  exact key _ (hS.sublevel_carrier a i) _

/-- *The action filtration as the image of the sublevel limit.* When the actions are not raised, the
generators of action $`< a` form a subsystem, and for a colimit {lean}`c'` of its cohomology, the
part $`SH^{<a}` of action below {lean}`a`, the level {lean}`a` of the action filtration of a cocone
{lean}`c` is the image of the map $`SH^{<a}` → {lean}`c.pt` induced by the inclusions of the
subcomplexes. So the spectral invariant of a class $`\sigma` is the infimum of the levels {lean}`a`
at which $`\sigma` comes from $`SH^{<a}`. -/
theorem IsActionNonincreasing.range_desc_eq_actionHomologyFiltration
    {act : ∀ i, S.P i → ℝ} (hS : S.IsActionNonincreasing act) (c : Cocone (S.homologyFunctor hM n))
    (a : ℝ) {c' : Cocone ((hS.sublevel a).toSub.homologyFunctor hM n)} (hc' : IsColimit c') :
    LinearMap.range
        (hc'.desc ((Cocone.precompose ((hS.sublevel a).homologyι hM n)).obj c)).hom =
      S.actionHomologyFiltration hM act c a := by
  rw [LinearMap.range_eq_map, ← ModuleCat.iSup_range_eq_top_of_isColimit hc', Submodule.map_iSup,
    actionHomologyFiltration_def]
  refine iSup_congr fun i ↦ ?_
  -- On the leg at `i`, the induced map is the inclusion of the sublevel subcomplex followed by
  -- the leg of `c`, and the inclusion has image the level `a` at `i`.
  rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, hc'.fac]
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.range_comp]
  rw [hS.range_sublevel_homologyι_app]
  -- The two sides differ only in how the source of the leg at `i` is written.
  rfl

/-! ### Morphisms of continuation systems -/

/-- *Morphisms which do not raise the actions do not raise spectral invariants.* Let
$`\varphi : S \longrightarrow S'` be a morphism of continuation systems which does not raise the
actions, {lean}`c` a colimit of the cohomology of {lean}`S` and {lean}`c'` a cocone over that of
{lean}`S'`. Then the map {lean}`c.pt → c'.pt` induced by {lean}`φ` does not raise spectral
invariants. In Floer theory such morphisms come from monotone homotopies of Hamiltonians. -/
theorem Hom.IsActionNonincreasing.spectralInvariant_desc_le
    {S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι} {φ : S ⟶ S'} {act' : ∀ i, S'.P i → ℝ}
    (hφ : φ.IsActionNonincreasing act act') {c : Cocone (S.homologyFunctor hM n)}
    (hc : IsColimit c) (c' : Cocone (S'.homologyFunctor hM n)) (σ : c.pt) :
    spectralInvariant (S'.actionHomologyFiltration hM act' c')
        ((hc.desc ((Cocone.precompose (homologyMap φ hM n)).obj c')).hom σ) ≤
      spectralInvariant (S.actionHomologyFiltration hM act c) σ := by
  refine (spectralInvariant_map_le _ (E := 0) (fun a ↦ ?_) σ).trans_eq (add_zero _)
  rw [add_zero, actionHomologyFiltration_def, Submodule.map_iSup]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
  -- The continuation cocycle of `φ` at `i` does not raise the actions.
  have hφτ := (φ.σ i).map_actionHomologyFiltration_le_of_nonincreasing hM (hφ.σ_eq_zero i) n a
    ⟨τ, hτ, rfl⟩
  -- On the leg at `i`, the induced map is `φ` at `i` followed by the leg of `c'`.
  have hfac := ConcreteCategory.congr_hom
    (hc.fac ((Cocone.precompose (homologyMap φ hM n)).obj c') i) τ
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, homologyMap_app] at hfac
  exact (congrArg (· ∈ S'.actionHomologyFiltration hM act' c' a) hfac).mpr
    (S'.ι_app_mem_actionHomologyFiltration hM act' c' hφτ)

end ContinuationSystem

end TauCeti
