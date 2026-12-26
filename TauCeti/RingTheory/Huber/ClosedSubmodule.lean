/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.DenseSubmodule
public import TauCeti.Topology.Algebra.Module.Noetherian
public import TauCeti.Topology.Algebra.IsUniformGroup.Submodule
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Topology.Algebra.Nonarchimedean.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed submodules and noetherianity over Tate rings

A submodule of a complete, metrisable module over a complete Tate ring whose topological closure
is module-finite is itself closed. This is Bosch–Güntzer–Remmert §3.7.2/1 in its closure form. It
gives the _only if_ direction of Wedhorn's Proposition 6.17, that every submodule of a noetherian
module is closed; with the converse {name}`TauCeti.isNoetherian_of_forall_isClosed`
this file proves Proposition 6.17 in both directions. Its consequence for a
noetherian ring — every submodule of a finitely generated module is closed — is what makes a finite
presentation of a finite module _strict_, which is the form in which Wedhorn's Remark 8.29 consumes
Proposition 6.18(2).

The proof is one application of {name}`TauCeti.Huber.eq_top_of_dense_of_module_finite`, made inside
the closure {name}`Submodule.topologicalClosure` of $`N` rather than inside the ambient module. That
closure is closed in a complete space, so it is complete — the one instance that has to be supplied
by hand; it is a uniform additive group with a countably generated uniformity by
{name}`Submodule.isUniformAddGroup` and {name}`Submodule.isCountablyGenerated_uniformity`; and it is
module-finite by hypothesis. Inside that closure the submodule $`N` is dense, by the very definition
of the closure. So $`N` is everything in the closure, that is $`\overline{N} = N`, and $`N` is
closed because its closure is.

## Main results

* {forward}`TauCeti.Huber.isClosed_of_module_finite_topologicalClosure`: a submodule whose
  topological closure is module-finite is closed.
* {forward}`TauCeti.Huber.isClosed_of_isNoetherian`: in a noetherian module, _every_ submodule is
  closed.
* {forward}`TauCeti.Huber.isNoetherian_iff_forall_isClosed` and
  {forward}`TauCeti.Huber.isNoetherianRing_iff_forall_isClosed`: Wedhorn's Proposition 6.17, that a
  complete Hausdorff first-countable module over a complete Hausdorff Tate ring, and in particular
  the ring itself, is noetherian exactly when all of its submodules are closed. The converse
  direction is {name}`TauCeti.isNoetherian_of_forall_isClosed`.
* {forward}`TauCeti.Huber.IsTateRing.exists_presentation_isStrictMap_isOpenMap`: over a complete
  noetherian Tate ring, a finite module with its module topology has a presentation
  $`A^n \xrightarrow{u} A^m \xrightarrow{p} M \to 0` with $`u` strict and $`p` open — Wedhorn's
  Remark 8.29's use of Proposition 6.18(2).

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §3.7.2/1.
* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Propositions 6.17–6.18 and Remark 8.29.

## Provenance

Adapted from the AINTLIB development ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces) at commit
[37bbdaeb9ad9][AINTLIB-37bbdae], file [projects/AdicSpaces/Adic
spaces/WedhornBanachTheorem.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9/projects/AdicSpaces/Adic%20spaces/WedhornBanachTheorem.lean),
where the same statement is {lit}`fg_topologicalClosure_isClosed`. The argument is AINTLIB's, and
the density step follows its proof closely. Three things differ. AINTLIB establishes the
uniform-group, countable-generation, separation and {name}`ContinuousSMul` instances on the
closure by hand; here all four are found by instance search — the first two from
{name}`Submodule.isUniformAddGroup` and
{name}`Submodule.isCountablyGenerated_uniformity`, the last from this repository's
{name}`ContinuousSMul` instance on a submodule — so only completeness is supplied. The engine is
this repository's {name}`TauCeti.Huber.eq_top_of_dense_of_module_finite`, stated with
{name}`T0Space`, rather than AINTLIB's {name}`T2Space`-based density lemma. And the passage from
$`N' = \top` back to $`\overline{N} \le N` is {name}`Submodule.comap_subtype_eq_top` rather than
AINTLIB's element-level unfolding.

{forward}`TauCeti.Huber.isClosed_of_isNoetherian` follows the same development's auxiliary lemma
that finitely generated submodules are closed (same file, line 778 at the commit above), which is
where the plan of discharging closedness from noetherianity is taken from. Only the plan is shared:
that proof concludes closedness from _completeness_ of the finitely generated submodule, via its
auxiliary lemma that finitely generated submodules are complete and
{name}`completeSpace_coe_iff_isComplete`, whereas the proof here routes through this file's own
{forward (full := TauCeti.Huber.isClosed_of_module_finite_topologicalClosure)}`isClosed_of_module_finite_topologicalClosure`
and so never mentions completeness of $`N`. The hypotheses differ too: that statement asks for an
{name}`IsNoetherianRing` instance on $`A` together with an explicit hypothesis that $`N` is finitely
generated ({name}`Submodule.FG`), while an {name}`IsNoetherian` instance for $`V` over $`A` here
covers every submodule at once and needs no finite-generation argument at the call site. Sharing
only the plan is not a stylistic choice: that proof reaches completeness through auxiliary lemma
that finitely generated submodules are complete, whose body in that development is {lean}`sorry`
(same file, line 611), so its route is not available to import even in principle.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

open Filter Topology
open scoped Uniformity

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T2Space A] [IsTopologicalRing A] [IsTateRing A]
  {V : Type*} [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [CompleteSpace V]
  [(𝓤 V).IsCountablyGenerated] [T0Space V] [Module A V] [ContinuousSMul A V]

/-- *A submodule whose topological closure is module-finite is closed*
(Bosch–Güntzer–Remmert §3.7.2/1).

Working inside {lean}`N.topologicalClosure`, which is complete because it is closed in a complete
space, the submodule {lean}`N` is dense and that closure is module-finite, so
{name}`eq_top_of_dense_of_module_finite` gives {lean}`N = N.topologicalClosure`. -/
theorem isClosed_of_module_finite_topologicalClosure (N : Submodule A V)
    (hfin : Module.Finite A N.topologicalClosure) : IsClosed (N : Set V) := by
  have hclosed : IsClosed (N.topologicalClosure : Set V) := N.isClosed_topologicalClosure
  have : CompleteSpace N.topologicalClosure := hclosed.completeSpace_coe
  -- `N` seen inside its own closure, where it is dense.
  set N' : Submodule A N.topologicalClosure := N.comap N.topologicalClosure.subtype
  have himg : Subtype.val '' (N' : Set N.topologicalClosure) = (N : Set V) := by
    ext z
    exact ⟨fun ⟨⟨_, _⟩, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, N.le_topologicalClosure hz⟩, hz, rfl⟩⟩
  have hdense : Dense (N' : Set N.topologicalClosure) := fun x ↦ by
    rw [closure_subtype, himg, ← N.topologicalClosure_coe]
    exact x.property
  -- `N' = ⊤` inside the closure says exactly that the closure is contained in `N`.
  have hle : N.topologicalClosure ≤ N :=
    Submodule.comap_subtype_eq_top.mp (eq_top_of_dense_of_module_finite N' hdense)
  exact le_antisymm hle N.le_topologicalClosure ▸ hclosed

/-- *In a noetherian module, every submodule is closed.*

Every submodule of a noetherian module is finitely generated — the topological closure of {lean}`N`
included. That closure is therefore module-finite, which is exactly what
{name}`TauCeti.Huber.isClosed_of_module_finite_topologicalClosure` asks of it.

The hypothesis is on the module and not on the ring, because that is all the argument uses: the
noetherian-base, module-finite case is recovered from Mathlib's instance
{name}`isNoetherian_of_isNoetherianRing_of_finite`, so no separate statement of it is needed.

This is the _only if_ direction of {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Proposition 6.17;
the equivalence is {forward}`TauCeti.Huber.isNoetherian_iff_forall_isClosed`. -/
theorem isClosed_of_isNoetherian [IsNoetherian A V] (N : Submodule A V) :
    IsClosed (N : Set V) :=
  isClosed_of_module_finite_topologicalClosure N <|
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

/-- *A complete Hausdorff first-countable module over a complete Hausdorff Tate ring is noetherian
if and only if all of its submodules are closed* ({cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_],
Proposition 6.17). The forward direction is {name}`TauCeti.Huber.isClosed_of_isNoetherian`; the
converse, a Baire category argument, is {name}`TauCeti.isNoetherian_of_forall_isClosed`. -/
theorem isNoetherian_iff_forall_isClosed :
    IsNoetherian A V ↔ ∀ N : Submodule A V, IsClosed (N : Set V) :=
  ⟨fun _ ↦ isClosed_of_isNoetherian, TauCeti.isNoetherian_of_forall_isClosed⟩

/-- *A complete Hausdorff Tate ring is noetherian if and only if all of its ideals are closed*
({cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Proposition 6.17, the case of the ring itself). -/
theorem isNoetherianRing_iff_forall_isClosed :
    IsNoetherianRing A ↔ ∀ I : Ideal A, IsClosed (I : Set A) :=
  have : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  isNoetherian_iff_forall_isClosed

section ModuleFinite

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A] [NonarchimedeanRing A] [IsTateRing A]
  [IsNoetherianRing A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] [TopologicalSpace M]
  [IsModuleTopology A M]

/-- *A finite module over a complete noetherian Tate ring has a strict finite presentation.* This is
the sentence Wedhorn's Remark 8.29 opens with: "we find a presentation
$`A^n \xrightarrow{u} A^m \xrightarrow{p} M \to 0` (because {lean}`A` is noetherian). Proposition
6.18(2) shows that $`u` and $`p` are continuous and open onto its image."

{lean}`M` carries its canonical topology, which is Mathlib's module topology: every complete
first-countable module topology on a finite module is the module topology
({name}`TauCeti.Huber.IsTateRing.isModuleTopology`), so {lean}`IsModuleTopology A M` is the topology
Proposition 6.18(1) speaks of, and nothing else is asked of {lean}`M`. The presentation is Mathlib's
{name}`Module.FinitePresentation.exists_fin'`, available because a finite module over a noetherian
ring is finitely presented. Both maps are continuous by
{name}`IsModuleTopology.continuous_of_linearMap`, $`p` is open by
{name}`IsModuleTopology.isOpenMap_of_surjective` — the module topology on {lean}`M` is the quotient
topology along any linear surjection from $`A^m` — and $`u` is strict by
{name}`LinearMap.isStrictMap_of_isClosed_range_of_isTateRing`, its range being closed in $`A^m` by
{name}`TauCeti.Huber.isClosed_of_isNoetherian`. That closedness is the one place, beyond the
existence of the presentation, where {lean}`A` being noetherian enters, and the open mapping theorem
is spent on the free module $`A^m`, not on {lean}`M`. -/
theorem IsTateRing.exists_presentation_isStrictMap_isOpenMap :
    ∃ (n m : ℕ) (u : (Fin n → A) →ₗ[A] (Fin m → A)) (p : (Fin m → A) →ₗ[A] M),
      Continuous u ∧ Continuous p ∧ Function.Surjective p ∧ Function.Exact u p ∧
        Topology.IsStrictMap u ∧ IsOpenMap p := by
  have : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have := Module.finitePresentation_of_finite A M
  have := IsModuleTopology.toContinuousAdd A M
  obtain ⟨m, n, p, u, hsurj, hexact⟩ := Module.FinitePresentation.exists_fin' A M
  have hu : Continuous u := IsModuleTopology.continuous_of_linearMap u
  exact ⟨n, m, u, p, hu, IsModuleTopology.continuous_of_linearMap p, hsurj, hexact,
    u.isStrictMap_of_isClosed_range_of_isTateRing hu.continuousAt (isClosed_of_isNoetherian _),
    IsModuleTopology.isOpenMap_of_surjective hsurj⟩

end ModuleFinite

end TauCeti.Huber
