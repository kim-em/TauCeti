/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homeomorph.Quotient
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.IsLocalHomeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Connected covers of a lattice quotient are quotients by sublattices

Let $`L` be a discrete additive subgroup of a simply connected, locally path-connected topological
additive commutative group $`E`. This file shows that every connected covering space of the quotient
of $`E` by the translations of $`L` is, up to isomorphism over it, the quotient $`E / \Lambda` by a
subgroup $`\Lambda \le L`. For instance, when $`L` is a full lattice in a finite-dimensional complex
vector space $`E`, such as a lattice in $`\mathbb{C}`, the quotient is a complex torus. A connected
cover with finitely many sheets then corresponds to a subgroup $`\Lambda` of finite index in $`L`,
which is again a full lattice, so the cover is again a complex torus. A cover with infinitely many
sheets need not be a torus: for a lattice in $`\mathbb{C}` it can be $`\mathbb{C}` itself or a
cylinder $`\mathbb{C} / \mathbb{Z} \gamma`.

The quotient is given as a quotient covering map $`q : E \to B` for the translation action of $`L`
({name}`IsAddQuotientCoveringMap` for $`q` and $`L`), so the statements apply both to the quotient
group $`E / L` ({name}`AddSubgroup.isAddQuotientCoveringMap_of_comm`) and to the orbit space
{name}`AddAction.orbitRel.Quotient` of $`L` acting on $`E`
({name}`AddSubgroup.isAddQuotientCoveringMap_quotientMk`).

*The proof.* Let $`p : X \to B` be a covering map with $`X` preconnected. Since $`E` is simply
connected and locally path connected, $`q` lifts through $`p` to a continuous map
$`\mathcal{l} : E \to X` through any chosen point of $`X`
({name}`IsCoveringMap.existsUnique_continuousMap_lifts`). For $`\gamma \in L` the translate
$`u \mapsto \mathcal{l} (u + \gamma)` is another lift, so it equals $`\mathcal{l}` as soon as it
agrees with $`\mathcal{l}` at one point, by uniqueness of lifts
({name}`IsAddQuotientCoveringMap.apply_add_sub_eq_of_apply_eq`). Hence the periods of
$`\mathcal{l}`, its right-translation stabilizer $`\Lambda`
({name}`TauCeti.addRightTranslationStabilizer`), lie in $`L`, and $`\mathcal{l} z = \mathcal{l} w`
exactly when $`w - z \in \Lambda`. Since $`\mathcal{l}` is a continuous map between two covering
spaces of $`B` with locally connected target, it is itself a covering map
({name}`IsCoveringMap.of_comp_eq`), onto the preconnected space $`X`
({name}`IsCoveringMap.surjective`), hence a quotient map. Its fibres are the cosets of $`\Lambda`,
so it descends to a homeomorphism from $`E / \Lambda` onto $`X`
({name}`Topology.IsQuotientMap.homeomorph`).

*The number of sheets.* Over $`B = E / L`, the isomorphism identifies $`p` with the projection
$`E / \Lambda \to E / L` ({name}`AddSubgroup.quotientMapOfLE`), each of whose fibres has
$`[L : \Lambda]` points, counted with {name}`Nat.card`
({name}`AddSubgroup.card_fiber_quotientMapOfLE`). So a cover with $`d \ne 0` sheets is the quotient
by a subgroup of index $`d` in $`L`. Over any quotient $`B`, a single finite fibre of $`p` already
forces $`\Lambda` to have finite index in $`L`
({forward}`IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`): the cosets of $`\Lambda` in $`L`
inject into it.

## Main results

* {forward}`IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`: the lift
  $`\mathcal{l} : E \to X` of $`q`, a covering map onto $`X`, with $`\mathcal{l} z = \mathcal{l} w`
  exactly when $`w - z` lies in a subgroup $`\Lambda \le L`.
* {forward}`IsCoveringMap.exists_homeomorph_apply_mk_eq`: a homeomorphism $`e : E / \Lambda \to X`,
  for some $`\Lambda \le L`, with $`p(e(z)) = q(z)`.
* {forward}`IsCoveringMap.exists_homeomorph_comp_eq_quotientMapOfLE`: over $`E / L`, $`p` is
  isomorphic to $`E / \Lambda \to E / L`, and each of its fibres has {name}`AddSubgroup.relIndex`
  (of Λ in $`L`) points.
* {forward}`IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`: if one fibre of $`p` is finite,
  the periods $`\Lambda` of the lift have finite index in $`L`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion), Proposition 1.34 (uniqueness of lifts) and Theorem 1.38 (classification of
  connected covers).
-/

public section

namespace IsCoveringMap

variable {E B X : Type*} [AddCommGroup E] [TopologicalSpace E] {L : AddSubgroup E}
  [TopologicalSpace B] {q : E → B} [TopologicalSpace X] {p : X → B}

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [PreconnectedSpace X]

/-- *The lift of a lattice quotient to a connected cover.* Let {lean}`L` be a subgroup of a simply
connected, locally path-connected additive commutative group {lean}`E`, let $`q : E \to B` be a
quotient covering map for the translations of {lean}`L`, and let $`p : X \to B` be a covering map
with preconnected total space. For any $`v : E` and any point {lean}`x₀` of {lean}`X` over
{lean}`q v`, there are a subgroup $`\Lambda \le L` and a continuous map $`\mathcal{l} : E \to X`
lifting {lean}`q` through {lean}`p`, with $`\mathcal{l} v = x_0`, such that
$`\mathcal{l} z = \mathcal{l} w` exactly when $`w - z \in \Lambda`. This lift is itself a covering
map, onto {lean}`X`. -/
theorem exists_continuousMap_comp_eq_and_apply_eq_apply_iff (hq : IsAddQuotientCoveringMap q L)
    (hp : IsCoveringMap p) {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (ℓ : C(E, X)), Λ ≤ L ∧ p ∘ ℓ = q ∧ ℓ v = x₀ ∧
      IsCoveringMap ℓ ∧ Function.Surjective ℓ ∧ ∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ := by
  obtain ⟨ℓ, ⟨hℓv, hℓ⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ v x₀ hx₀
  replace hℓ : p ∘ ℓ = q := hℓ
  -- The periods of `ℓ`.
  let Λ := TauCeti.addRightTranslationStabilizer (ℓ : E → X)
  have hΛ (z w : E) : ℓ z = ℓ w ↔ w - z ∈ Λ :=
    ⟨fun h ↦ TauCeti.mem_addRightTranslationStabilizer.2
      (hq.apply_add_sub_eq_of_apply_eq hp ℓ.continuous hℓ h), fun h ↦ by
      simpa using (TauCeti.mem_addRightTranslationStabilizer.1 h z).symm⟩
  -- `ℓ` is a map of covering spaces of `B`, so a covering map, hence onto.
  have : LocallyPathConnectedSpace B := hq.toIsQuotientMap.locallyPathConnectedSpace
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hℓcov : IsCoveringMap ℓ := hq.isCoveringMap.of_comp_eq hp ℓ.continuous hℓ
  refine ⟨Λ, ℓ, fun γ hγ ↦ ?_, hℓ, hℓv, hℓcov, hℓcov.surjective, hΛ⟩
  have h0γ : ℓ 0 = ℓ γ := (hΛ 0 γ).2 (by simpa using hγ)
  simpa using hq.apply_eq_apply_iff_sub_mem.1 <|
    (congrFun hℓ 0).symm.trans ((congrArg p h0γ).trans (congrFun hℓ γ))

/-- *Connected covers of a lattice quotient.* Let {lean}`L` be a subgroup of a simply connected,
locally path-connected additive commutative group {lean}`E`, let $`q : E \to B` be a quotient
covering map for the translations of {lean}`L`, and let $`p : X \to B` be a covering map with
preconnected total space. Then there are a subgroup $`\Lambda \le L` and a homeomorphism
$`e : E / \Lambda \to X` over {lean}`B`, that is with $`p(e(z)) = q(z)` for every $`z : E`. For any
$`v : E` and any point {lean}`x₀` of {lean}`X` over {lean}`q v`, $`e` can be chosen to send the
class of {lean}`v` to {lean}`x₀`. -/
theorem exists_homeomorph_apply_mk_eq (hq : IsAddQuotientCoveringMap q L) (hp : IsCoveringMap p)
    {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (_ : Λ ≤ L) (e : E ⧸ Λ ≃ₜ X), (∀ z : E, p (e z) = q z) ∧ e v = x₀ := by
  obtain ⟨Λ, ℓ, hΛL, hℓ, hℓv, hℓcov, hℓs, hΛ⟩ :=
    hp.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hx₀
  -- `ℓ` is a quotient map whose fibres are the cosets of `Λ`.
  let e : E ⧸ Λ ≃ₜ X :=
    (Homeomorph.Quotient.congrRight (r := QuotientAddGroup.leftRel Λ) (r' := Setoid.ker ℓ)
      fun z w ↦ by
        rw [QuotientAddGroup.leftRel_apply, ← sub_eq_neg_add]; exact (hΛ z w).symm).trans
      (hℓcov.isQuotientMap hℓs).homeomorph
  -- Both wrappers act on representatives, so `e` sends the class of `z` to `ℓ z` by definition.
  have he (z : E) : e z = ℓ z := rfl
  refine ⟨Λ, hΛL, e, fun z ↦ ?_, by rw [he, hℓv]⟩
  rw [he]
  exact congrFun hℓ z

variable [IsTopologicalAddGroup E]

/-- *Connected covers of a quotient group by a lattice.* Let {lean}`L` be a discrete subgroup of a
simply connected, locally path-connected topological additive commutative group {lean}`E`, and let
$`p : X \to E / L` be a covering map with preconnected total space. Then there are a subgroup
$`\Lambda \le L` and a homeomorphism $`e : E / \Lambda \to X` with $`p \circ e` the projection
$`E / \Lambda \to E / L`, sending the class of a chosen $`v : E` to a chosen point {lean}`x₀` over
the class of {lean}`v`. Every fibre of {lean}`p` has {name}`AddSubgroup.relIndex` (of Λ in $`L`)
points, counted with {name}`Nat.card`: a cover with $`d \ne 0` sheets is the quotient by a subgroup
of index $`d` in {lean}`L`. -/
theorem exists_homeomorph_comp_eq_quotientMapOfLE [DiscreteTopology L] {p : X → E ⧸ L}
    (hp : IsCoveringMap p) {v : E} {x₀ : X} (hx₀ : p x₀ = v) :
    ∃ (Λ : AddSubgroup E) (hΛ : Λ ≤ L) (e : E ⧸ Λ ≃ₜ X),
      p ∘ e = AddSubgroup.quotientMapOfLE hΛ ∧ e v = x₀ ∧
        ∀ y : E ⧸ L, Nat.card (p ⁻¹' {y}) = Λ.relIndex L := by
  obtain ⟨Λ, hΛ, e, hpe, hev⟩ := hp.exists_homeomorph_apply_mk_eq
    (L.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.2 ‹_›)) hx₀
  have hpe' : p ∘ e = AddSubgroup.quotientMapOfLE hΛ := by
    ext z
    induction z using QuotientAddGroup.induction_on
    simpa only [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk] using hpe _
  refine ⟨Λ, hΛ, e, hpe', hev, fun y ↦ ?_⟩
  rw [← AddSubgroup.card_fiber_quotientMapOfLE hΛ y, ← hpe']
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ ↦ by simp).symm

end IsCoveringMap

namespace IsAddQuotientCoveringMap

variable {E B X : Type*} [AddCommGroup E] [TopologicalSpace E] {L Λ : AddSubgroup E}
  [TopologicalSpace B] {q : E → B} {p : X → B}

/-- *A cover with a finite fibre has finite index.* Let $`q : E \to B` be a quotient covering map
for the translations of {lean}`L`, and let $`\mathcal{l} : E \to X` lift {lean}`q` through
$`p : X \to B`, with $`\mathcal{l} z = \mathcal{l} w` exactly when $`w - z \in \Lambda`, as for the
lift of {name}`IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`. If one fibre of
{lean}`p` is finite, then {lean}`Λ` has finite index in {lean}`L`:
$`\gamma \mapsto \mathcal{l} (v + \gamma)` maps the cosets of {lean}`Λ` in {lean}`L` injectively
into the fibre over {lean}`q v`. -/
theorem relIndex_ne_zero_of_finite (hq : IsAddQuotientCoveringMap q L) {ℓ : E → X}
    (hℓ : p ∘ ℓ = q) (hΛ : ∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ) {v : E}
    (hfin : (p ⁻¹' {q v}).Finite) : Λ.relIndex L ≠ 0 := by
  have := hfin.to_subtype
  have hmem (γ : L) : ℓ (v + γ) ∈ p ⁻¹' {q v} := by
    simpa [← congrFun hℓ] using hq.apply_eq_apply_iff_sub_mem.2 (by simp)
  have hrel (a b : L) : ℓ (v + a) = ℓ (v + b) ↔ -a + b ∈ Λ.addSubgroupOf L := by
    simp [hΛ, AddSubgroup.mem_addSubgroupOf, neg_add_eq_sub]
  -- The cosets of `Λ` in `L` inject into the finite fibre over `q v`.
  have : Finite (L ⧸ Λ.addSubgroupOf L) := by
    refine Finite.of_injective (β := p ⁻¹' {q v})
      (Quotient.lift (fun γ : L ↦ (⟨ℓ (v + γ), hmem γ⟩ : p ⁻¹' {q v})) fun a b h ↦
        Subtype.ext ((hrel a b).2 (QuotientAddGroup.leftRel_apply.1 h))) fun a b h ↦ ?_
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((hrel _ _).1 (congrArg Subtype.val h)))
  exact AddSubgroup.index_ne_zero_of_finite

end IsAddQuotientCoveringMap
