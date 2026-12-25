/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of a product of groups by a subgroup

Let $`A` and $`K` be groups and let $`\Gamma` be a subgroup of $`A \times K`. Write
$`\Lambda = \{a \mid (a, 1) \in \Gamma\}` for the part of $`\Gamma` lying in the first factor, the
subgroup $`\Gamma` pulled back along {name}`MonoidHom.inl` from $`A` to $`A \times K` (by
{name}`Subgroup.comap`) of $`A`. Two points $`(a, k)` and $`(a', k)` with the same second coordinate
lie in the same coset of $`\Gamma` exactly when $`a` and $`a'` lie in the same coset of $`\Lambda`.
So the projection $`A \times K \to (A \times K) / \Gamma` factors through

the map {forward}`Subgroup.prodQuotientMap` of $`\Gamma`,
$`(A / \Lambda) \times K \to (A \times K) / \Gamma`, $`([a], k) \mapsto [(a, k)]`.

Its fibres are in bijection with the image $`\operatorname{snd}(\Gamma)`, taken by
{name}`Subgroup.map` along {name}`MonoidHom.snd`, of $`\Gamma` in the second factor
({forward}`Subgroup.natCard_prodQuotientMap_preimage`), so they are finite when that image is
finite, for instance when $`\Gamma` is central and $`K` has finite centre
({forward}`Subgroup.finite_map_snd_of_le_center`). By {name}`Subgroup.relIndex_ker`, the fibre
cardinality is the index of $`\Lambda \times 1 = \Gamma \sqcap \ker(\operatorname{snd})` in
$`\Gamma`.

For topological groups and discrete $`\Gamma`, this map is a covering map; see
{module -checked}`TauCeti.Topology.Algebra.Group.Quotient.Prod`.

The file also treats central quotients of a product, with separate notation: $`G` is a group and
$`A` is a commutative group, unrelated to the $`A` and $`K` of the material on $`\Gamma`. Since
$`Z(G \times A) = Z(G) \times A`, the inclusion $`g \mapsto (g, 1)` induces an isomorphism
{forward}`TauCeti.centralQuotientInl` $`: G / Z(G) \simeq_{*} (G \times A) / Z(G \times A)`. The
isoclinism {name (scope := "TauCeti.GroupTheory.Commutator.Isoclinism")}`TauCeti.Isoclinism.inl`
from $`G` to $`G \times A` uses it.

## Main declarations

* {forward}`Subgroup.prodQuotientMap`: the map $`(A / \Lambda) \times K \to (A \times K) / \Gamma`.
* {forward}`Subgroup.natCard_prodQuotientMap_preimage`: its fibres have the cardinality of the image
  of $`\Gamma` in $`K`.
* {forward}`Subgroup.finite_map_snd_of_le_center`: that image is finite when $`\Gamma` is central
  and $`K` has finite centre.
* {forward}`Subgroup.pow_natCard_map_snd_mem_comap_inl`: if that image has $`m` elements, then
  $`\gamma^m` lies in $`\Lambda \times 1` for every $`\gamma \in \Gamma`.
* {forward}`TauCeti.centralQuotientInl`: for a commutative group $`A`, the isomorphism
  $`G / Z(G) \simeq_{*} (G \times A) / Z(G \times A)` induced by the inclusion $`g \mapsto (g, 1)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Example 6.30 and
  Proposition 6.31).
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, Theorem 8.1 (the finite covering $`T \times K \to G`).
-/

public section

noncomputable section

namespace Subgroup

variable {A K : Type*} [Group A] [Group K] (Γ : Subgroup (A × K))

/-- Two points of $`A \times K` with the same second coordinate lie in the same coset of {lean}`Γ`
exactly when their first coordinates lie in the same coset of {lean}`Γ.comap (MonoidHom.inl A K)`.
-/
theorem quotientMk_mk_eq_quotientMk_mk_iff {a a' : A} (k : K) :
    ((a, k) : (A × K) ⧸ Γ) = ((a', k) : (A × K) ⧸ Γ) ↔
      (a : A ⧸ Γ.comap (MonoidHom.inl A K)) = a' := by
  simp [QuotientGroup.eq]

/-- The map $`(A / \Lambda) \times K \to (A \times K) / \Gamma`, $`([a], k) \mapsto [(a, k)]`, for
$`\Lambda = \{a \mid (a, 1) \in \Gamma\}`, through which the projection
$`A \times K \to (A \times K) / \Gamma` factors. -/
def prodQuotientMap : (A ⧸ Γ.comap (MonoidHom.inl A K)) × K → (A × K) ⧸ Γ :=
  fun p ↦ Quotient.liftOn' p.1 (fun a ↦ ((a, p.2) : (A × K) ⧸ Γ))
    fun _ _ h ↦ (Γ.quotientMk_mk_eq_quotientMk_mk_iff p.2).2 (Quotient.sound' h)

@[simp]
theorem prodQuotientMap_mk (a : A) (k : K) :
    Γ.prodQuotientMap ((a : A ⧸ Γ.comap (MonoidHom.inl A K)), k) = ((a, k) : (A × K) ⧸ Γ) :=
  (rfl)

theorem surjective_prodQuotientMap : Function.Surjective Γ.prodQuotientMap := by
  intro x
  obtain ⟨⟨a, k⟩, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨(a, k), rfl⟩

/-- The fibre of {lean}`Γ.prodQuotientMap` over $`[(a, k)]` is in bijection with the image of
{lean}`Γ` in {lean}`K`, by $`([a'], k') \mapsto k^{-1} k'`. -/
def prodQuotientMapPreimageEquiv (a : A) (k : K) :
    Γ.prodQuotientMap ⁻¹' {((a, k) : (A × K) ⧸ Γ)} ≃ Γ.map (MonoidHom.snd A K) :=
  Equiv.ofBijective
    (fun p ↦ ⟨k⁻¹ * p.val.2, by
      obtain ⟨⟨t, k'⟩, hp⟩ := p
      obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective t
      rw [Set.mem_preimage, Set.mem_singleton_iff, prodQuotientMap_mk, eq_comm,
        QuotientGroup.eq] at hp
      exact ⟨_, hp, by simp⟩⟩)
    (by
      constructor
      · rintro ⟨⟨t₁, k₁⟩, h₁⟩ ⟨⟨t₂, k₂⟩, h₂⟩ h
        have hk : k₁ = k₂ := by simpa using congrArg Subtype.val h
        subst hk
        obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective t₁
        obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective t₂
        rw [Set.mem_preimage, Set.mem_singleton_iff, prodQuotientMap_mk] at h₁ h₂
        exact Subtype.ext <| Prod.ext
          ((Γ.quotientMk_mk_eq_quotientMk_mk_iff k₁).1 (h₁.trans h₂.symm)) rfl
      · rintro ⟨_, γ, hγ, rfl⟩
        refine ⟨⟨((a * γ.1 : A), k * γ.2), ?_⟩, Subtype.ext (by simp)⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, prodQuotientMap_mk, eq_comm, QuotientGroup.eq]
        simpa using hγ)

@[simp]
theorem coe_prodQuotientMapPreimageEquiv_apply (a : A) (k : K)
    (p : Γ.prodQuotientMap ⁻¹' {((a, k) : (A × K) ⧸ Γ)}) :
    (Γ.prodQuotientMapPreimageEquiv a k p : K) = k⁻¹ * p.val.2 :=
  (rfl)

/-- *The fibres of $`(A / \Lambda) \times K \to (A \times K) / \Gamma` have the cardinality of the
image of {lean}`Γ` in {lean}`K`.* By {name}`Subgroup.relIndex_ker` this is the index of
$`\Lambda \times 1 = \Gamma \sqcap \ker(\operatorname{snd})` in {lean}`Γ`. -/
theorem natCard_prodQuotientMap_preimage (x : (A × K) ⧸ Γ) :
    Nat.card (Γ.prodQuotientMap ⁻¹' {x}) = Nat.card (Γ.map (MonoidHom.snd A K)) := by
  obtain ⟨⟨a, k⟩, rfl⟩ := QuotientGroup.mk_surjective x
  exact Nat.card_congr (Γ.prodQuotientMapPreimageEquiv a k)

/-- The fibres of {lean}`Γ.prodQuotientMap` are finite when the image of {lean}`Γ` in {lean}`K` is
finite. -/
theorem finite_prodQuotientMap_preimage [Finite (Γ.map (MonoidHom.snd A K))]
    (x : (A × K) ⧸ Γ) : Finite (Γ.prodQuotientMap ⁻¹' {x}) := by
  obtain ⟨⟨a, k⟩, rfl⟩ := QuotientGroup.mk_surjective x
  exact Finite.of_equiv _ (Γ.prodQuotientMapPreimageEquiv a k).symm

/-- A central subgroup of $`A \times K` has finite image in {lean}`K` when {lean}`K` has finite
centre. -/
theorem finite_map_snd_of_le_center [Finite (center K)] (hΓ : Γ ≤ center (A × K)) :
    Finite (Γ.map (MonoidHom.snd A K)) := by
  refine Finite.Set.subset (center K : Set K) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  rw [SetLike.mem_coe, mem_center_iff]
  intro k
  simpa using congrArg Prod.snd ((mem_center_iff.1 (hΓ hγ)) (1, k))

/-- If the image of {lean}`Γ` in {lean}`K` has $`m` elements, then for $`\gamma \in \Gamma` the
power $`\gamma^m` has trivial second coordinate, so
$`\gamma_1^m \in \Lambda = \{a \mid (a, 1) \in \Gamma\}`, where $`\gamma_1` is the first coordinate
of $`\gamma`. When the image is infinite, $`m = 0` and the statement is trivial. -/
theorem pow_natCard_map_snd_mem_comap_inl {γ : A × K} (hγ : γ ∈ Γ) :
    γ.1 ^ Nat.card (Γ.map (MonoidHom.snd A K)) ∈ Γ.comap (MonoidHom.inl A K) := by
  set m := Nat.card (Γ.map (MonoidHom.snd A K))
  have h2 : γ.2 ^ m = 1 := by
    have := congrArg Subtype.val
      (pow_card_eq_one' (x := (⟨γ.2, γ, hγ, rfl⟩ : Γ.map (MonoidHom.snd A K))))
    rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this
  have hpow : MonoidHom.inl A K (γ.1 ^ m) = γ ^ m := by
    ext <;> simp [h2]
  rw [mem_comap, hpow]
  exact pow_mem hγ m

end Subgroup

namespace TauCeti

open Subgroup

variable (G A : Type*) [Group G] [Group A] [IsMulCommutative A]

/-- The isomorphism $`G / Z(G) \simeq_{*} (G \times A) / Z(G \times A)` induced by the inclusion
$`g \mapsto (g, 1)`, for a commutative group {lean}`A`. -/
def centralQuotientInl : G ⧸ center G ≃* (G × A) ⧸ center (G × A) :=
  MulEquiv.ofBijective
    (QuotientGroup.map _ _ (MonoidHom.inl G A) fun g hg ↦ by
      rw [mem_comap, MonoidHom.inl_apply, Subgroup.center_prod, mem_prod]
      exact ⟨hg, one_mem _⟩) <| by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, Subgroup.center_prod] at hx
      exact (QuotientGroup.eq_one_iff g).2 hx.1
    · obtain ⟨⟨g, a⟩, rfl⟩ := QuotientGroup.mk_surjective x
      refine ⟨g, ?_⟩
      rw [QuotientGroup.map_mk, QuotientGroup.eq, Subgroup.center_prod, center_eq_top (G := A)]
      exact ⟨by simp, mem_top _⟩

/-- The isomorphism {lean}`centralQuotientInl G A` sends the class of {lean}`g` to the class of
$`(g, 1)`. -/
@[simp]
theorem centralQuotientInl_mk (g : G) :
    centralQuotientInl G A (g : G ⧸ center G) = ((g, 1) : G × A) :=
  (rfl)

/-- The inverse of {lean}`centralQuotientInl G A` sends the class of $`(g, a)` to the class of
{lean}`g`. -/
@[simp]
theorem centralQuotientInl_symm_mk (g : G) (a : A) :
    (centralQuotientInl G A).symm (((g, a) : G × A) : (G × A) ⧸ center (G × A)) =
      (g : G ⧸ center G) :=
  (MulEquiv.symm_apply_eq _).2 <| by
    rw [centralQuotientInl_mk, QuotientGroup.eq, Subgroup.center_prod, center_eq_top (G := A)]
    exact ⟨by simp, mem_top _⟩

end TauCeti
