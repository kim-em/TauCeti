/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Group.Subgroup.Inflate
public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted-norm descent for inflated semidirect-product functions

Let $`K \le G` be a subgroup stable under an endomorphism $`\sigma` of $`G`, let $`Q` act on $`N`
via a monoid homomorphism $`\varphi` from $`Q` to {name}`MulAut` $`N`, and let a monoid homomorphism
$`\operatorname{red}` from $`K` to $`N` intertwine $`\sigma` with $`\varphi \tau` for a fixed
$`\tau : Q`.

On elements of $`K`, the $`m`-th power of
$`\operatorname{inl}(\operatorname{red}(a)) \cdot \operatorname{inr}(\tau)` in
$`N \rtimes[\varphi] Q` computes the reduction of the $`m`-th twisted norm
$`\operatorname{twistedNorm}_{\sigma}(m, a)`. Consequently, when
$`S : N \rtimes[\varphi] Q \to \alpha` is $`N`-conjugation-invariant, inflating
$`x \mapsto S(\operatorname{inl}(x) \cdot \operatorname{inr}(\tau))` via
{name}`Subgroup.inflateSubgroup` is invariant under twisted conjugation
$`\delta \mapsto k^{-1} \delta \sigma(k)` by $`k \in K`; when $`S` descends over the coset of
$`\tau` to $`X` on $`N^{\tau}` ({name}`MonoidHom.DescendsOnCoset`), the inflated function matches
the inflated descent on elements whose $`\operatorname{orderOf}(\tau)`-th twisted norm agrees with
the base-changed element.

## Main results

* {forward}`TauCeti.inl_red_mul_inr_pow_eq_twistedNorm`,
  {forward}`TauCeti.inl_red_mul_inr_pow_orderOf`: powers in $`N \rtimes[\varphi] Q` compute
  reductions of twisted norms.
* {forward}`TauCeti.inflateSubgroup_twistedConj`: twisted-conjugation invariance for
  $`N`-conjugation-invariant functions on $`N \rtimes[\varphi] Q`.
* {forward}`TauCeti.inflateSubgroup_eq_of_descendsOnCoset`,
  {forward}`TauCeti.inflateSubgroup_eq_inflateSubgroup_of_descendsOnCoset`: pointwise matching of
  inflated functions under coset descent.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/GaloisRep/BaseChange/ShintaniLift.lean][ShintaniLift] (the source's definition of the
inflated conjugation function, the source's lemma relating powers of reduced elements to reductions
of twisted norms, the source's matching-pair lemma for the inflated conjugation function),
generalized from $`\operatorname{GL}_n` over local fields to arbitrary groups and equivariant
reductions.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ShintaniLift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/ShintaniLift.lean
-/

public section

open SemidirectProduct

namespace TauCeti

variable {G N Q α : Type*} [Group G] [Group N] [Group Q] {σ : G →* G} {K : Subgroup G}
  {φ : Q →* MulAut N} {τ : Q} {red : K →* N}
  (hK : ∀ g ∈ K, σ g ∈ K) (hred : ∀ k : K, red ⟨σ k, hK k k.property⟩ = φ τ (red k))

include hred in
/-- In $`N \rtimes[\varphi] Q`, the {lean}`m`-th power of {lean}`inl (red ⟨a, ha⟩) * inr τ` computes
the reduction of {lean}`σ.twistedNorm m a` over $`\tau^m`. -/
theorem inl_red_mul_inr_pow_eq_twistedNorm {a : G} (ha : a ∈ K) (m : ℕ) :
    (inl (red ⟨a, ha⟩) * inr τ : N ⋊[φ] Q) ^ m =
      inl (red ⟨σ.twistedNorm m a, σ.twistedNorm_mem hK ha m⟩) * inr (τ ^ m) := by
  rw [inl_mul_inr_pow]
  congr 2
  let σK : K →* K := (σ.domRestrict K).codRestrict K fun k ↦ hK k k.property
  have hsub : K.subtype (σK.twistedNorm m ⟨a, ha⟩) = σ.twistedNorm m a :=
    K.subtype.map_twistedNorm (fun _ ↦ rfl) m ⟨a, ha⟩
  rw [← red.map_twistedNorm (τ := σK) (τ' := (φ τ).toMonoidHom) hred m ⟨a, ha⟩]
  congr 1
  exact Subtype.ext hsub

include hred in
/-- At exponent {lean}`orderOf τ`, {lean}`(inl (red ⟨a, ha⟩) * inr τ) ^ orderOf τ` equals
$`\operatorname{inl}(\operatorname{red}(\operatorname{twistedNorm}_{\sigma}(\operatorname{orderOf}(\tau), a)))`.
-/
theorem inl_red_mul_inr_pow_orderOf {a : G} (ha : a ∈ K) :
    (inl (red ⟨a, ha⟩) * inr τ : N ⋊[φ] Q) ^ orderOf τ =
      inl (red ⟨σ.twistedNorm (orderOf τ) a, σ.twistedNorm_mem hK ha (orderOf τ)⟩) := by
  rw [inl_red_mul_inr_pow_eq_twistedNorm hK hred ha, pow_orderOf_eq_one, map_one, mul_one]

include hred in
/-- Inflating the {lean}`τ`-coset restriction of an {lean}`N`-conjugation-invariant function
$`S : N \rtimes[\varphi] Q \to \alpha` yields a function invariant under twisted conjugation
$`\delta \mapsto k^{-1} \delta \sigma(k)` by $`k \in K`. -/
theorem inflateSubgroup_twistedConj [Zero α] {S : N ⋊[φ] Q → α}
    (hS : ∀ (x : N ⋊[φ] Q) (y : N), S ((inl y)⁻¹ * x * inl y) = S x) {k : G} (hk : k ∈ K) (δ : G) :
    K.inflateSubgroup red (fun x ↦ S (inl x * inr τ)) (k⁻¹ * δ * σ k) =
      K.inflateSubgroup red (fun x ↦ S (inl x * inr τ)) δ := by
  have hσk : σ k ∈ K := hK k hk
  by_cases hδ : δ ∈ K
  · have hconj : k⁻¹ * δ * σ k ∈ K := mul_mem (mul_mem (inv_mem hk) hδ) hσk
    rw [Subgroup.inflateSubgroup_of_mem hconj, Subgroup.inflateSubgroup_of_mem hδ]
    have hmul : (⟨k⁻¹ * δ * σ k, hconj⟩ : K) =
        (⟨k, hk⟩ : K)⁻¹ * ⟨δ, hδ⟩ * ⟨σ k, hσk⟩ := rfl
    rw [hmul, red.map_mul, red.map_mul, red.map_inv, hred ⟨k, hk⟩]
    have hsem : ((inl (red ⟨k, hk⟩))⁻¹ * (inl (red ⟨δ, hδ⟩) * inr τ) * inl (red ⟨k, hk⟩) :
        N ⋊[φ] Q) = inl ((red ⟨k, hk⟩)⁻¹ * red ⟨δ, hδ⟩ * φ τ (red ⟨k, hk⟩)) * inr τ := by
      have h1 := inl_mul_inl_mul_inr_mul_inv (φ := φ) (red ⟨k, hk⟩)⁻¹ (red ⟨δ, hδ⟩) τ
      simpa [inv_inv, map_inv] using h1
    rw [← hsem]
    exact hS (inl (red ⟨δ, hδ⟩) * inr τ) (red ⟨k, hk⟩)
  · have hnot : k⁻¹ * δ * σ k ∉ K := fun h ↦
      hδ ((mul_mem_cancel_left (inv_mem hk)).mp ((mul_mem_cancel_right hσk).mp h))
    rw [Subgroup.inflateSubgroup_of_notMem hnot, Subgroup.inflateSubgroup_of_notMem hδ]

include hred in
/-- If $`S : N \rtimes[\varphi] Q \to \alpha` descends to {lean}`X` on $`N^{\tau}`, then on
$`a \in K` whose {lean}`orderOf τ`-th twisted norm equals {lean}`g` with
$`\operatorname{red}(g) \in N^{\tau}`, the inflated function agrees with
$`X(\operatorname{red}(g))`. -/
theorem inflateSubgroup_eq_of_descendsOnCoset [Zero α] {S : N ⋊[φ] Q → α}
    {X : fixedSubgroup (φ τ).toMonoidHom → α} (hdesc : φ.DescendsOnCoset τ S X)
    {a g : G} (ha : a ∈ K) (hnorm : σ.twistedNorm (orderOf τ) a = g)
    (hfix : red ⟨g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩ ∈
      fixedSubgroup (φ τ).toMonoidHom) :
    K.inflateSubgroup red (fun x ↦ S (inl x * inr τ)) a =
      X ⟨red ⟨g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩, hfix⟩ := by
  rw [Subgroup.inflateSubgroup_of_mem ha]
  refine (MonoidHom.descendsOnCoset_iff_forall.mp hdesc) (inl (red ⟨a, ha⟩) * inr τ) _ (by simp) ?_
  simpa [hnorm] using inl_red_mul_inr_pow_orderOf hK hred ha

include hred in
/-- Pointwise matching of inflated functions across a homomorphism {lean}`bc : G' →* G` compatible
with reductions {lean}`red' : H →* N₀` and
{lean}`emb : N₀ →* fixedSubgroup (φ τ).toMonoidHom` (into $`N^\tau`) when
$`a \in K \leftrightarrow g \in H` and {lean}`σ.twistedNorm (orderOf τ) a = bc g`. -/
theorem inflateSubgroup_eq_inflateSubgroup_of_descendsOnCoset [Zero α] {G' N₀ : Type*} [Group G']
    [Group N₀] {H : Subgroup G'} {bc : G' →* G} {red' : H →* N₀}
    {emb : N₀ →* fixedSubgroup (φ τ).toMonoidHom}
    (hbc : ∀ h : H, bc h ∈ K)
    (hemb : ∀ h : H, red ⟨bc h, hbc h⟩ = (emb (red' h) : N))
    {S : N ⋊[φ] Q → α} {X : fixedSubgroup (φ τ).toMonoidHom → α}
    (hdesc : φ.DescendsOnCoset τ S X) {g : G'} {a : G}
    (hmem : a ∈ K ↔ g ∈ H) (hnorm : σ.twistedNorm (orderOf τ) a = bc g) :
    K.inflateSubgroup red (fun x ↦ S (inl x * inr τ)) a =
      H.inflateSubgroup red' (fun y ↦ X (emb y)) g := by
  by_cases ha : a ∈ K
  · have hg : g ∈ H := hmem.mp ha
    have hfix : red ⟨bc g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩ ∈
        fixedSubgroup (φ τ).toMonoidHom := by
      rw [hemb ⟨g, hg⟩]; exact (emb (red' ⟨g, hg⟩)).property
    rw [inflateSubgroup_eq_of_descendsOnCoset hK hred hdesc ha hnorm hfix,
      Subgroup.inflateSubgroup_of_mem hg]
    exact congrArg X (Subtype.ext (hemb ⟨g, hg⟩))
  · rw [Subgroup.inflateSubgroup_of_notMem ha, Subgroup.inflateSubgroup_of_notMem (hmem.not.mp ha)]

end TauCeti
