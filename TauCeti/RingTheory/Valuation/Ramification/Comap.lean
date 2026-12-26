/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.Ramification.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of decomposition and inertia groups along ring isomorphisms

Let $`c \colon L' \simeq_{+*} L` be a ring isomorphism of fields, $`A` a valuation subring of $`L`,
and $`A'`, the preimage of $`A` under $`c` (via {name}`ValuationSubring.comap`), its pullback to
$`L'`. Restricting $`c` via {name}`RingEquiv.restrict` gives a ring isomorphism $`A' \simeq_{+*} A`.
For a homomorphism $`\varphi` from the group of $`K'`-algebra automorphisms of $`L'` to the group of
$`K`-algebra automorphisms of $`L` intertwining $`c` ($`\varphi(g)(c(x)) = c(g(x))`), $`\varphi`
pulls back the decomposition and inertia groups of $`A` to those of $`A'`, induces an injective
equivariant map on decomposition groups, and preserves the $`q`-power Frobenius condition on residue
fields.

## Main definitions and results

* {forward}`ValuationSubring.mem_decompositionSubgroup_comap_iff`,
  {forward}`ValuationSubring.comap_decompositionSubgroup`: pullback of decomposition groups along
  $`\varphi`.
* {forward}`ValuationSubring.decompositionSubgroupComap`
  ({forward}`ValuationSubring.coe_decompositionSubgroupComap`,
  {forward}`ValuationSubring.decompositionSubgroupComap_injective`): the induced injective
  homomorphism from the decomposition group ({name}`ValuationSubring.decompositionSubgroup`) over
  $`K'` of the pullback of $`A` along $`c` to the decomposition group over $`K` of $`A`.
* {forward}`ValuationSubring.restrict_smul`,
  {forward}`ValuationSubring.residueField_mapEquiv_restrict_smul`: equivariance of the restricted
  ring isomorphism $`A' \simeq_{+*} A` and its induced residue-field isomorphism.
* {forward}`ValuationSubring.residue_smul_decompositionSubgroupComap_eq_pow_iff`: compatibility with
  the $`q`-power Frobenius action on residue fields.
* {forward}`ValuationSubring.decompositionSubgroupComap_mem_inertiaSubgroup_iff`,
  {forward}`ValuationSubring.comap_map_inertiaSubgroup`: pullback of inertia subgroups, inside
  decomposition groups and in the ambient Galois groups.

## Attribution

Adapted from the source's lemma characterizing membership in the decomposition group, the source's
lemma on pulling back inertia-group membership, and the source's induced map on decomposition groups
in
[src/Lib/GaloisRep/Main/LocalConditions.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/Main/LocalConditions.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grh-commit], Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh-commit]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
-/

public section

namespace ValuationSubring

section Decomposition

open IsLocalRing

variable {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
  [Algebra K L] [Algebra K' L'] (A : ValuationSubring L) (c : L' ≃+* L)

/-- If {lean}`∀ x : L', h (c x) = c (g x)` for all $`x`, then {lean}`h` lies in the decomposition
group of {lean}`A` iff {lean}`g` lies in the decomposition group of {lean}`A.comap (c : L' →+* L)`.
-/
theorem mem_decompositionSubgroup_comap_iff {g : L' ≃ₐ[K'] L'} {h : L ≃ₐ[K] L}
    (hgh : ∀ x : L', h (c x) = c (g x)) :
    h ∈ A.decompositionSubgroup K ↔ g ∈ (A.comap (c : L' →+* L)).decompositionSubgroup K' := by
  rw [mem_decompositionSubgroup_iff, mem_decompositionSubgroup_iff, c.surjective.forall]
  simp only [hgh, mem_comap, RingHom.coe_coe]

variable (φ : (L' ≃ₐ[K'] L') →* (L ≃ₐ[K] L))
  (hφ : ∀ (g : L' ≃ₐ[K'] L') (x : L'), φ g (c x) = c (g x))

include hφ in
/-- The preimage of {lean}`A.decompositionSubgroup K` under {lean}`φ` is the pullback decomposition
group. -/
theorem comap_decompositionSubgroup :
    (A.decompositionSubgroup K).comap φ = (A.comap (c : L' →+* L)).decompositionSubgroup K' :=
  Subgroup.ext fun g ↦ A.mem_decompositionSubgroup_comap_iff c (hφ g)

/-- The induced homomorphism between decomposition groups. -/
def decompositionSubgroupComap :
    (A.comap (c : L' →+* L)).decompositionSubgroup K' →* A.decompositionSubgroup K :=
  (φ.comp ((A.comap (c : L' →+* L)).decompositionSubgroup K').subtype).codRestrict
    (A.decompositionSubgroup K) fun g ↦
      (A.mem_decompositionSubgroup_comap_iff c (hφ g.val)).mpr g.property

@[simp] theorem coe_decompositionSubgroupComap
    (g : (A.comap (c : L' →+* L)).decompositionSubgroup K') :
    ((A.decompositionSubgroupComap c φ hφ g : A.decompositionSubgroup K) : L ≃ₐ[K] L) =
      φ g.val := by rfl

/-- {name}`decompositionSubgroupComap` is injective, because {lean}`c` is injective. -/
theorem decompositionSubgroupComap_injective :
    Function.Injective (A.decompositionSubgroupComap c φ hφ) := fun g₁ g₂ h ↦ by
  refine Subtype.ext (AlgEquiv.ext fun x ↦ c.injective ?_)
  rw [← hφ g₁.val x, ← hφ g₂.val x]
  exact congrArg (fun τ : A.decompositionSubgroup K ↦ (τ : L ≃ₐ[K] L) (c x)) h

/-- The restricted isomorphism {lean}`A.comap (c : L' →+* L) ≃+* A` intertwines the
decomposition-group actions. -/
theorem restrict_smul (g : (A.comap (c : L' →+* L)).decompositionSubgroup K')
    (x : A.comap (c : L' →+* L)) :
    c.restrict (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap) (g • x) =
      A.decompositionSubgroupComap c φ hφ g •
        c.restrict (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap) x :=
  Subtype.ext <| by
    simp only [coe_decompositionSubgroup_smul, coe_decompositionSubgroupComap,
      c.restrict_apply_coe (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap), hφ]

/-- The induced residue-field isomorphism intertwines the decomposition-group actions. -/
theorem residueField_mapEquiv_restrict_smul
    (g : (A.comap (c : L' →+* L)).decompositionSubgroup K')
    (r : ResidueField (A.comap (c : L' →+* L))) :
    ResidueField.mapEquiv (c.restrict (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap)) (g • r) =
      A.decompositionSubgroupComap c φ hφ g •
        ResidueField.mapEquiv (c.restrict (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap)) r := by
  obtain ⟨x, rfl⟩ := residue_surjective r
  simp only [← ResidueField.residue_smul, ResidueField.mapEquiv_apply, ResidueField.map_residue,
    RingHom.coe_coe, A.restrict_smul c φ hφ g x]

/-- {name}`decompositionSubgroupComap` acts as $`r \mapsto r^q` on {lean}`ResidueField A` iff
{lean}`g` does on $`A'`. -/
theorem residue_smul_decompositionSubgroupComap_eq_pow_iff
    (g : (A.comap (c : L' →+* L)).decompositionSubgroup K') (q : ℕ) :
    (∀ r : ResidueField A, A.decompositionSubgroupComap c φ hφ g • r = r ^ q) ↔
      ∀ r : ResidueField (A.comap (c : L' →+* L)), g • r = r ^ q := by
  let e := ResidueField.mapEquiv (c.restrict (A.comap (c : L' →+* L)) A (fun _ ↦ mem_comap))
  rw [e.surjective.forall]
  refine forall_congr' fun r ↦ ?_
  rw [← A.residueField_mapEquiv_restrict_smul c φ hφ g r, ← map_pow]
  exact e.injective.eq_iff

/-- {name}`decompositionSubgroupComap` maps {lean}`g` into {lean}`A.inertiaSubgroup K` iff {lean}`g`
is inertial. -/
theorem decompositionSubgroupComap_mem_inertiaSubgroup_iff
    (g : (A.comap (c : L' →+* L)).decompositionSubgroup K') :
    A.decompositionSubgroupComap c φ hφ g ∈ A.inertiaSubgroup K ↔
      g ∈ (A.comap (c : L' →+* L)).inertiaSubgroup K' := by
  simpa only [mem_inertiaSubgroup_iff, ResidueField.residue_smul, pow_one,
    residue_surjective.forall] using
      A.residue_smul_decompositionSubgroupComap_eq_pow_iff c φ hφ g 1

include hφ in
/-- In the ambient Galois groups, the preimage under {lean}`φ` of the inertia group of {lean}`A` is
the inertia group of {lean}`A.comap (c : L' →+* L)`. -/
theorem comap_map_inertiaSubgroup :
    ((A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype).comap φ =
      ((A.comap (c : L' →+* L)).inertiaSubgroup K').map
        ((A.comap (c : L' →+* L)).decompositionSubgroup K').subtype := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_map, Subgroup.coe_subtype]
  refine ⟨?_, fun ⟨⟨g', hg⟩, hgI, hg'⟩ ↦ ?_⟩
  · rintro ⟨⟨τ, hτ⟩, hτI, hτg⟩
    have hg := (A.mem_decompositionSubgroup_comap_iff c (hφ g)).mp (by rw [← hτg]; exact hτ)
    refine ⟨⟨g, hg⟩, (A.decompositionSubgroupComap_mem_inertiaSubgroup_iff c φ hφ ⟨g, hg⟩).mp ?_,
      rfl⟩
    have hEq : A.decompositionSubgroupComap c φ hφ ⟨g, hg⟩ = ⟨τ, hτ⟩ :=
      Subtype.ext (by rw [coe_decompositionSubgroupComap, hτg])
    exact hEq ▸ hτI
  · subst hg'
    exact ⟨A.decompositionSubgroupComap c φ hφ ⟨g', hg⟩,
      (A.decompositionSubgroupComap_mem_inertiaSubgroup_iff c φ hφ ⟨g', hg⟩).mpr hgI,
      A.coe_decompositionSubgroupComap c φ hφ ⟨g', hg⟩⟩

end Decomposition

end ValuationSubring
