/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of a given stabilizer and the orbit-type pieces of an orbit space

Let a group $`G` act on $`X`, let $`S` be a $`G`-invariant subset of $`X` and let $`K` be a subgroup
of $`G`. The points of $`S` whose stabilizer is exactly $`K` form the set

$`S_K = \{x \in S \mid G_x = K\}`  ({forward}`SubMulAction.stabilizerEq` of $`S` and $`K`),

and the points of $`S` whose stabilizer is conjugate to $`K` form the orbit-type set
$`S_K = G \cdot S_K`, the points $`x \in S` with $`G_{g \cdot x} = K` for some $`g \in G`. These are
the pieces of the decomposition of $`S` by orbit types, and the images of the sets $`S_K` in the
orbit space $`X / G` are the pieces of the decomposition of $`S / G` by orbit types. For a
Hamiltonian action and $`S` a level set of the moment map over a coadjoint orbit, the strata of the
singular reduced space $`S / G` are built from these pieces.

Since $`G_{g \cdot x} = g G_x g^{-1}`, a translate $`g \cdot x` of a point of $`S_K` lies in $`S_K`
exactly when $`g` lies in the normalizer $`N(K)` of $`K`
({name}`MulAction.stabilizer_smul_eq_iff_mem_normalizer`). So $`N(K)` acts on $`S_K`, and the
elements of $`G` carrying a point of $`S_K` into $`S_K` all lie in $`N(K)`
({forward}`SubMulAction.mem_normalizer_of_smul_mem_stabilizerEq`). Hence the map

$`S_K / N(K) \to X / G`

sending an $`N(K)`-orbit to its $`G`-orbit is injective
({forward}`SubMulAction.orbitRelQuotientMap_stabilizerEq_injective`), and its image is the image of
$`S_K`: the orbits through $`S` of orbit type $`(K)`
({forward}`SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`). The stabilizer in $`N(K)`
of a point of $`S_K` is $`K` itself ({forward}`SubMulAction.stabilizer_stabilizerEq`), so the Weyl
group $`N(K) / K` acts freely on $`S_K`. This is the description of the orbit-type pieces of
$`S / G` through which the strata of singular reduced spaces are reduced spaces of free actions.

When $`G` is a Lie group acting properly, the map $`S_K / N(K) \to X / G` is moreover a topological
embedding ({module -checked}`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType`).

## Main definitions

* {forward}`SubMulAction.stabilizerEq` of $`S` and $`K`: the points of $`S` with stabilizer $`K`,
  invariant under the normalizer of $`K`.

## Main results

* {forward}`SubMulAction.orbitRelQuotientMap_stabilizerEq_injective`: two points of $`S_K` in the
  same $`G`-orbit lie in the same $`N(K)`-orbit.
* {forward}`SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`: the orbits of
  $`S_K / N(K)` are the orbits through the orbit-type set $`S_K`.
* {forward}`SubMulAction.stabilizer_stabilizerEq`: the stabilizer in $`N(K)` of a point of $`S_K` is
  $`K`.

## References

* E. Lerman and R. Sjamaar, _Stratified symplectic spaces and reduction_, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
* G. E. Bredon, _Introduction to Compact Transformation Groups_, Academic Press, 1972, Chapter II.
-/

public section

open MulAction

namespace SubMulAction

variable {G X : Type*} [Group G] [MulAction G X] (S : SubMulAction G X) (K : Subgroup G)

/-- *The points of {lean}`S` with stabilizer {lean}`K`.* For a {lean}`G`-invariant subset {lean}`S`
and a subgroup {lean}`K`, the points of {lean}`S` whose stabilizer in {lean}`G` is exactly
{lean}`K`. This set is invariant under the normalizer of {lean}`K`. -/
def stabilizerEq : SubMulAction (Subgroup.normalizer (K : Set G)) X where
  carrier := {x | x ∈ S ∧ stabilizer G x = K}
  smul_mem' n _ hx :=
    ⟨S.smul_mem (n : G) hx.1, (stabilizer_smul_eq_iff_mem_normalizer hx.2).2 n.property⟩

variable {S K}

@[simp]
theorem mem_stabilizerEq {x : X} : x ∈ S.stabilizerEq K ↔ x ∈ S ∧ stabilizer G x = K :=
  Iff.rfl

/-- *Only the normalizer moves points of $`S_K` into $`S_K`.* If {lean}`x` and $`g \cdot x` both
have stabilizer {lean}`K`, then {lean}`g` normalizes {lean}`K`. -/
theorem mem_normalizer_of_smul_mem_stabilizerEq {g : G} {x : X} (hx : x ∈ S.stabilizerEq K)
    (hgx : g • x ∈ S.stabilizerEq K) : g ∈ Subgroup.normalizer (K : Set G) :=
  (stabilizer_smul_eq_iff_mem_normalizer hx.2).1 hgx.2

variable (S K)

/-- *The stabilizer in the normalizer.* The stabilizer in $`N(K)` of a point with stabilizer
{lean}`K` is {lean}`K`, viewed as a subgroup of $`N(K)`. So the Weyl group $`N(K) / K` acts freely
on $`S_K`. -/
theorem stabilizer_stabilizerEq (x : S.stabilizerEq K) :
    stabilizer (Subgroup.normalizer (K : Set G)) x =
      K.subgroupOf (Subgroup.normalizer (K : Set G)) := by
  rw [SubMulAction.stabilizer_eq_subgroupOf, x.property.2]

/-- *Orbits of $`S_K` under the normalizer.* Two points with stabilizer {lean}`K` lying in the same
{lean}`G`-orbit lie in the same $`N(K)`-orbit, so the map $`S_K / N(K) \to X / G` is injective. -/
theorem orbitRelQuotientMap_stabilizerEq_injective :
    Function.Injective (S.stabilizerEq K).orbitRelQuotientMap :=
  (S.stabilizerEq K).orbitRelQuotientMap_injective fun _ _ hx hgx ↦
    mem_normalizer_of_smul_mem_stabilizerEq hx hgx

/-- *The orbit-type piece of the orbit space.* A point of {lean}`X` lies over the image of
$`S_K / N(K)` in $`X / G` exactly when it lies in {lean}`S` and its stabilizer is conjugate to
{lean}`K`, that is, when it lies in the orbit-type set $`S_K = G \cdot S_K`. -/
theorem preimage_range_orbitRelQuotientMap_stabilizerEq :
    Quotient.mk (orbitRel G X) ⁻¹' Set.range (S.stabilizerEq K).orbitRelQuotientMap =
      {x | x ∈ S ∧ ∃ g : G, stabilizer G (g • x) = K} := by
  ext x
  simp only [range_orbitRelQuotientMap, Set.mem_preimage, Set.mem_image, SetLike.mem_coe,
    mem_stabilizerEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hyS, hyK⟩, hyx⟩
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hyx))
    exact ⟨by simpa using S.smul_mem g⁻¹ hyS, g, hyK⟩
  · rintro ⟨hxS, g, hg⟩
    exact ⟨g • x, ⟨S.smul_mem g hxS, hg⟩, Quotient.sound (orbitRel_apply.mpr (mem_orbit x g))⟩

end SubMulAction
