/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Weight
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.Index.DvdPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Cover multiplicities

Let a group $`G` act on $`X`, let $`S` and $`A` be subgroups of $`G` and $`T \subseteq X`. The
*cover multiplicity* of a point $`t` counts the classes $`r (S \cap A)` of elements $`r \in S` with
$`r^{-1} \cdot t \in T`, a class being counted when at least one of its representatives qualifies,
and it is $`0` when there are infinitely many. Inverting representatives identifies these classes
with the right cosets $`(S \cap A) g`, $`g \in S`, with $`g \cdot t \in T`, so the cover
multiplicity is the orbit weight {name}`Subgroup.orbitWeight` of {name}`Subgroup.subgroupOf`
$`A` $`S` at $`T` and $`t` for the action of $`S` ({forward}`Subgroup.coverMultiplicity_def`),
and the whole orbit-weight API applies to it; in particular the counted cosets are
{name}`Subgroup.orbitWeightCosets` of {name}`Subgroup.subgroupOf`
$`A` $`S` at $`T` and $`t`, tested on a chosen representative by
{name}`Subgroup.mk_mem_orbitWeightCosets_iff` when $`T` is stable under $`S \cap A`. Read on left
cosets of $`A` in $`G`, it is the number of cosets $`r A` of the $`r \in S` with
$`r^{-1} \cdot t \in T` ({forward}`Subgroup.coverMultiplicity_eq_ncard_image`).

When $`T` is stable under $`S \cap A`, the condition $`r^{-1} \cdot t \in T` depends only on the
class of $`r`, so the multiplicity of $`t` counts the classes $`r (S \cap A)` with
$`t \in r \cdot T`. It is constant on $`S`-orbits ({forward}`Subgroup.coverMultiplicity_smul`), so
dividing by it normalizes the cover by the translates of $`T` pointwise: at a point $`t` of finite,
nonzero multiplicity, the sum of $`1_T(r^{-1} \cdot t) / \operatorname{mult}(r^{-1} \cdot t)` over
all classes $`r (S \cap A)` is $`1`.

When the points of $`T` in the $`S`-orbit of $`t` lie in the $`(S \cap A)`-orbit of $`t`, and there
is at least one, the multiplicity of $`t` is the relative index {name}`Subgroup.relIndex` of $`A` in
$`H`, the index of $`A \cap H` in the stabiliser $`H` of $`t` in $`S`. If it is finite (nonzero) and
every element of $`H` has a $`q`-power power in $`A`, it divides a power of $`q`, by
{name}`Subgroup.exists_index_dvd_pow_of_forall_exists_pow_pow_mem`.

For the left cosets of compact open subgroups of a topological group, finite sets $`T` with these
properties are constructed in {module -checked}`TauCeti.Topology.Algebra.Group.CoverMultiplicity`.

## Main definitions

* {forward}`Subgroup.coverMultiplicity` applied to $`S`, $`A`, $`T` and $`t`: the number of classes
  of $`r \in S` modulo $`S \cap A` with $`r^{-1} \cdot t \in T`, and $`0` if there are infinitely
  many.

## Main results

* {forward}`Subgroup.coverMultiplicity_eq_ncard_image`: the cover multiplicity counts the cosets
  $`r A` of the $`r \in S` with $`r^{-1} \cdot t \in T`;
  {forward}`Subgroup.finite_orbitWeightCosets_subgroupOf_iff` is the same comparison for finiteness.
* {forward}`Subgroup.coverMultiplicity_smul`: the cover multiplicity is constant on $`S`-orbits.
* {forward}`Subgroup.coverMultiplicity_eq_relIndex`: if the points of $`T` in the $`S`-orbit of $`t`
  lie in the $`(S \cap A)`-orbit of $`t`, and there is at least one, the cover multiplicity of $`t`
  is the relative index {name}`Subgroup.relIndex` of $`A` in $`H`, the index of $`A \cap H` in the
  stabiliser $`H` of $`t` in $`S`.
* {forward}`Subgroup.exists_coverMultiplicity_dvd_pow`: in that situation, if the multiplicity is
  finite (nonzero) and every element of $`H` has a $`q`-power power in $`A`, the multiplicity
  divides a power of $`q`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93, for the class sets of
  groups compact at infinity weighted by inverse orders of stabilisers.
* grh-lean, https://github.com/lsernau/grh-lean, file
  [src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean)
  (declarations the source's definition of the cover multiplicity and the source's lemma that the
  cover multiplicity is constant on orbits); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  definition and the description of the multiplicity as the index of a stabiliser follow the method
  of this proof.
-/

public section

open MulAction QuotientGroup

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] (S A : Subgroup G) (T : Set X)

/-- The *cover multiplicity* of a point {lean}`t`, for subgroups {lean}`S`, {lean}`A` of {lean}`G`
and a set $`T \subseteq X`: the number of classes $`r (S \cap A)` of elements $`r \in S` with
$`r^{-1} \cdot t \in T`, a class being counted when at least one of its representatives qualifies,
and $`0` if there are infinitely many. It is the orbit weight of the action of {lean}`S`, the class
$`r (S \cap A)` being recorded by the right coset $`(S \cap A) r^{-1}` of {lean}`A.subgroupOf S`.
When {lean}`T` is stable under $`S \cap A`, the condition $`r^{-1} \cdot t \in T` depends only on
the class of $`r`. -/
noncomputable def coverMultiplicity (t : X) : ℕ :=
  (A.subgroupOf S).orbitWeight T t

/-- The cover multiplicity is the orbit weight of the action of {lean}`S` relative to $`S \cap A`:
the number of right cosets $`(S \cap A) g`, $`g \in S`, with $`g \cdot t \in T`. -/
theorem coverMultiplicity_def (t : X) :
    S.coverMultiplicity A T t = (A.subgroupOf S).orbitWeight T t :=
  (rfl)

/-- Inverting representatives, $`(S \cap A) g \mapsto g^{-1} A`, embeds the right cosets of
$`S \cap A` in {lean}`S` into the left cosets of {lean}`A` in {lean}`G`, and carries the cosets
counted by the cover multiplicity onto the cosets $`r A` of the $`r \in S` with
$`r^{-1} \cdot t \in T`. -/
private theorem exists_injective_image_orbitWeightCosets_eq (t : X) :
    ∃ F : Quotient (rightRel (A.subgroupOf S)) → G ⧸ A, F.Injective ∧
      F '' (A.subgroupOf S).orbitWeightCosets T t =
        ((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T} := by
  have hrel (a b : S) :
      rightRel (A.subgroupOf S) a b ↔ (((a : G)⁻¹ : G) : G ⧸ A) = ((b : G)⁻¹ : G) := by
    rw [rightRel_apply, QuotientGroup.eq, inv_inv, mem_subgroupOf, ← inv_mem_iff]
    simp
  refine ⟨Quotient.lift (fun g : S ↦ (((g : G)⁻¹ : G) : G ⧸ A)) fun a b hab ↦ (hrel a b).1 hab,
    fun c d hcd ↦ ?_, ?_⟩
  · induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).2 hcd)
  · ext q
    simp only [Set.mem_image, mem_orbitWeightCosets, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨(g : G)⁻¹, ⟨inv_mem g.property, by rwa [inv_inv, ← Subgroup.smul_def]⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hrt⟩, rfl⟩
      exact ⟨_, ⟨⟨r⁻¹, inv_mem hr⟩, by rwa [Subgroup.mk_smul], rfl⟩, by simp⟩

/-- The cover multiplicity is the number of left cosets $`r A` of the elements $`r \in S` with
$`r^{-1} \cdot t \in T`. -/
theorem coverMultiplicity_eq_ncard_image (t : X) :
    S.coverMultiplicity A T t = (((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T}).ncard := by
  obtain ⟨F, hF, himage⟩ := exists_injective_image_orbitWeightCosets_eq S A T t
  rw [coverMultiplicity_def, orbitWeight_def, ← himage, Set.ncard_image_of_injective _ hF]

/-- Finitely many classes are counted by the cover multiplicity exactly when finitely many left
cosets $`r A` of elements $`r \in S` satisfy $`r^{-1} \cdot t \in T`. -/
theorem finite_orbitWeightCosets_subgroupOf_iff (t : X) :
    ((A.subgroupOf S).orbitWeightCosets T t).Finite ↔
      (((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T}).Finite := by
  obtain ⟨F, hF, himage⟩ := exists_injective_image_orbitWeightCosets_eq S A T t
  rw [← himage, Set.finite_image_iff hF.injOn]

variable {S A T}

/-- *The cover multiplicity is constant on {lean}`S`-orbits.* -/
@[simp]
theorem coverMultiplicity_smul {s : G} (hs : s ∈ S) (t : X) :
    S.coverMultiplicity A T (s • t) = S.coverMultiplicity A T t := by
  rw [coverMultiplicity_def, coverMultiplicity_def, ← Subgroup.mk_smul s hs, orbitWeight_smul]

/-- *The cover multiplicity as the index of a stabiliser.* If {lean}`T` meets the {lean}`S`-orbit of
{lean}`t`, and only in points of the $`(S \cap A)`-orbit of {lean}`t`, then the cover multiplicity
of {lean}`t` is the index of $`A \cap H` in the stabiliser $`H = S \cap \operatorname{Stab}(t)` of
{lean}`t` in {lean}`S`. This is {name}`Subgroup.orbitWeight_eq_relIndex` for the action of {lean}`S`
relative to $`S \cap A`, transported along {name}`MulAction.orbit_subgroupOf` and
{name}`Subgroup.relIndex_subgroupOf`. -/
theorem coverMultiplicity_eq_relIndex {t : X} (hT : (T ∩ orbit S t).Nonempty)
    (hTA : T ∩ orbit S t ⊆ orbit (S ⊓ A : Subgroup G) t) :
    S.coverMultiplicity A T t = A.relIndex (S ⊓ stabilizer G t) := by
  -- The orbit of `S ∩ A` is the orbit of `A` viewed as a subgroup of `S`.
  rw [inf_comm S A, ← orbit_subgroupOf] at hTA
  rw [coverMultiplicity_def, orbitWeight_eq_relIndex hT hTA, ← stabilizer_subgroupOf,
    ← inf_subgroupOf_left (stabilizer G t) S, relIndex_subgroupOf inf_le_left]

/-- *The cover multiplicity divides a power of {lean}`q`.* If the points of {lean}`T` in the
{lean}`S`-orbit of {lean}`t` lie in the $`(S \cap A)`-orbit of {lean}`t`, the cover multiplicity of
{lean}`t` is finite and nonzero, and every element $`g` of the stabiliser of {lean}`t` in {lean}`S`
has a power $`g^{q^n}` in {lean}`A`, then the cover multiplicity of {lean}`t` divides a power of
{lean}`q`. -/
theorem exists_coverMultiplicity_dvd_pow {t : X}
    (hTA : T ∩ orbit S t ⊆ orbit (S ⊓ A : Subgroup G) t)
    (hne : S.coverMultiplicity A T t ≠ 0) {q : ℕ}
    (hq : ∀ g ∈ S ⊓ stabilizer G t, ∃ n : ℕ, g ^ q ^ n ∈ A) :
    ∃ n : ℕ, S.coverMultiplicity A T t ∣ q ^ n := by
  -- A nonzero multiplicity counts some coset, whose representatives carry `t` into `T`.
  have hT : (T ∩ orbit S t).Nonempty := by
    rw [coverMultiplicity_def, orbitWeight_def] at hne
    obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero hne
    obtain ⟨g, hg, -⟩ := mem_orbitWeightCosets.1 hc
    exact ⟨g • t, hg, mem_orbit t g⟩
  rw [coverMultiplicity_eq_relIndex hT hTA] at hne ⊢
  have : (A.subgroupOf (S ⊓ stabilizer G t)).FiniteIndex := ⟨hne⟩
  exact (A.subgroupOf _).exists_index_dvd_pow_of_forall_exists_pow_pow_mem fun g ↦ by
    simpa [mem_subgroupOf] using hq g g.property

end Subgroup
