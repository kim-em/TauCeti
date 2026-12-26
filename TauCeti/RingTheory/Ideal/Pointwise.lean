/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals under pointwise group actions

A group acting on a ring by ring automorphisms permutes its maximal ideals: the translate
$`g \cdot I` is the preimage of $`I` under the ring automorphism $`g^{-1}`. This is the
maximal-ideal companion of Mathlib's {name}`Ideal.IsPrime.smul`. In a commutative semiring, distinct
ideals in the orbit of a maximal ideal are therefore pairwise coprime. For an $`A`-linear action on
$`S`, any extended ideal {name}`Ideal.map` of $`I` along {name}`algebraMap` from $`A` to $`S` and
any ideal stabilized by $`g` map into themselves under {name}`MulSemiringAction.toAlgHom` applied to
$`A`, $`S` and $`g`. Contracting an ideal along {name}`algebraMap` from $`A` to $`B` intertwines the
pointwise actions of automorphisms of $`A` and $`B` that {name}`algebraMap` from $`A` to $`B`
intertwines.

## Main results

* {forward}`Ideal.IsMaximal.smul`: the translate of a maximal ideal is maximal.
* {forward}`Ideal.pairwise_isCoprime_orbit_of_isMaximal`: distinct ideals in the orbit of a maximal
  ideal are pairwise coprime.
* {forward}`Ideal.map_le_comap_toAlgHom`: an extended ideal from $`A` is mapped into itself by any
  $`A`-linear action element.
* {forward}`Ideal.le_comap_toAlgHom_of_mem_stabilizer`: an element of the stabilizer
  {name}`MulAction.stabilizer` of $`I` in $`G` maps $`I` into itself via
  {name}`MulSemiringAction.toAlgHom`.
* {forward}`Ideal.under_smul_eq_smul_under`: if
  $`\operatorname{algebraMap}_{A,B}(\sigma \cdot a) = \delta \cdot \operatorname{algebraMap}_{A,B}(a)`
  for all $`a`, then
  $`\operatorname{under}(A, \delta \cdot Q) = \sigma \cdot \operatorname{under}(A, Q)`.
* {forward}`Ideal.orbit_inertia_stabilizer`: for any $`G`-action, the orbits of the inertia subgroup
  of the stabilizer {name}`MulAction.stabilizer` of $`Q` in $`G` coincide with the orbits of the
  inertia subgroup {name}`Ideal.inertia` of $`Q` in $`G`.
-/

public section

open scoped Pointwise

namespace Ideal

section Semiring

variable {M R : Type*} [Group M] [Semiring R] [MulSemiringAction M R]

/-- *Translates of maximal ideals are maximal.* The translate $`g \cdot I` is the preimage of
{lean}`I` under a ring automorphism, so it is maximal whenever {lean}`I` is. -/
instance IsMaximal.smul {I : Ideal R} [I.IsMaximal] (g : M) : (g • I).IsMaximal := by
  rw [I.pointwise_smul_eq_comap]
  infer_instance

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Distinct ideals in the orbit of a maximal ideal under a group action by ring automorphisms
are pairwise coprime. -/
theorem pairwise_isCoprime_orbit_of_isMaximal (I : Ideal R) [I.IsMaximal] (G : Type*) [Group G]
    [MulSemiringAction G R] :
    (MulAction.orbit G I).Pairwise IsCoprime := by
  rintro P hP Q hQ hne
  obtain ⟨g₁, rfl⟩ := MulAction.mem_orbit_iff.mp hP
  obtain ⟨g₂, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
  exact isCoprime_of_isMaximal hne

end CommSemiring

/-- Extending an ideal of {lean}`A` to {lean}`S` gives an ideal mapped into itself by any
{lean}`A`-linear action of {lean}`G`. -/
theorem map_le_comap_toAlgHom {A S G : Type*} [CommSemiring A] [Semiring S] [Algebra A S]
    [Monoid G] [MulSemiringAction G S] [SMulCommClass G A S] (I : Ideal A) (g : G) :
    I.map (algebraMap A S) ≤ (I.map (algebraMap A S)).comap (MulSemiringAction.toAlgHom A S g) :=
  map_le_iff_le_comap.mpr fun a ha ↦
    mem_comap.mpr (mem_comap.mpr
      (((MulSemiringAction.toAlgHom A S g).commutes a).symm ▸
        mem_map_of_mem (algebraMap A S) ha))

/-- An element of {lean}`MulAction.stabilizer G I` maps {lean}`I` into itself via
{name}`MulSemiringAction.toAlgHom`. -/
theorem le_comap_toAlgHom_of_mem_stabilizer {A S G : Type*} [CommSemiring A] [Semiring S]
    [Algebra A S] [Group G] [MulSemiringAction G S] [SMulCommClass G A S] (I : Ideal S) {g : G}
    (hg : g ∈ MulAction.stabilizer G I) :
    I ≤ I.comap (MulSemiringAction.toAlgHom A S g) := by
  have hg' : g • I = I := MulAction.mem_stabilizer_iff.mp hg
  intro s hs
  rw [mem_comap, RingHom.coe_coe, MulSemiringAction.toAlgHom_apply, ← hg']
  exact smul_mem_pointwise_smul g s I hs

/-- *Contraction intertwines pointwise actions.* If {lean}`σ` acting on {lean}`A` and {lean}`δ`
acting on {lean}`B` are intertwined by {lean}`algebraMap A B`, then the contraction of
$`\delta \cdot Q` to {lean}`A` is {lean}`σ` applied to the contraction of {lean}`Q`. Unlike
{name}`Ideal.smul_under`, the groups acting on {lean}`A` and on {lean}`B` may differ. -/
theorem under_smul_eq_smul_under {A B G H : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    [Group G] [Group H] [MulSemiringAction G A] [MulSemiringAction H B] {σ : G} {δ : H}
    (h : ∀ a : A, algebraMap A B (σ • a) = δ • algebraMap A B a) (Q : Ideal B) :
    (δ • Q).under A = σ • Q.under A := by
  ext y
  rw [mem_pointwise_smul_iff_inv_smul_mem, mem_under, mem_under, ← smul_inv_smul σ y, h,
    inv_smul_smul, smul_mem_pointwise_smul_iff]

/-- For any action of {lean}`G` on {lean}`X`, the orbits of the inertia subgroup of the stabilizer
of {lean}`Q` coincide with the orbits of {lean}`Q.inertia G`, because
{lean}`Q.inertia G ≤ MulAction.stabilizer G Q`. -/
theorem orbit_inertia_stabilizer {G R X : Type*} [Group G] [Ring R] [MulSemiringAction G R]
    [MulAction G X] (Q : Ideal R) (x : X) :
    MulAction.orbit (Q.inertia (MulAction.stabilizer G Q)) x = MulAction.orbit (Q.inertia G) x := by
  ext y
  simp only [MulAction.mem_orbit_iff, Subgroup.smul_def]
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩
    exact ⟨⟨d.val, Ideal.coe_mem_inertia.mpr hd⟩, rfl⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨⟨⟨g, Q.inertia_le_stabilizer hg⟩, Ideal.coe_mem_inertia.mp hg⟩, rfl⟩

end Ideal
