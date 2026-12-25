/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating parabolic subgroups of a Tits system

For a Tits system $`(B, N)` in a group $`G`, an element $`g` that conjugates $`B` into a subgroup
$`P \supseteq B` already lies in $`P`. Consequently, for subgroups $`P, Q \supseteq B`, the
conjugate $`g P g^{-1}` lies in $`Q` exactly when $`P \le Q` and $`g \in Q`, and $`g P g^{-1} = Q`
exactly when $`P = Q` and $`g \in P`. Since every subgroup containing $`B` is a standard parabolic
({name}`TauCeti.TitsSystem.standardParabolic_eq_of_subgroupB_le`), this says for subsets $`J, J'` of
the simple reflections that $`g P_J g^{-1} \subseteq P_{J'}` holds exactly when $`J \subseteq J'`
and $`g \in P_{J'}`. In particular two conjugate standard parabolics are equal, with the conjugating
element in the parabolic.

Conjugates are written in Mathlib's convention {name}`MulAut.conj` $`g` acting on $`H` by the
pointwise action for $`g H g^{-1}`.

The key step, {forward}`TauCeti.TitsSystem.mem_of_conj_subgroupB_le`, is proved by induction on the
length of the Weyl element $`w` with $`g \in B w B`. Writing $`w = s w'` with $`s` simple and $`w'`
shorter, the cell $`B w B \cdot B w^{-1} B` lies in $`P` and contains
$`B s B \cdot B s B \supseteq B s B`, so $`B s B \subseteq P`. Peeling off a factor from $`B s B`
leaves an element of $`B w' B` that still conjugates $`B` into $`P`.

These are statements about an arbitrary Tits system, with no topology, field or finiteness.

## Main declarations

* {forward}`TauCeti.TitsSystem.mem_of_conj_subgroupB_le`: if $`g B g^{-1} \subseteq P` for a
  subgroup $`P \supseteq B`, then $`g \in P`;
  {forward}`TauCeti.TitsSystem.conj_smul_subgroupB_le_iff` is the iff form.
* {forward}`TauCeti.TitsSystem.conj_smul_le_iff_of_subgroupB_le`: for $`P, Q \supseteq B`,
  $`g P g^{-1} \le Q` iff $`P \le Q` and $`g \in Q`.
* {forward}`TauCeti.TitsSystem.conj_smul_eq_iff_of_subgroupB_le`: for $`P, Q \supseteq B`,
  $`g P g^{-1} = Q` iff $`P = Q` and $`g \in P`.
* {forward}`TauCeti.TitsSystem.conj_smul_standardParabolic_le_iff`: $`g P_J g^{-1} \le P_{J'}` iff
  $`J \subseteq J'` and $`g \in P_{J'}`, with the elementwise form
  {forward (full := TauCeti.TitsSystem.conj_standardParabolic_le_iff)}`conj_standardParabolic_le_iff`.
* {forward}`TauCeti.TitsSystem.conj_standardParabolic_eq_iff`: $`g P_J g^{-1} = P_{J'}` iff
  $`J = J'` and $`g \in P_J`.
* Simp-normal companions such as
  {forward}`TauCeti.TitsSystem.conj_smul_subgroupB_le_standardParabolic_iff` for the cases where
  $`B` itself (that is, $`P_\emptyset`) appears.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Chapter IV, §2, nos. 5--6.
* A. Borel and J. Tits, _Groupes réductifs_, Publ. Math. IHÉS 27 (1965), Corollaire 5.18.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

/-- If $`g B g^{-1} \subseteq P` for a subgroup $`P \supseteq B` and $`g \in B (s w) B` with
{lean}`s` simple and $`\ell(w) \le \ell(s w)`, then $`B s B \subseteq P`. -/
private theorem bruhatCell_subset_of_conj_subgroupB_le {P : Subgroup G}
    (hB : T.subgroupB ≤ P) {s w : T.WeylGroup} (hs : s ∈ T.simple)
    (hw : ℓ w ≤ ℓ (s * w)) {g : G} (hg : g ∈ T.bruhatCell (s * w))
    (hconj : ∀ b ∈ T.subgroupB, g * b * g⁻¹ ∈ P) :
    T.bruhatCell s ⊆ P := by
  have hcell := T.bruhatCell_mul_eq_of_wordLength_le hs hw
  rw [T.bruhatCell_eq_doubleCoset hg] at hcell
  obtain ⟨n, _, hn⟩ := T.exists_mem_bruhatCell w
  -- An element `x n` with `x ∈ B s B` has the form `b₁ g b₂`.
  have hdc : ∀ x ∈ T.bruhatCell s, ∃ b₁ ∈ T.subgroupB, ∃ b₂ ∈ T.subgroupB,
      x * n = b₁ * g * b₂ := by
    intro x hx
    have hxn : x * n ∈ DoubleCoset.doubleCoset g T.subgroupB T.subgroupB :=
      hcell ▸ Set.mul_mem_mul hx hn
    exact DoubleCoset.mem_doubleCoset.mp hxn
  intro x hx
  have hx2 : x ∈ T.bruhatCell s * T.bruhatCell s := by
    rw [T.bruhatCell_mul_self_eq_union_of_mem_simple hs]
    exact Or.inr hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx2
  have hv' : v⁻¹ ∈ T.bruhatCell s := by
    simpa only [T.inv_bruhatCell, T.inv_simple hs] using Set.inv_mem_inv.mpr hv
  obtain ⟨b₁, hb₁, b₂, hb₂, h₁⟩ := hdc u hu
  obtain ⟨b₃, hb₃, b₄, hb₄, h₂⟩ := hdc v⁻¹ hv'
  have huv : u * v = b₁ * (g * (b₂ * b₄⁻¹) * g⁻¹) * b₃⁻¹ := by
    calc u * v = (u * n) * (v⁻¹ * n)⁻¹ := by group
      _ = _ := by rw [h₁, h₂]; group
  rw [huv]
  exact P.mul_mem (P.mul_mem (hB hb₁)
    (hconj _ (T.subgroupB.mul_mem hb₂ (T.subgroupB.inv_mem hb₄)))) (P.inv_mem (hB hb₃))

/-- If a conjugate $`g B g^{-1}` of the distinguished subgroup $`B` lies in a subgroup
$`P \supseteq B`, then $`g \in P`. -/
theorem mem_of_conj_subgroupB_le {P : Subgroup G} (hB : T.subgroupB ≤ P) {g : G}
    (hconj : ∀ b ∈ T.subgroupB, g * b * g⁻¹ ∈ P) : g ∈ P := by
  obtain ⟨w, hg, -⟩ := T.existsUnique_mem_bruhatCell g
  obtain ⟨l, hl, hlen, rfl⟩ := T.exists_prod_eq_of_wordLength w
  induction l generalizing g with
  | nil =>
    rw [List.prod_nil, T.bruhatCell_one] at hg
    exact hB hg
  | cons s l ih =>
    have hs := hl s List.mem_cons_self
    have hl' : ∀ t ∈ l, t ∈ T.simple := fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
    have hbound := T.wordLength_simple_mul_le hs l.prod
    have htail := T.wordLength_prod_le hl'
    simp only [List.length_cons, List.prod_cons] at hlen hg
    have hle : ℓ l.prod ≤ ℓ (s * l.prod) := by omega
    have hsP := T.bruhatCell_subset_of_conj_subgroupB_le hB hs hle hg hconj
    rw [← T.bruhatCell_mul_eq_of_wordLength_le hs hle] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
    have hxP := hsP hx
    refine P.mul_mem hxP (ih ?_ hl' hy (by omega))
    intro b hb
    have h := hconj b hb
    rwa [mul_inv_rev, ← mul_assoc, P.mul_mem_cancel_right (P.inv_mem hxP), mul_assoc x,
      mul_assoc x, P.mul_mem_cancel_left hxP] at h

/-- *Conjugating $`B` into an overgroup.* For a subgroup {lean}`P` containing $`B`, the conjugate
$`g B g^{-1}` lies in {lean}`P` exactly when {lean}`g` does. -/
theorem conj_smul_subgroupB_le_iff {P : Subgroup G} (hB : T.subgroupB ≤ P) {g : G} :
    MulAut.conj g • T.subgroupB ≤ P ↔ g ∈ P :=
  ⟨fun h ↦ T.mem_of_conj_subgroupB_le hB fun b hb ↦
      h (Subgroup.smul_mem_pointwise_smul b _ _ hb),
    fun hg ↦ (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hB).trans
      (Subgroup.conj_smul_eq_self_of_mem hg).le⟩

/-- For subgroups {lean}`P` and {lean}`Q` containing $`B`, the conjugate $`g P g^{-1}` lies in
{lean}`Q` exactly when $`P \le Q` and $`g \in Q`. -/
theorem conj_smul_le_iff_of_subgroupB_le {P Q : Subgroup G} (hP : T.subgroupB ≤ P)
    (hQ : T.subgroupB ≤ Q) {g : G} :
    MulAut.conj g • P ≤ Q ↔ P ≤ Q ∧ g ∈ Q := by
  refine ⟨fun h ↦ ?_, fun ⟨hPQ, hg⟩ ↦
    (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hPQ).trans
      (Subgroup.conj_smul_eq_self_of_mem hg).le⟩
  have hg : g ∈ Q := (T.conj_smul_subgroupB_le_iff hQ).mp
    ((Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hP).trans h)
  rw [← Subgroup.conj_smul_eq_self_of_mem hg, Subgroup.pointwise_smul_le_pointwise_smul_iff] at h
  exact ⟨h, hg⟩

/-- For subgroups {lean}`P` and {lean}`Q` containing $`B`, the conjugate $`g P g^{-1}` equals
{lean}`Q` exactly when $`P = Q` and $`g \in P`: distinct overgroups of $`B` are never conjugate, and
each is self-normalizing. -/
theorem conj_smul_eq_iff_of_subgroupB_le {P Q : Subgroup G} (hP : T.subgroupB ≤ P)
    (hQ : T.subgroupB ≤ Q) {g : G} :
    MulAut.conj g • P = Q ↔ P = Q ∧ g ∈ P := by
  refine ⟨fun h ↦ ?_, fun ⟨hPQ, hg⟩ ↦ hPQ ▸ Subgroup.conj_smul_eq_self_of_mem hg⟩
  have hg : g ∈ Q := ((T.conj_smul_le_iff_of_subgroupB_le hP hQ).mp h.le).2
  rw [← Subgroup.conj_smul_eq_self_of_mem hg, smul_left_cancel_iff] at h
  exact ⟨h, h ▸ hg⟩

/-- *Conjugation into a standard parabolic.* For subsets $`J, J'` of the simple reflections,
$`g P_J g^{-1} \le P_{J'}` holds exactly when $`J \subseteq J'` and $`g \in P_{J'}`. For
$`J = \emptyset` this says that $`g B g^{-1} \le P_{J'}` forces $`g \in P_{J'}`; applied to
{lean}`g` and $`g^{-1}` it says that conjugate standard parabolics are equal (Bourbaki, Ch. IV §2,
nos. 5--6; Borel--Tits 1965, Corollaire 5.18 (ii)). -/
@[simp]
theorem conj_smul_standardParabolic_le_iff (J J' : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J ≤ T.standardParabolic J' ↔
      J ⊆ J' ∧ g ∈ T.standardParabolic J' := by
  rw [T.conj_smul_le_iff_of_subgroupB_le (T.subgroupB_le_standardParabolic J)
    (T.subgroupB_le_standardParabolic J'), T.standardParabolic_le_standardParabolic_iff]

/-- The elementwise form of {name}`conj_smul_standardParabolic_le_iff`: $`g p g^{-1} \in P_{J'}` for
every $`p \in P_J` exactly when $`J \subseteq J'` and $`g \in P_{J'}`. -/
@[simp]
theorem conj_standardParabolic_le_iff (J J' : Set T.simple) (g : G) :
    (∀ p ∈ T.standardParabolic J, g * p * g⁻¹ ∈ T.standardParabolic J') ↔
      J ⊆ J' ∧ g ∈ T.standardParabolic J' := by
  rw [← T.conj_smul_standardParabolic_le_iff]
  refine ⟨fun h y hy ↦ ?_, fun h p hp ↦ h (Subgroup.smul_mem_pointwise_smul p _ _ hp)⟩
  obtain ⟨p, hp, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hy
  exact h p hp

/-- *Conjugate standard parabolics are equal.* For subsets $`J, J'` of the simple reflections,
$`g P_J g^{-1} = P_{J'}` holds exactly when $`J = J'` and $`g \in P_J`. -/
@[simp]
theorem conj_standardParabolic_eq_iff (J J' : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J = T.standardParabolic J' ↔
      J = J' ∧ g ∈ T.standardParabolic J := by
  rw [T.conj_smul_eq_iff_of_subgroupB_le (T.subgroupB_le_standardParabolic J)
    (T.subgroupB_le_standardParabolic J'), le_antisymm_iff,
    T.standardParabolic_le_standardParabolic_iff, T.standardParabolic_le_standardParabolic_iff,
    ← Set.Subset.antisymm_iff]

/-- $`g B g^{-1} \le P_J` exactly when $`g \in P_J`; the simp-normal form of
{name}`conj_smul_standardParabolic_le_iff` for $`J = \emptyset`. -/
@[simp]
theorem conj_smul_subgroupB_le_standardParabolic_iff (J : Set T.simple) (g : G) :
    MulAut.conj g • T.subgroupB ≤ T.standardParabolic J ↔ g ∈ T.standardParabolic J :=
  T.conj_smul_subgroupB_le_iff (T.subgroupB_le_standardParabolic J)

/-- $`g P_J g^{-1} \le B` exactly when $`J = \emptyset` and $`g \in B`; the simp-normal form of
{name}`conj_smul_standardParabolic_le_iff` for $`J' = \emptyset`. -/
@[simp]
theorem conj_smul_standardParabolic_le_subgroupB_iff (J : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J ≤ T.subgroupB ↔ J = ∅ ∧ g ∈ T.subgroupB := by
  simpa only [standardParabolic_empty, Set.subset_empty_iff] using
    T.conj_smul_standardParabolic_le_iff J ∅ g

/-- $`g B g^{-1} \le B` exactly when $`g \in B`. -/
@[simp]
theorem conj_smul_subgroupB_le_self_iff (g : G) :
    MulAut.conj g • T.subgroupB ≤ T.subgroupB ↔ g ∈ T.subgroupB :=
  T.conj_smul_subgroupB_le_iff le_rfl

/-- $`g B g^{-1} = P_J` exactly when $`J = \emptyset` and $`g \in B`; the simp-normal form of
{name}`conj_standardParabolic_eq_iff` for $`J = \emptyset`. -/
@[simp]
theorem conj_smul_subgroupB_eq_standardParabolic_iff (J : Set T.simple) (g : G) :
    MulAut.conj g • T.subgroupB = T.standardParabolic J ↔ J = ∅ ∧ g ∈ T.subgroupB := by
  simpa only [standardParabolic_empty, eq_comm (a := (∅ : Set T.simple))] using
    T.conj_standardParabolic_eq_iff ∅ J g

/-- $`g P_J g^{-1} = B` exactly when $`J = \emptyset` and $`g \in B`; the simp-normal form of
{name}`conj_standardParabolic_eq_iff` for $`J' = \emptyset`. -/
@[simp]
theorem conj_smul_standardParabolic_eq_subgroupB_iff (J : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J = T.subgroupB ↔ J = ∅ ∧ g ∈ T.subgroupB := by
  have h := T.conj_standardParabolic_eq_iff J ∅ g
  rw [T.standardParabolic_empty] at h
  exact h.trans (and_congr_right fun hJ ↦ by rw [hJ, T.standardParabolic_empty])

/-- $`g B g^{-1} = B` exactly when $`g \in B`. -/
@[simp]
theorem conj_smul_subgroupB_eq_self_iff (g : G) :
    MulAut.conj g • T.subgroupB = T.subgroupB ↔ g ∈ T.subgroupB := by
  rw [T.conj_smul_eq_iff_of_subgroupB_le le_rfl le_rfl, and_iff_right rfl]

end TauCeti.TitsSystem
