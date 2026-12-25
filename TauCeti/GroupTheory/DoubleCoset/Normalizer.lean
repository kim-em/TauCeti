/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Double cosets at a normalizing element

A double coset $`\Gamma g \Gamma` is in general a union of several cosets on either side. When $`g`
normalizes $`\Gamma` it is a _single_ coset, and the two sides agree:

$`\Gamma g \Gamma = \Gamma(g \Gamma g^{-1})g = \Gamma \Gamma g = \Gamma g`.

The same computation applies to two subgroups: if $`gKg^{-1} \subseteq H`, then
$`HgK = H(gKg^{-1})g = Hg`. In $`\operatorname{GL}_2(\mathbb{Q})`, for $`dM \mid N` the matrix
$`\operatorname{diag}(d, 1)` conjugates $`\Gamma_0(N)` into $`\Gamma_0(M)`, so the double coset
$`\Gamma_0(M) \operatorname{diag}(d, 1) \Gamma_0(N)` of a degeneracy map between the levels $`N` and
$`M` is the single right coset $`\Gamma_0(M) \operatorname{diag}(d, 1)`.

This file records that collapse, together with the observation that a double coset at a normalizing
element consists of normalizing elements. Both are used wherever a Hecke double coset attached to an
element of the normalizer has to be recognised as a single coset — for
$`\Gamma_1(N) \trianglelefteq \Gamma_0(N)`, this is what makes the diamond operators double-coset
operators.

## Main results

* {forward}`DoubleCoset.doubleCoset_eq_rightCoset_of_conj_mem`: $`HgK = Hg` when
  $`gKg^{-1} \subseteq H`.
* {forward}`DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer`: $`\Gamma g \Gamma = \Gamma g`
  for $`g` normalizing $`\Gamma`.
* {forward}`DoubleCoset.mem_normalizer_of_mem_doubleCoset`: every element of such a
  $`\Gamma g \Gamma` again normalizes $`\Gamma`, so the collapse propagates to any representative of
  the double coset.
* {forward}`DoubleCoset.mem_rightCoset_conj_iff_of_mem_normalizer`,
  {forward}`DoubleCoset.conj_mem_doubleCoset_conj_iff_of_mem_normalizer`: conjugation by $`g` in the
  normalizer carries the right cosets $`\Gamma a` and the double cosets $`HaK` ($`g` normalizing
  $`H` and $`K`) to the right and double cosets of the conjugate $`g^{-1}ag`.
* {forward}`DoubleCoset.doubleCoset_conj_eq_iUnion_rightCosets_conj_iff` and
  {forward}`DoubleCoset.injective_rightCoset_conj_iff`: conjugation by a normalizing element
  preserves and reflects right-coset decompositions and distinctness of their cosets.
-/

public section

open MulOpposite

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G] {Γ : Subgroup G} {g : G}

/-- *A double coset $`HgK` with $`gKg^{-1} \subseteq H` is the single right coset $`Hg`.* The
right-hand factor $`b` of $`a \cdot g \cdot b` is absorbed into {lean}`H` by rewriting
$`g \cdot b = (g \cdot b \cdot g^{-1}) \cdot g`. -/
theorem doubleCoset_eq_rightCoset_of_conj_mem {H K : Subgroup G}
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ H) : doubleCoset g H K = op g • (H : Set G) := by
  ext x
  rw [mem_doubleCoset, mem_rightCoset_iff]
  refine ⟨?_, fun hx ↦ ⟨x * g⁻¹, hx, 1, K.one_mem, by simp⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  have hrw : a * (g * b * g⁻¹) = a * g * b * g⁻¹ := by group
  exact hrw ▸ H.mul_mem ha (hg b hb)

/-- *A double coset at a normalizing element is a single right coset*: the case $`H = K = \Gamma`
of {name}`doubleCoset_eq_rightCoset_of_conj_mem`.

The left-coset form is the same statement, $`\Gamma g \Gamma = g \Gamma`, read through
$`g\Gamma = \Gamma g`; only the right-coset form is stated, because that is the handedness in which
Hecke operators decompose a double coset. -/
theorem doubleCoset_eq_rightCoset_of_mem_normalizer (hg : g ∈ Subgroup.normalizer (Γ : Set G)) :
    doubleCoset g Γ Γ = op g • (Γ : Set G) :=
  doubleCoset_eq_rightCoset_of_conj_mem fun k ↦ (Subgroup.mem_normalizer_iff.mp hg k).mp

/-- *A double coset at a normalizing element consists of normalizing elements.* Every
$`a \cdot g \cdot b` with $`a, b \in \Gamma` lies in the normalizer of {lean}`Γ`, which contains
both {lean}`Γ` and {lean}`g`. Consequently {name}`doubleCoset_eq_rightCoset_of_mem_normalizer`
applies to _any_ representative of the double coset, not only to the chosen {lean}`g`. -/
theorem mem_normalizer_of_mem_doubleCoset (hg : g ∈ Subgroup.normalizer (Γ : Set G)) {x : G}
    (hx : x ∈ doubleCoset g Γ Γ) : x ∈ Subgroup.normalizer (Γ : Set G) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.le_normalizer ha) hg)
    (Subgroup.le_normalizer hb)

/-- *Conjugation by a normalizing element carries right cosets to right cosets*:
$`x \in \Gamma(g^{-1}ag)` exactly when $`gxg^{-1} \in \Gamma a`. -/
theorem mem_rightCoset_conj_iff_of_mem_normalizer (hg : g ∈ Subgroup.normalizer (Γ : Set G))
    (a x : G) : x ∈ op (g⁻¹ * a * g) • (Γ : Set G) ↔ g * x * g⁻¹ ∈ op a • (Γ : Set G) := by
  rw [mem_rightCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
    Subgroup.mem_normalizer_iff.mp hg]
  exact iff_of_eq (congrArg (· ∈ Γ) (by group))

/-- *Conjugation by an element normalizing both flanks carries double cosets to double
cosets*: $`g^{-1}xg \in H(g^{-1}ag)K` exactly when $`x \in HaK`. -/
theorem conj_mem_doubleCoset_conj_iff_of_mem_normalizer {H K : Subgroup G}
    (hH : g ∈ Subgroup.normalizer (H : Set G)) (hK : g ∈ Subgroup.normalizer (K : Set G))
    (a x : G) : g⁻¹ * x * g ∈ doubleCoset (g⁻¹ * a * g) H K ↔ x ∈ doubleCoset a H K := by
  simp only [mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, h', hh', he⟩
    refine ⟨g * h * g⁻¹, (Subgroup.mem_normalizer_iff.mp hH h).mp hh,
      g * h' * g⁻¹, (Subgroup.mem_normalizer_iff.mp hK h').mp hh', ?_⟩
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = g * h * g⁻¹ * a * (g * h' * g⁻¹) := by rw [he]; group
  · rintro ⟨h, hh, h', hh', rfl⟩
    exact ⟨g⁻¹ * h * g, (Subgroup.mem_normalizer_iff''.mp hH h).mp hh,
      g⁻¹ * h' * g, (Subgroup.mem_normalizer_iff''.mp hK h').mp hh', by group⟩

/-- *Conjugation by an element normalizing both flanks preserves right-coset
decompositions*: $`H(g^{-1}ag)K = \bigcup_i H(g^{-1}r_ig)` exactly when $`HaK = \bigcup_i Hr_i`. -/
theorem doubleCoset_conj_eq_iUnion_rightCosets_conj_iff {H K : Subgroup G} {a : G}
    (hH : g ∈ Subgroup.normalizer (H : Set G))
    (hK : g ∈ Subgroup.normalizer (K : Set G)) {ι : Sort*} (r : ι → G) :
    doubleCoset (g⁻¹ * a * g) H K = ⋃ i, op (g⁻¹ * r i * g) • (H : Set G) ↔
      doubleCoset a H K = ⋃ i, op (r i) • (H : Set G) := by
  -- both conjugated sets are preimages under conjugation `x ↦ gxg⁻¹`, a bijection
  have hdc : doubleCoset (g⁻¹ * a * g) H K = MulAut.conj g ⁻¹' doubleCoset a H K := by
    ext x
    have hx : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [Set.mem_preimage, MulAut.conj_apply,
      ← conj_mem_doubleCoset_conj_iff_of_mem_normalizer hH hK a, hx]
  have hcosets : ⋃ i, op (g⁻¹ * r i * g) • (H : Set G) =
      MulAut.conj g ⁻¹' ⋃ i, op (r i) • (H : Set G) := by
    rw [Set.preimage_iUnion]
    refine Set.iUnion_congr fun i ↦ Set.ext fun x ↦ ?_
    rw [Set.mem_preimage, MulAut.conj_apply, mem_rightCoset_conj_iff_of_mem_normalizer hH]
  rw [hdc, hcosets]
  exact (Set.preimage_injective.mpr (MulAut.conj g).surjective).eq_iff

/-- *Conjugation by a normalizing element preserves distinctness of right cosets*: the cosets
$`\Gamma(g^{-1}r_ig)` are pairwise distinct exactly when the cosets $`\Gamma r_i` are. -/
theorem injective_rightCoset_conj_iff {ι : Sort*} (r : ι → G)
    (hg : g ∈ Subgroup.normalizer (Γ : Set G)) :
    (Function.Injective fun i ↦ op (g⁻¹ * r i * g) • (Γ : Set G)) ↔
      Function.Injective fun i ↦ op (r i) • (Γ : Set G) := by
  -- each conjugated coset is the preimage of `Γrᵢ` under conjugation `x ↦ gxg⁻¹`, a bijection
  have hcoset : (fun i ↦ op (g⁻¹ * r i * g) • (Γ : Set G)) =
      Set.preimage (MulAut.conj g) ∘ fun i ↦ op (r i) • (Γ : Set G) := by
    ext i x
    rw [Function.comp_apply, Set.mem_preimage, MulAut.conj_apply,
      mem_rightCoset_conj_iff_of_mem_normalizer hg]
  rw [hcoset]
  exact (Set.preimage_injective.mpr (MulAut.conj g).surjective).of_comp_iff _

end DoubleCoset
