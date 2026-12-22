/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Borel
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.SimpleWeyl
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Weyl
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bruhat decomposition of Steinberg's presented group

For a valid Dynkin type $`t` and a commutative ring $`A`, let $`\operatorname{St}` be the group
presented by Steinberg's relations, {name}`TauCeti.DynkinType.steinbergRelators`, with Borel
subgroup $`\hat{B}` ({name}`TauCeti.DynkinType.steinbergBorelSubgroup`) and Weyl subgroup $`\hat{N}`
({name}`TauCeti.DynkinType.steinbergWeylSubgroup`). This file proves:

* $`\hat{B}` and $`\hat{N}` generate $`\operatorname{St}`, over every commutative ring: a generator
  $`X_{\gamma}(u)` at a negative root is the conjugate
  $`W_{-\gamma}(1) X_{-\gamma}(-u) W_{-\gamma}(1)^{-1}` of a positive one by a Weyl element, and
  every Weyl element lies in $`\hat{N}`;
* over a field $`K`, every element of $`\operatorname{St}` is a product $`b n b'` with
  $`b, b' \in \hat{B}` and $`n \in \hat{N}`.

The second statement is the Bruhat decomposition $`\operatorname{St} = \hat{B} \hat{N} \hat{B}`,
proved inside $`\operatorname{St}` from its relations, as for a group with a $`BN`-pair. The set
$`\hat{B} \hat{N} \hat{B}` is stable under left multiplication by $`\hat{B}`, and by each simple
Weyl element $`W_{\alpha_i}(1)`. Factoring $`\hat{B} = \hat{U}^{(i)} T X_{\alpha_i}`, with
$`\hat{U}^{(i)}` and the torus $`T` normalized by $`W_{\alpha_i}(1)`, this reduces to
$`W_{\alpha_i}(1) X_{\alpha_i}(a) n \in \hat{B} \hat{N} \hat{B}` for $`n \in \hat{N}`. Conjugation
by $`n^{-1}` carries the root generators at $`\pm\alpha_i` into those at $`\pm\delta` for a root
$`\delta`. If $`\delta` is positive,
$`W_{\alpha_i}(1) X_{\alpha_i}(a) n = W_{\alpha_i}(1) n (n^{-1} X_{\alpha_i}(a) n)` already lies in
$`\hat{B} \hat{N} \hat{B}`. If $`\delta` is negative, the rank-one identity
$`X_{-\alpha_i}(c) = X_{\alpha_i}(c^{-1}) W_{\alpha_i}(-c^{-1}) X_{\alpha_i}(c^{-1})` for
$`c \ne 0`, which is where the field is used, gives
$`W_{\alpha_i}(1) \hat{B} W_{\alpha_i}(1) \subseteq \hat{B} \cup \hat{B} W_{\alpha_i}(1) \hat{B}`,
and the first case finishes.

Together with the injectivity of Steinberg's homomorphism on $`\hat{B}` and on $`\hat{N}`, this
decomposition shows that the homomorphism is injective on all of $`\operatorname{St}` over a field.

## Main results

All declarations are in the namespace {name}`TauCeti.DynkinType`.

* {forward (full := TauCeti.DynkinType.steinbergBorelSubgroup_sup_steinbergWeylSubgroup)}`steinbergBorelSubgroup_sup_steinbergWeylSubgroup`:
  $`\hat{B} \sqcup \hat{N} = \top`.
* {forward (full := TauCeti.DynkinType.exists_steinbergBorelSubgroup_mul_steinbergWeylSubgroup_mul_steinbergBorelSubgroup_eq)}`exists_steinbergBorelSubgroup_mul_steinbergWeylSubgroup_mul_steinbergBorelSubgroup_eq`:
  over a field, every element of $`\operatorname{St}` is a product $`b n b'` with
  $`b, b' \in \hat{B}` and $`n \in \hat{N}`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 25, and Chapter 6, proof of
  Theorem 8.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 8.2.1 and Chapter 12.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

universe u

variable {t : DynkinType} {ht : t.Valid} {A : Type u} [CommRing A]

/-! ## Generation by the Borel and Weyl subgroups -/

/-- The negative $`-\gamma` of a negative root {lean}`γ` is positive, for the pinned rational base.
-/
private theorem reflectionPerm_self_mem_posRoots_of_mem_negRoots {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    (t.simplyConnectedRootDatum ht).reflectionPerm γ γ ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [← reflectionPerm_rationalRootSystem]
  exact (reflectionPerm_self_mem_posRoots_iff_mem_negRoots _ _ γ).mpr hγ

/-- A root generator at a negative root is the conjugate of a positive one by a Weyl element, so
every root generator lies in $`\hat{B} \sqcup \hat{N}`. -/
private theorem steinbergRootSubgroup_mem_steinbergBorelSubgroup_sup_steinbergWeylSubgroup
    (γ : Fin t.numRoots) (u : A) :
    t.steinbergRootSubgroup ht A γ (ofAdd u) ∈
      t.steinbergBorelSubgroup ht A ⊔ t.steinbergWeylSubgroup ht A := by
  rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with hγ | hγ
  · exact Subgroup.mem_sup_left (steinbergRootSubgroup_mem_steinbergBorelSubgroup hγ _)
  have h := steinbergWeylElement_one_conj_steinbergRootSubgroup_self t ht A
    ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) (-u)
  rw [RootPairing.reflectionPerm_reflectionPerm_self, neg_neg] at h
  rw [← h]
  have hW := Subgroup.mem_sup_right (S := t.steinbergBorelSubgroup ht A)
    (steinbergWeylElement_mem_steinbergWeylSubgroup (ht := ht)
      ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) 1)
  exact mul_mem (mul_mem hW
    (Subgroup.mem_sup_left (steinbergRootSubgroup_mem_steinbergBorelSubgroup
      (reflectionPerm_self_mem_posRoots_of_mem_negRoots hγ) _))) (inv_mem hW)

variable (t ht A) in
/-- *The Borel and Weyl subgroups generate Steinberg's presented group*, over every commutative
ring. -/
@[simp]
theorem steinbergBorelSubgroup_sup_steinbergWeylSubgroup :
    t.steinbergBorelSubgroup ht A ⊔ t.steinbergWeylSubgroup ht A = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨⟨γ, u⟩, rfl⟩
  have h := steinbergRootSubgroup_mem_steinbergBorelSubgroup_sup_steinbergWeylSubgroup
    (ht := ht) γ u
  rwa [steinbergRootSubgroup_apply, toAdd_ofAdd] at h

/-! ## Conjugating root generators by the Weyl subgroup -/

/-- An element {lean}`g` of the presented group _permutes the root generators_ if for every root
$`\gamma` there is a root $`\delta` such that conjugation by {lean}`g` carries the generators at
$`\gamma` and $`-\gamma` into those at $`\delta` and $`-\delta`. -/
private def PermutesSteinbergRootSubgroups (g : PresentedGroup (t.steinbergRelators ht A)) :
    Prop :=
  ∀ γ, ∃ δ, (∀ u, ∃ v, g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A δ (ofAdd v)) ∧
    ∀ u, ∃ v, g * t.steinbergRootSubgroup ht A
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ) (ofAdd v)

private theorem PermutesSteinbergRootSubgroups.mul
    {g h : PresentedGroup (t.steinbergRelators ht A)} (hg : PermutesSteinbergRootSubgroups g)
    (hh : PermutesSteinbergRootSubgroups h) : PermutesSteinbergRootSubgroups (g * h) := by
  intro γ
  obtain ⟨δ, hδ₁, hδ₂⟩ := hh γ
  obtain ⟨ε, hε₁, hε₂⟩ := hg δ
  have hconj (x : PresentedGroup (t.steinbergRelators ht A)) :
      g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := by group
  refine ⟨ε, fun u => ?_, fun u => ?_⟩
  · obtain ⟨v, hv⟩ := hδ₁ u
    obtain ⟨w, hw⟩ := hε₁ v
    exact ⟨w, by rw [hconj, hv, hw]⟩
  · obtain ⟨v, hv⟩ := hδ₂ u
    obtain ⟨w, hw⟩ := hε₂ v
    exact ⟨w, by rw [hconj, hv, hw]⟩

private theorem permutesSteinbergRootSubgroups_steinbergTorus (s : Fin t.rank → Aˣ) :
    PermutesSteinbergRootSubgroups (t.steinbergTorus ht A s) :=
  fun γ => ⟨γ, fun u => ⟨_, steinbergTorus_conj_steinbergRootSubgroup γ s u⟩,
    fun u => ⟨_, steinbergTorus_conj_steinbergRootSubgroup _ s u⟩⟩

private theorem permutesSteinbergRootSubgroups_steinbergWeylElement (i : Fin t.rank) :
    PermutesSteinbergRootSubgroups (t.steinbergWeylElement ht A (t.simpleIndex ht i) 1) := by
  intro γ
  refine ⟨(t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ,
    exists_steinbergWeylElement_simpleIndex_conj_steinbergRootSubgroup i γ 1, fun u => ?_⟩
  rw [← RootPairing.reflectionPerm_reflectionPerm_self_right]
  exact exists_steinbergWeylElement_simpleIndex_conj_steinbergRootSubgroup i _ 1 u

/-- Every element of the Weyl subgroup $`\hat{N}` permutes the root generators. -/
private theorem permutesSteinbergRootSubgroups_of_mem_steinbergWeylSubgroup
    {n : PresentedGroup (t.steinbergRelators ht A)} (hn : n ∈ t.steinbergWeylSubgroup ht A) :
    PermutesSteinbergRootSubgroups n := by
  obtain ⟨l, s, rfl⟩ := mem_steinbergWeylSubgroup_iff_exists_list_prod_mul_steinbergTorus.mp hn
  clear hn
  refine PermutesSteinbergRootSubgroups.mul ?_ (permutesSteinbergRootSubgroups_steinbergTorus s)
  induction l with
  | nil =>
    intro γ
    exact ⟨γ, fun u => ⟨u, by simp⟩, fun u => ⟨u, by simp⟩⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (permutesSteinbergRootSubgroups_steinbergWeylElement i).mul ih

/-! ## The Bruhat decomposition over a field -/

/-- An element of $`\hat{B}` factors as $`v T(s) X_{\alpha_i}(a)` with $`v \in \hat{U}^{(i)}`; as
$`W_{\alpha_i}(1)` normalizes $`\hat{U}^{(i)}` and the torus,
$`W_{\alpha_i}(1) b = b' W_{\alpha_i}(1) X_{\alpha_i}(a)` with $`b' \in \hat{B}`. -/
private theorem exists_steinbergWeylElement_simpleIndex_mul_eq (i : Fin t.rank)
    {b : PresentedGroup (t.steinbergRelators ht A)} (hb : b ∈ t.steinbergBorelSubgroup ht A) :
    ∃ b' ∈ t.steinbergBorelSubgroup ht A, ∃ a : A,
      t.steinbergWeylElement ht A (t.simpleIndex ht i) 1 * b =
        b' * t.steinbergWeylElement ht A (t.simpleIndex ht i) 1 *
          t.steinbergRootSubgroup ht A (t.simpleIndex ht i) (ofAdd a) := by
  obtain ⟨x, hx, s, rfl⟩ := mem_steinbergBorelSubgroup_iff.mp hb
  obtain ⟨v, hv, c, rfl⟩ :=
    (mem_steinbergPositiveSubgroup_iff_exists_mul_steinbergRootSubgroup i x).mp hx
  have hvW : t.steinbergWeylElement ht A (t.simpleIndex ht i) 1 * v *
      (t.steinbergWeylElement ht A (t.simpleIndex ht i) 1)⁻¹ ∈ t.steinbergBorelSubgroup ht A :=
    steinbergPositiveSubgroup_le_steinbergBorelSubgroup t ht A
      (steinbergPuncturedPositiveSubgroup_le_steinbergPositiveSubgroup t ht A i
        ((Subgroup.mem_normalizer_iff.mp
          (steinbergWeylElement_simpleIndex_mem_normalizer_steinbergPuncturedPositiveSubgroup i 1)
          v).mp hv))
  have hsW : t.steinbergWeylElement ht A (t.simpleIndex ht i) 1 * t.steinbergTorus ht A s *
      (t.steinbergWeylElement ht A (t.simpleIndex ht i) 1)⁻¹ ∈ t.steinbergBorelSubgroup ht A :=
    range_steinbergTorus_le_steinbergBorelSubgroup t ht A
      ((Subgroup.mem_normalizer_iff.mp
        (steinbergWeylElement_simpleIndex_mem_normalizer_range_steinbergTorus i) _).mp ⟨s, rfl⟩)
  -- Move the torus point past `X_{αᵢ}(c)`.
  have hts := steinbergTorus_conj_steinbergRootSubgroup (ht := ht) (t.simpleIndex ht i) s⁻¹
    (toAdd c)
  rw [map_inv, inv_inv, ofAdd_toAdd] at hts
  refine ⟨_, mul_mem hvW hsW,
    (torusCharacter s⁻¹ ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) : A) * toAdd c,
    ?_⟩
  rw [← hts]
  group

variable {K : Type u} [Field K]

/-- *The rank-one Bruhat decomposition*: over a field,
$`W_{\alpha_i}(1) X_{\alpha_i}(a) W_{\alpha_i}(1)` lies in $`\hat{B}` (when $`a = 0`) or in
$`\hat{B} W_{\alpha_i}(1) \hat{B}`. -/
private theorem steinbergWeylElement_mul_steinbergRootSubgroup_mul_steinbergWeylElement_mem
    (i : Fin t.rank) (a : K) :
    t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
        t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) *
        t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 ∈ t.steinbergBorelSubgroup ht K ∨
      ∃ b ∈ t.steinbergBorelSubgroup ht K, ∃ b' ∈ t.steinbergBorelSubgroup ht K,
        t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
            t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) *
            t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 =
          b * t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 * b' := by
  -- `W X_{αᵢ}(a) W = X_{-αᵢ}(-a) W²`, and `W² = T(-1)` lies in the torus.
  have h : t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
        t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) *
        t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 =
      t.steinbergRootSubgroup ht K ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) (ofAdd (-a)) *
        t.steinbergTorus ht K (Pi.mulSingle i (-1)) := by
    rw [steinbergTorus_mulSingle, ← steinbergWeylElement_mul_self,
      ← steinbergWeylElement_one_conj_steinbergRootSubgroup_self]
    group
  rw [h]
  by_cases ha : a = 0
  · left
    rw [ha, neg_zero, ofAdd_zero, map_one, one_mul]
    exact steinbergTorus_mem_steinbergBorelSubgroup t ht K _
  right
  -- `X_{-αᵢ}(c) = X_{αᵢ}(c⁻¹) T(-c⁻¹) W X_{αᵢ}(c⁻¹)` for `c = -a ≠ 0`.
  let c : Kˣ := Units.mk0 (-a) (neg_ne_zero.mpr ha)
  have hX := steinbergRootSubgroup_reflectionPerm_self_eq t ht K (t.simpleIndex ht i) c
  rw [Units.val_mk0, steinbergWeylElement_simpleIndex_eq_steinbergTorus_mul] at hX
  rw [hX]
  have hx := steinbergRootSubgroup_mem_steinbergBorelSubgroup
    (simpleIndex_mem_posRoots (ht := ht) i) (ofAdd ((c⁻¹ : Kˣ) : K))
  exact ⟨_, mul_mem hx (steinbergTorus_mem_steinbergBorelSubgroup t ht K (Pi.mulSingle i (-c⁻¹))),
    _, mul_mem hx (steinbergTorus_mem_steinbergBorelSubgroup t ht K (Pi.mulSingle i (-1))),
    by group⟩

/-- The set $`\hat{B} \hat{N} \hat{B}` of products $`b n b'` with $`b, b' \in \hat{B}` and
$`n \in \hat{N}`. -/
private def steinbergBruhatSet (t : DynkinType) (ht : t.Valid) (A : Type u) [CommRing A] :
    Set (PresentedGroup (t.steinbergRelators ht A)) :=
  {g | ∃ b ∈ t.steinbergBorelSubgroup ht A, ∃ n ∈ t.steinbergWeylSubgroup ht A,
    ∃ b' ∈ t.steinbergBorelSubgroup ht A, b * n * b' = g}

private theorem mul_mem_steinbergBruhatSet {b g : PresentedGroup (t.steinbergRelators ht A)}
    (hb : b ∈ t.steinbergBorelSubgroup ht A) (hg : g ∈ steinbergBruhatSet t ht A) :
    b * g ∈ steinbergBruhatSet t ht A := by
  obtain ⟨b₁, hb₁, n, hn, b₂, hb₂, rfl⟩ := hg
  exact ⟨b * b₁, mul_mem hb hb₁, n, hn, b₂, hb₂, by group⟩

private theorem mul_mem_steinbergBruhatSet_right {b g : PresentedGroup (t.steinbergRelators ht A)}
    (hb : b ∈ t.steinbergBorelSubgroup ht A) (hg : g ∈ steinbergBruhatSet t ht A) :
    g * b ∈ steinbergBruhatSet t ht A := by
  obtain ⟨b₁, hb₁, n, hn, b₂, hb₂, rfl⟩ := hg
  exact ⟨b₁, hb₁, n, hn, b₂ * b, mul_mem hb₂ hb, by group⟩

/-- For $`n \in \hat{N}`, the product $`W_{\alpha_i}(1) X_{\alpha_i}(a) n` lies in
$`\hat{B} \hat{N} \hat{B}`. -/
private theorem steinbergWeylElement_mul_steinbergRootSubgroup_mul_mem_steinbergBruhatSet
    (i : Fin t.rank) (a : K) {n : PresentedGroup (t.steinbergRelators ht K)}
    (hn : n ∈ t.steinbergWeylSubgroup ht K) :
    t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
        t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) * n ∈
      steinbergBruhatSet t ht K := by
  have hW : t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 ∈ t.steinbergWeylSubgroup ht K :=
    steinbergWeylElement_simpleIndex_mem_steinbergWeylSubgroup i 1
  obtain ⟨δ, h₁, h₂⟩ :=
    permutesSteinbergRootSubgroups_of_mem_steinbergWeylSubgroup (inv_mem hn) (t.simpleIndex ht i)
  rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) δ with hδ | hδ
  · -- `n⁻¹ X_{αᵢ}(a) n` is a positive root generator.
    obtain ⟨v, hv⟩ := h₁ a
    refine ⟨1, one_mem _, _, mul_mem hW hn, t.steinbergRootSubgroup ht K δ (ofAdd v),
      steinbergRootSubgroup_mem_steinbergBorelSubgroup hδ _, ?_⟩
    rw [← hv]
    group
  rcases steinbergWeylElement_mul_steinbergRootSubgroup_mul_steinbergWeylElement_mem i a with
    hB | ⟨b₀, hb₀, b₁, hb₁, hB⟩
  · exact ⟨_, hB, _, mul_mem (inv_mem hW) hn, 1, one_mem _, by group⟩
  -- `W X_{αᵢ}(a) n = b₀ W b₁ W⁻¹ n`, and `W b₁ W⁻¹ = b₂ W X_{αᵢ}(a₂) W⁻¹ = b₂ X_{-αᵢ}(-a₂)`, which
  -- conjugation by `n⁻¹` carries to a generator at the positive root `-δ`.
  obtain ⟨b₂, hb₂, a₂, hb₂'⟩ := exists_steinbergWeylElement_simpleIndex_mul_eq i hb₁
  obtain ⟨v, hv⟩ := h₂ (-a₂)
  refine ⟨b₀ * b₂, mul_mem hb₀ hb₂, n, hn,
    t.steinbergRootSubgroup ht K ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ) (ofAdd v),
    steinbergRootSubgroup_mem_steinbergBorelSubgroup
      (reflectionPerm_self_mem_posRoots_of_mem_negRoots hδ) _, ?_⟩
  have hB' : t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
      t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) =
        b₀ * (t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 * b₁) *
          (t.steinbergWeylElement ht K (t.simpleIndex ht i) 1)⁻¹ := by
    rw [← mul_assoc, ← hB]
    group
  rw [← hv, ← steinbergWeylElement_one_conj_steinbergRootSubgroup_self, hB', hb₂']
  group

/-- The set $`\hat{B} \hat{N} \hat{B}` is stable under left multiplication by $`W_{\alpha_i}(1)`. -/
private theorem steinbergWeylElement_mul_mem_steinbergBruhatSet (i : Fin t.rank)
    {g : PresentedGroup (t.steinbergRelators ht K)} (hg : g ∈ steinbergBruhatSet t ht K) :
    t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 * g ∈ steinbergBruhatSet t ht K := by
  obtain ⟨b, hb, n, hn, b', hb', rfl⟩ := hg
  obtain ⟨b₁, hb₁, a, h⟩ := exists_steinbergWeylElement_simpleIndex_mul_eq i hb
  have key := steinbergWeylElement_mul_steinbergRootSubgroup_mul_mem_steinbergBruhatSet i a hn
  rw [show t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 * (b * n * b') =
      t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 * b * n * b' by group, h,
    show b₁ * t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
        t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) * n * b' =
      b₁ * (t.steinbergWeylElement ht K (t.simpleIndex ht i) 1 *
        t.steinbergRootSubgroup ht K (t.simpleIndex ht i) (ofAdd a) * n) * b' by group]
  exact mul_mem_steinbergBruhatSet_right hb' (mul_mem_steinbergBruhatSet hb₁ key)

/-- *The Bruhat decomposition of Steinberg's presented group.* Over a field {lean}`K`, every element
of the presented group is a product $`b n b'` with $`b, b'` in the Borel subgroup $`\hat{B}` and
$`n` in the Weyl subgroup $`\hat{N}`. -/
theorem exists_steinbergBorelSubgroup_mul_steinbergWeylSubgroup_mul_steinbergBorelSubgroup_eq
    (g : PresentedGroup (t.steinbergRelators ht K)) :
    ∃ b ∈ t.steinbergBorelSubgroup ht K, ∃ n ∈ t.steinbergWeylSubgroup ht K,
      ∃ b' ∈ t.steinbergBorelSubgroup ht K, b * n * b' = g := by
  -- The elements `x` with `x (B̂ N̂ B̂) = B̂ N̂ B̂` form a subgroup containing `B̂` and `N̂`.
  let S : Subgroup (PresentedGroup (t.steinbergRelators ht K)) :=
    { carrier := {x | ∀ y, y ∈ steinbergBruhatSet t ht K ↔ x * y ∈ steinbergBruhatSet t ht K}
      one_mem' := fun y => by rw [one_mul]
      mul_mem' := fun {x x'} hx hx' y => by rw [hx' y, hx (x' * y), mul_assoc]
      inv_mem' := fun {x} hx y => by rw [hx (x⁻¹ * y), mul_inv_cancel_left] }
  have hB : t.steinbergBorelSubgroup ht K ≤ S := fun b hb y =>
    ⟨mul_mem_steinbergBruhatSet hb, fun h => by
      simpa using mul_mem_steinbergBruhatSet (inv_mem hb) h⟩
  have hN : t.steinbergWeylSubgroup ht K ≤ S := by
    rw [steinbergWeylSubgroup_def, Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨i, rfl⟩)
    · exact hB (steinbergTorus_mem_steinbergBorelSubgroup t ht K s)
    · refine fun y => ⟨steinbergWeylElement_mul_mem_steinbergBruhatSet i, fun h => ?_⟩
      -- `W_{αᵢ}(1)⁻¹ = T(-1) W_{αᵢ}(1)`.
      have := mul_mem_steinbergBruhatSet
        (steinbergTorus_mem_steinbergBorelSubgroup t ht K (Pi.mulSingle i (-1)))
        (steinbergWeylElement_mul_mem_steinbergBruhatSet i h)
      rwa [← mul_assoc, ← steinbergWeylElement_simpleIndex_one_inv, inv_mul_cancel_left] at this
  have hS : S = ⊤ := top_le_iff.mp
    (steinbergBorelSubgroup_sup_steinbergWeylSubgroup t ht K ▸ sup_le hB hN)
  have h1 : (1 : PresentedGroup (t.steinbergRelators ht K)) ∈ steinbergBruhatSet t ht K :=
    ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by group⟩
  have hg : g ∈ S := hS ▸ Subgroup.mem_top g
  have := (hg 1).mp h1
  rw [mul_one] at this
  exact this

end TauCeti.DynkinType
