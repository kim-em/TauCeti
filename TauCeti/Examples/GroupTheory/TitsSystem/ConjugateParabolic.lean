/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Separation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate standard parabolics of a Tits system: examples

These examples check {name}`TauCeti.TitsSystem.conj_standardParabolic_le_iff` and
{name}`TauCeti.TitsSystem.conj_standardParabolic_eq_iff` ($`g P_J g^{-1} \subseteq P_{J'}` exactly
when $`J \subseteq J'` and $`g \in P_{J'}`) in the standard Tits system {name}`TauCeti.glTitsSystem`
of $`\operatorname{GL}_3(k)` and in degenerate ranks.

* In $`\operatorname{GL}_3(k)`, the maximal standard parabolics $`P_{\{s_0\}}` and $`P_{\{s_1\}}`,
  of block sizes $`(2, 1)` and $`(1, 2)`, are not conjugate
  ({forward (full := TauCeti.Examples.TitsSystemConjugateParabolic.conj_smul_standardParabolic_ne)}`conj_smul_standardParabolic_ne`),
  and the permutation matrix of $`s_1 \notin W_{\{s_0\}}` conjugates $`B` out of $`P_{\{s_0\}}`
  ({forward (full := TauCeti.Examples.TitsSystemConjugateParabolic.not_conj_smul_subgroupB_le_standardParabolic)}`not_conj_smul_subgroupB_le_standardParabolic`).
* With no simple reflections ($`B = G`), every conjugate of every standard parabolic is every
  standard parabolic
  ({forward (full := TauCeti.Examples.TitsSystemConjugateParabolic.conj_smul_standardParabolic_eq_of_simple_eq_empty)}`conj_smul_standardParabolic_eq_of_simple_eq_empty`).
* For a simple reflection $`s` and $`g \in B s B`, $`g B g^{-1} \not\subseteq B`
  ({forward (full := TauCeti.Examples.TitsSystemConjugateParabolic.not_conj_smul_subgroupB_le_self_of_mem_bruhatCell)}`not_conj_smul_subgroupB_le_self_of_mem_bruhatCell`),
  the axiom $`s B s \ne B`; and the reversed inclusion $`J' \subseteq J` fails at $`J = \emptyset`,
  $`J' = S`, $`g = 1` as soon as there is a simple reflection
  ({forward (full := TauCeti.Examples.TitsSystemConjugateParabolic.not_forall_conj_smul_standardParabolic_le_imp_subset)}`not_forall_conj_smul_standardParabolic_le_imp_subset`).
-/

public section

open scoped Pointwise

namespace TauCeti.Examples.TitsSystemConjugateParabolic

open TauCeti TauCeti.TitsSystem

section GL3

variable (k : Type*) [Field k]

/-- *The two maximal standard parabolics of $`\operatorname{GL}_3(k)` are not conjugate*: no
conjugate of the block $`(2, 1)` parabolic $`P_{\{s_0\}}` is the block $`(1, 2)` parabolic
$`P_{\{s_1\}}`.
-/
theorem conj_smul_standardParabolic_ne (g : GL (Fin 3) k) :
    MulAut.conj g • (glTitsSystem k 2).standardParabolic {glTitsSystemSimple k 2 0} ≠
      (glTitsSystem k 2).standardParabolic {glTitsSystemSimple k 2 1} := by
  rw [Ne, conj_standardParabolic_eq_iff, Set.singleton_eq_singleton_iff]
  exact fun h ↦ absurd (glTitsSystemSimple_injective k 2 h.1) (by decide)

/-- *A permutation matrix outside $`W_J` conjugates $`B` out of $`P_J`*: the permutation matrix of
the transposition $`(1\ 2)`, which represents $`s_1 \notin W_{\{s_0\}}`, conjugates the
upper-triangular group out of $`P_{\{s_0\}}`. -/
theorem not_conj_smul_subgroupB_le_standardParabolic :
    ¬ MulAut.conj (glTitsSystemSimpleRep k 2 1 : GL (Fin 3) k) • (glTitsSystem k 2).subgroupB ≤
      (glTitsSystem k 2).standardParabolic {glTitsSystemSimple k 2 0} := by
  rw [conj_smul_subgroupB_le_standardParabolic_iff, coe_mem_standardParabolic_iff,
    Set.image_singleton, Subgroup.mem_closure_singleton]
  rintro ⟨m, hm⟩
  have h := congrArg (fun w ↦ glTitsSystemWeylGroupMulEquivPerm k 2 w 2) hm
  simp only [map_zpow, glTitsSystemWeylGroupMulEquivPerm_glTitsSystemSimple,
    glTitsSystemWeylGroupMulEquivPerm_simpleRep] at h
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide)] at h
  exact absurd h (by decide)

end GL3

section Degenerate

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- *No simple reflections*: when $`S = \emptyset`, so that $`B = G`, every standard parabolic is
{lean}`G` and every conjugate of $`P_J` is $`P_{J'}`. -/
theorem conj_smul_standardParabolic_eq_of_simple_eq_empty (h : T.simple = ∅)
    (J J' : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J = T.standardParabolic J' := by
  have htop (J : Set T.simple) : T.standardParabolic J = ⊤ :=
    top_unique ((T.subgroupB_eq_top_iff.2 h).symm.le.trans (T.subgroupB_le_standardParabolic J))
  rw [htop, htop]
  exact Subgroup.conj_smul_eq_self_of_mem (Subgroup.mem_top g)

/-- *$`s B s \ne B`*: for a simple reflection {lean}`s` and $`g \in B s B`, the conjugate
$`g B g^{-1}` is not contained in $`B`. This is the case $`J = J' = \emptyset` of
{name}`conj_smul_standardParabolic_le_iff`. -/
theorem not_conj_smul_subgroupB_le_self_of_mem_bruhatCell {s : T.WeylGroup} (hs : s ∈ T.simple)
    {g : G} (hg : g ∈ T.bruhatCell s) :
    ¬ MulAut.conj g • T.subgroupB ≤ T.subgroupB := by
  rw [conj_smul_subgroupB_le_self_iff]
  intro hgB
  rw [← SetLike.mem_coe, ← T.bruhatCell_one] at hgB
  exact Set.disjoint_left.1 (T.bruhatCell_one_disjoint_bruhatCell (T.simple_ne_one hs)) hgB hg

/-- *The inclusion of types goes $`J \subseteq J'`*: as soon as there is a simple reflection, the
reversed conclusion $`J' \subseteq J` fails at $`J = \emptyset`, $`J' = S` and $`g = 1`, where
$`g P_J g^{-1} = B \subseteq G = P_S`. -/
theorem not_forall_conj_smul_standardParabolic_le_imp_subset [Nonempty T.simple] :
    ¬ ∀ (J J' : Set T.simple) (g : G),
      MulAut.conj g • T.standardParabolic J ≤ T.standardParabolic J' → J' ⊆ J := by
  intro h
  have hle : MulAut.conj (1 : G) • T.standardParabolic ∅ ≤ T.standardParabolic Set.univ := by
    rw [standardParabolic_univ]
    exact le_top
  obtain ⟨s⟩ := ‹Nonempty T.simple›
  exact h ∅ Set.univ 1 hle (Set.mem_univ s)

end Degenerate

end TauCeti.Examples.TitsSystemConjugateParabolic
