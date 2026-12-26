/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized
import scripts.DocRoles

set_option doc.verso true

/-!
# Corestriction of trivialised cocycles

A trivialised cocycle $`(f, z)` for a $`G`-set $`X` and a set $`I \subseteq G` is a continuous
$`z : G \to M` vanishing on $`I` together with $`f : X \to M` satisfying
$`g \cdot f x = f (g \cdot x) + z g` ({name}`TauCeti.ContCohomology.trivializedCocycles`).

Let $`P` be an open subgroup of finite index, $`t : G / P \to G` a transversal and
$`\mathcal{l}^t_u(g)` the transversal word {name}`TauCeti.lWord`. A trivialised cocycle $`(f, c)` of
$`P` gives the trivialised cocycle
$`(y \mapsto \sum_u t(u) \cdot f(t(u)^{-1} \cdot y), \operatorname{cor}^1_t(c))` of $`G`, with
$`\operatorname{cor}^1_t` the degree-one corestriction cochain
{name}`TauCeti.ContCohomology.cochainsCor1`. For the vanishing on $`I`, the set $`I` must lie in
$`P` and be stable under conjugation; then every $`g \in I` fixes each coset of $`P`, and each
transversal word of $`g` is a conjugate of $`g`.

## Main results

* {forward}`TauCeti.ContCohomology.TrivializedCocycles.cor`: corestriction of trivialised cocycles
  from an open subgroup of finite index, as an additive map.
* {forward}`TauCeti.ContCohomology.TrivializedCocycles.val_cor`: its two components.

## Provenance

The construction is adapted from the source's corestriction lemma for trivialised cocycles of
discrete modules in
[grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean][SplitPrimeReciprocity] of
https://github.com/lsernau/grh-lean at commit [72fead1][grhlean-72fead1] (Apache 2.0, Copyright 2026
Anthropic, PBC). There the coefficients are discrete modules and $`G` is a topological group. Here
the coefficients are topological abelian groups, and continuity of the corestricted cocycle needs
only {name}`SeparatelyContinuousMul` for $`G`, openness of $`P` and continuity of each translation
$`m \mapsto g \cdot m`. The coset lemma used for the transversal words of the source is
{name}`TauCeti.lWord_mem`.

[SplitPrimeReciprocity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.ContCohomology.TrivializedCocycles

open MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {X M : Type*}
  [MulAction G X] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousConstSMul G M] {I : Set G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable (P : Subgroup G) [P.FiniteIndex] (hP : IsOpen (P : Set G)) (t : G ⧸ P → G)
  (ht : ∀ u : G ⧸ P, (QuotientGroup.mk (t u) : G ⧸ P) = u) (hIP : I ⊆ P)
  (hI : ∀ g ∈ I, ∀ s : G, s⁻¹ * g * s ∈ I)

include hP hIP hI in
/-- The two components of the corestriction of a trivialised cocycle of {lean}`P` form a trivialised
cocycle of {lean}`G`. -/
private theorem cor_mem {p : (X → M) × (P → M)}
    (hp : p ∈ trivializedCocycles X (Subtype.val ⁻¹' I) M) :
    (fun y ↦ ∑ u : G ⧸ P, t u • p.1 ((t u)⁻¹ • y), cochainsCor1 G M P t ht p.2) ∈
      trivializedCocycles X I M := by
  obtain ⟨hc, hcI, hlaw⟩ := mem_trivializedCocycles_iff.mp hp
  refine mem_trivializedCocycles_iff.mpr
    ⟨continuous_cochainsCor1 G M P t ht hP hc, fun g hg ↦ ?_, fun g y ↦ ?_⟩
  · -- Every conjugate of `g` lies in `P`: `g` fixes each coset, and each word is a conjugate.
    dsimp only
    rw [cochainsCor1_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h_mem : lWord P t u g ∈ I := by
      rw [lWord_eq_conj_of_forall_conj_mem P t (fun s ↦ hIP (hI g hg s))]
      exact hI g hg (t u)
    rw [hcI _ h_mem, smul_zero]
  · -- Match the term of the coset `g⁻¹ • v` on the left with the term of `v` on the right.
    simp only [cochainsCor1_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (toPerm g⁻¹) _ _ fun v ↦ ?_).symm
    have hw := hlaw ⟨lWord P t v g, lWord_mem P t ht v g⟩ ((t (g⁻¹ • v))⁻¹ • y)
    have h_point : lWord P t v g • (t (g⁻¹ • v))⁻¹ • y = (t v)⁻¹ • g • y := by
      simp only [lWord_def, mul_smul, smul_inv_smul]
    simp only [Subgroup.mk_smul] at hw
    rw [h_point] at hw
    rw [toPerm_apply, smul_smul g, ← transversal_mul_lWord P t v g, mul_smul, hw, smul_add]

include hP hIP hI in
/-- *Corestriction of trivialised cocycles.* Let {lean}`P` be an open subgroup of finite index with
a transversal {lean}`t`, and let $`I \subseteq P` be stable under conjugation. A trivialised cocycle
$`(f, c)` of {lean}`P` for {lean}`I` goes to the trivialised cocycle of {lean}`G` for {lean}`I`
whose components are $`y \mapsto \sum_u t(u) \cdot f(t(u)^{-1} \cdot y)` and the corestriction
$`\operatorname{cor}^1_t(c)`. -/
noncomputable def cor :
    trivializedCocycles X (Subtype.val ⁻¹' I : Set P) M →+ trivializedCocycles X I M where
  toFun p := ⟨(fun y ↦ ∑ u : G ⧸ P, t u • p.val.1 ((t u)⁻¹ • y),
    cochainsCor1 G M P t ht p.val.2), cor_mem P hP t ht hIP hI p.property⟩
  map_zero' := by
    apply Subtype.ext
    ext <;> simp
  map_add' p q := by
    apply Subtype.ext
    ext <;> simp [smul_add, Finset.sum_add_distrib]

include hP hIP hI in
/-- The components of the corestriction of a trivialised cocycle. -/
@[simp] theorem val_cor (p : trivializedCocycles X (Subtype.val ⁻¹' I : Set P) M) :
    (cor P hP t ht hIP hI p).val =
      (fun y ↦ ∑ u : G ⧸ P, t u • p.val.1 ((t u)⁻¹ • y), cochainsCor1 G M P t ht p.val.2) :=
  (rfl)

end TauCeti.ContCohomology.TrivializedCocycles
