/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Dominance triangularity for maps out of a Specht module

A nonzero map of representations from the Specht module $`S^{lam}` to the Young permutation module
$`M^{\mu}` forces the shape of $`lam` to dominate $`\mu`
({forward}`TauCeti.dominates_of_intertwiningMap_ne_zero`). Equivalently,
$`\operatorname{Hom}(S^{lam}, M^{\mu})` vanishes unless $`lam` dominates $`\mu`: the matrix of
multiplicities of the Specht modules in the permutation modules is triangular for the dominance
order. This is the shape-comparison half of the classification of the Specht modules, and it is what
turns James's dominance lemma of {module}`TauCeti.RepresentationTheory.Symmetric.Dominance` into a
statement about maps.

The proof has two steps beyond that lemma.

* *Off the tabloid basis.* James's dominance lemma sees the column antisymmetrizer $`b_t` only on a
  single tabloid. When $`lam` fails to dominate $`\mu` the lemma says $`b_t` kills every tabloid, so
  by linearity it kills all of $`M^{\mu}`; that extension lives beside the lemma itself, as
  {name}`TauCeti.YoungTableau.dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero`.
* *Producing a preimage of the polytabloid inside $`S^{lam}`.* The polytabloid is
  $`e_t = b_t \cdot \{t\}`, but the tabloid $`\{t\}` is not in the Specht module, so $`b_t` cannot
  be moved across a map defined only on $`S^{lam}`. The tabloid form supplies an invariant
  complement $`M^{lam} = S^{lam} \oplus W` ({name}`TauCeti.isCompl_orthogonalSubrepresentation`);
  splitting $`\{t\}` along it and applying $`b_t` to both summands, the $`W`-part lands in
  $`S^{lam} \sqcap W = \bot`, so the $`S^{lam}`-part $`e` already satisfies $`b_t\cdot e = e_t`
  ({forward}`TauCeti.YoungTableau.exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid`).

With those, a nonzero $`f : S^{lam} \to M^{\mu}` is injective, because $`S^{lam}` is irreducible, so
$`f e \ne 0` and $`b_t \cdot f e = f (b_t \cdot e) = f e_t \ne 0`, and the first step applies.

Combining the theorem with itself in both directions is what shows the Specht modules of distinct
shapes to be non-isomorphic; that combination needs the Specht module of a partition of $`n`
presented inside the permutation module of the _same_ index type {forward_lean}`Fin n`, and is not
carried out here.

## Main results

* {forward}`TauCeti.YoungTableau.exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid`: the
  polytabloid is $`b_t` applied to a vector already inside the Specht module.
* {forward}`TauCeti.dominates_of_intertwiningMap_ne_zero`: a nonzero map $`S^{lam} \to M^{\mu}`
  forces dominance.
* {forward}`TauCeti.intertwiningMap_eq_zero_of_not_dominates`: the contrapositive, as the vanishing
  of the whole $`\operatorname{Hom}` space.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 4.
* B. E. Sagan, _The Symmetric Group_, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open scoped BigOperators

variable {lam : YoungDiagram}

namespace YoungTableau

/-! ### A preimage of the polytabloid inside the Specht module -/

/-- *The polytabloid is already in the image of the column antisymmetrizer on $`S^{lam}`.* Splitting
the tabloid $`\{t\}` as $`e + w` along the invariant orthogonal decomposition
$`M^{lam} = S^{lam} \oplus (S^{lam})^{\perp}` and applying $`b_t`, the two images stay in their
summands while their sum is the polytabloid $`e_t`, which lies in $`S^{lam}`; so the second image
lies in the intersection of the two summands and vanishes.

This is what lets $`b_t` be moved across a map that is defined only on the Specht module: the
tabloid $`\{t\}` itself is not available there, but $`e` is. -/
theorem exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid (t : YoungTableau lam) :
    ∃ e ∈ (spechtSubrepresentation (R := ℚ) lam).toSubmodule,
      (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom (columnAntisymmetrizer (R
        := ℚ) t) e =
        polytabloid (R := ℚ) t := by
  have hc : IsCompl (spechtSubrepresentation (R := ℚ) lam)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)) :=
    isCompl_orthogonalSubrepresentation _
  have hstable : ∀ (σ : Subrepresentation (permutationModule (R := ℚ) (shapePartition lam)).ρ)
      (g : Equiv.Perm (Fin lam.card)), ∀ v ∈ σ.toSubmodule,
      (permutationModule (R := ℚ) (shapePartition lam)).ρ g v ∈ σ.toSubmodule :=
    fun σ g _ hv => σ.apply_mem_toSubmodule g hv
  -- split the tabloid along the invariant decomposition
  have hsup : MonoidAlgebra.single (tabloid t) (1 : ℚ) ∈
      (spechtSubrepresentation (R := ℚ) lam).toSubmodule ⊔
        (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule := by
    have h := congrArg Subrepresentation.toSubmodule hc.sup_eq_top
    rw [Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_top] at h
    rw [h]
    exact Submodule.mem_top
  obtain ⟨e, he, w, hw, hsum⟩ := Submodule.mem_sup.mp hsup
  refine ⟨e, he, ?_⟩
  -- the two images stay in their summands
  have hmemS : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) e ∈
      (spechtSubrepresentation (R := ℚ) lam).toSubmodule :=
    Representation.asAlgebraHom_mem_of_forall_mem _ _ (hstable _) e he _
  have hmemW : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) w ∈
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule :=
    Representation.asAlgebraHom_mem_of_forall_mem _ _ (hstable _) w hw _
  -- their sum is the polytabloid, so the second image lies in both summands
  have hadd : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) e +
      (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom (columnAntisymmetrizer (R
        := ℚ) t) w =
      polytabloid (R := ℚ) t := by
    rw [← map_add, hsum, polytabloid_def]
  have hmemW' : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := ℚ) t) w ∈ (spechtSubrepresentation (R := ℚ) lam).toSubmodule
        := by
    have : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := ℚ) t) w =
        polytabloid (R := ℚ) t -
          (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
            (columnAntisymmetrizer (R := ℚ) t) e := by
      rw [← hadd]
      exact (add_sub_cancel_left _ _).symm
    rw [this]
    exact Submodule.sub_mem _ (polytabloid_mem_spechtSubrepresentation t) hmemS
  have hdisj : Disjoint (spechtSubrepresentation (R := ℚ) lam).toSubmodule
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule :=
    disjoint_iff.mpr (by
      rw [← Subrepresentation.toSubmodule_inf, hc.inf_eq_bot, Subrepresentation.toSubmodule_bot])
  rw [← hadd, Submodule.disjoint_def.mp hdisj _ hmemW' hmemW, add_zero]

end YoungTableau

/-! ### Dominance from a nonzero map out of the Specht module -/

open YoungTableau

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-- *The dominance triangularity of maps out of a Specht module.* A nonzero map of representations
from the Specht module of {lean}`lam` to the Young permutation module $`M^{\mu}` forces the shape of
{lean}`lam` to dominate {lean}`μ`.

The Specht module is irreducible, so {lean}`f` is injective. Pick a {lean}`lam`-tableau $`t` and a
vector $`e` of $`S^{lam}` with $`b_t \cdot e = e_t`; then $`f e_t \ne 0` and, because {lean}`f`
intertwines the actions, $`b_t \cdot f e = f (b_t \cdot e) = f e_t`, so $`b_t` does not annihilate
$`M^{\mu}` and James's dominance lemma applies. -/
theorem dominates_of_intertwiningMap_ne_zero (μ : lam.card.Partition)
    {f : Representation.IntertwiningMap (spechtSubrepresentation (R := ℚ) lam).toRepresentation
      (permutationModule (R := ℚ) μ).ρ} (hf : f ≠ 0) :
    (shapePartition lam).Dominates μ := by
  obtain ⟨t⟩ := YoungTableau.nonempty lam
  obtain ⟨e, he, hbe⟩ := exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid t
  have : (spechtSubrepresentation (R := ℚ) lam).toRepresentation.IsIrreducible :=
    isIrreducible_spechtSubrepresentation lam
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  -- the signed sum of the column translates of `e` is the polytabloid, hence nonzero
  set E : (spechtSubrepresentation (R := ℚ) lam).toSubmodule :=
    ∑ q : colSubgroup t, ((Equiv.Perm.sign (q : Equiv.Perm (Fin lam.card)) : ℤ) : ℚ) •
      (spechtSubrepresentation (R := ℚ) lam).toRepresentation q ⟨e, he⟩ with hE
  -- the action on the Specht module is the restriction of the ambient action
  have hact : ∀ (g : Equiv.Perm (Fin lam.card)) (v : (spechtSubrepresentation (R := ℚ)
    lam).toSubmodule),
      ((spechtSubrepresentation (R := ℚ) lam).toRepresentation g v :
          (permutationModule (R := ℚ) (shapePartition lam)).V) =
        (permutationModule (R := ℚ) (shapePartition lam)).ρ g v :=
    fun g v =>
      LinearMap.coe_restrict_apply ((spechtSubrepresentation (R := ℚ) lam).apply_mem_toSubmodule
        g) v
  have hEcoe : (E : (permutationModule (R := ℚ) (shapePartition lam)).V) = polytabloid (R := ℚ)
    t := by
    rw [hE, ← hbe, asAlgebraHom_columnAntisymmetrizer_apply]
    push_cast
    exact Finset.sum_congr rfl fun q _ => by rw [hact]
  have hEne : E ≠ 0 := fun h =>
    polytabloid_ne_zero t (by rw [← hEcoe, h, ZeroMemClass.coe_zero])
  -- and `f` carries it to `b_t` applied to `f ⟨e, he⟩`
  have hfE : (permutationModule (R := ℚ) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := ℚ) t) (f
    ⟨e, he⟩)
    = f E := by
    rw [asAlgebraHom_columnAntisymmetrizer_apply, hE, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [map_smul, f.isIntertwining]
  refine dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero t μ
    (x := f ⟨e, he⟩) ?_
  rw [hfE]
  exact fun h => hEne (hinj (h.trans (map_zero f).symm))

/-- *The $`\operatorname{Hom}` space vanishes off the dominance order.* If the shape of {lean}`lam`
does not dominate {lean}`μ`, every map of representations from the Specht module of {lean}`lam` to
$`M^{\mu}` is zero. -/
theorem intertwiningMap_eq_zero_of_not_dominates (μ : lam.card.Partition)
    (h : ¬(shapePartition lam).Dominates μ)
    (f : Representation.IntertwiningMap (spechtSubrepresentation (R := ℚ) lam).toRepresentation
      (permutationModule (R := ℚ) μ).ρ) :
    f = 0 := by
  by_contra hf
  exact h (dominates_of_intertwiningMap_ne_zero μ hf)

end TauCeti
