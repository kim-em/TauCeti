/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Submodule.Quotient.Ioo
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
public import TauCeti.LinearAlgebra.Dimension.ProperSubspace
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a vertex of the tree of lattice classes

Let $`O` be a discrete valuation ring with fraction field $`K`, maximal ideal $`\mathfrak{m}` and
residue field $`\kappa`, and let $`V` be a $`K`-vector space. By
{name}`TauCeti.LatticeClass.neighborEquiv`, the neighbours of the class of a full lattice $`L` in
the graph {name}`TauCeti.LatticeClass.graph` on $`O`, $`K` and $`V` correspond to the submodules
strictly between $`\mathfrak{m} L` and $`L`. These in turn correspond to the proper nonzero
subspaces of the reduction $`\kappa \otimes_{O} L \cong L / \mathfrak{m} L` of $`L`
({forward}`TauCeti.LatticeClass.neighborSubspaceEquiv`), a $`\kappa`-vector space of dimension
$`\dim_K V`. In particular every vertex has a neighbour once $`\dim_K V \ge 2`.

When $`V` is a plane, the proper nonzero subspaces of $`\kappa \otimes_{O} L \cong \kappa^2` are its
lines, the points of the projective line over $`\kappa`
({forward}`TauCeti.LatticeClass.neighborProjectivizationEquiv`). If $`\kappa` has $`q` elements,
every vertex of the tree of $`\operatorname{SL}_2(K)` therefore has exactly $`q + 1` neighbours
({forward}`TauCeti.LatticeClass.natCard_neighborSet`).

## Main results

* {forward}`TauCeti.LatticeClass.finrank_residueField_tensorProduct`: for a full lattice $`L`, the
  reduction $`\kappa \otimes_{O} L` has dimension $`\dim_K V`.
* {forward}`TauCeti.LatticeClass.neighborSubspaceEquiv`: the neighbours of the class of $`L`
  correspond to the proper nonzero subspaces of $`\kappa \otimes_{O} L`;
  {forward (full := TauCeti.LatticeClass.one_tmul_mem_neighborSubspaceEquiv_iff)}`one_tmul_mem_neighborSubspaceEquiv_iff`
  reads the subspace of a neighbour on its representative between $`\mathfrak{m} L` and $`L`.
* {forward}`TauCeti.LatticeClass.neighborSet_nonempty`: if $`\dim_K V \ge 2`, every vertex has a
  neighbour.
* {forward}`TauCeti.LatticeClass.neighborProjectivizationEquiv`: for $`\dim_K V = 2`, the neighbours
  of the class of $`L` are the points of the projective line $`\mathbb{P}(\kappa \otimes_{O} L)`;
  {forward (full := TauCeti.LatticeClass.submodule_neighborProjectivizationEquiv)}`submodule_neighborProjectivizationEquiv`
  identifies the point of a neighbour with its line.
* {forward}`TauCeti.LatticeClass.natCard_neighborSet`: for $`\dim_K V = 2` and a residue field with
  $`q` elements, every vertex has $`q + 1` neighbours.

## References

* J.-P. Serre, _Trees_, Springer (1980), Chapter II, §1.1.
* P. Garrett, _Buildings and Classical Groups_, Chapman & Hall (1997), §19.3.
-/

public section

open scoped Pointwise TensorProduct LinearAlgebra.Projectivization
open IsLocalRing (maximalIdeal ResidueField)
open Module

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- *The reduction of a full lattice.* For a full lattice {lean}`L` over a discrete valuation ring
{lean}`O` with residue field $`\kappa`, the $`\kappa`-vector space $`\kappa \otimes_{O} L` has
dimension $`\dim_K V`. -/
theorem finrank_residueField_tensorProduct (L : fullLattices O K V) :
    finrank (ResidueField O) (ResidueField O ⊗[O] L) = finrank K V := by
  have := Submodule.IsLattice.finite K (L : Submodule O V)
  have := Module.IsTorsionFree.trans K (S := O) (M := V)
  rw [finrank_baseChange, Submodule.IsFullLattice.finrank_eq K]

/-- *The neighbours of a lattice class as subspaces.* The classes adjacent to the class of a full
lattice {lean}`L` correspond to the proper nonzero subspaces of the reduction
$`\kappa \otimes_{O} L` of {lean}`L` over the residue field $`\kappa`: the neighbour with
representative $`M` strictly between $`\mathfrak{m} L` and {lean}`L` corresponds to the image of
$`M` in $`\kappa \otimes_{O} L \cong L / \mathfrak{m} L`. -/
noncomputable def neighborSubspaceEquiv (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃
      {W : Submodule (ResidueField O) (ResidueField O ⊗[O] L) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  (neighborEquiv L).trans <|
    (Submodule.iooOrderIsoQuotientOfMapEq _ (by simp)).toEquiv.trans <|
    (submoduleQuotSMulOrderIso L (maximalIdeal O)).toEquiv.subtypeEquiv fun W ↦
      -- `ResidueField O` is by definition `O ⧸ maximalIdeal O`, so `⊥` and `⊤` agree up to
      -- unfolding, which `exact` sees and `simp` does not.
      ((map_eq_bot_iff (submoduleQuotSMulOrderIso L (maximalIdeal O))).not.and
        (map_eq_top_iff (submoduleQuotSMulOrderIso L (maximalIdeal O))).not).symm

/-- *Membership in the subspace of a neighbour.* For $`x \in L`, the vector $`1 \otimes x` of the
reduction $`\kappa \otimes_{O} L` lies in the subspace attached to a neighbour {lean}`y` exactly
when {lean}`x` lies in the representative {lean}`neighborEquiv L y` of {lean}`y` strictly between
$`\mathfrak{m} L` and {lean}`L`. -/
@[simp]
theorem one_tmul_mem_neighborSubspaceEquiv_iff (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) (x : (L : Submodule O V)) :
    (1 : ResidueField O) ⊗ₜ[O] x ∈ (neighborSubspaceEquiv L y).val ↔
      (x : V) ∈ (neighborEquiv L y : Submodule O V) := by
  simp only [neighborSubspaceEquiv, Equiv.trans_apply]
  -- `(1 : ResidueField O)` is by definition `(1 : O ⧸ maximalIdeal O)`.
  exact (one_tmul_mem_submoduleQuotSMulOrderIso_iff L (maximalIdeal O) _ x).trans
    (Submodule.mk_mem_iooOrderIsoQuotientOfMapEq_iff _ _ _ x)

/-- *No leaves.* If $`\dim_K V \ge 2`, every lattice class has a neighbour. -/
theorem neighborSet_nonempty (hV : 2 ≤ finrank K V) (x : LatticeClass O K V) :
    ((graph O K V).neighborSet x).Nonempty := by
  induction x using ind with | h L => ?_
  obtain ⟨W, hW⟩ := Submodule.exists_ne_bot_and_ne_top_of_two_le_finrank
    ((finrank_residueField_tensorProduct L).symm ▸ hV)
  exact ⟨_, ((neighborSubspaceEquiv L).symm ⟨W, hW⟩).property⟩

/-- *The neighbours of a vertex of the tree.* When {lean}`V` is a plane, the classes adjacent to the
class of a full lattice {lean}`L` correspond to the points of the projective line
$`\mathbb{P}(\kappa \otimes_{O} L)` over the residue field $`\kappa`. -/
noncomputable def neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V) :
    (graph O K V).neighborSet (mk L) ≃ ℙ (ResidueField O) (ResidueField O ⊗[O] L) :=
  (neighborSubspaceEquiv L).trans <|
    (Equiv.subtypeEquivRight fun W ↦ W.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two
      ((finrank_residueField_tensorProduct L).trans hV)).trans
    (Projectivization.equivSubmodule _ _).symm

/-- The point of $`\mathbb{P}(\kappa \otimes_{O} L)` attached to a neighbour {lean}`y` is the line
{lean}`neighborSubspaceEquiv L y` of $`\kappa \otimes_{O} L`. -/
@[simp]
theorem submodule_neighborProjectivizationEquiv (hV : finrank K V = 2) (L : fullLattices O K V)
    (y : (graph O K V).neighborSet (mk L)) :
    (neighborProjectivizationEquiv hV L y).submodule = (neighborSubspaceEquiv L y).val :=
  Projectivization.submodule_mk'' _ _

/-- *The tree of $`\operatorname{SL}_2` is $`(q + 1)`-regular.* When {lean}`V` is a plane and the
residue field of {lean}`O` has $`q` elements, every lattice class has exactly $`q + 1` neighbours.
-/
theorem natCard_neighborSet [Finite (ResidueField O)] (hV : finrank K V = 2)
    (x : LatticeClass O K V) :
    Nat.card ((graph O K V).neighborSet x) = Nat.card (ResidueField O) + 1 := by
  induction x using ind with | h L => ?_
  rw [Nat.card_congr (neighborProjectivizationEquiv hV L),
    Projectivization.card_of_finrank_two _ _ ((finrank_residueField_tensorProduct L).trans hV)]

end TauCeti.LatticeClass
