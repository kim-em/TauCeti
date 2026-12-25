/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Freeness and dimension of an exterior algebra

Mathlib records the graded pieces of an exterior algebra in full: {name}`exteriorPower.instFree`
says that $`\bigwedge^n_R M` is free when $`M` is, and {name}`exteriorPower.finrank_eq` computes its
rank as $`\binom{\operatorname{finrank}(R, M)}{n}`. It also builds the basis
{name}`Module.Basis.ExteriorAlgebra` of the whole algebra, indexed by the _finite subsets_ of the
index set of a basis of $`M`. This file records the consequences for the whole algebra:
{name}`ExteriorAlgebra` of $`R` and $`M` is a free module when $`M` is free, hence without
$`\mathbb{Z}`-torsion when $`R` has none, a finite module when $`M` is finite, and of rank
$`2^{\operatorname{finrank}(R, M)}` when $`M` is finite free.

The rank count is {name}`Fintype.card_finset`, the observation that a finite set with $`n` elements
has $`2^n` subsets, which is the same $`\sum_k \binom{n}{k} = 2^n` that summing
{name}`exteriorPower.finrank_eq` over the graded pieces would give. These counts are what the
dimension count for a Clifford algebra rests on: over a ring in which $`2` is invertible,
{name (scope := "Mathlib.LinearAlgebra.CliffordAlgebra.Contraction")}`CliffordAlgebra.equivExterior`
identifies {name}`CliffordAlgebra` of $`Q` with {name}`ExteriorAlgebra` of $`R` and $`M` as a
module, so every rank statement about the Clifford algebra is a rank statement about the exterior
algebra transported along that isomorphism. See
{module -checked}`TauCeti.LinearAlgebra.CliffordAlgebra.Dimension`.

No invertibility of $`2` is needed here: the exterior algebra of a free module has a basis over any
commutative ring.

## Main results

* {forward}`TauCeti.ExteriorAlgebra.instFree`: the exterior algebra of a free module is free.
* {forward}`TauCeti.ExteriorAlgebra.instHasUniqueDiv`: the exterior algebra of a free module over a
  ring without $`\mathbb{Z}`-torsion has no $`\mathbb{Z}`-torsion.
* {forward}`TauCeti.ExteriorAlgebra.instFinite`: the exterior algebra of a finite module is a finite
  module.
* {forward}`TauCeti.ExteriorAlgebra.finrank_eq_two_pow`:
  $`\operatorname{finrank}(R, \bigwedge_R M) = 2^{\operatorname{finrank}(R, M)}`.
* {forward}`TauCeti.ExteriorAlgebra.finrank_exteriorPower_sup`: over a field, exterior powers of two
  distinct degrees meet in zero, so their sum has dimension $`\binom{n}{i} + \binom{n}{j}`;
  {forward}`TauCeti.ExteriorAlgebra.finrank_one_sup_exteriorPower_finrank`: the scalars and the top
  exterior power of a nonzero finite-dimensional space span a plane.
-/

public section

open Module

universe u v

namespace TauCeti

namespace ExteriorAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior algebra of a free module is free, on the finite subsets of a basis index set. -/
instance instFree [Module.Free R M] : Module.Free R (ExteriorAlgebra R M) :=
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  .of_basis (Free.chooseBasis R M).ExteriorAlgebra

/-- The exterior algebra of a free module over a ring without $`\mathbb{Z}`-torsion, for instance of
a free $`\mathbb{Z}`-module or of a free module over a domain of characteristic zero, has no
$`\mathbb{Z}`-torsion: as an additive group it is a direct sum of copies of the ring. -/
instance instHasUniqueDiv [HasUniqueDiv R] [Module.Free R M] :
    HasUniqueDiv (ExteriorAlgebra R M) :=
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  Function.Injective.hasUniqueDiv (Free.chooseBasis R M).ExteriorAlgebra.repr.toAddMonoidHom
    (Free.chooseBasis R M).ExteriorAlgebra.repr.injective

/-- The exterior algebra of a finite module is a finite module. -/
instance instFinite [Module.Finite R M] : Module.Finite R (ExteriorAlgebra R M) := by
  -- A surjection `(Fin n → R) → M` induces a surjection of exterior algebras, and the exterior
  -- algebra of `Fin n → R` has a finite basis.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : Module.Finite R (ExteriorAlgebra R (Fin n → R)) :=
    .of_basis (Pi.basisFun R (Fin n)).ExteriorAlgebra
  exact .of_surjective (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map_surjective_iff.2 hf)

/-- The exterior algebra of a finite free module of rank $`n` has rank $`2^n`. -/
theorem finrank_eq_two_pow [Nontrivial R] [Module.Free R M] [Module.Finite R M] :
    finrank R (ExteriorAlgebra R M) = 2 ^ finrank R M := by
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  rw [finrank_eq_card_basis (Free.chooseBasis R M).ExteriorAlgebra, Fintype.card_finset,
    finrank_eq_card_chooseBasisIndex]

section Field

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a field, the exterior powers of two distinct degrees $`i \ne j` meet in zero, so their sum
has dimension $`\binom{n}{i} + \binom{n}{j}` for $`n = \operatorname{finrank}(K, V)`. -/
theorem finrank_exteriorPower_sup {i j : ℕ} (hij : i ≠ j) :
    finrank K ↥(⋀[K]^i V ⊔ ⋀[K]^j V) = (finrank K V).choose i + (finrank K V).choose j := by
  have hdisj : Disjoint (⋀[K]^i V) (⋀[K]^j V) :=
    (DirectSum.Decomposition.isInternal fun k : ℕ ↦ ⋀[K]^k V).submodule_iSupIndep.pairwiseDisjoint
      hij
  have := Submodule.finrank_sup_add_finrank_inf_eq (⋀[K]^i V) (⋀[K]^j V)
  rwa [hdisj.eq_bot, finrank_bot, add_zero, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
    at this

/-- *The scalars and the top exterior power span a plane*: for a nonzero finite-dimensional space
{lean}`V`, the scalars $`1 = \bigwedge^0 V` and the top exterior power $`\bigwedge^n V`,
$`n = \operatorname{finrank}(K, V)`, are lines in different degrees. -/
theorem finrank_one_sup_exteriorPower_finrank (h : finrank K V ≠ 0) :
    finrank K ↥(1 ⊔ ⋀[K]^(finrank K V) V) = 2 := by
  have hone : (1 : Submodule K (ExteriorAlgebra K V)) = ⋀[K]^0 V := (pow_zero _).symm
  rw [hone, finrank_exteriorPower_sup h.symm, Nat.choose_zero_right, Nat.choose_self]

end Field

end ExteriorAlgebra

end TauCeti
