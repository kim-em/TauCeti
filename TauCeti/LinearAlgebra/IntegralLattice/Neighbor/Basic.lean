/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Index
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# Kneser neighbors

Two integral lattices $`L` and $`M` on the same rational quadratic space are $`p`-neighbors when
their intersection $`L \cap M` has index $`p` in each of them. Neighbor steps are the moves of
Kneser's method for exploring a genus. This file defines the relation, proves that it is symmetric,
that $`1`-neighbors are equal, and that neighbors have equal determinants: the determinant of
$`L \cap M` is both $`p^2 \det L` and $`p^2 \det M`. In particular a neighbor of a unimodular
lattice is unimodular.

The intersection $`L \cap M` is the integral lattice {name}`TauCeti.IntegralLattice.inf` from
{module}`TauCeti.LinearAlgebra.IntegralLattice.Restriction`, carrying the form of $`L`.

## Main definitions

* {forward}`TauCeti.IntegralLattice.IsNeighbor`: Kneser's $`p`-neighbor relation.

## Main results

* {forward}`TauCeti.IntegralLattice.IsNeighbor.symm`: the neighbor relation is symmetric.
* {forward}`TauCeti.IntegralLattice.IsNeighbor.transport`: neighbors transport along rational linear
  equivalences.
* {forward}`TauCeti.IntegralLattice.isNeighbor_one_iff`: $`1`-neighbors are equal.
* {forward}`TauCeti.IntegralLattice.IsNeighbor.determinant_eq`: neighbors have equal determinants.
* {forward}`TauCeti.IntegralLattice.IsNeighbor.isUnimodular_iff`: neighbors are unimodular together.

## References

* M. Kneser, _Klassenzahlen definiter quadratischer Formen_, Arch. Math. 8 (1957), 241--250.
* M. Kneser, _Quadratische Formen_, revised with R. Scharlau, Springer (2002), §28.
* J. Voight, _Kneser's method of neighbors_, arXiv:2308.11566.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L M : IntegralLattice V)

/-- *Kneser neighbors.* Integral lattices {lean}`L` and {lean}`M` on the same rational quadratic
space are {lean}`p`-neighbors when their intersection has index {lean}`p` in each of them, that is
$`[L : L \cap M] = [M : L \cap M] = p`. -/
structure IsNeighbor (p : ℕ) : Prop where
  /-- Neighbors carry the same rational form. -/
  form_eq : L.form = M.form
  /-- The intersection has index {lean}`p` in {lean}`L`. -/
  relIndex_inf_left : (L.carrier ⊓ M.carrier).toAddSubgroup.relIndex L.carrier.toAddSubgroup = p
  /-- The intersection has index {lean}`p` in {lean}`M`. -/
  relIndex_inf_right : (L.carrier ⊓ M.carrier).toAddSubgroup.relIndex M.carrier.toAddSubgroup = p

variable {L M} {p : ℕ}

/-- The neighbor relation is symmetric. -/
@[symm]
theorem IsNeighbor.symm (h : L.IsNeighbor M p) : M.IsNeighbor L p where
  form_eq := h.form_eq.symm
  relIndex_inf_left := by rw [inf_comm]; exact h.relIndex_inf_right
  relIndex_inf_right := by rw [inf_comm]; exact h.relIndex_inf_left

/-- {lean}`M` is a {lean}`p`-neighbor of {lean}`L` exactly when {lean}`L` is a {lean}`p`-neighbor of
{lean}`M`. -/
theorem isNeighbor_comm : L.IsNeighbor M p ↔ M.IsNeighbor L p :=
  ⟨.symm, .symm⟩

/-- *Neighbors transport along rational linear equivalences.* Transporting two {lean}`p`-neighbors
along the same equivalence of their ambient spaces gives {lean}`p`-neighbors. -/
theorem IsNeighbor.transport {W : Type*} [AddCommGroup W] [Module ℚ W] (h : L.IsNeighbor M p)
    (e : V ≃ₗ[ℚ] W) : (L.transport e).IsNeighbor (M.transport e) p := by
  -- Transport is injective on carriers, so it preserves the relative index of an intersection.
  have hrel (A B : IntegralLattice V) :
      ((A.transport e).carrier ⊓ (B.transport e).carrier).toAddSubgroup.relIndex
        (A.transport e).carrier.toAddSubgroup =
        (A.carrier ⊓ B.carrier).toAddSubgroup.relIndex A.carrier.toAddSubgroup := by
    rw [transport_carrier, transport_carrier, ← Submodule.map_inf _ (e.restrictScalars ℤ).injective,
      Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
      AddSubgroup.relIndex_map_map_of_injective _ _ (e.restrictScalars ℤ).injective]
  refine ⟨by rw [transport_form, transport_form, h.form_eq], ?_, ?_⟩
  · rw [hrel]
    exact h.relIndex_inf_left
  · rw [inf_comm, hrel, inf_comm]
    exact h.relIndex_inf_right

/-- The common index of two neighbors is nonzero, since the intersection of two lattices on the
same rational space has finite index in each. -/
theorem IsNeighbor.ne_zero (h : L.IsNeighbor M p) : p ≠ 0 :=
  h.relIndex_inf_left ▸ AddSubgroup.relIndex_ne_zero

/-- Two integral lattices are $`1`-neighbors exactly when they are equal. -/
@[simp]
theorem isNeighbor_one_iff : L.IsNeighbor M 1 ↔ L = M := by
  constructor
  · intro h
    have hLM := AddSubgroup.relIndex_eq_one.mp h.relIndex_inf_left
    have hML := AddSubgroup.relIndex_eq_one.mp h.relIndex_inf_right
    refine ext (le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)) h.form_eq
    · exact (hLM hx).2
    · exact (hML hx).1
  · rintro rfl
    refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- *Neighbors have equal determinants.* The intersection $`L \cap M` has determinant
$`[L : L \cap M]^2 \det L = [M : L \cap M]^2 \det M`, and both indices equal the nonzero integer
{lean}`p`. -/
theorem IsNeighbor.determinant_eq (h : L.IsNeighbor M p) : L.determinant = M.determinant := by
  have hL := (L.inf M).determinant_eq_mul_relIndex_sq L (inf_form L M)
    ((inf_carrier L M).trans_le inf_le_left)
  have hM := (L.inf M).determinant_eq_mul_relIndex_sq M ((inf_form L M).trans h.form_eq)
    ((inf_carrier L M).trans_le inf_le_right)
  rw [inf_carrier, h.relIndex_inf_left] at hL
  rw [inf_carrier, h.relIndex_inf_right] at hM
  exact mul_right_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr h.ne_zero)) (hL.symm.trans hM)

/-- Neighbors have equal discriminants. -/
theorem IsNeighbor.discriminant_eq (h : L.IsNeighbor M p) : L.discriminant = M.discriminant := by
  rw [discriminant_def, discriminant_def, h.determinant_eq]

/-- *Neighbors of unimodular lattices are unimodular*, since neighbors have equal
discriminants. -/
theorem IsNeighbor.isUnimodular (h : L.IsNeighbor M p) (hL : L.IsUnimodular) :
    M.IsUnimodular := by
  let : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  let : M.IsNondegenerate := ⟨h.form_eq ▸ hL.nondegenerate⟩
  rw [M.isUnimodular_iff_discriminant_eq_one, ← h.discriminant_eq,
    ← L.isUnimodular_iff_discriminant_eq_one]
  exact hL

/-- Two neighbors are unimodular together. -/
theorem IsNeighbor.isUnimodular_iff (h : L.IsNeighbor M p) : L.IsUnimodular ↔ M.IsUnimodular :=
  ⟨h.isUnimodular, h.symm.isUnimodular⟩

end TauCeti.IntegralLattice
