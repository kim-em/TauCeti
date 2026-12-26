/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattices in matrix representations

Let $`K` be a commutative algebra over a commutative ring $`O`. A representation $`u`, a monoid hom
from $`G` to {forward_lean}`Matrix n n O`, is a _lattice in_ $`r`, a monoid hom from $`G` to
{forward_lean}`Matrix n n K` ({forward}`MonoidHom.IsLatticeIn`) if one
$`P \in \operatorname{GL} n K` conjugates every $`r(g)` to the image of $`u(g)` in
{forward_lean}`Matrix n n K`. This is the matrix form of an integral model: for a continuous
representation on a vector space with a stable lattice $`\Lambda`,
{name (scope := "TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic")}`TauCeti.GaloisLattice.IntegralModel`
records $`\Lambda`, and
{name (scope := "TauCeti.RepresentationTheory.Continuous.IntegralModel.Matrix")}`TauCeti.GaloisLattice.IntegralModel.toGL`
is the matrix form in a basis of $`\Lambda`.

## Main definitions

* {forward}`MonoidHom.IsLatticeIn`: $`u` is conjugate to $`r` in $`\operatorname{GL}(n, K)`.

## Main results

* {forward}`MonoidHom.isLatticeIn_iff`: the defining property of {forward}`MonoidHom.IsLatticeIn`.
* {forward}`MonoidHom.IsLatticeIn.charpoly_eq_map`: a lattice has the same characteristic
  polynomials.
* {forward}`MonoidHom.exists_conj_apply_eq_map_of_mem`: if the entries of all
  $`P^{-1} \cdot r(g) \cdot P` lie in a subalgebra $`A`, then $`P` conjugates $`r` to a
  representation with entries in $`A`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean][SemisimpleRepresentations],
declarations the source's New.Selmer.IsLatticeIn (here {forward}`MonoidHom.IsLatticeIn`), the
source's New.Selmer.IsLatticeIn.charpoly_eq_map (here
{forward}`MonoidHom.IsLatticeIn.charpoly_eq_map`).

[SemisimpleRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean
-/

public section

open Matrix

variable {G n : Type*} [Fintype n] [DecidableEq n]

namespace MonoidHom

variable {O K : Type*} [CommRing O] [CommRing K]

variable [Algebra O K]

/-- The representation {lean}`u` with entries in {lean}`O` is a _lattice in_ {lean}`r`: there is one
$`P \in \operatorname{GL} n K` with $`P^{-1} \cdot r(g) \cdot P = u(g)` for every $`g`, where
$`u(g)` is read in {lean}`K` through {lean}`algebraMap O K`. -/
def IsLatticeIn [Monoid G] (u : G →* Matrix n n O) (r : G →* Matrix n n K) : Prop :=
  ∃ P : GL n K, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap O K)

/-- The defining property of {name}`MonoidHom.IsLatticeIn`: one $`P \in \operatorname{GL} n K`
conjugates every $`r(g)` to the image of $`u(g)`. -/
theorem isLatticeIn_iff [Monoid G] {u : G →* Matrix n n O} {r : G →* Matrix n n K} :
    u.IsLatticeIn r ↔ ∃ P : GL n K, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap O K) :=
  (Iff.rfl)

/-- If {lean}`u` is a lattice in {lean}`r`, then the characteristic polynomial of {lean}`r g` is the
image of that of {lean}`u g`. -/
theorem IsLatticeIn.charpoly_eq_map [Monoid G] {u : G →* Matrix n n O} {r : G →* Matrix n n K}
    (h : u.IsLatticeIn r) (g : G) :
    (r g).charpoly = (u g).charpoly.map (algebraMap O K) := by
  obtain ⟨P, hP⟩ := h
  rw [← charpoly_map, ← hP g, coe_units_inv, charpoly_units_conj']

/-- If the entries of $`P^{-1} \cdot r(g) \cdot P` lie in a subalgebra {lean}`A` for every $`g`,
then there is a representation $`u` with entries in {lean}`A` and
$`P^{-1} \cdot r(g) \cdot P = u(g)` in {lean}`Matrix n n K`; in particular $`u` is a lattice in
{lean}`r` ({name}`MonoidHom.IsLatticeIn`) ({name}`MonoidHom.isLatticeIn_iff`). -/
theorem exists_conj_apply_eq_map_of_mem [Monoid G] {R : Type*} [CommRing R] [Algebra R K]
    {A : Subalgebra R K} (r : G →* Matrix n n K) (P : GL n K)
    (h : ∀ g i j, ((P⁻¹).val * r g * P.val) i j ∈ A) :
    ∃ u : G →* Matrix n n A, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap A K) := by
  -- Lift the conjugate `r.conj P⁻¹` through the injective entrywise inclusion
  -- `Matrix n n A →* Matrix n n K`.
  let f : Matrix n n A →* Matrix n n K := (algebraMap A K).mapMatrix.toMonoidHom
  have hf (M : Matrix n n A) : f M = M.map (algebraMap A K) := RingHom.mapMatrix_apply _ M
  have hinj : Function.Injective f := fun M N hMN ↦
    map_injective (FaithfulSMul.algebraMap_injective A K) (by rwa [hf, hf] at hMN)
  obtain ⟨u, hu, -⟩ := (existsUnique_comp_eq_iff_of_injective (r.conj P⁻¹) f hinj).mpr fun g ↦ by
    obtain ⟨M, hM⟩ := Subalgebra.exists_map_algebraMap_eq (M := r.conj P⁻¹ g)
      (by simpa only [conj_inv_apply] using h g)
    exact ⟨M, by rw [hf, hM]⟩
  exact ⟨u, fun g ↦ by rw [← conj_inv_apply, ← hf, ← MonoidHom.comp_apply, hu]⟩

end MonoidHom
