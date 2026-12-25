/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.One
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ParkerLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conway group $`\mathrm{Co}_1` lifts to automorphisms of Conway's group $`Q_x`

Conway's group $`Q_x`, the diagonal extension of the Parker loop, is an extraspecial group of order
$`2^{25}` whose quotient by its centre is the Leech lattice modulo two, $`\Lambda / 2\Lambda`
({name}`TauCeti.BinaryGolay.leechModTwoHom`). The first Conway group $`\mathrm{Co}_1` acts on
$`\Lambda / 2\Lambda`, preserving the quadratic form $`v \mapsto \langle v, v\rangle / 2` modulo
two, which is the squaring map of $`Q_x`. Hence every element of $`\mathrm{Co}_1` is induced by an
automorphism of $`Q_x`
({name}`TauCeti.BinaryGolay.exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup`).

The automorphism is not unique: it may be composed with any automorphism of $`Q_x` acting trivially
on $`\Lambda / 2\Lambda`. This lifting is the starting point of the construction of the maximal
subgroup $`2^{1+24}.\mathrm{Co}_1` of the Monster, in which the automorphisms of $`Q_x` lying above
$`\mathrm{Co}_1` are realized, up to scalars, on the irreducible representation of $`Q_x` of degree
$`4096`.

## Main results

* {forward}`TauCeti.Sporadic.Co1.exists_mulAut_leechModTwoHom_eq`: every element of $`\mathrm{Co}_1`
  is induced by an automorphism of $`Q_x`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math.
  *79* (1985), 513–540.
* G. Höhn and M. Seysen, _The order of the Monster finite simple group_, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti.Sporadic

open BinaryCode BinaryGolay CodeLoop

/-- *Every element of $`\mathrm{Co}_1` lifts to an automorphism of Conway's group $`Q_x`*: for
{lean}`g` in the first Conway group there is an automorphism of the diagonal extension of a code
loop of the extended binary Golay code, in particular of the Parker loop, that induces the action of
{lean}`g` on the Leech lattice modulo two. -/
theorem Co1.exists_mulAut_leechModTwoHom_eq (θ : LoopFactorSet code) (g : Co1) :
    ∃ α : MulAut (DiagonalExtension θ),
      ∀ x, leechModTwoHom θ (α x) = .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  obtain ⟨α, hα⟩ := (exists_mulAut_leechModTwoHom_eq_iff_mem_orthogonalGroup θ _).mpr
    (Co1.reductionModTwoHom g).property
  exact ⟨α, fun x ↦ by rw [hα, Co1.coe_reductionModTwoHom_apply]⟩

end TauCeti.Sporadic
