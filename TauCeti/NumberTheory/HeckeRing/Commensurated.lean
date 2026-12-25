/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.NumberTheory.HeckeRing.Basic
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroups commensurated by the whole group

A subgroup $`U` of a group $`G` commensurated by every element of $`G` is the same as a Hecke triple
({name}`IsHeckeTriple`) $`(U, G, U)`, where $`G` stands for its top submonoid. The basic source
of such subgroups is a compact open subgroup of a topological group
({forward}`IsHeckeTriple.top_of_isCompact_of_isOpen`). For such $`U` the
point stabilizers of $`G / U` have finite orbits
({forward}`TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`), so the Hecke algebra of level $`U`
({name (scope := "TauCeti.RepresentationTheory.OfMulAction.Hecke.Level")}`TauCeti.HeckeAlgebraLevel`)
is an algebra.

## Main results

* {forward}`IsHeckeTriple.top_of_isCompact_of_isOpen`: a compact open subgroup of a topological
  group is commensurated by the whole group.
* {forward}`IsHeckeTriple.finite_decompQuotient_top`: for $`U` commensurated by $`G`, the
  decomposition quotient ({name (full := DoubleCoset.DecompQuotient)}`DecompQuotient`) of $`U`,
  $`U` and $`g` is finite at every $`g : G`.
* {forward}`TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`: for $`U` commensurated by $`G`, the
  point stabilizers of $`G / U` have finite orbits.
-/

public section

open MulAction DoubleCoset

/-- *A compact open subgroup and the whole group form a Hecke pair*: every element of the group
commensurates a compact open subgroup. -/
theorem IsHeckeTriple.top_of_isCompact_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) : IsHeckeTriple (⊤ : Submonoid G) U U :=
  .of_diagonal le_top (by
    rw [Subgroup.Commensurable.commensurator_eq_top_of_isCompact_of_isOpen hc ho,
      Subgroup.top_toSubmonoid])

/-- For {lean}`U` commensurated by {lean}`G`, the decomposition quotient
{lean}`DecompQuotient U U g` is finite at every $`g : G`. This restates the {name}`IsHeckeTriple`
instance, which is stated at $`(x : G)` for $`x : \top`, at a plain $`g : G`; instance search does
not find it at an explicit {lean}`(⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G))`, so it is taken at
a variable and then applied. -/
instance IsHeckeTriple.finite_decompQuotient_top {G : Type*} [Group G] {U : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) U U] (g : G) : Finite (DecompQuotient U U g) :=
  have (x : (⊤ : Submonoid G)) : Finite (DecompQuotient U U x) := inferInstance
  this ⟨g, Submonoid.mem_top g⟩

namespace TauCeti

variable {G : Type*} [Group G] {U : Subgroup G}

/-- For a subgroup {lean}`U` commensurated by {lean}`G`, every orbit of a point stabilizer on
$`G / U` is finite. The stabilizer of $`aU` is $`aUa^{-1}`, and its orbit through $`bU` is the
translate by $`a` of the set of left cosets of {lean}`U` in $`U a^{-1}b U`, which is finite by
commensurability. -/
instance FiniteStabilizerOrbits.of_isHeckeTriple [IsHeckeTriple (⊤ : Submonoid G) U U] :
    FiniteStabilizerOrbits G (G ⧸ U) where
  finite_orbit x y := by
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    have hfin := (Subgroup.isCosetSystem_out_mul U U (a⁻¹ * b)).finite_iff.mp inferInstance
    refine (hfin.image (a • ·)).subset ?_
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    have hsa : a⁻¹ * s * a ∈ U := by
      simpa [mul_assoc] using U.inv_mem (QuotientGroup.eq.mp (mem_stabilizer_iff.mp hs))
    refine ⟨((a⁻¹ * s * a * (a⁻¹ * b) : G) : G ⧸ U),
      ⟨_, mem_doubleCoset.mpr ⟨_, hsa, 1, U.one_mem, by simp⟩, rfl⟩, ?_⟩
    simp [mul_assoc]

end TauCeti
