/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.TableRow.A5FourthD4.CyclicSymmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful action of the glue-pattern symmetries across all 23 rootful Niemeier rows

Every row $`r` of the rootful rank-24 table is presented by glue patterns
({name}`TauCeti.RootfulNiemeierType.gluePatterns` of $`r`), each carrying an indicated symmetry
group {name}`TauCeti.GluePattern.symmetries` of $`p`. On the 22 rows other than $`A_5^4 D_4`, those
coordinate permutations preserve {name}`TauCeti.RootfulNiemeierType.glueSubgroup` of $`r` directly
and act on {name}`TauCeti.RootfulNiemeierType.lattice` of $`r` via
{name}`TauCeti.RootfulNiemeierType.patternIsometryHom`. On $`A_5^4 D_4`, the cyclic pattern
$`[2(024)0]` acts on {name}`TauCeti.niemeierA5FourthD4` by coupling its marked-block rotation with
$`D_4` triality ({name}`TauCeti.RootfulNiemeierType.a5FourthD4CyclicSymmetryHom`).

This module combines both cases into a uniform action
{forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom` defined for every pattern of every
rootful Niemeier row without exception, and proves that every pattern symmetry group acts faithfully
on its row's lattice
({forward (full := TauCeti.RootfulNiemeierType.coupledPatternIsometryHom_injective)}`coupledPatternIsometryHom_injective`).

## Main declarations

* {forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom`: action of
  {name}`TauCeti.GluePattern.symmetries` of $`p` on
  {name}`TauCeti.RootfulNiemeierType.lattice` of $`r` for every $`p` in
  {name}`TauCeti.RootfulNiemeierType.gluePatterns` of $`r` across all 23 rootful Niemeier rows.
* {forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom_eq_patternIsometryHom`,
  {forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom_a5FourthD4_cyclic`,
  {forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom_literal`: agreement with
  {forward_lean (ns := TauCeti.RootfulNiemeierType)}`patternIsometryHom` away from $`A_5^4 D_4`,
  with {forward_lean (ns := TauCeti.RootfulNiemeierType)}`a5FourthD4CyclicSymmetryHom` on
  $`[2(024)0]`, and triviality on literal patterns.
* {forward}`TauCeti.RootfulNiemeierType.coupledPatternIsometryHom_injective`: every pattern symmetry
  group embeds faithfully into {name}`TauCeti.IntegralLattice.Isometry` from
  {name}`TauCeti.RootfulNiemeierType.lattice` of $`r` to itself.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Chapter 4
  §§3 and 7, and Chapter 16 §1, Table 16.1.
-/

public section

namespace TauCeti

namespace RootfulNiemeierType

open IntegralLattice

/-- *Every table pattern of every rootful Niemeier row acts on the lattice of its row*: by pure
component permutation ({name}`patternIsometryHom`) on the 22 rows other than $`A_5^4 D_4`, and by
the coupled triality action ({name}`a5FourthD4CyclicSymmetryHom`) on $`A_5^4 D_4`. -/
noncomputable def coupledPatternIsometryHom {r : RootfulNiemeierType} {p : GluePattern}
    (hp : p ∈ r.gluePatterns) :
    p.symmetries →* Isometry r.lattice r.lattice :=
  if hr : r = a5FourthD4 then
    match p, hp with
    | .literal _, _ => 1
    | .evenPermutations _, hp => by simp [hr, gluePatterns] at hp
    | .cyclic pre block post, hp => by
      have hp' : pre = [2] ∧ block = [0, 2, 4] ∧ post = [0] := by
        simpa [hr, gluePatterns] using hp
      rcases hp' with ⟨rfl, rfl, rfl⟩
      subst hr
      exact a5FourthD4CyclicSymmetryHom
  else
    patternIsometryHom hr hp

/-- On every row other than $`A_5^4 D_4`, {name}`coupledPatternIsometryHom` agrees with
{name}`patternIsometryHom`. -/
@[simp]
theorem coupledPatternIsometryHom_eq_patternIsometryHom {r : RootfulNiemeierType}
    (hr : r ≠ a5FourthD4) {p : GluePattern} (hp : p ∈ r.gluePatterns) :
    coupledPatternIsometryHom hp = patternIsometryHom hr hp := by
  simp [coupledPatternIsometryHom, hr]

/-- On the cyclic pattern $`[2(024)0]` of $`A_5^4 D_4`, {name}`coupledPatternIsometryHom` is
{name}`a5FourthD4CyclicSymmetryHom`. -/
@[simp]
theorem coupledPatternIsometryHom_a5FourthD4_cyclic
    (hp : GluePattern.cyclic [2] [0, 2, 4] [0] ∈ a5FourthD4.gluePatterns) :
    coupledPatternIsometryHom hp = a5FourthD4CyclicSymmetryHom := by
  simp [coupledPatternIsometryHom]

/-- On any literal pattern of any row, {name}`coupledPatternIsometryHom` is trivial. -/
@[simp]
theorem coupledPatternIsometryHom_literal {r : RootfulNiemeierType} (word : List ℕ)
    (hp : GluePattern.literal word ∈ r.gluePatterns) :
    coupledPatternIsometryHom hp = 1 := by
  ext g
  rw [Subsingleton.elim g 1, map_one, MonoidHom.one_apply]

/-- *Every pattern symmetry group across all 23 rootful Niemeier rows embeds faithfully into the
isometry group of its row's lattice.* -/
theorem coupledPatternIsometryHom_injective {r : RootfulNiemeierType} {p : GluePattern}
    (hp : p ∈ r.gluePatterns) :
    Function.Injective (coupledPatternIsometryHom hp) := by
  by_cases hr : r = a5FourthD4
  · subst hr
    rcases p with word | ⟨pre, block, post⟩ | @⟨n, word⟩
    · exact fun a b _ ↦ Subsingleton.elim a b
    · have hp' : pre = [2] ∧ block = [0, 2, 4] ∧ post = [0] := by
        simpa [gluePatterns] using hp
      rcases hp' with ⟨rfl, rfl, rfl⟩
      rw [coupledPatternIsometryHom_a5FourthD4_cyclic]
      exact a5FourthD4CyclicSymmetryHom_injective
    · simp [gluePatterns] at hp
  · rw [coupledPatternIsometryHom_eq_patternIsometryHom hr]
    exact patternIsometryHom_injective hr hp

end RootfulNiemeierType

end TauCeti
