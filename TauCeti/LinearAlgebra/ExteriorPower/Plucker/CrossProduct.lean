/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.Order.Hom.PowersetCard
import scripts.DocRoles

set_option doc.verso true

/-!
# Plücker coordinates of pairs of vectors in $`R^3` and the cross product

The Plücker coordinates of two vectors $`u` and $`v` of $`R^3` are the three $`2 \times 2` minors
$`(p_{01}, p_{02}, p_{12})` of $`(u, v)`, indexed by the two-element subsets of {lean}`Fin 3`.
Written as $`(p_{12}, -p_{02}, p_{01})`, that is as the coordinates of $`u \land v` in the basis
$`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)` of $`\bigwedge^2 R^3`, they are the coordinates of
the cross product $`u \times_3 v`.

## Main definitions

* {forward}`TauCeti.pluckerCrossEquiv` applied to $`R`: the relabelling
  $`(p_{01}, p_{02}, p_{12}) \mapsto (p_{12}, -p_{02}, p_{01})`, as a linear equivalence over $`R`
  from $`\operatorname{powersetCard}(\operatorname{Fin}(3), 2) \to R` to
  $`\operatorname{Fin}(3) \to R`.

## Main results

* {forward}`TauCeti.pluckerCrossEquiv_plucker`: it sends the Plücker coordinates of $`(u, v)` to
  $`u \times_3 v`.
-/

public section

noncomputable section

open Set.powersetCard

open scoped Matrix

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The relabelling of the Plücker coordinates $`(p_{01}, p_{02}, p_{12})` of $`\bigwedge^2 R^3`,
indexed by the two-element subsets of {lean}`Fin 3`, as the coordinates $`(p_{12}, -p_{02}, p_{01})`
in the basis $`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)`. It sends the Plücker coordinates of
$`(u, v)` to the cross product $`u \times_3 v` ({forward}`TauCeti.pluckerCrossEquiv_plucker`). -/
def pluckerCrossEquiv : (Set.powersetCard (Fin 3) 2 → R) ≃ₗ[R] (Fin 3 → R) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi ![LinearMap.proj (ofLtPair ⟨(1, 2), by decide⟩),
      -LinearMap.proj (ofLtPair ⟨(0, 2), by decide⟩),
      LinearMap.proj (ofLtPair ⟨(0, 1), by decide⟩)])
    (LinearMap.pi fun s ↦
      if s = ofLtPair ⟨(1, 2), by decide⟩ then LinearMap.proj 0
      else if s = ofLtPair ⟨(0, 2), by decide⟩ then -LinearMap.proj 1 else LinearMap.proj 2)
    (by
      ext w i
      fin_cases i <;> simp)
    (by
      ext c s
      obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := ofLtPair.surjective s
      revert hij
      fin_cases i <;> fin_cases j <;> intro hij <;> first | exact absurd hij (by decide) | simp)

variable {R}

/-- The coordinates of {lean}`TauCeti.pluckerCrossEquiv R c` are
$`(c(\{1, 2\}), -c(\{0, 2\}), c(\{0, 1\}))`.
-/
theorem pluckerCrossEquiv_apply (c : Set.powersetCard (Fin 3) 2 → R) :
    pluckerCrossEquiv R c =
      ![c (ofLtPair ⟨(1, 2), by decide⟩), -c (ofLtPair ⟨(0, 2), by decide⟩),
        c (ofLtPair ⟨(0, 1), by decide⟩)] := by
  ext i
  fin_cases i <;> rfl

/-- *The Plücker coordinates of a pair of vectors of $`R^3` are its cross product*: relabelled in
the basis $`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)` of $`\bigwedge^2 R^3`, the $`2 \times 2`
minors of $`(u, v)` are the coordinates of $`u \times_3 v`. -/
@[simp]
theorem pluckerCrossEquiv_plucker (u v : Fin 3 → R) :
    pluckerCrossEquiv R (plucker ![u, v]) = u ⨯₃ v := by
  ext i
  fin_cases i <;>
    simp [pluckerCrossEquiv_apply, plucker_apply, Matrix.det_fin_two, cross_apply]

/-- The cross product $`u \times_3 v`, read back as Plücker coordinates, is the family of
$`2 \times 2` minors of $`(u, v)`. -/
@[simp]
theorem pluckerCrossEquiv_symm_crossProduct (u v : Fin 3 → R) :
    (pluckerCrossEquiv R).symm (u ⨯₃ v) = plucker ![u, v] := by
  rw [← pluckerCrossEquiv_plucker, LinearEquiv.symm_apply_apply]

end TauCeti
