/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.Cube.Level
import scripts.DocRoles

set_option doc.verso true

/-!
# The cubical section of a vertex blow-up and its homotopy

The lattice of the blow-up of a plumbing graph at a vertex $`v` is {forward_lean}`Option V → ℤ`, the
new vertex being {name}`none`, and its cubes are the plumbing cubes on {forward_lean}`Option V`.
Forgetting the coordinate at {name}`none` projects this cube complex onto the cube complex of
$`V \to \mathbb{Z}` ({name}`TauCeti.PlumbingCube.dropNoneChain`). This file specializes the section
and the homotopy of {module}`TauCeti.LowDimTopology.Plumbing.Cube.Level` to the heights $`x(v) + c`
over a cube based at $`x`, for an integer $`c`; with the weight bounds of
{module -checked}`TauCeti.LowDimTopology.Plumbing.BlowUp.Invariance` they become the homotopy
equivalences of sublevel sets in Némethi's proof of blow-up invariance.

*The section* ({forward}`TauCeti.PlumbingCube.blowUpSection` applied to $`v` and $`c`) lifts a
lattice point $`x` of $`V \to \mathbb{Z}` to the point $`\varphi(x, c)` with the coordinate
$`x(v) + c` at {name}`none` ($`\varphi` is {name}`TauCeti.PlumbingGraph.blowUpVertexEquiv`). A cube
$`(x, I)` with $`v \notin I` lifts to the cube $`(\varphi(x, c), I)`. If $`v \in I` the lifted
vertices are not the vertices of a cube, since the coordinate at {name}`none` follows the coordinate
at $`v`; there the edge from $`x` to $`x + E_v` lifts to the path going first along $`E_v` and then
along $`E_{\operatorname{none}}`, and the cube $`(x, I)` lifts to the sum of $`(\varphi(x, c), I)`
and the cube $`(\varphi(x, c) + E_v, I - v + \operatorname{none})`
({forward}`TauCeti.PlumbingCube.blowUpSection_single`). It is a cubical chain map
({name}`TauCeti.PlumbingCube.cubicalBoundary_comp_levelSection`) and a right inverse of the
projection ({name}`TauCeti.PlumbingCube.dropNoneChain_comp_levelSection`).

*The homotopy* ({forward}`TauCeti.PlumbingCube.blowUpHomotopy` applied to $`v` and $`c`) sends a
cube $`C = (y, J)` without the direction {name}`none` to the strip of cubes
$`(y[\operatorname{none} \mapsto j], J + \operatorname{none})` for the integers $`j` between the
section level $`y(v) + c` and $`y(\operatorname{none})`, and kills the other cubes
({forward}`TauCeti.PlumbingCube.blowUpHomotopy_single_of_none_notMem`). It contracts each fibre of
the projection onto the section: $`\partial H + H \partial = id + \sigma \pi`
({name}`TauCeti.PlumbingCube.cubicalBoundary_comp_levelHomotopy_add`), the cubical form of the
statement that the projection is a homotopy equivalence. Both the section and the homotopy depend on
the integer $`c`, which the weight bounds fix in terms of the value of the characteristic covector
on the exceptional class. Both are abbreviations for the level constructions, so the cubical
identities, the dimension bounds and the other results of
{module}`TauCeti.LowDimTopology.Plumbing.Cube.Level` apply to them directly; this file only adds
their values on single cubes.

## Main definitions

* {forward}`TauCeti.PlumbingCube.blowUpSection`: the cubical section of the projection through the
  level $`x(v) + c`.
* {forward}`TauCeti.PlumbingCube.blowUpHomotopy`: the homotopy between the identity and section
  after projection.

## References

* A. Némethi, _Lattice cohomology of normal surface singularities_,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (blow-up invariance, by
  projection in the direction of the exceptional class).
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [DecidableEq V]

open PlumbingGraph (blowUpVertexEquiv blowUpVertexEquiv_apply_none blowUpVertexEquiv_apply_some)

/-! ### The section -/

/-- The *cubical section* of the projection through the level $`x(v) + c`: the section
{name}`TauCeti.PlumbingCube.levelSection` through the height $`x(v) + c` over a cube based at $`x`.
A cube $`(x, I)` goes to the cube $`(\varphi(x, c), I)`, where $`\varphi(x, c)` is $`x` with the
coordinate $`x(v) + c` at {name}`none`; if $`v \in I`, the cube
$`(\varphi(x, c) + E_v, I - v + \operatorname{none})` is added, so that the edge from $`x` to
$`x + E_v` lifts to the path from $`\varphi(x, c)` along $`E_v` and then along
$`E_{\operatorname{none}}` to $`\varphi(x + E_v, c)`. -/
noncomputable abbrev blowUpSection (v : V) (c : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  levelSection fun D => D.base v + c

/-- The section of a single cube. -/
theorem blowUpSection_single (v : V) (c : ℤ) (D : PlumbingCube V) :
    blowUpSection v c (Finsupp.single D 1) =
      Finsupp.single ⟨blowUpVertexEquiv v (D.base, c), D.directions.map Function.Embedding.some⟩ 1 +
        if v ∈ D.directions then
          Finsupp.single ⟨blowUpVertexEquiv v (D.base, c) + Pi.single (some v) 1,
            Finset.insertNone (D.directions.erase v)⟩ 1
        else 0 := by
  obtain ⟨x, I⟩ := D
  rw [blowUpSection, levelSection_single, faceSum_eq_sum, map_sum]
  dsimp only
  congr 1
  · -- The lift of the cube to its height.
    congr 1
    ext1
    · funext a
      cases a <;> simp [blowUpVertexEquiv_apply_none, blowUpVertexEquiv_apply_some]
    · exact liftAt_directions _ _
  · -- Only the upper face in the direction `v` lies at another height, one above the cube.
    refine (Finset.sum_congr rfl fun w _ => ?_).trans (Finset.sum_ite_eq' I v fun w =>
      Finsupp.single (⟨blowUpVertexEquiv v (x, c) + Pi.single (some v) 1,
        Finset.insertNone (I.erase w)⟩ : PlumbingCube (Option V)) (1 : ZMod 2))
    simp only [map_add, levelStripTo_single]
    by_cases hw : w = v
    · subst hw
      rw [Pi.add_apply, Pi.single_eq_same, add_right_comm (x w) 1 c,
        levelStrip_comm (x w + c + 1), levelStrip_add_one, levelPrism_single]
      simp only [levelStrip_single, min_self, max_self, Finset.Ico_self, Finset.sum_empty, zero_add,
        ↓reduceIte]
      congr 1
      ext1
      · funext a
        cases a <;> simp [blowUpVertexEquiv_apply_none, blowUpVertexEquiv_apply_some,
          Pi.single_apply]
      · exact prismAt_directions _ _
    · simp [levelStrip_single, Ne.symm hw, hw]

/-! ### The homotopy -/

/-- The *cubical homotopy* contracting the fibres of the projection onto the section through the
level $`x(v) + c`: the homotopy {name}`TauCeti.PlumbingCube.levelHomotopy` for the heights
$`x(v) + c`. A cube $`(y, J)` without the direction {name}`none` goes to the strip of the cubes
$`(y[\operatorname{none} \mapsto j], J + \operatorname{none})` for the integers $`j` from the
section level $`y(v) + c` to $`y(\operatorname{none})` (either way round); a cube spanning the
direction {name}`none` goes to zero. -/
noncomputable abbrev blowUpHomotopy (v : V) (c : ℤ) :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  levelHomotopy fun D => D.base v + c

/-- The homotopy of a cube without the direction {name}`none` is the strip of cubes between the
section level and the cube. -/
theorem blowUpHomotopy_single_of_none_notMem (v : V) (c : ℤ) {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) :
    blowUpHomotopy v c (Finsupp.single C 1) =
      ∑ j ∈ Finset.Ico (min (C.base (some v) + c) (C.base none))
          (max (C.base (some v) + c) (C.base none)),
        Finsupp.single ⟨Function.update C.base none j, insert none C.directions⟩ 1 := by
  rw [blowUpHomotopy, levelHomotopy_single_of_none_notMem _ h, levelStrip_single, dropNone_base,
    min_comm, max_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext1
  · funext a
    cases a <;> simp
  · rw [prismAt_directions, dropNone_directions, Finset.insertNone_eraseNone]

end PlumbingCube

end TauCeti
