/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.KnotGroup
public import TauCeti.KnotTheory.Slice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Freedman's theorem: Alexander polynomial one knots are topologically slice

Kirby's problem 1.36 (L. Taylor) asks whether a knot with Alexander polynomial one is slice.
Smoothly the answer is no, but topologically it is yes: Freedman proved that such a knot bounds a
locally flat disc in $`D^4`, whose complement moreover has infinite cyclic fundamental group.

The hypothesis is stated through the knot group $`\pi = \pi_1(S^3 \setminus K)`, as in Freedman and
Quinn, Theorem 11.7B: the natural homomorphism $`\pi \to \mathbb{Z}`, the abelianization, has
perfect kernel. That kernel is the commutator subgroup $`\pi'`, so the condition is
{name}`TauCeti.SmoothCircleEmbedding.HasPerfectCommutatorSubgroup`, saying $`\pi'' = \pi'`. The
abelian group $`\pi' / \pi''` is the Alexander module $`H_1(X_\infty)` of the infinite cyclic cover
of the complement, which a Seifert matrix $`V` presents over $`\mathbb{Z}[t, t^{-1}]` by the square
matrix $`tV - V^{T}`. The module vanishes exactly when its order ideal $`(\Delta)` is the unit
ideal, so $`\pi'' = \pi'` is equivalent to $`\Delta \doteq 1`, a result Freedman and Quinn attribute
to Crowell. Reading the hypothesis off the knot group keeps the statement free of any choice of
Seifert surface or diagram.

{forward}`TauCeti.FreedmanSliceTheorem` asserts that every knot in $`S^3` with perfect commutator
subgroup is topologically slice ({name}`TauCeti.IsTopologicallySlice`). It is recorded as a
proposition and not proved. Both sides are exercised on the unknot: its knot group is infinite
cyclic, so it has perfect commutator subgroup ({name}`TauCeti.hasPerfectCommutatorSubgroup_unknot`),
and it is topologically slice ({name}`TauCeti.isTopologicallySlice_unknot`).

## Main definitions

* {forward}`TauCeti.FreedmanSliceTheorem`: a knot in $`S^3` whose knot group has perfect commutator
  subgroup, that is, whose Alexander polynomial is one, is topologically slice.

## Main results

* {forward}`TauCeti.FreedmanSliceTheorem.isTopologicallySlice`: applying the theorem to a knot.
* {forward}`TauCeti.FreedmanSliceTheorem.isTopologicallySlice_of_smoothAmbientIsotopic`: applying it
  to an ambient-isotopic representative.

## References

* M. Freedman, _The topology of four-dimensional manifolds_, J. Differential Geom. 17 (1982),
  357–453.
* M. Freedman and F. Quinn, _Topology of 4-Manifolds_, Princeton (1990), Theorem 11.7B and
  Section 12.3D.
* R. Kirby (ed.), _Problems in Low-Dimensional Topology_, Problem 1.36, in _Geometric Topology_,
  AMS/IP Stud. Adv. Math. 2.2 (1997).
-/

public section

open Metric
open scoped Manifold EuclideanSpace

namespace TauCeti

/-- *Freedman's theorem that Alexander polynomial one knots are topologically slice.* Every knot
$`K : S^1 \to S^3` whose knot group $`\pi` has perfect commutator subgroup, $`\pi'' = \pi'`, bounds
a locally flat disc in $`D^4`. For a knot in $`S^3` the condition $`\pi'' = \pi'` says that the
Alexander module $`\pi' / \pi''` vanishes, which is equivalent to the Alexander polynomial being
one. -/
def FreedmanSliceTheorem : Prop :=
  ∀ K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    K.HasPerfectCommutatorSubgroup → IsTopologicallySlice K

/-- Freedman's theorem spelled out: every knot in $`S^3` with perfect commutator subgroup is
topologically slice. -/
theorem freedmanSliceTheorem_iff :
    FreedmanSliceTheorem ↔
      ∀ K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        K.HasPerfectCommutatorSubgroup → IsTopologicallySlice K :=
  Iff.rfl

/-- By Freedman's theorem, a knot in $`S^3` with perfect commutator subgroup is topologically
slice. -/
theorem FreedmanSliceTheorem.isTopologicallySlice (h : FreedmanSliceTheorem)
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K.HasPerfectCommutatorSubgroup) : IsTopologicallySlice K :=
  h K hK

/-- Freedman's conclusion is available for any smooth ambient-isotopic representative of an
Alexander-one knot. -/
theorem FreedmanSliceTheorem.isTopologicallySlice_of_smoothAmbientIsotopic
    (h : FreedmanSliceTheorem)
    {K K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hKK' : SmoothEmbedding.SmoothAmbientIsotopic K K')
    (hK : K.HasPerfectCommutatorSubgroup) : IsTopologicallySlice K' :=
  h.isTopologicallySlice
    ((SmoothCircleEmbedding.hasPerfectCommutatorSubgroup_smoothAmbientIsotopic_iff hKK').mp hK)

end TauCeti
