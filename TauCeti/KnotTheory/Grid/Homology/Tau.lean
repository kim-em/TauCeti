/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Relation
public import TauCeti.KnotTheory.Grid.Homology.NonTorsion
import TauCeti.KnotTheory.Grid.Homology.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant $`\tau` of a knot grid diagram

For a knot grid $`G` over a commutative ring $`K` of characteristic two, the unblocked grid homology
$`\operatorname{GH}^-(G)` is a $`K[U]`-module graded by the Alexander grading, on which $`U` lowers
the degree by one. Its invariant $`\tau(G)` is minus the largest Alexander degree of a homogeneous
element that is not $`K[U]`-torsion
({forward (full := TauCeti.GridDiagram.IsKnot.tau)}`GridDiagram.IsKnot.tau`). This is the definition
of the concordance invariant $`\tau` of Ozsváth--Stipsicz--Szabó, read on a single grid diagram. Its
independence of the diagram presenting a knot follows from the invariance of $`\operatorname{GH}^-`
under grid moves
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Invariance")}`TauCeti.GridDiagram.IsKnot.unblockedHomologyIsomorphic_of_movesTo`),
which is not part of this file.

The definition is through
{name (full := TauCeti.InternalGrading.supNonTorsionDegree)}`InternalGrading.supNonTorsionDegree`,
the supremum of the non-torsion degrees. When $`\operatorname{GH}^-(G)` is not a torsion module that
supremum is attained
({forward (full := TauCeti.GridDiagram.IsKnot.isGreatest_nonTorsionDegrees_neg_tau)}`GridDiagram.IsKnot.isGreatest_nonTorsionDegrees_neg_tau`),
so $`-\tau(G)` is the Alexander degree of a homogeneous non-torsion class and every such class has
degree at most $`-\tau(G)`
({forward (full := TauCeti.GridDiagram.IsKnot.le_neg_tau)}`GridDiagram.IsKnot.le_neg_tau`). If
$`\operatorname{GH}^-(G)` were torsion the supremum would be that of the empty set, which Mathlib
takes to be $`0`
({forward (full := TauCeti.GridDiagram.IsKnot.tau_eq_zero_of_isTorsion)}`GridDiagram.IsKnot.tau_eq_zero_of_isTorsion`).

Two transfer principles are recorded, which are the algebraic content of the inequalities satisfied
by $`\tau` under chain maps between grid complexes. Knot grids whose homologies are isomorphic as
Alexander-graded $`K[U]`-modules have the same invariant
({forward (full := TauCeti.GridDiagram.IsKnot.UnblockedHomologyIsomorphic.tau_eq)}`GridDiagram.IsKnot.UnblockedHomologyIsomorphic.tau_eq`,
specialized to diagonal reflection in
{forward (full := TauCeti.GridDiagram.IsKnot.tau_transpose)}`GridDiagram.IsKnot.tau_transpose`);
this is how the invariance of $`\operatorname{GH}^-` descends to $`\tau`. A homogeneous
$`K[U]`-linear map of Alexander degree $`\delta` from $`\operatorname{GH}^-(G)` to
$`\operatorname{GH}^-(G')` with a left inverse up to multiplication by a power of $`U` satisfies
$`\tau(G') \le \tau(G) - \delta`, provided $`\operatorname{GH}^-(G)` is not torsion
({forward (full := TauCeti.GridDiagram.IsKnot.tau_le_tau_sub_of_comp_eq_X_pow_smul)}`GridDiagram.IsKnot.tau_le_tau_sub_of_comp_eq_X_pow_smul`);
the crossing change maps of Ozsváth--Stipsicz--Szabó, Chapter 6, supply such pairs of maps in
degrees $`0` and $`-1`, and the resulting two inequalities bound the change of $`\tau` under a
crossing change.

Finally, over a field, when the $`X`-marking state {name}`TauCeti.GridDiagram.X` of $`G` receives an
even number of counted rectangles from every grid state and has the largest Alexander grading of any
grid state, $`\tau(G) = -A(G.X)`
({forward (full := TauCeti.GridDiagram.IsKnot.tau_eq_neg_alexanderℤ_X)}`GridDiagram.IsKnot.tau_eq_neg_alexanderℤ_X`).
The standard torus knot grids satisfy both hypotheses; their values of $`\tau` are in
{module -checked}`TauCeti.KnotTheory.Grid.TorusLink.Tau`.

## Main definitions

* {forward}`TauCeti.GridDiagram.IsKnot.tau`: minus the maximal Alexander degree of a homogeneous
  non-torsion element of $`\operatorname{GH}^-(G)`.

## Main results

* {forward}`TauCeti.GridDiagram.IsKnot.isGreatest_nonTorsionDegrees_neg_tau` and
  {forward}`TauCeti.GridDiagram.IsKnot.le_neg_tau`: $`-\tau(G)` is the greatest non-torsion
  Alexander degree when $`\operatorname{GH}^-(G)` is not torsion, and an upper bound for the
  non-torsion degrees without that hypothesis.
* {forward}`TauCeti.GridDiagram.IsKnot.tau_eq_zero_of_isTorsion`: $`\tau(G) = 0` when
  $`\operatorname{GH}^-(G)` is torsion.
* {forward}`TauCeti.GridDiagram.IsKnot.tau_eq_of_eq`: equal knot grids have the same $`\tau`.
* {forward}`TauCeti.GridDiagram.IsKnot.tau_swapColumns_swapColumns`: exchanging the same two columns
  twice does not change $`\tau`.
* {forward}`TauCeti.GridDiagram.IsKnot.UnblockedHomologyIsomorphic.tau_eq`,
  {forward}`TauCeti.GridDiagram.IsKnot.BigradedUnblockedHomologyIsomorphic.tau_eq`, and
  {forward}`TauCeti.GridDiagram.IsKnot.tau_transpose`: isomorphic Alexander-graded or bigraded
  unblocked homologies have the same invariant; in particular diagonal reflection preserves $`\tau`.
* {forward}`TauCeti.GridDiagram.IsKnot.tau_le_tau_sub_of_comp_eq_X_pow_smul`: a homogeneous map of
  degree $`\delta` out of a non-torsion $`\operatorname{GH}^-(G)` with a left inverse up to a power
  of $`U` gives $`\tau(G') \le \tau(G) - \delta`.
* {forward}`TauCeti.GridDiagram.IsKnot.tau_eq_neg_alexanderℤ_X`: $`\tau(G)` from the $`X`-marking
  state when that state is a parity-protected cycle of maximal Alexander grading.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Chapter 6, for the definition of $`\tau` as minus the maximal Alexander
  grading of a homogeneous non-torsion element of $`\operatorname{GH}^-`, and for the crossing
  change maps whose composites are multiplication by $`U`.
-/

public section

open Polynomial

namespace TauCeti

namespace GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

section Ring

variable (K : Type*) [CommRing K] [CharP K 2]

/-- *The invariant $`\tau` of a knot grid diagram*: minus the largest Alexander degree of a
homogeneous element of the unblocked grid homology $`\operatorname{GH}^-(G)` that is not
$`K[U]`-torsion.

The supremum is attained as soon as $`\operatorname{GH}^-(G)` is not a torsion module
({forward}`isGreatest_nonTorsionDegrees_neg_tau`); if $`\operatorname{GH}^-(G)` is torsion the value
is $`0`, the supremum of the empty set. It is an invariant of the presented knot: knot grids
connected by grid moves have the same $`\tau`
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Invariance")}`TauCeti.GridDiagram.IsKnot.tau_eq_of_movesTo`,
in {module -checked}`TauCeti.KnotTheory.Grid.Homology.Invariance`). This is the grid definition of
the concordance invariant $`\tau` of Ozsváth--Stipsicz--Szabó. -/
noncomputable def tau : ℤ :=
  letI := hG.unblockedHomologyModule K;
  -(hG.alexanderUnblockedHomologyGrading K).supNonTorsionDegree

/-- $`\tau(G)` is minus the supremal non-torsion Alexander degree of $`\operatorname{GH}^-(G)`. -/
theorem tau_def :
    letI := hG.unblockedHomologyModule K
    hG.tau K = -(hG.alexanderUnblockedHomologyGrading K).supNonTorsionDegree :=
  (rfl)

/-- If $`\operatorname{GH}^-(G)` is a torsion $`K[U]`-module, then $`\tau(G) = 0`: there is no
homogeneous non-torsion class, and the supremum of the empty set of degrees is $`0`. -/
theorem tau_eq_zero_of_isTorsion :
    letI := hG.unblockedHomologyModule K
    Module.IsTorsion K[X] (G.unblockedHomology K) → hG.tau K = 0 := by
  let _ := hG.unblockedHomologyModule K
  intro hT
  rw [tau_def, InternalGrading.supNonTorsionDegree_eq_zero_of_isTorsion _ hT, neg_zero]

/-- Equal knot grids have the same $`\tau`, independently of their knot witnesses. -/
theorem tau_eq_of_eq {G₁ : GridDiagram n} {hG₁ : G₁.IsKnot} (h : G₁ = G) :
    hG₁.tau K = hG.tau K := by
  subst h
  rfl

/-- Exchanging the same two columns twice returns the original knot grid, with the same $`\tau`. -/
theorem tau_swapColumns_swapColumns (a b : Fin n) :
    ((hG.swapColumns a b).swapColumns a b).tau K = hG.tau K :=
  hG.tau_eq_of_eq K (G.swapColumns_swapColumns a b)

section Transfer

variable {m : ℕ} {G' : GridDiagram m} (hG' : G'.IsKnot)

variable {hG hG' K} in
/-- Knot grids whose unblocked homologies are isomorphic as Alexander-graded $`K[U]`-modules have
the same invariant $`\tau`. -/
theorem UnblockedHomologyIsomorphic.tau_eq (h : hG.UnblockedHomologyIsomorphic hG' K) :
    hG.tau K = hG'.tau K := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  obtain ⟨e, he⟩ := unblockedHomologyIsomorphic_def.mp h
  rw [tau_def, tau_def, InternalGrading.supNonTorsionDegree_eq_of_linearEquiv e he]

variable {hG hG' K} in
/-- Knot grids with isomorphic bigraded $`\operatorname{GH}^-` have the same invariant $`\tau`. -/
theorem BigradedUnblockedHomologyIsomorphic.tau_eq
    (h : hG.BigradedUnblockedHomologyIsomorphic hG' K) :
    hG.tau K = hG'.tau K :=
  h.unblockedHomologyIsomorphic.tau_eq

/-- *Comparison of $`\tau` along a map with a left inverse up to a power of $`U`.* Let {lean}`f` be
a $`K[U]`-linear map from $`\operatorname{GH}^-(G)` to $`\operatorname{GH}^-(G')`, homogeneous of
Alexander degree {lean}`δ`, and let {lean}`g` be a $`K[U]`-linear map back with $`g \circ f = U^k`.
If $`\operatorname{GH}^-(G)` is not torsion, then $`\tau(G') \le \tau(G) - \delta`: the image of a
homogeneous non-torsion class of degree $`-\tau(G)` is a homogeneous non-torsion class of degree
$`-\tau(G) + \delta`. -/
theorem tau_le_tau_sub_of_comp_eq_X_pow_smul {δ : ℤ} (k : ℕ) :
    letI := hG.unblockedHomologyModule K
    letI := hG'.unblockedHomologyModule K
    ∀ (f : G.unblockedHomology K →ₗ[K[X]] G'.unblockedHomology K)
      (g : G'.unblockedHomology K →ₗ[K[X]] G.unblockedHomology K),
      LinearMap.IsHomogeneous f (hG.alexanderUnblockedHomologyGrading K).piece
        (hG'.alexanderUnblockedHomologyGrading K).piece δ →
      (∀ y, g (f y) = (Polynomial.X ^ k : K[X]) • y) →
      ¬Module.IsTorsion K[X] (G.unblockedHomology K) →
      hG'.tau K ≤ hG.tau K - δ := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  intro f g hf hgf hT
  have h := InternalGrading.supNonTorsionDegree_add_le
    ((InternalGrading.nonTorsionDegrees_nonempty_iff _).mpr hT)
    (hG'.bddAbove_nonTorsionDegrees_alexanderUnblockedHomologyGrading K) hf
    (Submodule.comap_torsion_of_comp_eq_smul (f := f) (g := g)
      (pow_mem Polynomial.X_mem_nonZeroDivisors k) hgf).le
  rw [tau_def, tau_def]
  omega

end Transfer

/-- Every Alexander degree of a homogeneous non-torsion class of $`\operatorname{GH}^-(G)` is at
most $`-\tau(G)`. -/
theorem le_neg_tau {a : ℤ} :
    letI := hG.unblockedHomologyModule K
    a ∈ (hG.alexanderUnblockedHomologyGrading K).nonTorsionDegrees → a ≤ -hG.tau K := by
  let _ := hG.unblockedHomologyModule K
  intro ha
  rw [tau_def, neg_neg]
  exact InternalGrading.le_supNonTorsionDegree
    (hG.bddAbove_nonTorsionDegrees_alexanderUnblockedHomologyGrading K) ha

/-- When $`\operatorname{GH}^-(G)` is not a torsion $`K[U]`-module, $`-\tau(G)` is the greatest
Alexander degree of a homogeneous non-torsion class: there is such a class in degree $`-\tau(G)`,
and none in any higher degree. -/
theorem isGreatest_nonTorsionDegrees_neg_tau :
    letI := hG.unblockedHomologyModule K
    ¬Module.IsTorsion K[X] (G.unblockedHomology K) →
      IsGreatest (hG.alexanderUnblockedHomologyGrading K).nonTorsionDegrees (-hG.tau K) := by
  let _ := hG.unblockedHomologyModule K
  intro hT
  rw [tau_def, neg_neg]
  exact InternalGrading.isGreatest_supNonTorsionDegree
    ((InternalGrading.nonTorsionDegrees_nonempty_iff _).mpr hT)
    (hG.bddAbove_nonTorsionDegrees_alexanderUnblockedHomologyGrading K)

omit hG in
/-- Diagonal reflection of a knot grid preserves $`\tau`. -/
@[simp]
theorem tau_transpose (hGt : G.transpose.IsKnot) :
    hGt.tau K = (G.isKnot_transpose.mp hGt).tau K :=
  ((G.isKnot_transpose.mp hGt).unblockedHomologyIsomorphic_transpose K).symm.tau_eq

end Ring

section Field

variable (K : Type*) [Field K] [CharP K 2]

/-- *$`\tau` from the {name}`X`-marking state.* Over a field, if every grid state has an even number
of counted rectangles into the {name}`X`-marking state {lean}`G.X`, and {lean}`G.X` has the largest
Alexander grading of any grid state, then $`\tau(G)` is minus the Alexander grading $`A` of that
state. -/
theorem tau_eq_neg_alexanderℤ_X
    (hX : ∀ x : GridState n, Even (G.unblockedRectangles x G.X).card)
    (h : ∀ x : GridState n, hG.toOddComponentGridDiagram.alexanderℤ x ≤
      hG.toOddComponentGridDiagram.alexanderℤ G.X) :
    hG.tau K = -hG.toOddComponentGridDiagram.alexanderℤ G.X := by
  rw [tau_def, hG.supNonTorsionDegree_alexanderUnblockedHomologyGrading_eq hX h]

end Field

end GridDiagram.IsKnot

end TauCeti
