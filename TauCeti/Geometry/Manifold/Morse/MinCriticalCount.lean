/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Morse.LusternikSchnirelmann
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Torus
import TauCeti.Geometry.Manifold.Morse.Projectivization
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.ComplexProjective
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.RealProjective
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.TwoCriticalPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimal number of critical points of a smooth function

The invariant {forward}`TauCeti.minCriticalCount` applied to $`I` and $`M` of a manifold $`M` is the
least number of critical points of a smooth real function on $`M`, the number $`c(M)` of
Lusternik–Schnirelmann theory. It takes values in {lean}`ℕ∞` and minimizes over *all* smooth
functions, with no Morse condition: a function with infinitely many critical points contributes
{lean}`(⊤ : ℕ∞)` and so never lowers the minimum. Since {lean}`ℕ∞` is well-ordered, the minimum is
attained by a smooth function ({forward}`TauCeti.exists_totalCriticalCount_eq_minCriticalCount`). It
is a diffeomorphism invariant ({forward}`Diffeomorph.minCriticalCount_eq`): a diffeomorphism carries
the critical points of the pullback of a function onto those of the function.

On a compact boundaryless manifold the minimum is finite
({forward}`TauCeti.minCriticalCount_ne_top`): a Morse function exists, and it has finitely many
critical points. Together with attainment this makes $`c(M)` a natural number, realized by a smooth
function with a finite critical set; no default natural value is assigned when the minimum is
infinite. The minimum is bounded below by the Lusternik–Schnirelmann count of $`M`
({forward}`TauCeti.lsCategoryCount_univ_le_minCriticalCount`), hence, when $`M` is nonempty, by the
cup length of $`M` plus one ({forward}`TauCeti.lsCupLength_add_one_le_minCriticalCount`); it
vanishes exactly on the empty manifold ({forward}`TauCeti.minCriticalCount_eq_zero_iff`), and it is
at least $`2` as soon as $`M` has two points ({forward}`TauCeti.two_le_minCriticalCount`), attained
on every sphere by the height function ({forward}`TauCeti.minCriticalCount_sphere`). Conversely,
$`c(M) = 2` only on a topological sphere: a smooth function with two critical points, degenerate or
not, makes a compact boundaryless manifold of dimension $`m` homeomorphic to $`S^m`
({name}`TauCeti.nonempty_homeomorph_sphere_of_two_criticalPoints`), so
{forward}`TauCeti.nonempty_homeomorph_sphere_of_minCriticalCount_eq_two` holds. Hence a compact
boundaryless manifold with at least two points which is not homeomorphic to $`S^m` has $`3 \le c(M)`
({forward}`TauCeti.three_le_minCriticalCount_of_isEmpty_homeomorph`), in particular when $`m \ge 2`
and $`M` is nonempty and not simply connected
({forward}`TauCeti.three_le_minCriticalCount_of_not_simplyConnectedSpace`). A moment function with
distinct weights has $`n + 1` critical points on $`\mathbb{R}P^n` and on $`\mathbb{C}P^n`, so
$`c(\mathbb{R}P^n) \le n + 1` and $`c(\mathbb{C}P^n) \le n + 1`
({forward}`TauCeti.minCriticalCount_projectivization_le`). Both bounds are sharp: the cup length of
$`\mathbb{R}P^n` over {lean}`ZMod 2` is $`n`
({name}`TauCeti.lsCupLength_projectivization_real_zmod_two`), and so is that of $`\mathbb{C}P^n`
over any nontrivial commutative ring ({name}`TauCeti.lsCupLength_projectivization_complex`). So both
Lusternik–Schnirelmann counts are $`n + 1`
({forward}`TauCeti.lsCategoryCount_univ_projectivization_real`,
{forward}`TauCeti.lsCategoryCount_univ_projectivization_complex`), as are $`c(\mathbb{R}P^n)` and
$`c(\mathbb{C}P^n)` ({forward}`TauCeti.minCriticalCount_projectivization_real`,
{forward}`TauCeti.minCriticalCount_projectivization_complex`): every smooth function on
$`\mathbb{R}P^n` or $`\mathbb{C}P^n`, degenerate or not, has at least $`n + 1` critical points
({forward}`TauCeti.add_one_le_totalCriticalCount_projectivization_real`,
{forward}`TauCeti.add_one_le_totalCriticalCount_projectivization_complex`), the classical bound of
Lusternik and Schnirelmann. On the torus $`T^m` the Lusternik–Schnirelmann count is $`m + 1`
({name}`TauCeti.lsCategoryCount_univ_pi_addCircle`), so every smooth function on $`T^m`, degenerate
or not, has at least $`m + 1` critical points
({forward}`TauCeti.card_add_one_le_totalCriticalCount_torus` and
{forward}`TauCeti.card_add_one_le_minCriticalCount_torus`).

The minimum is additive over a finite cover by pairwise disjoint open sets
({forward}`TauCeti.minCriticalCount_eq_sum`), in particular over the connected components of a
locally connected manifold with finitely many components
({forward}`TauCeti.minCriticalCount_eq_sum_connectedComponents`): a smooth function restricts to
smooth functions on the pieces, and smooth functions on the pieces glue to a smooth function. For
the same reason it is additive over disjoint unions $`M \oplus M'`
({forward}`TauCeti.minCriticalCount_sum`); two disjoint spheres have $`c = 2 + 2 = 4`
({forward}`TauCeti.minCriticalCount_sum_sphere`). On a compact boundaryless manifold of positive
dimension every component is a compact manifold with at least two points, so every continuous
function has at least twice as many critical points as there are components
({name}`TauCeti.two_mul_card_connectedComponents_le_totalCriticalCount`), hence so does $`c(M)`
({forward}`TauCeti.two_mul_card_connectedComponents_le_minCriticalCount`).

## Main declarations

* {forward}`TauCeti.minCriticalCount`: the minimal number of critical points of a smooth function.
* {forward}`TauCeti.minCriticalCount_le` and {forward}`TauCeti.le_minCriticalCount_iff`: its
  characterization as the greatest lower bound of the critical counts of smooth functions.
* {forward}`TauCeti.exists_totalCriticalCount_eq_minCriticalCount`: the minimum is attained.
* {forward}`Diffeomorph.minCriticalCount_eq`: the minimum is a diffeomorphism invariant.
* {forward}`TauCeti.minCriticalCount_ne_top`: the minimum is finite on a compact manifold.
* {forward}`TauCeti.lsCategoryCount_univ_le_minCriticalCount`: the Lusternik–Schnirelmann lower
  bound.
* {forward}`TauCeti.lsCupLength_add_one_le_minCriticalCount`: the cup-length lower bound for
  nonempty $`M`.
* {forward}`TauCeti.minCriticalCount_eq_zero_iff` and {forward}`TauCeti.two_le_minCriticalCount`:
  the elementary lower bounds.
* {forward}`TauCeti.minCriticalCount_sphere`: the minimum is $`2` on every sphere.
* {forward}`TauCeti.nonempty_homeomorph_sphere_of_minCriticalCount_eq_two`: a compact boundaryless
  manifold with $`c(M) = 2` is homeomorphic to a sphere.
* {forward}`TauCeti.three_le_minCriticalCount_of_isEmpty_homeomorph` and
  {forward}`TauCeti.three_le_minCriticalCount_of_not_simplyConnectedSpace`: $`3 \le c(M)` when $`M`
  is not homeomorphic to a sphere, in particular when it is not simply connected and
  $`\dim M \ge 2`.
* {forward}`TauCeti.lsCategoryCount_univ_projectivization_real`,
  {forward}`TauCeti.minCriticalCount_projectivization_real` and
  {forward}`TauCeti.add_one_le_totalCriticalCount_projectivization_real`: the Lusternik–Schnirelmann
  count of $`\mathbb{R}P^n` is $`n + 1`, so $`c(\mathbb{R}P^n) = n + 1` and every smooth function on
  $`\mathbb{R}P^n` has at least $`n + 1` critical points.
* {forward}`TauCeti.lsCategoryCount_univ_projectivization_complex`,
  {forward}`TauCeti.minCriticalCount_projectivization_complex` and
  {forward}`TauCeti.add_one_le_totalCriticalCount_projectivization_complex`: the same for
  $`\mathbb{C}P^n`.
* {forward}`TauCeti.minCriticalCount_eq_sum` and
  {forward}`TauCeti.minCriticalCount_eq_sum_connectedComponents`: the minimum is additive over
  finite disjoint open covers and over connected components.
* {forward}`TauCeti.minCriticalCount_sum` and {forward}`TauCeti.minCriticalCount_sum_sphere`: the
  minimum is additive over disjoint unions $`M \oplus M'`, so two disjoint spheres have $`c = 4`.
* {forward}`TauCeti.two_mul_card_connectedComponents_le_minCriticalCount`: each component of a
  compact boundaryless manifold of positive dimension contributes at least two to $`c(M)`.
* {forward}`TauCeti.card_add_one_le_totalCriticalCount_torus` and
  {forward}`TauCeti.card_add_one_le_minCriticalCount_torus`: every smooth function on the torus
  $`T^m` has at least $`m + 1` critical points.

## References

* O. Cornea, G. Lupton, J. Oprea and D. Tanré, _Lusternik–Schnirelmann Category_, Mathematical
  Surveys and Monographs 103, American Mathematical Society, 2003, Chapter 1.
* L. Lusternik and L. Schnirelmann, _Méthodes topologiques dans les problèmes variationnels_,
  Hermann, Paris, 1934.
* J. Milnor, _Sommes de variétés différentiables et structures différentiables des sphères_, Bull.
  Soc. Math. France 87 (1959), 439–444, Corollary 1: a compact space covered by two open sets
  homeomorphic to $`\mathbb{R}^m` is homeomorphic to $`S^m`, which gives Reeb's theorem that a
  closed manifold carrying a function with two critical points is homeomorphic to a sphere.
-/

public section

open Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

variable (I M) in
/-- The *minimal number of critical points* $`c(M)` of a smooth real function on {lean}`M`, in
{lean}`ℕ∞`. It is the infimum of {name}`TauCeti.totalCriticalCount` applied to $`I` and $`f` over
all smooth $`f`, Morse or not; it is attained
({forward}`TauCeti.exists_totalCriticalCount_eq_minCriticalCount`) and it is {lean}`(⊤ : ℕ∞)`
exactly when every smooth function has infinitely many critical points. -/
noncomputable def minCriticalCount : ℕ∞ :=
  ⨅ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, totalCriticalCount I f

/-- Every smooth function has at least $`c(M)` critical points. -/
theorem minCriticalCount_le (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    minCriticalCount I M ≤ totalCriticalCount I f :=
  iInf_le (fun g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ totalCriticalCount I g) ⟨f, hf⟩

/-- A lower bound for the number of critical points of every smooth function is a lower bound
for $`c(M)`. -/
theorem le_minCriticalCount_iff {n : ℕ∞} :
    n ≤ minCriticalCount I M ↔ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → n ≤ totalCriticalCount I f :=
  ⟨fun h _ hf ↦ h.trans (minCriticalCount_le hf), fun h ↦ le_iInf fun g ↦ h g g.contMDiff⟩

/-- The minimal number of critical points is attained by a smooth function. -/
theorem exists_totalCriticalCount_eq_minCriticalCount :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ totalCriticalCount I f = minCriticalCount I M := by
  obtain ⟨g, hg⟩ := ciInf_mem fun g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ totalCriticalCount I g
  exact ⟨g, g.contMDiff, hg⟩

/-- The empty manifold has $`c(M) = 0`. -/
@[simp]
theorem minCriticalCount_of_isEmpty [IsEmpty M] : minCriticalCount I M = 0 := by
  simpa [totalCriticalCount_def, eq_empty_of_isEmpty] using
    minCriticalCount_le (I := I) (f := (0 : M → ℝ)) contMDiff_const

/-- *Additivity of $`c(M)`.* If finitely many pairwise disjoint open subsets $`U(i)` cover
{lean}`M`, the minimal number of critical points of a smooth function on {lean}`M` is the sum of
those of the open submanifolds $`U(i)`. -/
theorem minCriticalCount_eq_sum {ι : Type*} [Fintype ι] (U : ι → Opens M)
    (hd : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤) :
    minCriticalCount I M = ∑ i, minCriticalCount I (U i) := by
  refine le_antisymm ?_ (le_minCriticalCount_iff.2 fun f hf ↦ ?_)
  · -- Glue smooth functions `g i` on the `U i` with `c(U i)` critical points into one function
    -- `F` on `M`, agreeing with `g i` on `U i`.
    choose g hg hgc using fun i ↦ exists_totalCriticalCount_eq_minCriticalCount (I := I) (M := U i)
    have hcover : ⋃ i, (U i : Set M) = univ := by rw [← Opens.coe_iSup, hU, Opens.coe_top]
    have hg_eq (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) : g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
      obtain rfl : i = j := by_contra fun h ↦ disjoint_left.1 (Opens.coe_disjoint.2 (hd h)) hi hj
      rfl
    set F : M → ℝ := liftCover (fun i ↦ (U i : Set M)) g hg_eq hcover
    have hF (i : ι) : (F ∘ Subtype.val : U i → ℝ) = g i :=
      funext fun x ↦ liftCover_coe (S := fun i ↦ (U i : Set M)) (hf := hg_eq) (hS := hcover) x
    have hFs : ContMDiff I 𝓘(ℝ) ∞ F := fun x ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (U i : Set M))
      rw [← contMDiffAt_subtype_iff (U := U i) (x := ⟨x, hi⟩)]
      exact (hF i ▸ hg i).contMDiffAt
    calc minCriticalCount I M ≤ totalCriticalCount I F := minCriticalCount_le hFs
      _ = ∑ i, minCriticalCount I (U i) := by
        rw [totalCriticalCount_eq_sum U hd hU]
        exact Finset.sum_congr rfl fun i _ ↦ hF i ▸ hgc i
  · rw [totalCriticalCount_eq_sum U hd hU]
    exact Finset.sum_le_sum fun i _ ↦ minCriticalCount_le (hf.comp contMDiff_subtypeVal)

/-- *The component sum formula for $`c(M)`.* If {lean}`M` is locally connected with finitely many
connected components, for instance compact and boundaryless, then $`c(M)` is the sum of the minimal
numbers of critical points of its components, each an open submanifold. -/
theorem minCriticalCount_eq_sum_connectedComponents [LocallyConnectedSpace M]
    [Fintype (ConnectedComponents M)] :
    minCriticalCount I M = ∑ C : ConnectedComponents M, minCriticalCount I C.opens :=
  minCriticalCount_eq_sum _ ConnectedComponents.pairwise_disjoint_opens
    ConnectedComponents.iSup_opens

/-- *$`c(M)` of a disjoint union.* The minimal number of critical points of a smooth function on
$`M \oplus M'` is the sum of those of {lean}`M` and {lean}`M'`: a smooth function on $`M \oplus M'`
is a pair of smooth functions on the summands, and its critical points are theirs. -/
@[simp]
theorem minCriticalCount_sum {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] :
    minCriticalCount I (M ⊕ M') = minCriticalCount I M + minCriticalCount I M' := by
  refine le_antisymm ?_ (le_minCriticalCount_iff.2 fun F hF ↦ ?_)
  · obtain ⟨f, hf, hfc⟩ := exists_totalCriticalCount_eq_minCriticalCount (I := I) (M := M)
    obtain ⟨g, hg, hgc⟩ := exists_totalCriticalCount_eq_minCriticalCount (I := I) (M := M')
    calc minCriticalCount I (M ⊕ M') ≤ totalCriticalCount I (Sum.elim f g) :=
          minCriticalCount_le (hf.sumElim hg)
      _ = minCriticalCount I M + minCriticalCount I M' := by
        rw [totalCriticalCount_sumElim, hfc, hgc]
  · rw [← Sum.elim_comp_inl_inr F, totalCriticalCount_sumElim]
    exact add_le_add (minCriticalCount_le (hF.comp ContMDiff.inl))
      (minCriticalCount_le (hF.comp ContMDiff.inr))

/-- A diffeomorphism $`\Phi : M \simeq M'` matches the critical points of $`f \circ \Phi` with those
of $`f`, so every smooth function on {lean}`M'` pulls back to one on {lean}`M` with as many critical
points. -/
private theorem minCriticalCount_le_of_diffeomorph {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] (Φ : M ≃ₘ⟮I, I'⟯ M') : minCriticalCount I M ≤ minCriticalCount I' M' := by
  refine le_minCriticalCount_iff.2 fun g hg ↦ ?_
  calc minCriticalCount I M ≤ totalCriticalCount I (g ∘ Φ) :=
        minCriticalCount_le (hg.comp Φ.contMDiff)
    _ = totalCriticalCount I' g := by
      rw [totalCriticalCount_def, totalCriticalCount_def,
        Φ.isLocalDiffeomorph.criticalPoints_comp (by simp)]
      exact encard_preimage_of_bijective Φ.toEquiv.bijective _

/-- *$`c(M)` is a diffeomorphism invariant.* Diffeomorphic manifolds, possibly modelled on
different spaces, have the same minimal number of critical points of a smooth function. -/
theorem _root_.Diffeomorph.minCriticalCount_eq {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] (Φ : M ≃ₘ⟮I, I'⟯ M') : minCriticalCount I M = minCriticalCount I' M' :=
  (minCriticalCount_le_of_diffeomorph Φ).antisymm (minCriticalCount_le_of_diffeomorph Φ.symm)

section Boundaryless

variable [I.Boundaryless] [CompactSpace M]

/-- On a compact boundaryless manifold, $`c(M) = 0` exactly when {lean}`M` is empty: on a nonempty
one every function has a critical point. -/
theorem minCriticalCount_eq_zero_iff : minCriticalCount I M = 0 ↔ IsEmpty M := by
  refine ⟨fun h ↦ not_nonempty_iff.1 fun hM ↦ ?_, fun _ ↦ minCriticalCount_of_isEmpty⟩
  obtain ⟨f, -, hfc⟩ := exists_totalCriticalCount_eq_minCriticalCount (I := I) (M := M)
  rw [h, totalCriticalCount_def, encard_eq_zero] at hfc
  exact (criticalPoints_nonempty (I := I) (f := f)).ne_empty hfc

/-- On a compact boundaryless manifold with at least two points, every smooth function has at
least two critical points, so $`2 \le c(M)`. -/
theorem two_le_minCriticalCount [Nontrivial M] : 2 ≤ minCriticalCount I M :=
  le_minCriticalCount_iff.2 fun _ hf ↦ two_le_totalCriticalCount hf.continuous

/-- On a compact boundaryless manifold of positive dimension, $`c(M)` is at least twice the number
of connected components. -/
theorem two_mul_card_connectedComponents_le_minCriticalCount [Nontrivial E] :
    2 * ENat.card (ConnectedComponents M) ≤ minCriticalCount I M :=
  le_minCriticalCount_iff.2 fun _ hf ↦
    two_mul_card_connectedComponents_le_totalCriticalCount hf.continuous

variable [T2Space M] [IsManifold I ∞ M] in
/-- On a compact boundaryless manifold the minimal number of critical points is finite: a Morse
function exists, and it has finitely many critical points. -/
theorem minCriticalCount_ne_top : minCriticalCount I M ≠ ⊤ := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  exact ne_top_of_le_ne_top hf.totalCriticalCount_ne_top (minCriticalCount_le hf.contMDiff)

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- *The Lusternik–Schnirelmann lower bound for $`c(M)`.* On a compact boundaryless manifold,
every smooth function has at least as many critical points as the Lusternik–Schnirelmann count of
{lean}`M`, so $`c(M)` is bounded below by that count. -/
theorem lsCategoryCount_univ_le_minCriticalCount : lsCategoryCount M univ ≤ minCriticalCount I M :=
  le_minCriticalCount_iff.2 fun _ hf ↦ lsCategoryCount_univ_le_totalCriticalCount hf

/-- *The cup-length lower bound for $`c(M)`.* On a nonempty compact boundaryless manifold {lean}`M`,
every smooth function has more critical points than the cup length of {lean}`M` with coefficients in
any commutative ring {lean}`R` in the universe of {lean}`M`, so
$`\operatorname{lsCupLength}(M, R) + 1 \le c(M)`. -/
theorem lsCupLength_add_one_le_minCriticalCount [Nonempty M] (R : Type _) [CommRing R] :
    lsCupLength M R + 1 ≤ minCriticalCount I M :=
  lsCupLength_add_one_le_lsCategoryCount_univ.trans lsCategoryCount_univ_le_minCriticalCount

/-- *A manifold with $`c(M) = 2` is a sphere.* If the minimal number of critical points of a smooth
function on a compact boundaryless manifold {lean}`M` modelled on a space of dimension $`m` is $`2`,
then {lean}`M` is homeomorphic to the sphere $`S^m`: a smooth function attaining the minimum has
exactly two critical points, possibly degenerate. The conclusion is topological; {lean}`M` need not
be diffeomorphic to the standard sphere. -/
theorem nonempty_homeomorph_sphere_of_minCriticalCount_eq_two (h : minCriticalCount I M = 2) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1) := by
  obtain ⟨f, hf, hfc⟩ := exists_totalCriticalCount_eq_minCriticalCount (I := I) (M := M)
  exact nonempty_homeomorph_sphere_of_two_criticalPoints hf (hfc.trans h)

/-- *Three critical points off the sphere.* On a compact boundaryless manifold {lean}`M` with at
least two points, modelled on a space of dimension $`m`, which is not homeomorphic to the sphere
$`S^m`, every smooth function has at least three critical points, so $`3 \le c(M)`. -/
theorem three_le_minCriticalCount_of_isEmpty_homeomorph [Nontrivial M]
    (h : IsEmpty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1)) :
    3 ≤ minCriticalCount I M :=
  Order.add_one_le_of_lt (two_le_minCriticalCount.lt_of_ne fun h2 ↦
    h.false (nonempty_homeomorph_sphere_of_minCriticalCount_eq_two h2.symm).some)

/-- *Three critical points on a manifold that is not simply connected.* On a nonempty compact
boundaryless manifold of dimension at least $`2` which is not simply connected, every smooth
function has at least three critical points, so $`3 \le c(M)`: such a manifold has at least two
points and is not homeomorphic to a sphere, since spheres of dimension at least $`2` are simply
connected. -/
theorem three_le_minCriticalCount_of_not_simplyConnectedSpace [Nonempty M]
    (hE : 2 ≤ finrank ℝ E) (h : ¬SimplyConnectedSpace M) : 3 ≤ minCriticalCount I M := by
  -- A nonempty subsingleton is contractible, hence simply connected.
  have : Nontrivial M := not_subsingleton_iff_nontrivial.1 fun _ ↦ h inferInstance
  refine three_le_minCriticalCount_of_isEmpty_homeomorph ⟨fun e ↦ h ?_⟩
  have := simplyConnectedSpace_sphere_euclideanSpace hE
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Boundaryless

end General

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- *The minimal number of critical points of a sphere is $`2`.* The height function has exactly
the two poles as critical points, and no smooth function on a compact manifold with at least two
points has fewer. -/
@[simp]
theorem minCriticalCount_sphere : minCriticalCount (𝓡 n) (sphere (0 : E) 1) = 2 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : Nontrivial E :=
    nontrivial_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; lia)
  obtain ⟨v⟩ : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nontrivial (sphere (0 : E) 1) := ⟨⟨v, -v, ne_neg_of_mem_unit_sphere ℝ v⟩⟩
  exact le_antisymm ((minCriticalCount_le (contMDiff_sphereHeight v)).trans_eq
    (totalCriticalCount_sphereHeight v)) two_le_minCriticalCount

/-- *The minimal number of critical points of two disjoint spheres is $`4`.* It is $`2 + 2`, one
pair of poles of a height function on each sphere, a value that a count for connected manifolds
only, such as Takens' $`F(M)`, does not define. -/
theorem minCriticalCount_sum_sphere {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [Fact (finrank ℝ E' = n + 1)] :
    minCriticalCount (𝓡 n) (sphere (0 : E) 1 ⊕ sphere (0 : E') 1) = 4 := by
  rw [minCriticalCount_sum, minCriticalCount_sphere, minCriticalCount_sphere]
  norm_num

end Sphere

section Projectivization

open Projectivization
open scoped LinearAlgebra.Projectivization

variable {n : ℕ}

/-- Some smooth function on the projective space $`\mathbb{k}P^n`, $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, a moment function with distinct weights, has exactly $`n + 1` critical points, so
$`c(\mathbb{k}P^n) \le n + 1`.
-/
theorem minCriticalCount_projectivization_le {𝕜 : Type*} [RCLike 𝕜] :
    minCriticalCount 𝓘(ℝ, Fin n → 𝕜) (ℙ 𝕜 (Fin (n + 1) → 𝕜)) ≤ n + 1 :=
  (minCriticalCount_le (contMDiff_projectiveMomentFunction (𝕜 := 𝕜) fun i ↦ (i : ℝ))).trans_eq
    (totalCriticalCount_projectiveMomentFunction fun _ _ h ↦ Fin.ext (by exact_mod_cast h))

/-- *The Lusternik–Schnirelmann count of $`\mathbb{R}P^n` is $`n + 1`*: $`n + 1` open subsets of
{lean}`ℙ ℝ (Fin (n + 1) → ℝ)` whose inclusions are nullhomotopic cover it, and {lean}`n` do not. The
lower bound is the cup length {lean}`n` over {lean}`ZMod 2` plus one, and the upper bound is the
number of critical points of a moment function with distinct weights. -/
@[simp]
theorem lsCategoryCount_univ_projectivization_real :
    lsCategoryCount (ℙ ℝ (Fin (n + 1) → ℝ)) univ = n + 1 :=
  le_antisymm ((lsCategoryCount_univ_le_minCriticalCount (I := 𝓘(ℝ, Fin n → ℝ))).trans
      minCriticalCount_projectivization_le)
    (add_one_le_lsCategoryCount_univ_realProjectiveSpace.trans_eq
      (RealProjectiveSpace.homeomorphProjectivization n).toHomotopyEquiv.lsCategoryCount_univ_eq)

/-- *The minimal number of critical points of $`\mathbb{R}P^n` is $`n + 1`.* Every smooth function
on real projective space $`\mathbb{R}P^n` has at least $`n + 1` critical points, degenerate or not,
and a moment function with distinct weights has exactly $`n + 1`. -/
@[simp]
theorem minCriticalCount_projectivization_real :
    minCriticalCount 𝓘(ℝ, Fin n → ℝ) (ℙ ℝ (Fin (n + 1) → ℝ)) = n + 1 :=
  le_antisymm minCriticalCount_projectivization_le
    (lsCategoryCount_univ_projectivization_real.symm.trans_le
      lsCategoryCount_univ_le_minCriticalCount)

/-- *The Lusternik–Schnirelmann bound on $`\mathbb{R}P^n`.* Every smooth function on real projective
space $`\mathbb{R}P^n` has at least $`n + 1` critical points, degenerate or not. -/
theorem add_one_le_totalCriticalCount_projectivization_real {f : ℙ ℝ (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ f) :
    (n + 1 : ℕ∞) ≤ totalCriticalCount 𝓘(ℝ, Fin n → ℝ) f :=
  minCriticalCount_projectivization_real.symm.trans_le (minCriticalCount_le hf)

/-- *The Lusternik–Schnirelmann count of $`\mathbb{C}P^n` is $`n + 1`*: $`n + 1` open subsets of
{lean}`ℙ ℂ (Fin (n + 1) → ℂ)` whose inclusions are nullhomotopic cover it, and {lean}`n` do not. The
lower bound is the cup length {lean}`n` plus one, and the upper bound is the number of critical
points of a moment function with distinct weights. -/
@[simp]
theorem lsCategoryCount_univ_projectivization_complex :
    lsCategoryCount (ℙ ℂ (Fin (n + 1) → ℂ)) univ = n + 1 :=
  le_antisymm ((lsCategoryCount_univ_le_minCriticalCount (I := 𝓘(ℝ, Fin n → ℂ))).trans
      minCriticalCount_projectivization_le)
    (add_one_le_lsCategoryCount_univ_complexProjectiveSpace.trans_eq
      (ComplexProjectiveSpace.homeomorphProjectivization n).toHomotopyEquiv.lsCategoryCount_univ_eq)

/-- *The minimal number of critical points of $`\mathbb{C}P^n` is $`n + 1`.* Every smooth function
on complex projective space $`\mathbb{C}P^n` has at least $`n + 1` critical points, degenerate or
not, and a moment function with distinct weights has exactly $`n + 1`. -/
@[simp]
theorem minCriticalCount_projectivization_complex :
    minCriticalCount 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) = n + 1 :=
  le_antisymm minCriticalCount_projectivization_le
    (lsCategoryCount_univ_projectivization_complex.symm.trans_le
      lsCategoryCount_univ_le_minCriticalCount)

/-- *The Lusternik–Schnirelmann bound on $`\mathbb{C}P^n`.* Every smooth function on complex
projective space $`\mathbb{C}P^n` has at least $`n + 1` critical points, degenerate or not. -/
theorem add_one_le_totalCriticalCount_projectivization_complex {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ f) :
    (n + 1 : ℕ∞) ≤ totalCriticalCount 𝓘(ℝ, Fin n → ℂ) f :=
  minCriticalCount_projectivization_complex.symm.trans_le (minCriticalCount_le hf)

end Projectivization

section Torus

variable {ι : Type*} [Fintype ι]

/-- *The Lusternik–Schnirelmann bound on the torus.* Every smooth function on the torus $`T^m` =
{lean}`∀ i, AddCircle (p i)` has at least $`m + 1` critical points, degenerate or not, since the
Lusternik–Schnirelmann count of $`T^m` is $`m + 1`. For Morse functions the stronger bound $`2^m`
holds
({name (scope := "TauCeti.Geometry.Manifold.Morse.Perfect")}`TauCeti.IsMorse.two_pow_card_le_totalCriticalCount_torus`).
-/
theorem card_add_one_le_totalCriticalCount_torus {p : ι → ℝ} [∀ i, Fact (0 < p i)]
    {f : (∀ i, AddCircle (p i)) → ℝ}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ f) :
    (Fintype.card ι + 1 : ℕ∞) ≤ totalCriticalCount (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) f :=
  lsCategoryCount_univ_pi_addCircle.symm.trans_le
    (lsCategoryCount_univ_le_totalCriticalCount hf)

/-- *The minimal number of critical points of the torus $`T^m` is at least $`m + 1`.* -/
theorem card_add_one_le_minCriticalCount_torus (p : ι → ℝ) [∀ i, Fact (0 < p i)] :
    (Fintype.card ι + 1 : ℕ∞) ≤
      minCriticalCount (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) :=
  le_minCriticalCount_iff.2 fun _ ↦ card_add_one_le_totalCriticalCount_torus

end Torus

end TauCeti
