/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
public import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Moore loop maps of $`n`-connected maps and the homology of double loop spaces

A based map $`f : X \to Y`, $`f(x) = y`, induces the continuous monoid homomorphism $`\Omega^{M} f`,
that is {name}`TauCeti.MooreLoopSpace.map` applied to $`f` and $`hf` of Moore loop spaces.
Normalizing Moore loops to the unit interval ({name}`TauCeti.MooreLoopSpace.homotopyEquivPath`) is a
homotopy equivalence which carries $`\Omega^{M} f` to the fixed-interval loop map
{name}`ContinuousMap.loopMap` ({name}`TauCeti.MooreLoopSpace.homotopyEquivPath_comp_map`, in
{module}`TauCeti.Topology.PathSpace.Moore.Comparison.Basic`), so the two loop maps have the same
connectivity. Hence, as for fixed-interval loops, Moore loop maps lower connectivity by one
({forward}`TauCeti.MooreLoopSpace.isNConnected_map`,
{forward}`ContinuousMap.IsNConnected.mooreLoopSpaceMap`), and the double Moore loop map of an
$`(n + 2)`-connected map is $`n`-connected
({forward}`ContinuousMap.IsNConnected.mooreLoopSpaceMap_map`). In particular the Moore loop map of a
weak homotopy equivalence is a weak homotopy equivalence
({forward}`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`), and so is the Moore loop map
of the inclusion of a subspace containing the path component of the base point
({forward}`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal`), although that
inclusion need not be a weak homotopy equivalence.

Through the comparison of $`n`-connected maps with singular homology, the double Moore loop map
$`\Omega^{M}\Omega^{M} f` of an $`(n + 2)`-connected map induces isomorphisms
$`H_m(\Omega^{M}\Omega^{M} X; R) \cong H_m(\Omega^{M}\Omega^{M} Y; R)` for $`m < n` and a surjection
for $`m = n`, for every coefficient ring $`R`
({forward}`ContinuousMap.IsNConnected.isIso_singularHomologyMap_mooreLoopSpaceMap_map`,
{forward}`ContinuousMap.IsNConnected.epi_singularHomologyMap_mooreLoopSpaceMap_map`). For instance,
for a fibration $`F \to E \to B` over an $`n`-connected base the fibre inclusion is $`n`-connected,
so the double loop spaces of the fibre and of the total space have the same homology below degree
$`n - 2`.

## Main results

* {forward}`TauCeti.MooreLoopSpace.isNConnected_map`: the Moore loop map is $`n`-connected when $`f`
  induces injections on $`\pi_{k+1}` at $`x` for $`k < n` and surjections for $`k \le n`.
* {forward}`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal`,
  {forward}`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_pathComponent`: the Moore loop map
  of the inclusion of a subspace containing the path component of the base point, for instance of
  that path component, is a weak homotopy equivalence.
* {forward}`ContinuousMap.IsNConnected.mooreLoopSpaceMap`,
  {forward}`ContinuousMap.IsNConnected.mooreLoopSpaceMap_map`: the Moore loop map of an
  $`(n + 1)`-connected map, and the double Moore loop map of an $`(n + 2)`-connected map, are
  $`n`-connected.
* {forward}`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`: the Moore loop map of a weak
  homotopy equivalence is a weak homotopy equivalence.
* {forward}`ContinuousMap.IsNConnected.isIso_singularHomologyMap_mooreLoopSpaceMap_map`,
  {forward}`ContinuousMap.IsNConnected.epi_singularHomologyMap_mooreLoopSpaceMap_map`: the homology
  of the double Moore loop spaces in the corresponding range.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 and Proposition 4.21.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.23.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup

namespace TauCeti.MooreLoopSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- *Moore loop maps lower connectivity by one.* If a based map $`f : X \to Y`, {lean}`f x = y`,
induces injections $`\pi_{k+1}(X, x) \to \pi_{k+1}(Y, y)` for $`k < n` and surjections for
$`k \le n`, then the Moore loop map {lean}`MooreLoopSpace X x → MooreLoopSpace Y y` is
{lean}`n`-connected. -/
theorem isNConnected_map (f : C(X, Y)) (hf : f x = y) {n : ℕ}
    (hinj : ∀ k < n, Function.Injective (HomotopyGroup.map (N := Fin (k + 1)) f hf))
    (hsurj : ∀ k ≤ n, Function.Surjective (HomotopyGroup.map (N := Fin (k + 1)) f hf)) :
    (map f hf).toContinuousMap.IsNConnected n :=
  ((homotopyEquivPath x).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    (homotopyEquivPath y).isWeakHomotopyEquivalence (homotopyEquivPath_comp_map f hf)).1
      (f.isNConnected_loopMap hf hinj hsurj)

/-- *Moore loops in a subspace containing a path component.* If a subspace {lean}`S` contains the
path component of a point $`x \in S`, the Moore loop map
{lean}`MooreLoopSpace S x → MooreLoopSpace X x` of the inclusion is a weak homotopy equivalence: the
inclusion is bijective on every homotopy group $`\pi_{k+1}` at {lean}`x`
({name}`HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset`). -/
theorem isWeakHomotopyEquivalence_map_subtypeVal {S : Set X} {x : S} {x' : X}
    (hS : pathComponent (x : X) ⊆ S) (hx : (x : X) = x') :
    (map ⟨Subtype.val, continuous_subtypeVal⟩ hx).toContinuousMap.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun _ ↦
    isNConnected_map _ hx
      (fun _ _ ↦ (HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset hS hx).1)
      (fun _ _ ↦ (HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset hS hx).2)

variable (x) in
/-- *Moore loops in the path component of the base point.* The Moore loop map of the inclusion
{lean}`pathComponent x → X`, at {lean}`x`, is a weak homotopy equivalence, although the inclusion
itself is not one when {lean}`X` is not path connected. -/
theorem isWeakHomotopyEquivalence_map_pathComponent :
    (map (x := ⟨x, mem_pathComponent_self x⟩)
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(pathComponent x, X))
      rfl).toContinuousMap.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_map_subtypeVal subset_rfl rfl

end TauCeti.MooreLoopSpace

namespace ContinuousMap.IsNConnected

open TauCeti

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)}
  {n : ℕ}

/-- *The Moore loop map of an $`(n + 1)`-connected map is {lean}`n`-connected.* -/
theorem mooreLoopSpaceMap (hf : f.IsNConnected (n + 1)) (hx : f x = y) :
    (MooreLoopSpace.map f hx).toContinuousMap.IsNConnected n := by
  subst hx
  exact MooreLoopSpace.isNConnected_map f rfl (fun k hk ↦ hf.injective (k + 1) (by omega) x)
    (fun k hk ↦ hf.surjective (k + 1) (by omega) x)

/-- *The double Moore loop map of an $`(n + 2)`-connected map is {lean}`n`-connected.* -/
theorem mooreLoopSpaceMap_map (hf : f.IsNConnected (n + 2)) (hx : f x = y) :
    (MooreLoopSpace.map (MooreLoopSpace.map f hx).toContinuousMap
      (MooreLoopSpace.map f hx).map_one).toContinuousMap.IsNConnected n :=
  (hf.mooreLoopSpaceMap hx).mooreLoopSpaceMap _

end

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)}
  {n : ℕ} (R : Type u) [Ring R]

/-- *Double Moore loop spaces have the same homology in a range.* If {lean}`f` is
$`(n + 2)`-connected, the double Moore loop map induces isomorphisms on singular homology with
coefficients in {lean}`R` in every degree $`m < n`. -/
theorem isIso_singularHomologyMap_mooreLoopSpaceMap_map (hf : f.IsNConnected (n + 2))
    (hx : f x = y) {m : ℕ} (hm : m < n) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (MooreLoopSpace.map (MooreLoopSpace.map f hx).toContinuousMap
        (MooreLoopSpace.map f hx).map_one).toContinuousMap)) :=
  (hf.mooreLoopSpaceMap_map hx).isIso_singularHomologyMap R hm

/-- If {lean}`f` is $`(n + 2)`-connected, the double Moore loop map induces a surjection on singular
homology with coefficients in {lean}`R` in degree {lean}`n` and below. -/
theorem epi_singularHomologyMap_mooreLoopSpaceMap_map (hf : f.IsNConnected (n + 2))
    (hx : f x = y) {m : ℕ} (hm : m ≤ n) :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (MooreLoopSpace.map (MooreLoopSpace.map f hx).toContinuousMap
        (MooreLoopSpace.map f hx).map_one).toContinuousMap)) :=
  (hf.mooreLoopSpaceMap_map hx).epi_singularHomologyMap R hm

end ContinuousMap.IsNConnected

namespace ContinuousMap.IsWeakHomotopyEquivalence

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)}

/-- *The Moore loop map of a weak homotopy equivalence is a weak homotopy equivalence.* -/
theorem mooreLoopSpaceMap (hf : f.IsWeakHomotopyEquivalence) (hx : f x = y) :
    (MooreLoopSpace.map f hx).toContinuousMap.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
    (hf.isNConnected (n + 1)).mooreLoopSpaceMap hx

end ContinuousMap.IsWeakHomotopyEquivalence
