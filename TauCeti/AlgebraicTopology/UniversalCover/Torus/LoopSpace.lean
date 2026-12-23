/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Covering.LoopSpace
public import TauCeti.Topology.Covering.Pi
public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Homotopy.GenLoop.Contractible
public import TauCeti.Topology.Homotopy.GenLoop.Covering
public import TauCeti.Topology.Homotopy.GenLoop.Loop
public import TauCeti.Topology.Path.Segment
public import TauCeti.Topology.PathSpace.Moore.Covering
public import TauCeti.Topology.PathSpace.Moore.Homotopy
public import Mathlib.Topology.Homotopy.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Contractible loop spaces of tori: $`\Omega_0T^n`, $`\Omega^N T^n` and $`\Omega^2T^n`

Let $`L` be a discrete additive subgroup of a real topological vector space $`E`, for instance a
lattice $`\mathbb{Z}^n \subseteq \mathbb{R}^n`, so that the orbit space $`E / L`, the type
{name}`AddAction.orbitRel.Quotient` of $`L`-orbits in $`E`, is a torus $`T^n` when $`L` is a full
lattice. The orbit projection $`E \to E / L` is a covering map, so in dimension at least two it
identifies the generalized loops of $`E / L` with those of $`E`
({name}`IsCoveringMap.genLoopHomeomorph`), and these contract onto the constant loop along straight
lines. Hence, at every basepoint:

* the space $`\Omega^N (E / L) x` of generalized loops is contractible for every nontrivial index
  type $`N` ({forward}`AddSubgroup.contractibleSpace_genLoop_orbitRelQuotient`);
* the double loop space $`\Omega^2(E / L) = \Omega(\Omega(E / L, x), \operatorname{Path.refl}(x))`
  is contractible
  ({forward}`AddSubgroup.contractibleSpace_loopSpace_loopSpace_orbitRelQuotient`).

In particular $`\Omega^2T^n` is path connected, as $`\pi_2(T^n) = 0`, and it is contractible, not
merely weakly contractible: a torus is the basic aspherical space whose double loop space has the
homology of a point. These statements are for the fixed-interval loop spaces with the compact-open
topology.

The same holds for the double Moore loop space $`\Omega_1 \Omega_x (E / L)`, the strictly
associative model: the double Moore loop map of the covering $`E \to E / L` is a homeomorphism
({name}`IsCoveringMap.doubleMooreLoopSpaceHomeomorph`), and the straight-line contraction of $`E`
onto $`e`, which fixes $`e`, contracts the double Moore loops of $`E`
({name}`TauCeti.MooreLoopSpace.contractibleSpace_of_homotopicRel`). The single Moore loop space of a
torus is not contractible: its path components are the elements of $`\pi_1`.

In the fixed-interval loop space $`\Omega (E / L) x`, the path component $`\Omega_0(E / L)` of the
constant loop is contractible
({forward}`AddSubgroup.contractibleSpace_pathComponent_refl_orbitRelQuotient`). The covering
$`E \to E / L` identifies these contractible loops at $`[e]` with the loops of $`E` at $`e`
({name}`IsCoveringMap.loopSpaceHomeomorph`), which contract along straight lines
({name}`Path.contractibleSpace_of_module`). The same holds for the torus $`(S^1)^{\iota}` =
{forward_lean}`ι → Circle`, $`\iota` finite, covered by $`\mathbb{R}^{\iota}` through
$`t \mapsto (\exp(t(i)))_i` ({forward}`Circle.contractibleSpace_pathComponent_refl_pi`), and for the
circle itself. Since $`(S^1)^{\iota}` is a topological group, its contractible free loops split as
$`\mathcal{L}_0T^r \cong T^r \times \Omega_0T^r`
({name (scope := "TauCeti.Topology.MappingSpace.FreeLoop")}`TauCeti.contractibleLoopsGroupHomeomorph`),
so evaluation at $`1` is a homotopy equivalence $`\mathcal{L}_0T^r \simeq_h T^r` with homotopy
inverse the constant loops
({name (scope := "TauCeti.Topology.MappingSpace.FreeLoop")}`TauCeti.contractibleLoopsGroupHomotopyEquiv`
applied to {forward_lean}`ι → Circle`). This is why the cotangent criterion of
Barraud–Damian–Humilière–Oancea (Proposition 5.9), which looks for classes killed by the constant
loops $`i_Q : Q \to \mathcal{L}_0Q`, has nothing to detect on a torus. For the circle this says
$`\mathcal{L}_0S^1 \simeq_h S^1` through the constant loops.

## Main results

* {forward}`AddSubgroup.contractibleSpace_genLoop_orbitRelQuotient`: $`\Omega^N (E / L) x` is
  contractible for nontrivial $`N`.
* {forward}`AddSubgroup.contractibleSpace_loopSpace_loopSpace_orbitRelQuotient`: $`\Omega^2(E / L)`
  is contractible.
* {forward}`AddSubgroup.contractibleSpace_mooreLoopSpace_mooreLoopSpace_orbitRelQuotient`: the
  double Moore loop space of $`E / L` is contractible.
* {forward}`AddSubgroup.contractibleSpace_pathComponent_refl_orbitRelQuotient`: the contractible
  loops $`\Omega_0(E / L)` form a contractible space.
* {forward}`Circle.contractibleSpace_pathComponent_refl_pi`,
  {forward}`Circle.contractibleSpace_pathComponent_refl`: the contractible loops at $`1` of
  {forward_lean}`ι → Circle`, $`\iota` finite, and of {name}`Circle` form contractible spaces.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 4.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Lemma 3.41 and Proposition 5.9.
-/

public section

open scoped Topology.Homotopy

namespace AddSubgroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] (L : AddSubgroup E) [DiscreteTopology L]

/-- *The generalized loops of a torus are contractible* in dimension at least two: for a discrete
subgroup {lean}`L` of a real topological vector space {lean}`E` and a nontrivial index type
{lean}`N`, the space of generalized loops $`\Omega^N (E / L) x` is contractible at every basepoint.
-/
theorem contractibleSpace_genLoop_orbitRelQuotient {N : Type*} [Nontrivial N]
    (x : AddAction.orbitRel.Quotient L E) :
    ContractibleSpace (Ω^ N (AddAction.orbitRel.Quotient L E) x) := by
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective x
  exact (L.isAddQuotientCoveringMap_quotientMk.isCoveringMap.genLoopHomeomorph e).symm
    |>.contractibleSpace

/-- *The double loop space of a torus is contractible*: for a discrete subgroup {lean}`L` of a real
topological vector space {lean}`E`, the double loop space
{lean}`Ω (Ω (AddAction.orbitRel.Quotient L E) x) (Path.refl x)` is contractible at every basepoint.
-/
theorem contractibleSpace_loopSpace_loopSpace_orbitRelQuotient
    (x : AddAction.orbitRel.Quotient L E) :
    ContractibleSpace (Ω (Ω (AddAction.orbitRel.Quotient L E) x) (Path.refl x)) :=
  have := L.contractibleSpace_genLoop_orbitRelQuotient (N := Fin 2) x
  ((GenLoop.homeomorphOfUnique (Fin 1)).symm.trans (GenLoop.genLoopLoopHomeomorph x 1))
    |>.contractibleSpace

/-- *The double Moore loop space of a torus is contractible*: for a discrete subgroup {lean}`L` of a
real topological vector space {lean}`E`, the double Moore loop space $`\Omega_1 \Omega_x (E / L)` is
contractible at every basepoint. -/
theorem contractibleSpace_mooreLoopSpace_mooreLoopSpace_orbitRelQuotient
    (x : AddAction.orbitRel.Quotient L E) :
    ContractibleSpace
      (TauCeti.MooreLoopSpace (TauCeti.MooreLoopSpace (AddAction.orbitRel.Quotient L E) x) 1) := by
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective x
  -- `E` contracts onto `e` along straight lines, which fix `e`; so do its double Moore loops.
  have hE : (ContinuousMap.id E).HomotopicRel (ContinuousMap.const E e) {e} :=
    ⟨{ toHomotopy := .affine _ _
       prop' t z hz := by
         rw [Set.mem_singleton_iff] at hz
         subst hz
         simp }⟩
  have := TauCeti.MooreLoopSpace.contractibleSpace_of_homotopicRel
    (TauCeti.MooreLoopSpace.homotopicRel_id_const_one hE)
  exact (IsCoveringMap.doubleMooreLoopSpaceHomeomorph (p := ⟨_, continuous_quotient_mk'⟩)
    L.isAddQuotientCoveringMap_quotientMk.isCoveringMap e).symm.contractibleSpace

/-- *The contractible loops of a torus are contractible*: for a discrete subgroup {lean}`L` of a
real topological vector space {lean}`E`, the path component of the constant loop in
$`\Omega (E / L) x` is contractible at every basepoint. -/
theorem contractibleSpace_pathComponent_refl_orbitRelQuotient
    (x : AddAction.orbitRel.Quotient L E) :
    ContractibleSpace (pathComponent (Path.refl x)) := by
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective x
  exact L.isAddQuotientCoveringMap_quotientMk.isCoveringMap.contractibleSpace_pathComponent_refl e

end AddSubgroup

namespace Circle

/-- *The contractible loops of the torus $`(S^1)^{\iota}` are contractible* for finite {lean}`ι`:
through the covering $`\mathbb{R}^{\iota} \to (S^1)^{\iota}`, $`t \mapsto (\exp(t(i)))_i`, they are
the loops of $`\mathbb{R}^{\iota}` at $`0`. -/
instance contractibleSpace_pathComponent_refl_pi {ι : Type*} [Finite ι] :
    ContractibleSpace (pathComponent (Path.refl (1 : ι → Circle))) :=
  have h : Pi.map (fun _ : ι ↦ exp) 0 = 1 := funext fun _ ↦ exp_zero
  h ▸ (IsCoveringMap.piMap fun _ : ι ↦ isCoveringMap_exp).contractibleSpace_pathComponent_refl 0

/-- *The contractible loops of the circle are contractible*: through the covering
$`\exp : \mathbb{R} \to S^1` they are the loops of $`\mathbb{R}` at $`0`. -/
instance contractibleSpace_pathComponent_refl :
    ContractibleSpace (pathComponent (Path.refl (1 : Circle))) :=
  exp_zero ▸ isCoveringMap_exp.contractibleSpace_pathComponent_refl 0

end Circle
