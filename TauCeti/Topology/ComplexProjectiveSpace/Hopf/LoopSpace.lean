/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalMonoid
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# The loop space of $`CP^n` splits as $`S^1 \times \Omega S^{2n+1}`

Let $`q : S^{2n+1} \to CP^n` be the Hopf fibration, $`n \ge 1`, and let $`v` be a unit vector of
$`\mathbb{C}^{n+1}`. Given a based map $`j : S^1 \to \Omega CP^n` from the circle to the Moore loop
space at $`[v]`, the *based Hopf product* ({forward}`TauCeti.ComplexProjectiveSpace.hopfProduct`) is

$`j \star \Omega q : S^1 \times \Omega S^{2n+1} \to \Omega CP^n`,
$`(z, \gamma) \mapsto j(z) \cdot \Omega q(\gamma)`,

the Moore concatenation of the loop $`j(z)` with the image of the loop $`\gamma` at $`v`. When $`j`
induces an isomorphism $`\pi_1(S^1) \cong \pi_1(\Omega CP^n)`, it is a weak homotopy equivalence
({forward}`TauCeti.ComplexProjectiveSpace.isWeakHomotopyEquivalence_hopfProduct`), and such maps
$`j` exist ({forward}`TauCeti.ComplexProjectiveSpace.exists_isWeakHomotopyEquivalence_hopfProduct`).

The proof compares homotopy groups through the exact homotopy sequence of the Hopf fibration
({module}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact`). Both spaces are path connected,
since $`S^{2n+1}` and $`CP^n` are simply connected. In positive degrees the Moore loop space is a
topological monoid with a strict unit, so the product acts on homotopy groups by
$`(j \star \Omega q)_*(a \times b) = j_*(a) \cdot (\Omega q)_*(b)`
({name}`HomotopyGroup.map_mul_prod`). In degree one the second factor vanishes, because
$`\pi_1(\Omega S^{2n+1}) = \pi_2(S^{2n+1}) = 0`, and $`j_*` is bijective by assumption. In degrees
$`k \ge 2` the first factor vanishes, because the higher homotopy groups of the circle are trivial,
and $`(\Omega q)_*` is bijective because the loop-space shift identifies it with
$`q_* : \pi_{k+1}(S^{2n+1}) \to \pi_{k+1}(CP^n)`, an isomorphism for $`k + 1 \ge 3`.

A suitable $`j` comes from a generator of $`\pi_1(\Omega CP^n) \cong \pi_2(CP^n)`, which the
boundary map of the Hopf fibration identifies with $`\pi_1(S^1) \cong \mathbb{Z}`: the generating
loop, read as a map from the circle, sends the counterclockwise generator of $`\pi_1(S^1)` to it.

Since weak homotopy equivalences induce isomorphisms on singular homology, the splitting reduces
the integral homology of $`\Omega CP^n` to that of $`S^1 \times \Omega S^{2n+1}`.

## Main definitions

* {forward}`TauCeti.ComplexProjectiveSpace.hopfProduct`: the based Hopf product $`j \star \Omega q`.
* {forward}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceFundamentalGroupMulEquiv`: for $`n \ge 1`,
  the isomorphism $`\pi_1(\Omega CP^n) \simeq_{*} \mathbb{Z}` through $`\pi_2(CP^n)` and the
  boundary map of the Hopf fibration.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.isWeakHomotopyEquivalence_hopfProduct`: for $`n \ge 1`,
  $`j \star \Omega q` is a weak homotopy equivalence whenever $`j` is bijective on fundamental
  groups.
* {forward}`TauCeti.ComplexProjectiveSpace.exists_isWeakHomotopyEquivalence_hopfProduct`: for
  $`n \ge 1`, there is a based map $`j` for which $`j \star \Omega q` is a weak homotopy
  equivalence.

## References

* A. Hatcher, _Algebraic Topology_, Theorem 4.41 and Example 4.45.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.
-/

public section

noncomputable section

open Metric
open scoped Topology Topology.Homotopy

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

/-- The *based Hopf product* $`j \star \Omega q : S^1 \times \Omega S^{2n+1} \to \Omega CP^n`,
$`(z, \gamma) \mapsto j(z) \cdot \Omega q(\gamma)`: the Moore concatenation of the loop $`j(z)` of
$`CP^n` with the image of the loop $`\gamma` of $`S^{2n+1}` under the Hopf fibration $`q`. -/
def hopfProduct (j : C(Circle, MooreLoopSpace (ComplexProjectiveSpace n) (mk n v))) :
    C(Circle × MooreLoopSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v,
      MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)) :=
  j.comp ContinuousMap.fst *
    (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap.comp
      ContinuousMap.snd

@[simp]
theorem hopfProduct_apply (j : C(Circle, MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)))
    (p : Circle × MooreLoopSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v) :
    hopfProduct v j p = j p.1 * MooreLoopSpace.map ⟨mk n, continuous_mk n⟩ rfl p.2 :=
  (rfl)

/-- The based Hopf product $`j \star \Omega q`, restricted to $`\{1\} \times \Omega S^{2n+1}`, is
the looped Hopf map $`\Omega q` when {lean}`j 1` is the unit. -/
theorem hopfProduct_comp_prodMk_const_one
    {j : C(Circle, MooreLoopSpace (ComplexProjectiveSpace n) (mk n v))} (hj : j 1 = 1) :
    (hopfProduct v j).comp ((ContinuousMap.const _ (1 : Circle)).prodMk (ContinuousMap.id _)) =
      (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap := by
  ext1 γ
  simp [hj]

variable {v}

/-- *The loop space of $`CP^n` splits as $`S^1 \times \Omega S^{2n+1}`.* For $`n \ge 1` and a based
map $`j : S^1 \to \Omega CP^n` inducing an isomorphism of fundamental groups, the based Hopf product
$`j \star \Omega q : S^1 \times \Omega S^{2n+1} \to \Omega CP^n`,
$`(z, \gamma) \mapsto j(z) \cdot \Omega q(\gamma)`, is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_hopfProduct (hn : n ≠ 0)
    {j : C(Circle, MooreLoopSpace (ComplexProjectiveSpace n) (mk n v))} (hj : j 1 = 1)
    (hjb : Function.Bijective (FundamentalGroup.mapOfEq j hj)) :
    (hopfProduct v j).IsWeakHomotopyEquivalence := by
  -- `S²ⁿ⁺¹` and `CPⁿ` are simply connected, so both loop spaces are path connected.
  have hS (k : ℕ) (hk : k < 2 * n + 1) :
      Subsingleton (π_ k (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v) :=
    subsingleton_homotopyGroup_sphere (N := Fin k) (by simpa using hk) v
  have : PathConnectedSpace
      (MooreLoopSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v) :=
    (MooreLoopSpace.pathConnectedSpace_iff_subsingleton_pi1 v).2 (hS 1 (by omega))
  refine ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ
    (x := (1, 1)) (by simp [hj] : hopfProduct v j (1, 1) = 1) fun k ↦ ?_
  rcases k with _ | k
  · -- Degree one: `π₁(ΩS²ⁿ⁺¹) = π₂(S²ⁿ⁺¹)` vanishes and `j` is bijective.
    have := (MooreLoopSpace.subsingleton_homotopyGroup_iff v 1).2 (hS 2 (by omega))
    exact HomotopyGroup.bijective_map_mul_of_bijective_of_subsingleton hj
      (map_one (MooreLoopSpace.map _ _))
      ((HomotopyGroup.bijective_map_iff_bijective_mapOfEq j hj).2 hjb)
  · -- Degrees `k + 2 ≥ 2`: the higher homotopy groups of the circle vanish.
    -- The loop-space shift identifies `(Ωq)_*` on `πₖ₊₂` with `q_*` on `πₖ₊₃`, an isomorphism.
    exact HomotopyGroup.bijective_map_mul_of_subsingleton_of_bijective hj
      (map_one (MooreLoopSpace.map _ _))
      ((MooreLoopSpace.bijective_homotopyGroup_map_iff _ rfl (k + 1)).2
        ((HomotopyGroup.bijective_map_iff_of_equiv _ rfl (finSuccEquiv (k + 2)).symm).1
          (bijective_homotopyGroupMap_mk (N := Fin (k + 2)) v)))

variable (v) in
/-- For $`n \ge 1`, $`\pi_1(\Omega CP^n) \cong \mathbb{Z}`: the loop-space shift gives
$`\pi_1(\Omega CP^n) \cong \pi_2(CP^n)`, the boundary map of the Hopf fibration gives
$`\pi_2(CP^n) \cong \pi_1(S^1)`, and $`\pi_1(S^1) \cong \mathbb{Z}` by the degree. -/
def mooreLoopSpaceFundamentalGroupMulEquiv (hn : n ≠ 0) :
    FundamentalGroup (MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)) 1 ≃*
      Multiplicative ℤ :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans <|
    (MooreLoopSpace.homotopyGroupMulEquiv (mk n v) 0).trans (pi2MulEquivInt v hn)

/-- The isomorphism $`\pi_1(\Omega CP^n) \simeq_{*} \mathbb{Z}` evaluated on a class {lean}`a`:
shift {lean}`a` to $`\pi_2(CP^n)` by the Moore loop-space shift, apply the boundary map of the Hopf
fibration to land in $`\pi_1(S^1)`, and take the degree of the resulting loop of the circle. -/
theorem mooreLoopSpaceFundamentalGroupMulEquiv_apply (hn : n ≠ 0)
    (a : FundamentalGroup (MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)) 1) :
    mooreLoopSpaceFundamentalGroupMulEquiv v hn a =
      Circle.fundamentalGroupMulEquiv 1 (HomotopyGroup.pi1MulEquivFundamentalGroup
        (HomotopyGroup.map ⟨Circle.homeomorphSphere.symm, Homeomorph.continuous _⟩
          (by ext; simp)
          (hopfBoundary v (Fin 1) (HomotopyGroup.congrEquiv (finSuccEquiv 1)
            (MooreLoopSpace.homotopyGroupMulEquiv (mk n v) 0
              (HomotopyGroup.pi1MulEquivFundamentalGroup.symm a)))))) := by
  simp [mooreLoopSpaceFundamentalGroupMulEquiv, pi2MulEquivInt_apply]

variable (v) in
/-- *The based Hopf product realizes the splitting.* For $`n \ge 1` there is a based map
$`j : S^1 \to \Omega CP^n` for which
$`j \star \Omega q : S^1 \times \Omega S^{2n+1} \to \Omega CP^n` is a weak homotopy equivalence: a
generating loop of $`\pi_1(\Omega CP^n) \cong \mathbb{Z}`, read as a map from the circle. -/
theorem exists_isWeakHomotopyEquivalence_hopfProduct (hn : n ≠ 0) :
    ∃ j : C(Circle, MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)),
      j 1 = 1 ∧ (hopfProduct v j).IsWeakHomotopyEquivalence :=
  ⟨_, Path.toCircle_one _, isWeakHomotopyEquivalence_hopfProduct hn _
    (Circle.bijective_mapOfEq_toCircle_of_apply_eq_ofAdd_one
      (mooreLoopSpaceFundamentalGroupMulEquiv v hn) _
      (by rw [FundamentalGroup.fromPath_mk_out, MulEquiv.apply_symm_apply]))⟩

end TauCeti.ComplexProjectiveSpace
