/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ReducedHomology
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.Punctured.StarConvex
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups of spheres up to their dimension

The unit sphere $`S^n` of an $`(n + 1)`-dimensional real normed space is $`(n - 1)`-connected:
$`\pi_k(S^n, x)` is trivial for every $`k < n`, in every degree including $`\pi_0`
({forward}`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`), so its Moore loop space is
$`(n - 2)`-connected ({forward}`TauCeti.subsingleton_homotopyGroup_mooreLoopSpace_sphere`), and for
$`n \ge 2` its fixed-interval loop space is path connected
({forward}`TauCeti.pathConnectedSpace_loopSpace_sphere`). From this connectivity, by the Hurewicz
theorem and the homology of spheres, $`\pi_n(S^n, x) \cong \mathbb{Z}` for $`n \ge 2`
({forward}`TauCeti.homotopyGroupSphereAddEquiv`), the double Moore loop space of $`S^3` has first
integral homology $`\mathbb{Z}`
({forward}`TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv`), and for $`m \ge 4` the double
Moore loop space of $`S^m` has integral homology $`\mathbb{Z}` in degree $`m - 2`
({forward}`TauCeti.MooreLoopSpace.doubleHomologySphereAddEquiv`). In particular $`\pi_n(S^n, x)` is
nontrivial for $`n \ge 2` ({forward}`TauCeti.nontrivial_homotopyGroup_sphere`). In degree zero, as
$`\pi_2(S^2) \cong \mathbb{Z}`, the double Moore loop space of $`S^2` has one path component for
each integer, and its reduced zeroth homology is the coproduct of copies of the coefficients indexed
by the nonzero integers ({forward}`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`); with
coefficients in a ring $`R` it contains a copy of $`R`, so an infinite cyclic subgroup for
$`R = \mathbb{Z}`
({forward}`TauCeti.MooreLoopSpace.exists_injective_doubleReducedHomology₀_sphere`).

The full homology of the loop space of $`S^n` is computed downstream, in
{module -checked}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic`
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic")}`TauCeti.isZero_singularHomology_mooreLoopSpace_sphere`).

The vanishing follows from cellular compression, as in Hatcher's Corollary 4.12. The sphere $`S^n`
has a CW structure with one $`0`-cell and one $`n`-cell ({name}`TauCeti.sphereCWComplex`), so its
$`(n - 1)`-skeleton is a single point. The inclusion of that skeleton is surjective on $`\pi_k` for
$`k \le n - 1` ({name}`TauCeti.surjective_homotopyGroupMap_skeletonLT`), so $`\pi_k(S^n)` is trivial
at the $`0`-cell, and hence at every base point since $`S^n` is path connected. Spheres of normed
spaces are reduced to Euclidean ones through {name}`TauCeti.sphereHomeomorphOfFinrankEq`. A
punctured space $`E \setminus \{y\}` is homotopy equivalent to the unit sphere, so it is
$`(n - 1)`-connected as well ({forward}`TauCeti.subsingleton_homotopyGroup_compl_singleton_of_lt`).

In particular the unit sphere $`S^{4k-1}` of the quaternionic coordinate space $`\mathbb{H}^k` is
$`(4k - 2)`-connected ({forward}`TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`), and
the unit quaternions $`S^3` are $`2`-connected
({forward}`TauCeti.subsingleton_homotopyGroup_sphere_quaternion`).

The isomorphism $`\pi_n(S^n, x) \cong \mathbb{Z}` is the cubical Hurewicz isomorphism
{name}`HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv` followed by the identification
{name}`TauCeti.reducedSingularHomologySphereIso` of $`H_n(S^n; \mathbb{Z})` with $`\mathbb{Z}`
determined by an orthonormal basis, so its sign depends on the orientation of that basis.

## Main declarations

* {forward}`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`: $`\pi_k(S^n, x)` is trivial for
  $`k < n`.
* {forward}`TauCeti.subsingleton_homotopyGroup_compl_singleton_of_lt`:
  $`\pi_k(E \setminus \{y\}, x)` is trivial for $`k < n`, for an $`(n + 1)`-dimensional real normed
  space $`E`.
* {forward}`TauCeti.subsingleton_homotopyGroup_mooreLoopSpace_sphere`: $`\pi_k(\Omega S^n)` is
  trivial for $`k + 1 < n`.
* {forward}`TauCeti.pathConnectedSpace_loopSpace_sphere`: $`\Omega S^n` is path connected for
  $`n \ge 2`.
* {forward}`TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`: $`\pi_k(S^{4m-1}, x)` is
  trivial for $`k < 4m - 1`, for the unit sphere of $`\mathbb{H}^m`.
* {forward}`TauCeti.subsingleton_homotopyGroup_sphere_quaternion`: $`\pi_k(S^3, x)` is trivial for
  $`k < 3`.
* {forward}`TauCeti.homotopyGroupSphereAddEquiv`: $`\pi_n(S^n, x) \cong \mathbb{Z}` for $`n \ge 2`,
  given an orthonormal basis.
* {forward}`TauCeti.homotopyGroupSphereQuaternionMulEquiv`: $`\pi_3(S^3, x) \cong \mathbb{Z}` for
  the unit quaternions.
* {forward}`TauCeti.homotopyGroupSphereAddEquivOfFinrankEq`: $`\pi_n(S^n, x) \cong \mathbb{Z}` for
  $`n \ge 2`, for the unit sphere of any $`(n + 1)`-dimensional real normed space.
* {forward}`TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv`:
  $`H_1(\Omega^M \Omega^M S^3; \mathbb{Z}) \cong \mathbb{Z}`.
* {forward}`TauCeti.MooreLoopSpace.doubleHomologySphereAddEquiv`:
  $`H_{m-2}(\Omega^M \Omega^M S^m; \mathbb{Z}) \cong \mathbb{Z}` for $`m \ge 4`.
* {forward}`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`:
  $`\tilde{H}_0(\Omega^M \Omega^M S^2; R) \cong \coprod_{k \ne 0} R`, with generator
  $`[\gamma] - [1]` at the integer class of $`\gamma`
  ({forward}`TauCeti.MooreLoopSpace.ι_doubleReducedHomology₀SphereIso_inv_ι`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollaries 4.9 and 4.12, and Section 4.2, Corollary 4.25.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.11 and 6.21.
-/

public section

noncomputable section

open Metric Set Module CategoryTheory Limits Topology.RelCWComplex
open scoped Topology Topology.Homotopy

namespace TauCeti

/-- *Spheres are $`(n - 1)`-connected* (Hatcher, Corollary 4.9). For the unit sphere $`S^n` of an
$`(n + 1)`-dimensional real normed space, the homotopy set $`\pi_k(S^n, x)` is trivial for every
$`k` = {lean}`Nat.card N` $`< n`. In degree zero this says that $`S^n` is path connected for
$`n \ge 1`. For an infinite index set {lean}`N` the cardinality {lean}`Nat.card N` is $`0` and the
homotopy set is trivial, as it is for every space ({name}`HomotopyGroup.subsingleton_of_infinite`).
-/
theorem subsingleton_homotopyGroup_sphere_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {N : Type*} (hN : Nat.card N < n) (x : sphere (0 : E) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : E) 1) x) := by
  by_cases hfin : Finite N
  swap
  · -- for an infinite index set every homotopy set is trivial
    have := not_finite_iff_infinite.1 hfin
    infer_instance
  have := Fintype.ofFinite N
  have := Module.finite_of_finrank_eq_succ hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  let F := EuclideanSpace ℝ (Fin (m + 2))
  have hF : Fintype.card (Fin (m + 2)) = m + 1 + 1 := Fintype.card_fin _
  let _ := sphereCWComplex hF
  -- The `m`-skeleton of the CW structure on `Sᵐ⁺¹` is its pole, the unique `0`-cell.
  have hA := skeletonLT_sphereCWComplex hF (k := m + 1) (by simp) le_rfl
  have hp : spherePole hF ∈ (skeletonLT (sphere (0 : F) 1) (m + 1) : Set F) :=
    hA ▸ mem_singleton _
  have : Subsingleton (skeletonLT (sphere (0 : F) 1) (m + 1)) :=
    (hA ▸ subsingleton_singleton : Set.Subsingleton _).coe_sort
  -- Every class at the `0`-cell comes from the `m`-skeleton (Hatcher, Corollary 4.12); move the
  -- base point along a path in the sphere, and pass from `F` to `E`.
  have hpole := (surjective_homotopyGroupMap_skeletonLT (N := N) (by omega) rfl
    (skeletonLT (sphere (0 : F) 1) _).subset_complex ⟨_, hp⟩).subsingleton
  have : PathConnectedSpace (sphere (0 : F) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega)
      0 zero_le_one
  let h := sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := m + 2)).symm :
    finrank ℝ E = finrank ℝ F)
  exact (HomotopyGroup.homeomorphEquiv (N := N) h x).subsingleton_congr.mpr
    (subsingleton_homotopyGroup_of_pathConnectedSpace hpole)

/-- *Punctured spaces are $`(n - 1)`-connected.* For an $`(n + 1)`-dimensional real normed space
{lean}`E` and any point $`y : E`, the homotopy set $`\pi_k(E \setminus \{y\}, x)` is trivial for
every $`k` = {lean}`Nat.card N` $`< n`, since $`E \setminus \{y\}` is homotopy equivalent to the
unit sphere $`S^n` ({name}`TauCeti.complSingletonHomotopyEquivSphere`). -/
theorem subsingleton_homotopyGroup_compl_singleton_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) (y : E)
    {N : Type*} (hN : Nat.card N < n) (x : ({y}ᶜ : Set E)) :
    Subsingleton (HomotopyGroup N ({y}ᶜ : Set E) x) := by
  by_cases hfin : Finite N
  swap
  · -- for an infinite index set every homotopy set is trivial
    have := not_finite_iff_infinite.1 hfin
    infer_instance
  let e := complSingletonHomotopyEquivSphere y
  have := subsingleton_homotopyGroup_sphere_of_lt hE hN (e.toFun x)
  exact (HomotopyGroup.equivOfHomotopyEquiv e x).subsingleton

/-- *The loop space of $`S^n` is $`(n - 2)`-connected.* For the unit sphere $`S^n` of an
$`(n + 1)`-dimensional real normed space, $`\pi_k(\Omega S^n)` is trivial for every $`k + 1 < n`. -/
theorem subsingleton_homotopyGroup_mooreLoopSpace_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) (x : sphere (0 : E) 1) {k : ℕ}
    (hk : k + 1 < n) : Subsingleton (π_ k (MooreLoopSpace (sphere (0 : E) 1) x) 1) :=
  (MooreLoopSpace.subsingleton_homotopyGroup_iff x k).2
    (subsingleton_homotopyGroup_sphere_of_lt hE (by simpa using hk) x)

/-- *The loop space of $`S^n` is path connected* for $`n \ge 2`, since $`S^n` is simply connected.
-/
theorem pathConnectedSpace_loopSpace_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) (hn : 2 ≤ n) (x : sphere (0 : E) 1) :
    PathConnectedSpace (Ω (sphere (0 : E) 1) x) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 x).2
    (subsingleton_homotopyGroup_sphere_of_lt hE (by simp; omega) x)

section Hurewicz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- {name}`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`, with the dimension read off an
orthonormal basis. -/
private theorem subsingleton_homotopyGroup_sphere_of_basis {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {N : Type} (hN : Nat.card N < m)
    (x : sphere (0 : E) 1) : Subsingleton (HomotopyGroup N (sphere (0 : E) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (by simp [finrank_eq_card_basis b.toBasis]) hN x

/-- *The {lean}`n`-th homotopy group of $`S^n` is $`\mathbb{Z}`* for $`n \ge 2` (Hatcher, Corollary
4.25). For the unit sphere of a real inner product space with an orthonormal basis {lean}`b` indexed
by {lean}`Fin (n + 3)`, this is the cubical Hurewicz isomorphism
$`\pi_{n+2}(S^{n+2}, x) \cong H_{n+2}(S^{n+2}; \mathbb{Z})` followed by the identification of
$`H_{n+2}(S^{n+2}; \mathbb{Z})` with $`\mathbb{Z}` determined by {lean}`b`. -/
def homotopyGroupSphereAddEquiv (b : OrthonormalBasis (Fin (n + 3)) ℝ E)
    (x : sphere (0 : E) 1) :
    Additive (π_ (n + 2) (sphere (0 : E) 1) x) ≃+ ℤ :=
  (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv fun _ hk ↦
      subsingleton_homotopyGroup_sphere_of_basis b (by simpa using hk) x).trans
    (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (n + 1)).app _).symm ≪≫
      reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).toLinearEquiv.toAddEquiv

/-- {name}`TauCeti.homotopyGroupSphereAddEquiv` is the cubical Hurewicz isomorphism followed by the
identification of the top homology of the sphere with $`\mathbb{Z}`. -/
theorem homotopyGroupSphereAddEquiv_apply (b : OrthonormalBasis (Fin (n + 3)) ℝ E)
    (x : sphere (0 : E) 1)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) x))
    (a : Additive (π_ (n + 2) (sphere (0 : E) 1) x)) :
    homotopyGroupSphereAddEquiv b x a =
      (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).hom.hom
        (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (n + 1)).inv.app _).hom
          (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hX a)) :=
  (rfl)

/-- *The first homology of the double loop space of $`S^3` is $`\mathbb{Z}`.* For the unit sphere
$`S^3` of a real inner product space with an orthonormal basis {lean}`b` indexed by {lean}`Fin 4`,
the first integral homology of the double Moore loop space $`\Omega^M \Omega^M S^3` is
$`\pi_3(S^3) \cong \mathbb{Z}`, through degree-one Hurewicz
({name}`TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv`) and
{name}`TauCeti.homotopyGroupSphereAddEquiv`. -/
def MooreLoopSpace.doubleFirstHomologySphereAddEquiv (b : OrthonormalBasis (Fin 4) ℝ E)
    (x : sphere (0 : E) 1) :
    ((singularChains ℤ).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1))).homology 1 ≃+ ℤ :=
  have : Subsingleton (π_ 2 (sphere (0 : E) 1) x) :=
    subsingleton_homotopyGroup_sphere_of_basis b (by simp) x
  (doubleFirstHomologyAddEquiv x).symm.trans (homotopyGroupSphereAddEquiv (n := 1) b x)

/-- {name}`TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv` is the inverse of degree-one
Hurewicz for the double Moore loop space followed by {name}`TauCeti.homotopyGroupSphereAddEquiv`. -/
theorem MooreLoopSpace.doubleFirstHomologySphereAddEquiv_apply
    (b : OrthonormalBasis (Fin 4) ℝ E) (x : sphere (0 : E) 1)
    [Subsingleton (π_ 2 (sphere (0 : E) 1) x)]
    (a : ((singularChains ℤ).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1))).homology 1) :
    doubleFirstHomologySphereAddEquiv b x a =
      homotopyGroupSphereAddEquiv (n := 1) b x ((doubleFirstHomologyAddEquiv x).symm a) :=
  (rfl)

/-- *The double loop space of $`S^{n+4}` has homology $`\mathbb{Z}` in degree $`n + 2`.* For the
unit sphere $`S^{n+4}` of a real inner product space with an orthonormal basis {lean}`b` indexed by
{lean}`Fin (n + 5)`, the integral homology of the double Moore loop space
$`\Omega^M \Omega^M S^{n+4}` in degree $`n + 2` is $`\pi_{n+4}(S^{n+4}) \cong \mathbb{Z}`, through
the Hurewicz identification {name}`TauCeti.MooreLoopSpace.doubleHomologyAddEquiv` and
{name}`TauCeti.homotopyGroupSphereAddEquiv`. -/
def MooreLoopSpace.doubleHomologySphereAddEquiv (b : OrthonormalBasis (Fin (n + 5)) ℝ E)
    (x : sphere (0 : E) 1) :
    ((singularChains ℤ).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1))).homology (n + 2) ≃+
        ℤ :=
  (doubleHomologyAddEquiv x n fun _ hk ↦
      subsingleton_homotopyGroup_sphere_of_basis b (by simpa using hk) x).symm.trans
    (homotopyGroupSphereAddEquiv (n := n + 2) b x)

/-- {name}`TauCeti.MooreLoopSpace.doubleHomologySphereAddEquiv` is the inverse of the Hurewicz
identification for the double Moore loop space followed by
{name}`TauCeti.homotopyGroupSphereAddEquiv`. -/
theorem MooreLoopSpace.doubleHomologySphereAddEquiv_apply
    (b : OrthonormalBasis (Fin (n + 5)) ℝ E) (x : sphere (0 : E) 1)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 2) (sphere (0 : E) 1) x))
    (a : ((singularChains ℤ).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1))).homology (n + 2)) :
    doubleHomologySphereAddEquiv b x a =
      homotopyGroupSphereAddEquiv (n := n + 2) b x ((doubleHomologyAddEquiv x n hX).symm a) :=
  (rfl)

/-- *$`\pi_n(S^n) \cong \mathbb{Z}` over any normed space* for $`n \ge 2`: for the unit sphere
$`S^{n+2}` of an $`(n + 3)`-dimensional real normed space,
$`\pi_{n+2}(S^{n+2}, x) \cong \mathbb{Z}`. This transports
{name}`TauCeti.homotopyGroupSphereAddEquiv` for the standard basis of
{lean}`EuclideanSpace ℝ (Fin (n + 3))` along a homeomorphism of unit spheres. -/
def homotopyGroupSphereAddEquivOfFinrankEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = n + 3) (x : sphere (0 : E) 1) :
    Additive (π_ (n + 2) (sphere (0 : E) 1) x) ≃+ ℤ :=
  have := Module.finite_of_finrank_eq_succ hE
  let h := sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := n + 3)).symm :
    finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin (n + 3))))
  (HomotopyGroup.homeomorphMulEquiv h x).toAdditive.trans
    (homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 3)) ℝ) (h x))

/-- {name}`TauCeti.homotopyGroupSphereAddEquivOfFinrankEq` is the map induced by the homeomorphism
{name}`TauCeti.sphereHomeomorphOfFinrankEq` with the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 3))`, followed by {name}`TauCeti.homotopyGroupSphereAddEquiv` for
its standard basis. -/
theorem homotopyGroupSphereAddEquivOfFinrankEq_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : finrank ℝ E = n + 3) (x : sphere (0 : E) 1)
    (a : Additive (π_ (n + 2) (sphere (0 : E) 1) x)) :
    homotopyGroupSphereAddEquivOfFinrankEq hE x a =
      haveI := Module.finite_of_finrank_eq_succ hE
      homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 3)) ℝ)
        (sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := n + 3)).symm) x)
        ((HomotopyGroup.homeomorphMulEquiv
          (sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := n + 3)).symm))
          x).toAdditive a) :=
  (rfl)

/-- *$`\pi_n(S^n)` is nontrivial* for $`n \ge 2`: for the unit sphere $`S^{n+2}` of an
$`(n + 3)`-dimensional real normed space, $`\pi_{n+2}(S^{n+2}, x)` is nontrivial. -/
theorem nontrivial_homotopyGroup_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = n + 3) (x : sphere (0 : E) 1) :
    Nontrivial (π_ (n + 2) (sphere (0 : E) 1) x) :=
  (Additive.ofMul.trans (homotopyGroupSphereAddEquivOfFinrankEq hE x).toEquiv).nontrivial

/-- The path components of the double Moore loop space of $`S^2` are the integers, through
$`\pi_2(S^2) \cong \mathbb{Z}`. -/
private def MooreLoopSpace.zerothHomotopyDoubleSphereEquiv (b : OrthonormalBasis (Fin 3) ℝ E)
    (x : sphere (0 : E) 1) :
    ZerothHomotopy (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1) ≃ ℤ :=
  (zerothHomotopyDoubleEquiv x).trans
    (Additive.ofMul.trans (homotopyGroupSphereAddEquiv (n := 0) b x).toEquiv)

private theorem MooreLoopSpace.zerothHomotopyDoubleSphereEquiv_mk_one
    (b : OrthonormalBasis (Fin 3) ℝ E) (x : sphere (0 : E) 1) :
    zerothHomotopyDoubleSphereEquiv b x (.mk 1) = 0 := by
  rw [zerothHomotopyDoubleSphereEquiv, Equiv.trans_apply, zerothHomotopyDoubleEquiv_mk_one]
  simp

/-- *Reduced zeroth homology of the double loop space of $`S^2`.* For the unit sphere $`S^2` of a
real inner product space with an orthonormal basis {lean}`b` indexed by {lean}`Fin 3`, the reduced
zeroth homology $`\tilde{H}_0(\Omega^M \Omega^M S^2; R)` is the coproduct of copies of {lean}`R`
indexed by the nonzero integers: the path components of $`\Omega^M \Omega^M S^2` are the elements of
$`\pi_2(S^2) \cong \mathbb{Z}` ({name}`TauCeti.homotopyGroupSphereAddEquiv`). -/
def MooreLoopSpace.doubleReducedHomology₀SphereIso {C : Type*} [Category C]
    [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C] [HasKernels C] (R : C)
    (b : OrthonormalBasis (Fin 3) ℝ E) (x : sphere (0 : E) 1) :
    (reducedSingularHomologyFunctor R 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) ≅
      ∐ fun _ : {k : ℤ // k ≠ 0} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R
    (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) 1
    (zerothHomotopyDoubleSphereEquiv b x) (zerothHomotopyDoubleSphereEquiv_mk_one b x)

/-- The generator of {name}`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso` at the integer
$`\pi_2(S^2) \cong \mathbb{Z}` assigns to the class of a double Moore loop {lean}`γ` is
$`[\gamma] - [1]`. -/
@[reassoc]
theorem MooreLoopSpace.ι_doubleReducedHomology₀SphereIso_inv_ι {C : Type*} [Category C]
    [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C] [HasKernels C] (R : C)
    (b : OrthonormalBasis (Fin 3) ℝ E) (x : sphere (0 : E) 1)
    (γ : MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)
    (h : homotopyGroupSphereAddEquiv (n := 0) b x
      (Additive.ofMul (zerothHomotopyDoubleEquiv x (.mk γ))) ≠ 0) :
    Sigma.ι (fun _ : {k : ℤ // k ≠ 0} ↦ R) ⟨_, h⟩ ≫
        (doubleReducedHomology₀SphereIso R b x).inv ≫
          (reducedSingularHomologyι R 0).app
            (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) =
      singularHomology₀Section R
          (X := TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) γ -
        singularHomology₀Section R
          (X := TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) 1 :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R
    (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)) 1 γ
    (zerothHomotopyDoubleSphereEquiv b x) (zerothHomotopyDoubleSphereEquiv_mk_one b x) h

/-- *The reduced zeroth homology of $`\Omega^M \Omega^M S^2` contains the coefficients.* For the
unit sphere $`S^2` of a real normed space of dimension three and a ring {lean}`R`, the kernel of the
augmentation $`H_0(\Omega^M \Omega^M S^2; R) \to H_0(\mathrm{pt}; R)` contains a copy of {lean}`R`;
for $`R = \mathbb{Z}` this is an infinite cyclic subgroup. -/
theorem MooreLoopSpace.exists_injective_doubleReducedHomology₀_sphere {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Type} [Ring R] (hE : finrank ℝ E = 3)
    (x : sphere (0 : E) 1) :
    ∃ f : R →ₗ[R] (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace (sphere (0 : E) 1) x) 1)),
      Function.Injective f :=
  have := nontrivial_homotopyGroup_sphere (n := 0) hE x
  exists_injective_doubleReducedHomology₀ x

end Hurewicz

section Quaternion

open scoped ENNReal Quaternion

/-- *The quaternionic sphere $`S^{4m-1}` is $`(4m - 2)`-connected.* For the unit sphere of the
quaternionic coordinate space $`\mathbb{H}^m` = {lean}`PiLp p (fun _ : ι ↦ ℍ)` with $`m` =
{lean}`Fintype.card ι`, the homotopy set $`\pi_k(S^{4m-1}, x)` is trivial for every
{forward_lean}`k = Nat.card N` with $`k + 1 < 4m`. -/
theorem subsingleton_homotopyGroup_sphere_piLp_quaternion {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} [Fintype ι] {N : Type*} (hN : Nat.card N + 1 < 4 * Fintype.card ι)
    (x : sphere (0 : PiLp p fun _ : ι ↦ ℍ) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : PiLp p fun _ : ι ↦ ℍ) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := 4 * Fintype.card ι - 1)
    (by rw [finrank_piLp_quaternion]; omega) (by omega) x

/-- *The unit quaternions $`S^3` are $`2`-connected*: $`\pi_k(S^3, x)` is trivial for every
$`k` = {lean}`Nat.card N` $`< 3`. -/
theorem subsingleton_homotopyGroup_sphere_quaternion {N : Type*} (hN : Nat.card N < 3)
    (x : sphere (0 : ℍ) 1) : Subsingleton (HomotopyGroup N (sphere (0 : ℍ) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt Quaternion.finrank_eq_four hN x

/-- *$`\pi_3(S^3) \cong \mathbb{Z}` for the unit quaternions*, at every base point: the isomorphism
{name}`TauCeti.homotopyGroupSphereAddEquiv` for the standard orthonormal basis of $`\mathbb{H}`,
written multiplicatively. -/
def homotopyGroupSphereQuaternionMulEquiv (x : sphere (0 : ℍ) 1) :
    π_ 3 (sphere (0 : ℍ) 1) x ≃* Multiplicative ℤ :=
  AddEquiv.toMultiplicativeRight (homotopyGroupSphereAddEquiv (n := 1)
    ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)) x)

/-- The isomorphism $`\pi_3(S^3) \cong \mathbb{Z}` for the unit quaternions is
{name}`TauCeti.homotopyGroupSphereAddEquiv` for the standard orthonormal basis of $`\mathbb{H}`. -/
theorem homotopyGroupSphereQuaternionMulEquiv_apply (x : sphere (0 : ℍ) 1)
    (a : π_ 3 (sphere (0 : ℍ) 1) x) :
    homotopyGroupSphereQuaternionMulEquiv x a =
      Multiplicative.ofAdd (homotopyGroupSphereAddEquiv (n := 1)
        ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)) x a) :=
  (rfl)

end Quaternion

end TauCeti
