/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Geometry.Sphere.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The cube modulo its boundary is a sphere

Mathlib's homotopy groups $`\pi_n X x` are built from generalized loops, maps $`I^n \to X` sending
the boundary of the cube to $`x`. The classical description of $`\pi_n(X, x)` is by pointed maps
$`(S^n, s_0) \to (X, x)` from the sphere, and the two are related by the homeomorphism
$`I^n / \partial I^n \cong S^n`. This file constructs that homeomorphism, for the unit sphere of
{forward_lean}`EuclideanSpace ℝ (Fin (n + 1))` pointed at its north pole $`e_{\mathrm{last}}`, and
transfers generalized loops, their homotopies and their homotopy classes to pointed maps out of the
sphere.

The map from the Euclidean closed unit ball of $`\mathbb{R}^n` to the unit sphere of
$`\mathbb{R}^{n+1}` is $`x \mapsto \left(2\sqrt{1 - \|x\|^2}\, x,\ 2\|x\|^2 - 1\right)`, the last
coordinate being the height ({forward}`TauCeti.closedBallToSphere`). It sends the centre to the
south pole $`-e_{\mathrm{last}}`, collapses the boundary sphere to the north pole
$`e_{\mathrm{last}}`, and is injective on the open ball. The cube map
{forward}`TauCeti.cubeToSphere` precomposes it with the homeomorphism
{name}`TauCeti.diskHomeomorphCube` of the disk onto the cube, the one through which
{name}`TauCeti.cubeBoundaryPair` and the Hurewicz maps are compared with the disk. In positive
dimension it is surjective, hence a quotient map since the cube is compact, and it induces the
homeomorphism $`I^n / \partial I^n \simeq_t S^n` ({forward}`TauCeti.cubeQuotientHomeomorphSphere`),
where $`I^n / \partial I^n` is the quotient by the relation {name}`TauCeti.cubeBoundarySetoid`
identifying all boundary points.

A generalized loop $`p` therefore descends to a pointed map {forward}`GenLoop.toSphere` applied to
$`p` out of the sphere, and {forward}`GenLoop.sphereEquiv` identifies generalized loops with pointed
maps. Two generalized loops are homotopic relative to the boundary of the cube exactly when the
corresponding maps are homotopic relative to the north pole
({forward}`GenLoop.homotopic_iff_toSphere`), so $`\pi_n(X, x)` is the set of pointed homotopy
classes of maps $`(S^n, e_{\mathrm{last}}) \to (X, x)` ({forward}`HomotopyGroup.sphereEquiv`). The
identification is natural in based maps ({forward}`GenLoop.toSphere_map`). A class is trivial
exactly when its map out of the sphere is null-homotopic, by a free homotopy that need not fix the
north pole ({forward}`HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere`). Every map out of the
sphere, based or not, is the map of a generalized loop at the image of the north pole
({forward}`GenLoop.exists_diskBoundaryMap_eq`); moving its class along a path to a fixed base point
shows that, in a path-connected space, null-homotopy of sphere maps after a based map depends only
on the kernel of the induced map on $`\pi_n` ({forward}`TopCat.Hom.nullhomotopic_comp_of_ker_le`).

## Main declarations

* {forward}`TauCeti.sphereNorthPole`: the north pole $`e_{\mathrm{last}}` of the unit sphere of
  {forward_lean}`EuclideanSpace ℝ (Fin (n + 1))`.
* {forward}`TauCeti.closedBallToSphere`: the closed unit ball of $`\mathbb{R}^n` modulo its boundary
  is the sphere, with {forward}`TauCeti.closedBallToSphere_eq_closedBallToSphere_iff` and
  {forward}`TauCeti.closedBallToSphere_surjective`.
* {forward}`TauCeti.cubeToSphere`: the same for the cube $`I^n`, a quotient map in positive
  dimension ({forward}`TauCeti.isQuotientMap_cubeToSphere`) collapsing exactly the boundary
  ({forward}`TauCeti.cubeToSphere_eq_cubeToSphere_iff`,
  {forward}`TauCeti.cubeToSphere_eq_sphereNorthPole_iff`).
* {forward}`TauCeti.liftProdCubeToSphere`: a family of maps out of the cube, parametrised by $`I`
  and constant on the boundary at each time, as a family of maps out of the sphere.
* {forward}`TauCeti.cubeQuotientHomeomorphSphere`: the pointed homeomorphism
  $`I^n / \partial I^n \simeq_t S^n`.
* {forward}`TauCeti.sphereGenLoop`: {forward}`TauCeti.cubeToSphere` as a generalized loop of the
  sphere.
* {forward}`TauCeti.sphereGenLoopClass`: its class in $`\pi_n(S^n)`.
* {forward}`GenLoop.toSphere` and {forward}`GenLoop.sphereEquiv`: generalized loops are pointed maps
  out of the sphere, compatible with products ({forward}`GenLoop.toSphere_prod`); $`p` is the image
  of {forward}`TauCeti.sphereGenLoop` under {forward}`GenLoop.toSphere` applied to $`p`
  ({forward}`GenLoop.map_toSphere_sphereGenLoop`).
* {forward}`GenLoop.injective_toSphere_iff` and {forward}`GenLoop.surjective_toSphere_iff`:
  {forward}`GenLoop.toSphere` applied to $`p` is injective exactly when $`p` identifies only
  boundary points, and surjective exactly when $`p` is.
* {forward}`TauCeti.exists_cubeToSphere_eq_of_ne`: {forward}`TauCeti.cubeToSphere` covers the sphere
  off the north pole in every dimension, including $`n = 0`.
* {forward}`TauCeti.exists_genLoop_sphere`: in dimension $`n + 1`, the unit sphere of any real inner
  product space is the image of a generalized loop out of $`I^n` at any of its points that covers it
  off the base point and identifies only boundary points of the cube.
* {forward}`TauCeti.diskBoundaryNorthPole` and {forward}`TauCeti.diskBoundaryGenLoop`: the
  universe-lifted north pole and tautological generalized loop on
  {forward_lean}`TopCat.diskBoundary (n + 1)`.
* {forward}`GenLoop.diskBoundaryMap`: the map {forward}`GenLoop.toSphere` applied to $`p` with its
  source written as Mathlib's sphere {forward_lean}`TopCat.diskBoundary (n + 1)`, the attaching map
  of a cell killing {forward_lean}`⟦p⟧`, sending {forward}`TauCeti.diskBoundaryNorthPole` to the
  base point ({forward}`GenLoop.diskBoundaryMap_diskBoundaryNorthPole`) and factoring $`p` through
  {forward}`TauCeti.diskBoundaryGenLoop`
  ({forward}`GenLoop.map_diskBoundaryMap_diskBoundaryGenLoop`).
* {forward}`GenLoop.diskMap`: a generalized loop $`\gamma` of dimension $`n` read on the disk
  $`\mathbb{D} n`, the map onto $`\gamma` of a sphere formed by attaching an $`n`-cell along a
  constant map.
* {forward}`GenLoop.homotopic_iff_toSphere` and {forward}`HomotopyGroup.sphereEquiv`: homotopy
  relative to the boundary of the cube is homotopy relative to the north pole, and $`\pi_n(X, x)` is
  the set of pointed homotopy classes of maps $`S^n \to X`, the classes of
  {name}`TauCeti.pointedHomotopySetoid`.
* {forward}`TauCeti.GenLoop.HomotopyAlong.homotopic_toSphere`: a homotopy of generalized loops along
  a path is a free homotopy of the corresponding maps out of the sphere.
* {forward}`HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere`: a class is trivial exactly when the
  corresponding map $`S^n \to X` is freely null-homotopic.
* {forward}`HomotopyGroup.nontrivial_of_not_nullhomotopic`: so a map $`S^n \to X` that is not
  null-homotopic makes $`\pi_n` nontrivial at the image of the north pole.
* {forward}`GenLoop.exists_diskBoundaryMap_eq`: every map
  {forward_lean}`TopCat.diskBoundary (n + 1) ⟶ X` is the attaching map of a generalized loop.
* {forward}`TopCat.Hom.nullhomotopic_comp_of_ker_le`: if every class of $`\pi_n(X, x)` killed by
  $`f` is killed by $`g`, every map $`S^n \to X` null-homotopic after $`f` is null-homotopic after
  $`g`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.1,
  where $`\pi_n(X, x_0)` is described both by maps $`(I^n, \partial I^n) \to (X, x_0)` and, through
  $`I^n / \partial I^n = S^n`, by maps $`(S^n, s_0) \to (X, x_0)`.
-/

public section

noncomputable section

universe u

open Metric Set Topology Topology.Homotopy
open scoped unitInterval

namespace TauCeti

section Ball

variable (n : ℕ)

/-- The north pole $`e_{\mathrm{last}}` of the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 1))`: the last standard basis vector. -/
def sphereNorthPole : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

@[simp]
lemma coe_sphereNorthPole :
    (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) 1 :=
  (rfl)

variable {n}

/-- A point of the unit sphere is the north pole exactly when its height is one. -/
theorem eq_sphereNorthPole_iff {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    y = sphereNorthPole n ↔ (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 1 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hy1 : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  -- The horizontal coordinates have vanishing sum of squares.
  have hy2 : ∑ i : Fin n, (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc ^ 2 = 0 := by
    have := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (n + 1)))
    rw [Fin.sum_univ_castSucc, hy1, h] at this
    linarith
  have hzero (i : Fin n) : (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hy2 i (Finset.mem_univ _)
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [h]
  · simp [hzero, Fin.castSucc_ne_last]

/-- A point of the unit sphere has height less than one exactly when it is not the north pole. -/
theorem apply_last_lt_one_iff_ne_sphereNorthPole
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) < 1 ↔ y ≠ sphereNorthPole n := by
  have hle : (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≤ 1 := by
    have := PiLp.norm_apply_le (p := 2) (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
    rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
    exact (abs_le.1 this).2
  rw [hle.lt_iff_ne, Ne, Ne, eq_sphereNorthPole_iff]

/-- The vector underlying {forward}`TauCeti.closedBallToSphere`:
$`\left(2\sqrt{1 - \|x\|^2}\, x,\ 2\|x\|^2 - 1\right)`. -/
private def closedBallToSphereAux (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ 2 * √(1 - ‖x‖ ^ 2) * x i) (2 * ‖x‖ ^ 2 - 1))

private lemma closedBallToSphereAux_castSucc (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    closedBallToSphereAux x i.castSucc = 2 * √(1 - ‖x‖ ^ 2) * x i := by
  simp [closedBallToSphereAux]

private lemma closedBallToSphereAux_last (x : EuclideanSpace ℝ (Fin n)) :
    closedBallToSphereAux x (Fin.last n) = 2 * ‖x‖ ^ 2 - 1 := by
  simp [closedBallToSphereAux]

private lemma norm_closedBallToSphereAux {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ‖closedBallToSphereAux x‖ = 1 := by
  have h₁ : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [closedBallToSphereAux_castSucc, closedBallToSphereAux_last, mul_pow,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt h₁]
  ring

variable (n) in
/-- *The closed unit ball modulo its boundary is the sphere.* The map from the closed unit ball of
$`\mathbb{R}^n` to the unit sphere of $`\mathbb{R}^{n+1}` sending $`x` to
$`\left(2\sqrt{1 - \|x\|^2}\, x,\ 2\|x\|^2 - 1\right)`, the last coordinate being the height. It
sends the centre to the south pole, collapses the boundary sphere to the north pole
({forward}`TauCeti.closedBallToSphere_eq_sphereNorthPole_iff`), is injective on the open ball
({forward}`TauCeti.closedBallToSphere_eq_closedBallToSphere_iff`) and is surjective in positive
dimension ({forward}`TauCeti.closedBallToSphere_surjective`). -/
def closedBallToSphere :
    C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  toFun x := ⟨closedBallToSphereAux x, by
    simpa using norm_closedBallToSphereAux (mem_closedBall_zero_iff.1 x.property)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine Continuous.finSnoc (continuous_pi fun i ↦ ?_) ?_ <;> fun_prop

@[simp]
lemma closedBallToSphere_apply_castSucc (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (i : Fin n) :
    (closedBallToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) * (x : EuclideanSpace ℝ (Fin n)) i :=
  closedBallToSphereAux_castSucc _ i

@[simp]
lemma closedBallToSphere_apply_last (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (closedBallToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      2 * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 - 1 :=
  closedBallToSphereAux_last _

/-- {name}`TauCeti.closedBallToSphere` sends exactly the boundary sphere to the north pole. -/
theorem closedBallToSphere_eq_sphereNorthPole_iff
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} :
    closedBallToSphere n x = sphereNorthPole n ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  constructor
  · intro h
    have := congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (s : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h
    simp only [closedBallToSphere_apply_last, coe_sphereNorthPole] at this
    simp only [PiLp.single_apply, ↓reduceIte] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  · intro h
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · norm_num [h]
    · simp [h, Fin.castSucc_ne_last]

private lemma norm_lt_one_of_closedBallToSphere_ne
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : closedBallToSphere n x ≠ sphereNorthPole n) : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.property) fun h ↦
    hx (closedBallToSphere_eq_sphereNorthPole_iff.2 h)

/-- {name}`TauCeti.closedBallToSphere` identifies exactly the points of the boundary sphere: it is
injective on the open ball, and its value there is not the north pole. -/
theorem closedBallToSphere_eq_closedBallToSphere_iff
    {x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} :
    closedBallToSphere n x = closedBallToSphere n y ↔
      x = y ∨ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 ∧ ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  constructor
  · intro h
    by_cases hx : closedBallToSphere n x = sphereNorthPole n
    · exact .inr ⟨closedBallToSphere_eq_sphereNorthPole_iff.1 hx,
        closedBallToSphere_eq_sphereNorthPole_iff.1 (h ▸ hx)⟩
    refine .inl ?_
    have hx' := norm_lt_one_of_closedBallToSphere_ne hx
    -- The heights agree, so the norms agree.
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have := congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (s : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h
      simp only [closedBallToSphere_apply_last] at this
      linarith
    have hpos : 0 < 2 * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
      have : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
      positivity
    ext i
    have := congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (s : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) h
    simp only [closedBallToSphere_apply_castSucc, ← hnorm] at this
    exact mul_left_cancel₀ hpos.ne' this
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [closedBallToSphere_eq_sphereNorthPole_iff.2 hx,
        closedBallToSphere_eq_sphereNorthPole_iff.2 hy]

/-- The point of the open ball sent by {name}`TauCeti.closedBallToSphere` to a point {lean}`y` of
the sphere other than the north pole: the horizontal part of {lean}`y` divided by
$`2\sqrt{(1 - h) / 2}`, where $`h` is the height of {lean}`y`. -/
private def sphereToBallAux (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ y i.castSucc / (2 * √((1 - y (Fin.last n)) / 2))

private lemma norm_sq_sphereToBallAux {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1)
    (hlast : y (Fin.last n) < 1) :
    ‖sphereToBallAux y‖ ^ 2 = (1 + y (Fin.last n)) / 2 := by
  have hy2 : ∑ i : Fin n, y i.castSucc ^ 2 + y (Fin.last n) ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq y
    rw [Fin.sum_univ_castSucc, hy, one_pow] at this
    exact this.symm
  have h₁ : 0 < (1 - y (Fin.last n)) / 2 := by linarith
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sphereToBallAux, PiLp.toLp_apply, div_pow, mul_pow, Real.sq_sqrt h₁.le,
    ← Finset.sum_div]
  rw [div_eq_div_iff (by positivity) two_ne_zero]
  nlinarith

/-- {name}`TauCeti.closedBallToSphere` is surjective in positive dimension: the north pole is the
image of the boundary sphere, which is nonempty, and every other point of the sphere has an explicit
preimage in the open ball. -/
theorem closedBallToSphere_surjective [NeZero n] : Function.Surjective (closedBallToSphere n) := by
  intro y
  by_cases hy : y = sphereNorthPole n
  · subst hy
    refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    exact closedBallToSphere_eq_sphereNorthPole_iff.2 (by simp)
  have hy1 : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hlast := apply_last_lt_one_iff_ne_sphereNorthPole.2 hy
  set x := sphereToBallAux (y : EuclideanSpace ℝ (Fin (n + 1)))
  have hx : ‖x‖ ^ 2 = (1 + (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) / 2 :=
    norm_sq_sphereToBallAux hy1 hlast
  have hxle : ‖x‖ ≤ 1 := by
    have : ‖x‖ ^ 2 ≤ 1 := by rw [hx]; linarith
    nlinarith [norm_nonneg x]
  refine ⟨⟨x, mem_closedBall_zero_iff.2 hxle⟩, ?_⟩
  have hsq : 1 - ‖x‖ ^ 2 = (1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) / 2 := by
    rw [hx]; ring
  have hpos : 0 < 2 * √((1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) / 2) := by
    have : 0 < (1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) / 2 := by linarith
    positivity
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [closedBallToSphere_apply_last]
    rw [Subtype.coe_mk, hx]
    ring
  · rw [closedBallToSphere_apply_castSucc]
    rw [Subtype.coe_mk, hsq]
    simp only [x, sphereToBallAux, PiLp.toLp_apply]
    exact mul_div_cancel₀ _ hpos.ne'

end Ball

section Cube

variable {n : ℕ}

variable (n) in
/-- *The cube modulo its boundary is the sphere.* The map from the cube $`I^n` to the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 1))` given by {name}`TauCeti.closedBallToSphere` after the inverse
of the homeomorphism {name}`TauCeti.diskHomeomorphCube` of the Euclidean disk onto the cube. It
collapses exactly the boundary of the cube, to the north pole
({forward}`TauCeti.cubeToSphere_eq_sphereNorthPole_iff`,
{forward}`TauCeti.cubeToSphere_eq_cubeToSphere_iff`), and is a quotient map in positive dimension
({forward}`TauCeti.isQuotientMap_cubeToSphere`). -/
def cubeToSphere : C(I^(Fin n), sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (closedBallToSphere n).comp <|
    (Homeomorph.ulift.{0} (X := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toContinuousMap.comp
      ((diskHomeomorphCube.{0} n).symm).toContinuousMap

lemma cubeToSphere_apply (y : I^(Fin n)) :
    cubeToSphere n y =
      closedBallToSphere n ((diskHomeomorphCube.{0} n).symm y :
        ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :=
  (rfl)

/-- {name}`TauCeti.cubeToSphere` sends exactly the boundary of the cube to the north pole. -/
theorem cubeToSphere_eq_sphereNorthPole_iff {y : I^(Fin n)} :
    cubeToSphere n y = sphereNorthPole n ↔ y ∈ Cube.boundary (Fin n) := by
  rw [cubeToSphere_apply, closedBallToSphere_eq_sphereNorthPole_iff,
    norm_down_diskHomeomorphCube_symm_eq_one_iff]

/-- {name}`TauCeti.cubeToSphere` identifies exactly the points of the boundary of the cube. -/
theorem cubeToSphere_eq_cubeToSphere_iff {y z : I^(Fin n)} :
    cubeToSphere n y = cubeToSphere n z ↔
      y = z ∨ y ∈ Cube.boundary (Fin n) ∧ z ∈ Cube.boundary (Fin n) := by
  rw [cubeToSphere_apply, cubeToSphere_apply, closedBallToSphere_eq_closedBallToSphere_iff,
    norm_down_diskHomeomorphCube_symm_eq_one_iff, norm_down_diskHomeomorphCube_symm_eq_one_iff]
  exact or_congr_left
    ⟨fun h ↦ (diskHomeomorphCube.{0} n).symm.injective (ULift.ext h), fun h ↦ h ▸ rfl⟩

variable (n) in
/-- *The tautological generalized loop of the sphere*: {name}`TauCeti.cubeToSphere`, which sends the
boundary of the cube to the north pole, as a generalized loop at the north pole. Every generalized
loop $`p` is its image under the pointed map {forward}`GenLoop.toSphere` applied to $`p`
({forward}`GenLoop.map_toSphere_sphereGenLoop`). -/
def sphereGenLoop :
    Ω^ (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) :=
  ⟨cubeToSphere n, fun _ hy ↦ cubeToSphere_eq_sphereNorthPole_iff.2 hy⟩

@[simp]
lemma sphereGenLoop_apply (y : I^(Fin n)) : sphereGenLoop n y = cubeToSphere n y :=
  (rfl)

variable (n) in
/-- *The class $`[\iota] \in \pi_n(S^n)` of the tautological loop* {lean}`TauCeti.sphereGenLoop n`,
the collapse $`I^n \to S^n` of the boundary of the cube to the north pole. -/
def sphereGenLoopClass :
    HomotopyGroup (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) :=
  ⟦sphereGenLoop n⟧

variable (n) in
theorem sphereGenLoopClass_def : sphereGenLoopClass n = ⟦sphereGenLoop n⟧ :=
  (rfl)

variable (n) in
/-- {name}`TauCeti.cubeToSphere` is surjective in positive dimension. -/
theorem cubeToSphere_surjective [NeZero n] : Function.Surjective (cubeToSphere n) :=
  (closedBallToSphere_surjective).comp <|
    Homeomorph.ulift.surjective.comp (diskHomeomorphCube.{0} n).symm.surjective

/-- {name}`TauCeti.cubeToSphere` covers the sphere off the north pole in every dimension. For
$`n = 0` the cube is a point, sent to the south pole, the only other point of the zero-sphere. -/
theorem exists_cubeToSphere_eq_of_ne {s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hs : s ≠ sphereNorthPole n) : ∃ y, cubeToSphere n y = s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- A point of the zero-sphere other than the north pole is its antipode.
    have key (t : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (ht : t ≠ sphereNorthPole 0) :
        (t : EuclideanSpace ℝ (Fin 1)) = -(sphereNorthPole 0 : EuclideanSpace ℝ (Fin 1)) :=
      (eq_or_eq_neg_of_norm_eq_of_finrank_eq_one finrank_euclideanSpace_fin
        (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])).resolve_left
        fun h ↦ ht (Subtype.ext h)
    have h0 : cubeToSphere 0 0 ≠ sphereNorthPole 0 := by
      rw [Ne, cubeToSphere_eq_sphereNorthPole_iff, Cube.boundary_eq_empty]
      exact Set.notMem_empty _
    exact ⟨0, Subtype.ext ((key _ h0).trans (key _ hs).symm)⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact cubeToSphere_surjective n s

/-- *The unit sphere is a sphere collapsed from a cube.* If {lean}`V` has dimension $`n + 1`, then
for every point {lean}`u₀` of its unit sphere there is a generalized loop of the sphere at
{lean}`u₀`, out of the cube $`I^n`, that covers the sphere off {lean}`u₀` and identifies only points
of the boundary of the cube: the collapse {name}`TauCeti.cubeToSphere` of the cube onto the unit
sphere of $`\mathbb{R}^{n+1}`, followed by a linear isometry of $`\mathbb{R}^{n+1}` onto {lean}`V`
sending the north pole to {lean}`u₀`. -/
theorem exists_genLoop_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hV : Module.finrank ℝ V = n + 1) (u₀ : sphere (0 : V) 1) :
    ∃ c : Ω^ (Fin n) (sphere (0 : V) 1) u₀, (∀ q, q ≠ u₀ → ∃ y, c y = q) ∧
      ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin n) ∧ z ∈ Cube.boundary (Fin n) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr.symm
  -- Move the image of the north pole onto `u₀`: the unit sphere is homogeneous.
  obtain ⟨r, hr⟩ := Sphere.exists_homeomorph_apply_eq
    (e₀.unitSphereIsometryEquiv (sphereNorthPole n)) u₀
  let F := e₀.unitSphereIsometryEquiv.toHomeomorph.trans r
  -- `F` applies `e₀` and then `r`, so this is `hr` by unfolding `Homeomorph.trans`.
  have he : F.toContinuousMap (sphereNorthPole n) = u₀ := hr
  refine ⟨GenLoop.map F.toContinuousMap he (sphereGenLoop n), fun q hq ↦ ?_, fun y z h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := exists_cubeToSphere_eq_of_ne (s := F.symm q) fun h ↦
      hq (by rw [← F.apply_symm_apply q, h]; exact he)
    exact ⟨y, by rw [GenLoop.map_apply, sphereGenLoop_apply, hy]; exact F.apply_symm_apply q⟩
  · rw [GenLoop.map_apply, GenLoop.map_apply, sphereGenLoop_apply, sphereGenLoop_apply] at h
    exact cubeToSphere_eq_cubeToSphere_iff.1 (F.injective h)

variable (n) in
/-- {name}`TauCeti.cubeToSphere` is a quotient map in positive dimension: it is a continuous
surjection from the compact cube onto the Hausdorff sphere. -/
theorem isQuotientMap_cubeToSphere [NeZero n] : IsQuotientMap (cubeToSphere n) :=
  (cubeToSphere n).continuous.isClosedMap.isQuotientMap (cubeToSphere n).continuous
    (cubeToSphere_surjective n)

variable (n) in
/-- The product of the identity of $`I` with {name}`TauCeti.cubeToSphere` is a quotient map in
positive dimension, as a continuous surjection from a compact space onto a Hausdorff space. -/
theorem isQuotientMap_prodMap_cubeToSphere [NeZero n] :
    IsQuotientMap ((ContinuousMap.id I).prodMap (cubeToSphere n)) :=
  ((ContinuousMap.id I).prodMap (cubeToSphere n)).continuous.isClosedMap.isQuotientMap
    ((ContinuousMap.id I).prodMap (cubeToSphere n)).continuous
    (Function.surjective_id.prodMap (cubeToSphere_surjective n))

private lemma factorsThrough_prodMap_cubeToSphere {X : Type*} [TopologicalSpace X]
    {F : C(I × I^(Fin n), X)}
    (hF : ∀ t, ∀ y ∈ Cube.boundary (Fin n), ∀ z ∈ Cube.boundary (Fin n), F (t, y) = F (t, z)) :
    Function.FactorsThrough F ((ContinuousMap.id I).prodMap (cubeToSphere n)) := by
  rintro ⟨s, y⟩ ⟨t, z⟩ h
  simp only [ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map_apply,
    Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rcases cubeToSphere_eq_cubeToSphere_iff.1 h with rfl | ⟨hy, hz⟩
  · rfl
  · exact hF s y hy z hz

/-- A family of maps out of the cube, parametrised by $`I` and constant on the boundary of the cube
at each time, as a family of maps out of the sphere: the map $`I \times S^n \to X` through which it
factors along {name}`TauCeti.cubeToSphere` ({forward}`TauCeti.liftProdCubeToSphere_apply`). It turns
homotopies of generalized loops, and homotopies of them along paths, into homotopies of maps out of
the sphere. -/
def liftProdCubeToSphere {X : Type*} [TopologicalSpace X] [NeZero n] (F : C(I × I^(Fin n), X))
    (hF : ∀ t, ∀ y ∈ Cube.boundary (Fin n), ∀ z ∈ Cube.boundary (Fin n), F (t, y) = F (t, z)) :
    C(I × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) :=
  (isQuotientMap_prodMap_cubeToSphere n).lift F (factorsThrough_prodMap_cubeToSphere hF)

@[simp]
theorem liftProdCubeToSphere_apply {X : Type*} [TopologicalSpace X] [NeZero n]
    (F : C(I × I^(Fin n), X))
    (hF : ∀ t, ∀ y ∈ Cube.boundary (Fin n), ∀ z ∈ Cube.boundary (Fin n), F (t, y) = F (t, z))
    (t : I) (z : I^(Fin n)) :
    liftProdCubeToSphere F hF (t, cubeToSphere n z) = F (t, z) :=
  DFunLike.congr_fun ((isQuotientMap_prodMap_cubeToSphere n).lift_comp F
    (factorsThrough_prodMap_cubeToSphere hF)) (t, z)

variable (n) in
/-- *The cube modulo its boundary is homeomorphic to the sphere*, by the map induced by
{name}`TauCeti.cubeToSphere`.  It is pointed: the class of the boundary goes to the north pole. -/
def cubeQuotientHomeomorphSphere [NeZero n] :
    Quotient (cubeBoundarySetoid (Fin n)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦
    cubeBoundarySetoid_iff.trans cubeToSphere_eq_cubeToSphere_iff.symm).trans
    (isQuotientMap_cubeToSphere n).homeomorph

@[simp]
lemma cubeQuotientHomeomorphSphere_mk [NeZero n] (y : I^(Fin n)) :
    cubeQuotientHomeomorphSphere n ⟦y⟧ = cubeToSphere n y := by
  unfold cubeQuotientHomeomorphSphere
  rfl

/-- {name}`TauCeti.cubeQuotientHomeomorphSphere` is pointed: it sends the class of the boundary of
the cube to the north pole. -/
lemma cubeQuotientHomeomorphSphere_mk_of_mem_boundary [NeZero n] {y : I^(Fin n)}
    (hy : y ∈ Cube.boundary (Fin n)) :
    cubeQuotientHomeomorphSphere n ⟦y⟧ = sphereNorthPole n :=
  (cubeQuotientHomeomorphSphere_mk y).trans (cubeToSphere_eq_sphereNorthPole_iff.2 hy)

/-- The inverse of {name}`TauCeti.cubeQuotientHomeomorphSphere` sends the north pole to the class of
the boundary of the cube, represented by its corner $`0`. -/
@[simp]
lemma cubeQuotientHomeomorphSphere_symm_sphereNorthPole [NeZero n] :
    (cubeQuotientHomeomorphSphere n).symm (sphereNorthPole n) = ⟦0⟧ :=
  (Homeomorph.symm_apply_eq _).2
    (cubeQuotientHomeomorphSphere_mk_of_mem_boundary zero_mem_cubeBoundary).symm

end Cube

end TauCeti

namespace GenLoop

open TauCeti

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
  {y : Y}

omit [NeZero n] in
/-- A generalized loop is constant on the fibres of {name}`TauCeti.cubeToSphere`. -/
private lemma factorsThrough_cubeToSphere (p : Ω^ (Fin n) X x) :
    Function.FactorsThrough p.val (cubeToSphere n) := fun y z h ↦ by
  rcases cubeToSphere_eq_cubeToSphere_iff.1 h with rfl | ⟨hy, hz⟩
  · rfl
  · exact (p.property y hy).trans (p.property z hz).symm

/-- A generalized loop $`I^n \to X`, constant on the boundary of the cube, descends along
{name}`TauCeti.cubeToSphere` to a map out of the unit sphere of
{lean}`EuclideanSpace ℝ (Fin (n + 1))` ({forward}`GenLoop.toSphere_cubeToSphere`), sending the north
pole to the base point ({forward}`GenLoop.toSphere_sphereNorthPole`). -/
def toSphere (p : Ω^ (Fin n) X x) : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) :=
  (isQuotientMap_cubeToSphere n).lift p.val (factorsThrough_cubeToSphere p)

@[simp]
theorem toSphere_cubeToSphere (p : Ω^ (Fin n) X x) (z : I^(Fin n)) :
    toSphere p (cubeToSphere n z) = p z :=
  DFunLike.congr_fun ((isQuotientMap_cubeToSphere n).lift_comp _ (factorsThrough_cubeToSphere p)) z

@[simp]
theorem toSphere_sphereNorthPole (p : Ω^ (Fin n) X x) : toSphere p (sphereNorthPole n) = x := by
  rw [← cubeToSphere_eq_sphereNorthPole_iff.2 zero_mem_cubeBoundary, toSphere_cubeToSphere]
  exact p.property 0 zero_mem_cubeBoundary

/-- The pointed map out of the sphere of the image of a generalized loop under a based map is the
composite. -/
@[simp]
theorem toSphere_map (f : C(X, Y)) (hf : f x = y) (p : Ω^ (Fin n) X x) :
    toSphere (GenLoop.map f hf p) = f.comp (toSphere p) := by
  ext s
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
  simp

/-- *Every generalized loop is an image of the tautological loop*: {lean}`p` is the image of
{lean}`TauCeti.sphereGenLoop n` under the pointed map {lean}`GenLoop.toSphere p` out of the sphere.
-/
@[simp]
theorem map_toSphere_sphereGenLoop (p : Ω^ (Fin n) X x) :
    GenLoop.map (toSphere p) (toSphere_sphereNorthPole p) (sphereGenLoop n) = p := by
  ext z
  simp

/-- The constant generalized loop corresponds to the constant map out of the sphere. -/
@[simp]
theorem toSphere_const : toSphere (const : Ω^ (Fin n) X x) = ContinuousMap.const _ x := by
  ext s
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
  simp [const_apply]

/-- The coordinatewise product of two generalized loops corresponds to the pairing of the maps out
of the sphere. -/
@[simp]
theorem toSphere_prod (p : Ω^ (Fin n) X x) (q : Ω^ (Fin n) Y y) :
    toSphere (GenLoop.prod p q) = (toSphere p).prodMk (toSphere q) := by
  refine ContinuousMap.ext fun s ↦ ?_
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
  simp

/-- The pointed map {lean}`GenLoop.toSphere p` out of the sphere is injective exactly when the
generalized loop {lean}`p` identifies only points of the boundary of the cube. -/
theorem injective_toSphere_iff (p : Ω^ (Fin n) X x) :
    Function.Injective (toSphere p) ↔
      ∀ y z, p y = p z → y = z ∨ y ∈ Cube.boundary (Fin n) ∧ z ∈ Cube.boundary (Fin n) := by
  refine ⟨fun h y z hyz ↦ ?_, fun h s s' hss' ↦ ?_⟩
  · rw [← toSphere_cubeToSphere, ← toSphere_cubeToSphere] at hyz
    exact cubeToSphere_eq_cubeToSphere_iff.1 (h hyz)
  · obtain ⟨y, rfl⟩ := cubeToSphere_surjective n s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s'
    rw [toSphere_cubeToSphere, toSphere_cubeToSphere] at hss'
    exact cubeToSphere_eq_cubeToSphere_iff.2 (h y z hss')

/-- The pointed map {lean}`GenLoop.toSphere p` out of the sphere is surjective exactly when the
generalized loop {lean}`p` is. -/
theorem surjective_toSphere_iff (p : Ω^ (Fin n) X x) :
    Function.Surjective (toSphere p) ↔ Function.Surjective p := by
  have h : ⇑(toSphere p) ∘ cubeToSphere n = p := funext (toSphere_cubeToSphere p)
  rw [← h, (cubeToSphere_surjective n).of_comp_iff]

variable (n X x) in
/-- *Generalized loops are pointed maps out of the sphere.* The bijection between generalized loops
$`(I^n, \partial I^n) \to (X, x)` and pointed maps $`(S^n, e_{\mathrm{last}}) \to (X, x)` out of the
unit sphere of {lean}`EuclideanSpace ℝ (Fin (n + 1))`, given by {name}`GenLoop.toSphere` and by
precomposition with {name}`TauCeti.cubeToSphere`. -/
def sphereEquiv :
    Ω^ (Fin n) X x ≃
      {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) // f (sphereNorthPole n) = x} where
  toFun p := ⟨toSphere p, toSphere_sphereNorthPole p⟩
  invFun f := ⟨f.val.comp (cubeToSphere n), fun z hz ↦ by
    simp [cubeToSphere_eq_sphereNorthPole_iff.2 hz, f.property]⟩
  left_inv p := by
    ext z
    exact toSphere_cubeToSphere p z
  right_inv f := by
    ext s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
    exact toSphere_cubeToSphere _ z

@[simp]
lemma coe_sphereEquiv_apply (p : Ω^ (Fin n) X x) : (sphereEquiv n X x p).val = toSphere p :=
  (rfl)

@[simp]
lemma coe_sphereEquiv_symm_apply
    (f : {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) // f (sphereNorthPole n) = x}) :
    ((sphereEquiv n X x).symm f).val = f.val.comp (cubeToSphere n) :=
  (rfl)

@[simp]
lemma sphereEquiv_symm_apply_apply
    (f : {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) // f (sphereNorthPole n) = x})
    (z : I^(Fin n)) :
    (sphereEquiv n X x).symm f z = f.val (cubeToSphere n z) :=
  (rfl)

/-- *Homotopies of generalized loops are pointed homotopies of maps out of the sphere.*  Two
generalized loops are homotopic relative to the boundary of the cube exactly when the corresponding
maps out of the sphere are homotopic relative to the north pole. -/
theorem homotopic_iff_toSphere {p q : Ω^ (Fin n) X x} :
    GenLoop.Homotopic p q ↔ (toSphere p).HomotopicRel (toSphere q) {sphereNorthPole n} := by
  constructor
  · rintro ⟨H⟩
    have hH (t : I) (y : I^(Fin n)) (hy : y ∈ Cube.boundary (Fin n)) (z : I^(Fin n))
        (hz : z ∈ Cube.boundary (Fin n)) : H (t, y) = H (t, z) :=
      (H.eq_fst t hy).trans <| (p.property y hy).trans <| (p.property z hz).symm.trans
          (H.eq_fst t hz).symm
    refine ⟨⟨⟨liftProdCubeToSphere H.toContinuousMap hH, fun s ↦ ?_, fun s ↦ ?_⟩, fun t s hs ↦ ?_⟩⟩
    · obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
      simp
    · obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
      simp
    · obtain rfl := Set.mem_singleton_iff.1 hs
      rw [← cubeToSphere_eq_sphereNorthPole_iff.2 zero_mem_cubeBoundary]
      simpa using H.eq_fst t zero_mem_cubeBoundary
  · rintro ⟨G⟩
    refine ⟨⟨⟨G.toContinuousMap.comp ((ContinuousMap.id I).prodMap (cubeToSphere n)),
      fun z ↦ ?_, fun z ↦ ?_⟩, fun t z hz ↦ ?_⟩⟩
    · simp
    · simp
    · simpa using G.eq_fst t
        (Set.mem_singleton_iff.2 (cubeToSphere_eq_sphereNorthPole_iff.2 hz))

end GenLoop

namespace TauCeti.GenLoop.HomotopyAlong

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {x y : X}

/-- *A homotopy of generalized loops along a path is a free homotopy of maps out of the sphere.* If
{lean}`h` is a homotopy from {lean}`f` to {lean}`g` whose boundary traces a path from the base point
of {lean}`f` to that of {lean}`g`, then the corresponding maps out of the sphere are homotopic. -/
theorem homotopic_toSphere {γ : Path x y} {f : Ω^ (Fin n) X x} {g : Ω^ (Fin n) X y}
    (h : HomotopyAlong γ f g) :
    (_root_.GenLoop.toSphere f).Homotopic (_root_.GenLoop.toSphere g) := by
  -- At each time the homotopy is constant on the boundary of the cube, so it descends to the
  -- product of `I` with the sphere.
  refine ⟨⟨liftProdCubeToSphere h.toContinuousMap
    (fun t y hy z hz ↦ (h.map_boundary t y hy).trans (h.map_boundary t z hz).symm),
    fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
    simp
  · obtain ⟨z, rfl⟩ := cubeToSphere_surjective n s
    simp

end TauCeti.GenLoop.HomotopyAlong

namespace TauCeti

/-- The north pole of the universe-lifted sphere {lean}`TopCat.diskBoundary.{u} (n + 1)`. -/
def diskBoundaryNorthPole (n : ℕ) : TopCat.diskBoundary.{u} (n + 1) :=
  ULift.up (sphereNorthPole n)

/-- Projecting {name}`TauCeti.diskBoundaryNorthPole` down to {lean}`Type 0` gives
{name}`TauCeti.sphereNorthPole`. -/
@[simp]
theorem diskBoundaryNorthPole_down (n : ℕ) :
    (diskBoundaryNorthPole.{u} n).down = sphereNorthPole n :=
  (rfl)

/-- *The tautological generalized loop of the universe-lifted sphere*
{lean}`TopCat.diskBoundary.{u} (n + 1)`, obtained by lifting {lean}`TauCeti.sphereGenLoop n`. -/
def diskBoundaryGenLoop (n : ℕ) :
    Ω^ (Fin n) (TopCat.diskBoundary.{u} (n + 1)) (diskBoundaryNorthPole.{u} n) :=
  GenLoop.map ⟨ULift.up, continuous_uliftUp⟩ rfl (sphereGenLoop n)

/-- Evaluating {name}`TauCeti.diskBoundaryGenLoop` and projecting down recovers
{name}`sphereGenLoop`. -/
@[simp]
theorem diskBoundaryGenLoop_apply_down (n : ℕ) (y : Fin n → I) :
    (diskBoundaryGenLoop.{u} n y).down = sphereGenLoop n y := by
  rw [diskBoundaryGenLoop]
  exact congrArg ULift.down (DFunLike.congr_fun (GenLoop.coe_map _ _ _) y)

end TauCeti

namespace GenLoop

open TauCeti

variable {n : ℕ} [NeZero n] {X : TopCat.{u}} {x : X}

/-- The attaching map $`\partial\mathbb{D} (n + 1) \longrightarrow X` of the $`(n + 1)`-cell that
kills the class of a generalized loop {lean}`p`: the pointed map $`S^n \to X` corresponding to
{lean}`p` ({name}`GenLoop.toSphere`), with its source written as Mathlib's sphere
{lean}`TopCat.diskBoundary (n + 1)`. -/
def diskBoundaryMap (p : Ω^ (Fin n) X x) : TopCat.diskBoundary.{u} (n + 1) ⟶ X :=
  TopCat.ofHom ((GenLoop.toSphere p).comp ⟨ULift.down, continuous_uliftDown⟩)

@[simp]
theorem diskBoundaryMap_apply (p : Ω^ (Fin n) X x) (s : TopCat.diskBoundary.{u} (n + 1)) :
    diskBoundaryMap p s = GenLoop.toSphere p s.down :=
  (rfl)

open CategoryTheory in
/-- The attaching map of the image of a generalized loop under a based map is the attaching map of
the loop followed by the map. -/
@[simp]
theorem diskBoundaryMap_map {Y : TopCat.{u}} (f : X ⟶ Y) {y : Y} (hf : f x = y)
    (p : Ω^ (Fin n) X x) : diskBoundaryMap (GenLoop.map f.hom hf p) = diskBoundaryMap p ≫ f := by
  ext s
  simp

/-- The attaching map {lean}`GenLoop.diskBoundaryMap p` sends the north pole of
$`\partial\mathbb{D} (n + 1)` to the base point {lean}`x`. -/
theorem diskBoundaryMap_diskBoundaryNorthPole (p : Ω^ (Fin n) X x) :
    diskBoundaryMap p (diskBoundaryNorthPole.{u} n) = x := by
  rw [diskBoundaryMap_apply, diskBoundaryNorthPole_down, toSphere_sphereNorthPole]

/-- Every generalized loop factors through {name}`TauCeti.diskBoundaryGenLoop` via
{name}`GenLoop.diskBoundaryMap`. -/
@[simp]
theorem map_diskBoundaryMap_diskBoundaryGenLoop (p : Ω^ (Fin n) X x) :
    GenLoop.map (diskBoundaryMap p).hom
        (diskBoundaryMap_diskBoundaryNorthPole p) (diskBoundaryGenLoop.{u} n) = p := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y ↦ ?_
  rw [DFunLike.congr_fun (GenLoop.coe_map _ _ _) y, ContinuousMap.comp_apply, GenLoop.coe_coe]
  exact (diskBoundaryMap_apply p (diskBoundaryGenLoop.{u} n y)).trans
    ((congrArg (toSphere p)
      ((diskBoundaryGenLoop_apply_down.{u} n y).trans (sphereGenLoop_apply y))).trans
      (toSphere_cubeToSphere p y))

/-- *Every map out of a sphere is the attaching map of a generalized loop*, at the image of the
north pole. -/
theorem exists_diskBoundaryMap_eq (r : TopCat.diskBoundary.{u} (n + 1) ⟶ X) :
    ∃ p : Ω^ (Fin n) X (r ⟨TauCeti.sphereNorthPole n⟩), diskBoundaryMap p = r := by
  refine ⟨(sphereEquiv n X _).symm ⟨r.hom.comp ⟨ULift.up, continuous_uliftUp⟩, rfl⟩, ?_⟩
  ext s
  rw [diskBoundaryMap_apply, ← coe_sphereEquiv_apply, Equiv.apply_symm_apply]
  -- Both sides evaluate `r` at `s`: `ULift.up s.down` is `s` by structure eta, and
  -- `TopCat.Hom.hom` and `ConcreteCategory.hom` agree by definition.
  rfl

end GenLoop

namespace GenLoop

open TauCeti

variable {n : ℕ} {X : TopCat.{u}} {x : X}

/-- A generalized loop {lean}`γ` of dimension {lean}`n`, read on the disk $`\mathbb{D} n` through
{name}`TauCeti.diskHomeomorphCube`. When {lean}`TopCat.diskBoundary n` is attached at {lean}`x`
along a constant map, this is the map onto {lean}`γ` of the resulting sphere. -/
def diskMap (γ : Ω^ (Fin n) X x) : TopCat.disk.{u} n ⟶ X :=
  TopCat.ofHom (γ.val.comp (diskHomeomorphCube n).toContinuousMap)

@[simp]
theorem diskMap_apply (γ : Ω^ (Fin n) X x) (s : TopCat.disk.{u} n) :
    diskMap γ s = γ (diskHomeomorphCube n s) :=
  (rfl)

open CategoryTheory in
/-- A generalized loop at {lean}`x`, read on the disk, is constant at {lean}`x` on the boundary
sphere. -/
@[reassoc (attr := simp)]
theorem diskBoundaryInclusion_comp_diskMap (γ : Ω^ (Fin n) X x) :
    TopCat.diskBoundaryInclusion n ≫ diskMap γ = TopCat.ofHom (ContinuousMap.const _ x) := by
  ext s
  -- The boundary sphere of the disk goes to the boundary of the cube, where `γ` is `x`.
  exact γ.property _ ((diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩)

end GenLoop

namespace HomotopyGroup

open TauCeti

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {x : X}

variable (n X x) in
/-- *Homotopy groups are pointed homotopy classes of maps out of spheres.* The bijection between
$`\pi_n(X, x)` and the pointed homotopy classes of maps $`(S^n, e_{\mathrm{last}}) \to (X, x)` out
of the unit sphere of {lean}`EuclideanSpace ℝ (Fin (n + 1))`, induced by
{name}`GenLoop.sphereEquiv`. -/
def sphereEquiv :
    HomotopyGroup (Fin n) X x ≃ Quotient (pointedHomotopySetoid (sphereNorthPole n) x) :=
  Quotient.congr (GenLoop.sphereEquiv n X x) fun _ _ ↦ by
    rw [pointedHomotopySetoid_iff, GenLoop.coe_sphereEquiv_apply, GenLoop.coe_sphereEquiv_apply]
    exact GenLoop.homotopic_iff_toSphere

@[simp]
lemma sphereEquiv_mk (p : Ω^ (Fin n) X x) :
    sphereEquiv n X x ⟦p⟧ = ⟦GenLoop.sphereEquiv n X x p⟧ := by
  unfold sphereEquiv
  exact Quotient.congr_mk _ _ p

/-- *A homotopy class is trivial exactly when its sphere map is null-homotopic.* The class of a
generalized loop {lean}`p` is the identity of $`\pi_n(X, x)` if and only if the corresponding map
$`S^n \to X`, namely {lean}`GenLoop.toSphere p`, is freely homotopic to a constant map. -/
theorem mk_eq_one_iff_nullhomotopic_toSphere (p : Ω^ (Fin n) X x) :
    (⟦p⟧ : HomotopyGroup (Fin n) X x) = (1 : HomotopyGroup (Fin n) X x) ↔
      (GenLoop.toSphere p).Nullhomotopic := by
  constructor
  · intro h
    have h' := (GenLoop.homotopic_iff_toSphere.1 (Quotient.exact (h.trans one_def))).homotopic
    rw [GenLoop.toSphere_const] at h'
    exact ⟨x, h'⟩
  · intro h
    -- `p` is the image under `GenLoop.toSphere p` of the tautological generalized loop of the
    -- sphere, the one corresponding to its identity map.
    have hp : GenLoop.map (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)
        ((GenLoop.sphereEquiv n _ _).symm ⟨ContinuousMap.id _, ContinuousMap.id_apply _⟩) = p :=
      GenLoop.ext _ _ fun z ↦ by simp
    rw [← hp, ← map_mk]
    exact map_eq_one_of_nullhomotopic h _ _

/-- *A map out of the sphere that is not null-homotopic gives a nontrivial homotopy group* at the
image of the north pole: its class there is not the identity. -/
theorem nontrivial_of_not_nullhomotopic (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X))
    (hf : ¬f.Nullhomotopic) : Nontrivial (HomotopyGroup (Fin n) X (f (sphereNorthPole n))) := by
  let p := (GenLoop.sphereEquiv n X _).symm ⟨f, rfl⟩
  have hp : GenLoop.toSphere p = f := by
    rw [← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
  exact ⟨⟦p⟧, 1, fun h ↦ hf (hp ▸ (mk_eq_one_iff_nullhomotopic_toSphere p).1 h)⟩

/-- *A homotopy class is trivial exactly when its attaching map is null-homotopic.* The class of a
generalized loop {lean}`p` is the identity of $`\pi_n(X, x)` if and only if the map
$`\partial\mathbb{D}(n + 1) \to X`, namely {lean}`GenLoop.diskBoundaryMap p`,, along which a cell
kills that class, is freely null-homotopic. -/
theorem mk_eq_one_iff_nullhomotopic_diskBoundaryMap {X : TopCat.{u}} {x : X}
    (p : Ω^ (Fin n) X x) :
    (⟦p⟧ : HomotopyGroup (Fin n) X x) = (1 : HomotopyGroup (Fin n) X x) ↔
      (GenLoop.diskBoundaryMap p).hom.Nullhomotopic := by
  rw [mk_eq_one_iff_nullhomotopic_toSphere]
  -- The attaching map is `GenLoop.toSphere p` precomposed with `ULift.down`, and conversely
  -- `GenLoop.toSphere p` is the attaching map precomposed with `ULift.up`.
  refine ⟨fun h ↦ h.comp_left ⟨ULift.down, continuous_uliftDown⟩, fun h ↦ ?_⟩
  have hp : GenLoop.toSphere p =
      (GenLoop.diskBoundaryMap p).hom.comp ⟨ULift.up, continuous_uliftUp⟩ := by
    ext s
    exact (GenLoop.diskBoundaryMap_apply p ⟨s⟩).symm
  exact hp ▸ h.comp_left _

open CategoryTheory in
/-- *A based map kills a class exactly when it extends the attaching map over a disk.* The image
of the class of {lean}`p` under a based map {lean}`f` is the identity exactly when the attaching map
{lean}`GenLoop.diskBoundaryMap p` followed by {lean}`f` is null-homotopic. -/
theorem map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : X ⟶ Y) (hf : f x = y) (p : Ω^ (Fin n) X x) :
    map f.hom hf (⟦p⟧ : HomotopyGroup (Fin n) X x) = 1 ↔
      (GenLoop.diskBoundaryMap p ≫ f).hom.Nullhomotopic := by
  rw [map_mk, ← GenLoop.diskBoundaryMap_map f hf]
  exact mk_eq_one_iff_nullhomotopic_diskBoundaryMap _

end HomotopyGroup

namespace TopCat.Hom

open TauCeti

variable {n : ℕ} [NeZero n] {X Y Z : TopCat.{u}} [PathConnectedSpace X] {x : X} {y : Y} {z : Z}

open CategoryTheory in
/-- *Null-homotopy of sphere maps is inherited along an inclusion of kernels.* Let {lean}`X` be path
connected, and let $`f : X \longrightarrow Y` and $`g : X \longrightarrow Z` be based maps such that
every class of $`\pi_n(X, x)` killed by {lean}`f` is killed by {lean}`g`. Then every map
$`r : S^n \to X` that becomes null-homotopic after {lean}`f` becomes null-homotopic after {lean}`g`.
The map {lean}`r` need not be based. -/
theorem nullhomotopic_comp_of_ker_le (f : X ⟶ Y) (g : X ⟶ Z) (hf : f x = y) (hg : g x = z)
    (hfg : (HomotopyGroup.mapHom (N := Fin n) f.hom hf).ker ≤
      (HomotopyGroup.mapHom g.hom hg).ker)
    (r : TopCat.diskBoundary.{u} (n + 1) ⟶ X) (hr : (r ≫ f).hom.Nullhomotopic) :
    (r ≫ g).hom.Nullhomotopic := by
  subst hf hg
  obtain ⟨p, hp⟩ := GenLoop.exists_diskBoundaryMap_eq r
  rw [← hp, ← HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp g rfl]
  rw [← hp, ← HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp f rfl] at hr
  -- Transport the class of `p` to the base point `x` along a path; based maps commute with
  -- transport, and transport is a group isomorphism.
  let γ := PathConnectedSpace.somePath (r ⟨sphereNorthPole n⟩) x
  have hmap {V : TopCat.{u}} (h : X ⟶ V) :
      HomotopyGroup.map h.hom rfl (homotopyGroupTransport γ ⟦p⟧) =
        homotopyGroupMulEquivOfPath (γ.map h.hom.continuous)
          (HomotopyGroup.map h.hom rfl ⟦p⟧) := by
    rw [homotopyGroupMulEquivOfPath_apply, homotopyGroupTransport_mk, HomotopyGroup.map_mk,
      HomotopyGroup.map_mk, GenLoop.map_transport, homotopyGroupTransport_mk]
  have h := MonoidHom.mem_ker.1 (hfg (MonoidHom.mem_ker.2 (by
    rw [HomotopyGroup.mapHom_apply, hmap f, hr, map_one])))
  rw [HomotopyGroup.mapHom_apply, hmap g] at h
  exact (homotopyGroupMulEquivOfPath _).injective (h.trans (map_one _).symm)

end TopCat.Hom
