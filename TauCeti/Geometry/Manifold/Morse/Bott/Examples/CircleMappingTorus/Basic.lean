/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.KleinBottle
public import TauCeti.Geometry.Manifold.Morse.Bott.Complex
import Mathlib.Data.ZMod.QuotientRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite Bott model of the height function on the Klein bottle

On the Klein bottle $`K = ([0, 1] \times S^1) / ((1, e^{i\theta}) \sim (0, e^{-i\theta}))`, the
height function $`[t, e^{i\theta}] \mapsto \cos \theta` is Morse–Bott
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Basic")}`TauCeti.KleinBottle.height`).
Its critical set consists of two circles: the minimum circle $`C_0 = \{\theta = \pi\}`, whose
negative normal bundle has rank $`0`, and the maximum circle $`C_1 = \{\theta = 0\}`, whose negative
normal bundle has rank $`1` and is not orientable
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Basic")}`TauCeti.KleinBottle.isEmpty_vectorBundleOrientation_negativeNormalSpace_criticalCircle_one`):
its orientation line $`o(\nu^-_{C_1})` is the rank-one local system on the circle with monodromy
$`-1`. The two families of trajectories from $`C_1` to $`C_0`, one through each open semicircle, are
exchanged at the seam of the mapping torus and contribute opposite signs, so the trajectory
correspondence from $`C_1` to $`C_0` vanishes. The Bott complex is then the direct sum of the
cellular complex of $`C_0` with trivial coefficients and the cellular complex of $`C_1` with
coefficients in $`o(\nu^-_{C_1})`, shifted by the rank $`1`. This file constructs this finite model
and computes its homology.

The model is stated for a monodromy $`u = \pm1` of $`o(\nu^-_{C_1})`
({forward}`TauCeti.BottChainData.circleMappingTorus`). The Klein bottle is $`u = -1`, the mapping
torus of the reflection $`z \mapsto \operatorname{conj}(z)` of the circle. The torus, the mapping
torus of the identity, with the same height function $`\cos \theta` and the symmetric metric, is
$`u = 1`: there the negative line of $`C_1` is trivial and the two trajectory families cancel
already on chains.

*Cellular chains.* On each critical circle take one vertex $`v` and one positively oriented edge
$`e`, with coefficient frames chosen at $`v` and along $`e`. The cellular chains are $`R \times R`,
the coefficients of $`v` and $`e` in degrees $`0` and $`1` ({name}`TauCeti.sphereCellGrading` with
$`d = 1`), and the boundary of $`e` is $`\rho(g) v - v = (u - 1) v`
({forward}`TauCeti.circleCellBoundary`): $`0` for trivial coefficients and $`-2` for the sign local
system ({forward}`TauCeti.circleCellBoundary_neg_one_apply`).

*The Bott differential.* The internal boundary of $`C_1` is twisted by $`(-1)^1`, so the Bott
differential sends the edge of $`C_1` to $`(1 - u)` times its vertex
({forward}`TauCeti.BottChainData.differential_circleMappingTorus_apply_one`): for the Klein bottle
the cellular boundary $`-2` becomes $`+2`
({forward}`TauCeti.BottChainData.differential_circleMappingTorus_neg_one_apply_one`). The
total-degree pieces of the Bott complex ({forward}`TauCeti.BottChainData.circleMappingTorusComplex`)
are $`R` in degree $`2` (the edge of $`C_1`), $`R^2` in degree $`1` (the edge of $`C_0`, then the
vertex of $`C_1`) and $`R` in degree $`0` (the vertex of $`C_0`), and zero in every other degree. In
these bases it is the finite complex $`R \to R^2 \to R` with $`d_2(n) = (0, (1 - u) n)` and
$`d_1 = 0` ({forward}`TauCeti.BottChainData.circleMappingTorusDegreeOneEquiv_d_two_one`,
{forward}`TauCeti.BottChainData.circleMappingTorusComplex_d_one_zero`). Hence

* $`H_0 = R`,
* $`H_1 = R \times R / (1 - u) R`,
* $`H_2 = \{r \in R \mid (1 - u) r = 0\}`,

and the other homology groups vanish. For the Klein bottle over $`\mathbb{Z}` this is
$`H_0 = \mathbb{Z}`, $`H_1 = \mathbb{Z}^2/\langle(0, 2)\rangle = \mathbb{Z} \times \mathbb{Z}/2` and
$`H_2 = 0`, the integral homology of the Klein bottle
({forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne`). Replacing the
negative line by a trivial line, $`u = 1`, would instead give $`H_1 = R^2` and $`H_2 = R`, the
homology of the torus.

*The critical circles in $`H_1`.* In degree one the comparison with $`H_1(K; \mathbb{Z})` is
geometric. Orient both critical circles by increasing $`t`. The edge of $`C_0` goes to the class of
$`C_0`, and the vertex of $`C_1` to the class of the fibre circle, which for a reflection-invariant
product metric is the closure of the unstable manifold of a point of $`C_1`
({forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one)}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one`
and
{forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero)}`circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero`).
In the coordinates $`(a, b \bmod 2)` of $`H_1 = \mathbb{Z} \times \mathbb{Z}/2`, the class of $`C_0`
is $`(1, 0)`, the fibre circle is $`(0, 1)`, and the class of $`C_1` is $`(1, 1)`
({forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one)}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one`).
So the two critical circles agree modulo torsion but differ by the nonzero torsion class. This rests
on the computation of their singular classes
({name}`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_one`,
{name}`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one`).

Only the model and this identification of homology are constructed here. They do not include the
identification of the model with the Bott complex of geometric chains of the height function, the
vanishing of the trajectory correspondence for a reflection-invariant metric, or chain maps between
the model and singular chains inducing the comparison.

## Main definitions

* {forward}`TauCeti.circleCellBoundary`: the boundary of the cellular chains of the circle with one
  vertex and one edge, graded by {name}`TauCeti.sphereCellGrading`, with coefficients in a rank-one
  local system of monodromy $`u`.
* {forward}`TauCeti.circleCellGradingEquiv`: the chains of a given degree are the multiples of one
  cell.
* {forward}`TauCeti.BottChainData.circleMappingTorus`: the finite Bott model.
* {forward}`TauCeti.BottChainData.circleMappingTorusComplex`: its Bott complex, whose term of degree
  $`k` is {forward}`TauCeti.BottChainData.circleMappingTorusChains`.
* {forward}`TauCeti.BottChainData.circleMappingTorusDegreeZeroEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusDegreeOneEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusDegreeTwoEquiv`: its total-degree pieces in the
  cellular bases.
* {forward}`TauCeti.BottChainData.circleMappingTorusHomologyZeroEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquiv`,
  {forward}`TauCeti.BottChainData.circleMappingTorusHomologyTwoEquiv`: its homology, $`H_0 = R`,
  $`H_1 = R \times R / (1 - u) R` and $`H_2 = \{r \mid (1 - u) r = 0\}`, each with a simp lemma
  giving the image of the homology class of a cycle in terms of its cellular coefficients.
* {forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquivNegOne`: for the Klein bottle
  over $`\mathbb{Z}`, $`H_1 = \mathbb{Z} \times \mathbb{Z}/2`.
* {forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquivOne`,
  {forward}`TauCeti.BottChainData.circleMappingTorusHomologyTwoEquivOne`: for a trivial negative
  line, $`H_1 = R^2` and $`H_2 = R`.

## Main results

* {forward}`TauCeti.BottChainData.circleMappingTorusDegreeOneEquiv_d_two_one`,
  {forward}`TauCeti.BottChainData.circleMappingTorusComplex_d_one_zero`,
  {forward}`TauCeti.BottChainData.isZero_X_circleMappingTorusComplex`: the comparison with the
  finite complex $`R \to R^2 \to R`.
* {forward}`TauCeti.BottChainData.isZero_homology_circleMappingTorusComplex`: the homology vanishes
  outside degrees $`0`, $`1` and $`2`.
* {forward}`TauCeti.BottChainData.isZero_homology_two_circleMappingTorusComplex_neg_one`: for the
  Klein bottle over $`\mathbb{Z}`, $`H_2 = 0`.
* {forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne`: in every degree,
  an isomorphism of the homology of the Klein bottle model over $`\mathbb{Z}` with the singular
  homology of the Klein bottle.
* {forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one)}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one`,
  {forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one)}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one`,
  {forward (full := TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero)}`circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero`:
  in degree one, the critical circles $`C_0` and $`C_1` correspond to $`(1, 0)` and $`(1, 1)` and
  the fibre circle to $`(0, 1)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex with coefficients in the
  orientation lines of the negative normal bundles) and §6.2.5 (its homology).
* A. Hatcher, _Algebraic Topology_, Section 3.H (homology with local coefficients) and
  Example 2.37 (the homology of the Klein bottle).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace TauCeti

variable {R : Type*} [Ring R]

/-! ### Cellular chains of the circle with a rank-one local system -/

section CircleCell

variable (R) in
/-- *The cellular boundary of the circle with coefficients in a rank-one local system* of monodromy
$`u = \pm1`. With one vertex $`v`, one positively oriented edge $`e` and coefficient frames chosen
at $`v` and along $`e`, the boundary of $`e` is $`\rho(g) v - v = (u - 1) v`, and that of $`v` is
$`0`: on $`R \times R` it sends $`(a, b)` to $`((u - 1) b, 0)`. This records the formula for the
cellular differential; it is the cellular differential of the circle with local coefficients by
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Cellular")}`TauCeti.WedgeSum.circleCellBoundary_eq_circleFramedDifferential`.
-/
def circleCellBoundary (u : ℤˣ) : R × R →ₗ[R] R × R :=
  ((u : ℤ) - 1) • (LinearMap.inl R R R ∘ₗ LinearMap.snd R R R)

@[simp]
theorem circleCellBoundary_apply (u : ℤˣ) (x : R × R) :
    circleCellBoundary R u x = (((u : ℤ) - 1) • x.2, 0) := by
  simp only [circleCellBoundary, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.inl_apply, Prod.smul_mk, smul_zero]

/-- With trivial coefficients the cellular boundary of the circle vanishes. -/
@[simp]
theorem circleCellBoundary_one : circleCellBoundary R 1 = 0 :=
  LinearMap.ext fun x ↦ by simp

/-- *The boundary of the sign circle*: with coefficients of monodromy $`-1`, the boundary of the
edge is $`-2` times the vertex. -/
theorem circleCellBoundary_neg_one_apply (x : R × R) :
    circleCellBoundary R (-1) x = ((-2 : ℤ) • x.2, 0) := by
  simp only [circleCellBoundary_apply, Units.val_neg, Units.val_one]
  norm_num

/-- The cellular boundary of the circle squares to zero. -/
@[simp]
theorem circleCellBoundary_comp_circleCellBoundary (u : ℤˣ) :
    circleCellBoundary R u ∘ₗ circleCellBoundary R u = 0 :=
  LinearMap.ext fun x ↦ by simp

/-- The cellular boundary of the circle lowers the degree by one. -/
theorem circleCellBoundary_mem_sphereCellGrading (u : ℤˣ) {j : ℤ} {x : R × R}
    (hx : x ∈ sphereCellGrading R R R 1 j) :
    circleCellBoundary R u x ∈ sphereCellGrading R R R 1 (j - 1) := by
  rw [mem_sphereCellGrading_iff] at hx ⊢
  exact ⟨fun h ↦ by simp [hx.2 (by omega)], fun _ ↦ by simp⟩

/-- *The piece of degree {lean}`j` of the cellular chains of the circle is {lean}`R`.* For $`j = i`,
the chains of degree {lean}`j` are the multiples of the cell {lean}`i`, the vertex for $`i = 0` and
the edge for $`i = 1`, and the coefficient of that cell is a linear isomorphism onto {lean}`R`. -/
def circleCellGradingEquiv (i : Fin 2) {j : ℤ} (h : (i : ℤ) = j) :
    sphereCellGrading R R R 1 j ≃ₗ[R] R where
  toFun x := ![x.val.1, x.val.2] i
  map_add' _ _ := by fin_cases i <;> rfl
  map_smul' _ _ := by fin_cases i <;> rfl
  invFun r := ⟨![(r, 0), (0, r)] i, by
    subst h
    fin_cases i <;> simp [mem_sphereCellGrading_iff]⟩
  left_inv x := by
    subst h
    have hx := mem_sphereCellGrading_iff.1 x.property
    fin_cases i <;> refine Subtype.ext (Prod.ext ?_ ?_) <;> simp_all
  right_inv _ := by fin_cases i <;> rfl

@[simp]
theorem circleCellGradingEquiv_apply (i : Fin 2) {j : ℤ} (h : (i : ℤ) = j)
    (x : sphereCellGrading R R R 1 j) : circleCellGradingEquiv i h x = ![x.val.1, x.val.2] i :=
  (rfl)

@[simp]
theorem circleCellGradingEquiv_symm_apply_coe (i : Fin 2) {j : ℤ} (h : (i : ℤ) = j) (r : R) :
    ((circleCellGradingEquiv i h).symm r : R × R) = ![(r, 0), (0, r)] i :=
  (rfl)

end CircleCell

/-! ### The finite Bott model -/

namespace BottChainData

variable (u : ℤˣ)

variable (R) in
/-- *The finite Bott model of the height function on the Klein bottle*, and more generally on the
mapping torus of a circle map whose maximum circle has a negative line of monodromy $`u = \pm1`. The
components are the minimum circle $`C_0 = 0`, of negative-normal rank $`0`, and the maximum circle
$`C_1 = 1`, of rank $`1`, both of dimension $`1`. The chains on each are its cellular chains
$`R \times R` (vertex, edge), with trivial coefficients on $`C_0` and coefficients in the local
system of monodromy {lean}`u` on $`C_1`, and there are no trajectory correspondences: for the Klein
bottle, $`u = -1`, the two trajectory families from $`C_1` to $`C_0` contribute opposite signs. -/
def circleMappingTorus : BottChainData R (Fin 2) fun _ ↦ R × R :=
  ofBoundary (fun C ↦ (C : ℕ)) (fun _ ↦ 1) ![0, circleCellBoundary R u] fun C ↦ by
    fin_cases C
    · exact LinearMap.zero_comp 0
    · exact circleCellBoundary_comp_circleCellBoundary u

@[simp]
theorem circleMappingTorus_rank : (circleMappingTorus R u).rank = fun C : Fin 2 ↦ (C : ℕ) :=
  ofBoundary_rank ..

@[simp]
theorem circleMappingTorus_dim : (circleMappingTorus R u).dim = fun _ ↦ 1 :=
  ofBoundary_dim ..

/-- The boundary on the minimum circle, with trivial coefficients, vanishes. -/
@[simp]
theorem circleMappingTorus_boundary_zero : (circleMappingTorus R u).boundary 0 = 0 :=
  congrFun (ofBoundary_boundary ..) 0

/-- The boundary on the maximum circle is the cellular boundary with coefficients in the local
system of monodromy {lean}`u`. -/
@[simp]
theorem circleMappingTorus_boundary_one :
    (circleMappingTorus R u).boundary 1 = circleCellBoundary R u :=
  congrFun (ofBoundary_boundary ..) 1

/-- With trivial monodromy, the torus, the cellular boundaries of both circles vanish. -/
theorem circleMappingTorus_one_boundary_eq_zero (C : Fin 2) :
    (circleMappingTorus R 1).boundary C = 0 := by
  fin_cases C <;> simp

@[simp]
theorem circleMappingTorus_pushforward (C D : Fin 2) :
    (circleMappingTorus R u).pushforward C D = 0 :=
  ofBoundary_pushforward ..

/-- The model has no trajectory correspondences. -/
@[simp]
theorem correspondence_circleMappingTorus (C D : Fin 2) :
    (circleMappingTorus R u).correspondence C D = 0 := by
  rw [circleMappingTorus]
  exact correspondence_ofBoundary ..

/-- The boundaries of the model lower the cellular degree by one. -/
theorem circleMappingTorus_boundary_mem (C : Fin 2) (j : ℤ) (x : R × R)
    (hx : x ∈ sphereCellGrading R R R 1 j) :
    (circleMappingTorus R u).boundary C x ∈ sphereCellGrading R R R 1 (j - 1) := by
  fin_cases C
  · simp
  · simpa using circleCellBoundary_mem_sphereCellGrading u hx

/-- The pushforwards of the model, which vanish, respect the cellular degrees. -/
theorem circleMappingTorus_pushforward_mem (C D : Fin 2) (j : ℤ) (x : R × R)
    (_ : x ∈ sphereCellGrading R R R 1 j) :
    (circleMappingTorus R u).pushforward C D x ∈
      sphereCellGrading R R R 1 (j + bottDegreeShift (circleMappingTorus R u).rank C D) := by
  simp

/-- The Bott differential of the model vanishes on the minimum circle. -/
theorem differential_circleMappingTorus_apply_zero (x : Fin 2 → R × R) :
    (circleMappingTorus R u).differential x 0 = 0 := by
  rw [circleMappingTorus, differential_ofBoundary_apply]
  simp

/-- *The Bott differential on the maximum circle* sends the edge to $`(-1)^1 (u - 1) = 1 - u` times
the vertex: for the Klein bottle, $`u = -1`, the cellular boundary $`-2` becomes $`+2` after the
rank-one shift. -/
theorem differential_circleMappingTorus_apply_one (x : Fin 2 → R × R) :
    (circleMappingTorus R u).differential x 1 = ((1 - (u : ℤ)) • (x 1).2, 0) := by
  rw [circleMappingTorus, differential_ofBoundary_apply]
  simp [← neg_mul, neg_sub]

/-- *The rank-one shift turns $`-2` into $`+2`*: for the Klein bottle, the Bott differential sends
the edge of the maximum circle to twice its vertex. -/
theorem differential_circleMappingTorus_neg_one_apply_one (x : Fin 2 → R × R) :
    (circleMappingTorus R (-1)).differential x 1 = ((2 : ℤ) • (x 1).2, 0) := by
  rw [differential_circleMappingTorus_apply_one]
  norm_num

variable (R) in
/-- The chains of the model of total degree {lean}`k`, a submodule of {lean}`Fin 2 → R × R`. -/
abbrev circleMappingTorusChains (k : ℤ) : Submodule R (Fin 2 → R × R) :=
  (circleMappingTorus R u).totalDegree (fun _ ↦ sphereCellGrading R R R 1) k

/-- A chain of the model has total degree {lean}`k` exactly when its vertex and edge coefficients on
$`C_0`, in chain degrees $`0` and $`1`, vanish unless $`k = 0` and $`k = 1`, and those on $`C_1`,
shifted by the rank $`1`, vanish unless $`k = 1` and $`k = 2`. -/
theorem mem_totalDegree_circleMappingTorus_iff {k : ℤ} {x : Fin 2 → R × R} :
    x ∈ circleMappingTorusChains R u k ↔
      (k ≠ 0 → (x 0).1 = 0) ∧ (k ≠ 1 → (x 0).2 = 0) ∧ (k ≠ 1 → (x 1).1 = 0) ∧
        (k ≠ 2 → (x 1).2 = 0) := by
  simp only [mem_totalDegree_iff, Fin.forall_fin_two, mem_sphereCellGrading_iff,
    circleMappingTorus_rank, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁, h₂, fun h ↦ h₃ (by omega), fun h ↦ h₄ (by omega)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂⟩, fun h ↦ h₃ (by omega), fun h ↦ h₄ (by omega)⟩

/-- A chain of the model of total degree {lean}`k` is determined by its four cellular coefficients,
of which only those in chain degree {lean}`k` can be nonzero. -/
theorem eq_of_mem_totalDegree_circleMappingTorus {k : ℤ} {x : Fin 2 → R × R}
    (hx : x ∈ circleMappingTorusChains R u k) :
    x = ![(if k = 0 then (x 0).1 else 0, if k = 1 then (x 0).2 else 0),
      (if k = 1 then (x 1).1 else 0, if k = 2 then (x 1).2 else 0)] := by
  obtain ⟨ha, hb, hc, hd⟩ := (mem_totalDegree_circleMappingTorus_iff u).1 hx
  funext C
  fin_cases C <;> refine Prod.ext ?_ ?_ <;> split_ifs <;> simp_all

variable (R) in
/-- *The Bott complex of the finite model*: {lean}`R` in total degree $`2` (the edge of $`C_1`),
$`R^2` in total degree $`1` (the edge of $`C_0` and the vertex of $`C_1`) and {lean}`R` in total
degree $`0` (the vertex of $`C_0`). Its term of degree $`k` is
{forward_lean}`ModuleCat.of R (circleMappingTorusChains R u k)` by definition
({name}`TauCeti.BottChainData.chainComplex_X`). -/
@[expose] noncomputable def circleMappingTorusComplex : ChainComplex (ModuleCat R) ℤ :=
  (circleMappingTorus R u).chainComplex (S := fun _ ↦ sphereCellGrading R R R 1)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)

/-- The differential of the Bott complex of the model is the Bott differential. -/
@[simp]
theorem circleMappingTorusComplex_d_apply (j : ℤ) (x : circleMappingTorusChains R u (j + 1)) :
    (((circleMappingTorusComplex R u).d (j + 1) j).hom x : circleMappingTorusChains R u j).val =
      (circleMappingTorus R u).differential x.val :=
  chainComplex_d_apply _ _ _ _ x

/-! ### The comparison with the finite complex $`R \to R^2 \to R`

The term of degree $`k` of {lean}`circleMappingTorusComplex R u` is the module of chains
{forward_lean}`circleMappingTorusChains R u k` by definition
({name}`TauCeti.BottChainData.chainComplex_X`), so below its elements are viewed as total-degree
chains by type ascription, and the linear structure of the degree equivalences is that of these
chains. -/

/-- The chains of the model of total degree $`k \notin \{0, 1, 2\}` vanish. -/
theorem eq_zero_of_mem_totalDegree_circleMappingTorus {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1)
    (h2 : k ≠ 2) {x : Fin 2 → R × R} (hx : x ∈ circleMappingTorusChains R u k) : x = 0 := by
  rw [eq_of_mem_totalDegree_circleMappingTorus u hx]
  simp [h0, h1, h2]

/-- *The Bott complex of the model vanishes in total degrees other than $`0`, $`1` and $`2`.* -/
theorem isZero_X_circleMappingTorusComplex {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    IsZero ((circleMappingTorusComplex R u).X k) :=
  have : Subsingleton (circleMappingTorusChains R u k) :=
    ⟨fun x y ↦ Subtype.ext
      ((eq_zero_of_mem_totalDegree_circleMappingTorus u h0 h1 h2 x.property).trans
        (eq_zero_of_mem_totalDegree_circleMappingTorus u h0 h1 h2 y.property).symm)⟩
  ModuleCat.isZero_of_subsingleton (ModuleCat.of R _)

/-- *The chains of total degree $`0` of the model* are the multiples of the vertex of the minimum
circle $`C_0`. -/
noncomputable def circleMappingTorusDegreeZeroEquiv :
    (circleMappingTorusComplex R u).X 0 ≃ₗ[R] R where
  toFun x := ((x : circleMappingTorusChains R u 0).val 0).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (⟨![(r, 0), 0], (mem_totalDegree_circleMappingTorus_iff u).2 (by simp)⟩ :
    circleMappingTorusChains R u 0)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_totalDegree_circleMappingTorus u
      (x : circleMappingTorusChains R u 0).property]
    simp [← Prod.mk_zero_zero]
  right_inv _ := rfl

@[simp]
theorem circleMappingTorusDegreeZeroEquiv_apply (x : (circleMappingTorusComplex R u).X 0) :
    circleMappingTorusDegreeZeroEquiv u x = ((x : circleMappingTorusChains R u 0).val 0).1 :=
  (rfl)

@[simp]
theorem coe_circleMappingTorusDegreeZeroEquiv_symm_apply (r : R) :
    ((circleMappingTorusDegreeZeroEquiv u).symm r : circleMappingTorusChains R u 0).val =
      ![(r, 0), 0] :=
  (rfl)

/-- *The chains of total degree $`1` of the model* are the combinations of the edge of the
minimum circle $`C_0` and of the vertex of the maximum circle $`C_1`, in this order. -/
noncomputable def circleMappingTorusDegreeOneEquiv :
    (circleMappingTorusComplex R u).X 1 ≃ₗ[R] R × R where
  toFun x :=
    letI y := (x : circleMappingTorusChains R u 1).val
    ((y 0).2, (y 1).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (⟨![(0, p.1), (p.2, 0)], (mem_totalDegree_circleMappingTorus_iff u).2 (by simp)⟩ :
    circleMappingTorusChains R u 1)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_totalDegree_circleMappingTorus u
      (x : circleMappingTorusChains R u 1).property]
    simp
  right_inv _ := rfl

@[simp]
theorem circleMappingTorusDegreeOneEquiv_apply (x : (circleMappingTorusComplex R u).X 1) :
    circleMappingTorusDegreeOneEquiv u x =
      (((x : circleMappingTorusChains R u 1).val 0).2,
        ((x : circleMappingTorusChains R u 1).val 1).1) :=
  (rfl)

@[simp]
theorem coe_circleMappingTorusDegreeOneEquiv_symm_apply (p : R × R) :
    ((circleMappingTorusDegreeOneEquiv u).symm p : circleMappingTorusChains R u 1).val =
      ![(0, p.1), (p.2, 0)] :=
  (rfl)

/-- *The chains of total degree $`2` of the model* are the multiples of the edge of the maximum
circle $`C_1`. -/
noncomputable def circleMappingTorusDegreeTwoEquiv :
    (circleMappingTorusComplex R u).X 2 ≃ₗ[R] R where
  toFun x := ((x : circleMappingTorusChains R u 2).val 1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (⟨![0, (0, r)], (mem_totalDegree_circleMappingTorus_iff u).2 (by simp)⟩ :
    circleMappingTorusChains R u 2)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_totalDegree_circleMappingTorus u
      (x : circleMappingTorusChains R u 2).property]
    simp [← Prod.mk_zero_zero]
  right_inv _ := rfl

@[simp]
theorem circleMappingTorusDegreeTwoEquiv_apply (x : (circleMappingTorusComplex R u).X 2) :
    circleMappingTorusDegreeTwoEquiv u x = ((x : circleMappingTorusChains R u 2).val 1).2 :=
  (rfl)

@[simp]
theorem coe_circleMappingTorusDegreeTwoEquiv_symm_apply (r : R) :
    ((circleMappingTorusDegreeTwoEquiv u).symm r : circleMappingTorusChains R u 2).val =
      ![0, (0, r)] :=
  (rfl)

/-- *The differential $`d_2` of the model* is $`n \mapsto (0, (1 - u) n)` in the cellular bases: it
sends the edge of $`C_1` to $`1 - u` times the vertex of $`C_1`, and misses the edge of $`C_0`. For
the Klein bottle, $`u = -1`, it is $`n \mapsto (0, 2 n)`. -/
theorem circleMappingTorusDegreeOneEquiv_d_two_one (x : (circleMappingTorusComplex R u).X 2) :
    circleMappingTorusDegreeOneEquiv u (((circleMappingTorusComplex R u).d 2 1).hom x) =
      (0, (1 - (u : ℤ)) • circleMappingTorusDegreeTwoEquiv u x) := by
  -- `2` is `1 + 1` by definition, so the differential is evaluated with `j = 1`.
  have hd : (((circleMappingTorusComplex R u).d 2 1).hom x : circleMappingTorusChains R u 1).val =
      (circleMappingTorus R u).differential (x : circleMappingTorusChains R u 2).val :=
    circleMappingTorusComplex_d_apply u 1 x
  rw [circleMappingTorusDegreeOneEquiv_apply, circleMappingTorusDegreeTwoEquiv_apply, hd,
    differential_circleMappingTorus_apply_zero, differential_circleMappingTorus_apply_one,
    Prod.snd_zero]

/-- *The differential $`d_1` of the model vanishes*: the edge of $`C_0` has trivial coefficients
and the vertex of $`C_1` is a cycle. -/
@[simp]
theorem circleMappingTorusComplex_d_one_zero : (circleMappingTorusComplex R u).d 1 0 = 0 := by
  ext x : 2
  apply (circleMappingTorusDegreeZeroEquiv u).injective
  -- `1` is `0 + 1` by definition, so the differential is evaluated with `j = 0`.
  have hd : (((circleMappingTorusComplex R u).d 1 0).hom x : circleMappingTorusChains R u 0).val =
      (circleMappingTorus R u).differential (x : circleMappingTorusChains R u 1).val :=
    circleMappingTorusComplex_d_apply u 0 x
  rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, circleMappingTorusDegreeZeroEquiv_apply,
    hd, differential_circleMappingTorus_apply_zero, Prod.fst_zero]

/-! ### Homology -/

/-- The differential of the model out of total degree $`0` vanishes: nothing has degree $`-1`. -/
private theorem circleMappingTorusComplex_d_zero_neg_one :
    (circleMappingTorusComplex R u).d 0 (-1) = 0 :=
  (isZero_X_circleMappingTorusComplex u (by norm_num) (by norm_num) (by norm_num)).eq_of_tgt _ _

/-- The differential of the model into total degree $`2` vanishes: nothing has degree $`3`. -/
private theorem circleMappingTorusComplex_d_three_two :
    (circleMappingTorusComplex R u).d 3 2 = 0 :=
  (isZero_X_circleMappingTorusComplex u (by norm_num) (by norm_num) (by norm_num)).eq_of_src _ _

variable (R) in
/-- *$`H_0 = R` for the model*, spanned by the vertex of the minimum circle: the class of a chain
of total degree $`0` corresponds to its coefficient on the vertex of $`C_0`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyZeroEquiv_moduleCatKerHomologyClass`). -/
noncomputable def circleMappingTorusHomologyZeroEquiv :
    (circleMappingTorusComplex R u).homology 0 ≃ₗ[R] R :=
  (circleMappingTorusComplex R u).homologyLinearEquivOfSurjective (m := -1) (by simp)
    (p := 1) (by simp)
    ((circleMappingTorusDegreeZeroEquiv u).toLinearMap ∘ₗ
      (LinearMap.ker ((circleMappingTorusComplex R u).d 0 (-1)).hom).subtype)
    -- The ascription keeps `Function.Surjective` in the type of the abstracted proof; without it
    -- that type is unfolded, the definition is no longer type-correct at instance transparency,
    -- and `simp` cannot apply the evaluation lemma below. The same holds for `H₁` and `H₂`.
    (show Function.Surjective _ from fun r ↦ ⟨⟨(circleMappingTorusDegreeZeroEquiv u).symm r,
      by simp [circleMappingTorusComplex_d_zero_neg_one]⟩, by simp⟩)
    (fun z ↦ by
      rw [circleMappingTorusComplex_d_one_zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.map_eq_zero_iff, Submodule.subtype_apply, Submodule.coe_eq_zero]
      simp)

/-- The class of a cycle of total degree $`0` in $`H_0 = R` is its coefficient on the vertex of the
minimum circle. -/
@[simp]
theorem circleMappingTorusHomologyZeroEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex R u).d 0 (-1)).hom) :
    circleMappingTorusHomologyZeroEquiv R u
        ((circleMappingTorusComplex R u).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeZeroEquiv u z := by
  rw [circleMappingTorusHomologyZeroEquiv]
  simp

variable (R) in
/-- *$`H_1 = R \times R / (1 - u) R` for the model.* Every chain of total degree $`1` is a cycle,
and the boundaries are the multiples of $`1 - u` times the vertex of $`C_1`. The class of a chain
corresponds to its coefficient on the edge of $`C_0` and the class of its coefficient on the vertex
of $`C_1`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquiv_moduleCatKerHomologyClass`). -/
noncomputable def circleMappingTorusHomologyOneEquiv :
    (circleMappingTorusComplex R u).homology 1 ≃ₗ[R]
      R × (R ⧸ LinearMap.range ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R)) :=
  (circleMappingTorusComplex R u).homologyLinearEquivOfSurjective (m := 0) (by simp)
    (p := 2) (by simp)
    ((LinearMap.id.prodMap (LinearMap.range ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R)).mkQ) ∘ₗ
      (circleMappingTorusDegreeOneEquiv u).toLinearMap ∘ₗ
      (LinearMap.ker ((circleMappingTorusComplex R u).d 1 0).hom).subtype)
    (show Function.Surjective _ by
      rintro ⟨a, q⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨⟨(circleMappingTorusDegreeOneEquiv u).symm (a, b), by simp⟩, by simp⟩)
    (fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk_eq_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨h₁, r, hr⟩
        refine ⟨(circleMappingTorusDegreeTwoEquiv u).symm r,
          (circleMappingTorusDegreeOneEquiv u).injective ?_⟩
        rw [circleMappingTorusDegreeOneEquiv_d_two_one, LinearEquiv.apply_symm_apply]
        exact Prod.ext h₁.symm hr
      · rintro ⟨y, hy⟩
        rw [← hy, circleMappingTorusDegreeOneEquiv_d_two_one]
        exact ⟨rfl, _, rfl⟩)

/-- The class of a cycle of total degree $`1` in $`H_1 = R \times R / (1 - u) R` is its coefficient
on the edge of $`C_0` and the class of its coefficient on the vertex of $`C_1`. -/
@[simp]
theorem circleMappingTorusHomologyOneEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex R u).d 1 0).hom) :
    circleMappingTorusHomologyOneEquiv R u
        ((circleMappingTorusComplex R u).moduleCatKerHomologyClass (by simp) z) =
      ((circleMappingTorusDegreeOneEquiv u z).1,
        Submodule.Quotient.mk (circleMappingTorusDegreeOneEquiv u z).2) := by
  rw [circleMappingTorusHomologyOneEquiv]
  simp

variable (R) in
/-- *$`H_2 = \{r \mid (1 - u) r = 0\}` for the model.* Nothing has total degree $`3`, and a multiple
$`r` of the edge of $`C_1` is a cycle exactly when $`(1 - u) r = 0`. The class of a cycle
corresponds to its coefficient on the edge of $`C_1`
({forward}`TauCeti.BottChainData.coe_circleMappingTorusHomologyTwoEquiv_moduleCatKerHomologyClass`).
-/
noncomputable def circleMappingTorusHomologyTwoEquiv :
    (circleMappingTorusComplex R u).homology 2 ≃ₗ[R]
      LinearMap.ker ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R) :=
  have hcyc (x : (circleMappingTorusComplex R u).X 2) :
      x ∈ LinearMap.ker ((circleMappingTorusComplex R u).d 2 1).hom ↔
        circleMappingTorusDegreeTwoEquiv u x ∈
          LinearMap.ker ((1 - (u : ℤ)) • LinearMap.id : R →ₗ[R] R) := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply,
      ← (circleMappingTorusDegreeOneEquiv u).map_eq_zero_iff,
      circleMappingTorusDegreeOneEquiv_d_two_one, Prod.mk_eq_zero]
    exact and_iff_right rfl
  (circleMappingTorusComplex R u).homologyLinearEquivOfSurjective (m := 1) (by simp)
    (p := 3) (by simp)
    ((circleMappingTorusDegreeTwoEquiv u).toLinearMap.restrict fun x hx ↦ by
      rw [LinearEquiv.coe_toLinearMap]
      exact (hcyc x).1 hx)
    (show Function.Surjective _ by
      rintro ⟨r, hr⟩
      refine ⟨⟨(circleMappingTorusDegreeTwoEquiv u).symm r, (hcyc _).2 ?_⟩, Subtype.ext ?_⟩
      · rwa [LinearEquiv.apply_symm_apply]
      · exact (circleMappingTorusDegreeTwoEquiv u).apply_symm_apply r)
    (fun z ↦ by simp [circleMappingTorusComplex_d_three_two])

/-- The class of a cycle of total degree $`2` in $`H_2 = \{r \mid (1 - u) r = 0\}` is its
coefficient on the edge of $`C_1`. -/
@[simp]
theorem coe_circleMappingTorusHomologyTwoEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex R u).d 2 1).hom) :
    (circleMappingTorusHomologyTwoEquiv R u
        ((circleMappingTorusComplex R u).moduleCatKerHomologyClass (by simp) z) : R) =
      circleMappingTorusDegreeTwoEquiv u z := by
  rw [circleMappingTorusHomologyTwoEquiv]
  simp

/-- *The other homology groups of the model vanish.* -/
theorem isZero_homology_circleMappingTorusComplex {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    IsZero ((circleMappingTorusComplex R u).homology k) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_X_circleMappingTorusComplex u h0 h1 h2)

/-! ### The Klein bottle and the trivial line -/

/-- Over $`\mathbb{Z}`, the multiples of $`1 - (-1) = 2` form the ideal generated by $`2`. -/
private theorem range_one_sub_neg_one_smul_id :
    LinearMap.range ((1 - ((-1 : ℤˣ) : ℤ)) • LinearMap.id : ℤ →ₗ[ℤ] ℤ) =
      Ideal.span {((2 : ℕ) : ℤ)} := by
  ext n
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩

/-- *$`H_1 = \mathbb{Z} \times \mathbb{Z}/2` for the Klein bottle model over $`\mathbb{Z}`*: the
edge of $`C_0` spans the free summand, and the vertex of $`C_1` is a cycle whose double is the
boundary of the edge of $`C_1`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquivNegOne_moduleCatKerHomologyClass`).
-/
noncomputable def circleMappingTorusHomologyOneEquivNegOne :
    (circleMappingTorusComplex ℤ (-1)).homology 1 ≃ₗ[ℤ] ℤ × ZMod 2 :=
  circleMappingTorusHomologyOneEquiv ℤ (-1) ≪≫ₗ (LinearEquiv.refl ℤ ℤ).prodCongr
    (Submodule.quotEquivOfEq _ _ range_one_sub_neg_one_smul_id ≪≫ₗ
      (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv)

/-- The class of a cycle of total degree $`1` in $`H_1 = \mathbb{Z} \times \mathbb{Z}/2` for the
Klein bottle model is its coefficient on the edge of $`C_0` and the residue mod $`2` of its
coefficient on the vertex of $`C_1`. -/
@[simp]
theorem circleMappingTorusHomologyOneEquivNegOne_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex ℤ (-1)).d 1 0).hom) :
    circleMappingTorusHomologyOneEquivNegOne
        ((circleMappingTorusComplex ℤ (-1)).moduleCatKerHomologyClass (by simp) z) =
      ((circleMappingTorusDegreeOneEquiv (-1) z).1,
        ((circleMappingTorusDegreeOneEquiv (-1) (z : (circleMappingTorusComplex ℤ (-1)).X 1)).2 :
          ZMod 2)) := by
  -- `simp` would first rewrite `1 - ↑(-1)` to `2` in the types of these equivalences, after which
  -- their evaluation lemmas no longer match, so those steps are rewritten explicitly.
  rw [circleMappingTorusHomologyOneEquivNegOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyOneEquiv_moduleCatKerHomologyClass, LinearEquiv.prodCongr_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  simp

/-- *$`H_2 = 0` for the Klein bottle model over $`\mathbb{Z}`*: the edge of $`C_1` has boundary
twice the vertex of $`C_1`, and $`2 n = 0` forces $`n = 0` in $`\mathbb{Z}`. -/
theorem isZero_homology_two_circleMappingTorusComplex_neg_one :
    IsZero ((circleMappingTorusComplex ℤ (-1)).homology 2) :=
  (circleMappingTorusComplex ℤ (-1)).isZero_homology_of_injective_d (m := 1) (by simp)
    fun x y hxy ↦ (circleMappingTorusDegreeTwoEquiv (-1)).injective <| by
      have h := congrArg (fun z ↦ (circleMappingTorusDegreeOneEquiv (-1) z).2) hxy
      simp only [circleMappingTorusDegreeOneEquiv_d_two_one, Units.val_neg, Units.val_one,
        smul_eq_mul] at h
      omega

/-- The automorphism $`(a, b) \mapsto (-a, b + a \bmod 2)` of $`\mathbb{Z} \times \mathbb{Z}/2`. It
converts the coordinates of the Klein bottle model (the coefficients on the edge of $`C_0` and on
the vertex of $`C_1`) into the coordinates of
$`H_1(K; \mathbb{Z}) \simeq \mathbb{Z} \times \mathbb{Z}/2` given by
{name}`TauCeti.KleinBottle.singularHomologyOneLinearEquiv`, in which the edge of $`C_0` is the
closed orbit through $`-1` and the vertex of $`C_1` the fibre circle. -/
private def circleMappingTorusCoordChange : (ℤ × ZMod 2) ≃ₗ[ℤ] ℤ × ZMod 2 :=
  (LinearEquiv.neg ℤ).skewProd (LinearEquiv.refl ℤ (ZMod 2))
    (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- *The Klein bottle model has the integral homology of the Klein bottle*: in every degree
{lean}`k`, the homology of the model over $`\mathbb{Z}` is isomorphic to the singular homology
$`H_k(K; \mathbb{Z})`. Both are $`\mathbb{Z}`, $`\mathbb{Z} \times \mathbb{Z}/2` and $`0` in degrees
$`0`, $`1` and $`\ge 2`. In degree $`0` the isomorphism is
{name}`TauCeti.BottChainData.circleMappingTorusHomologyZeroEquiv` followed by the inverse of
{name}`TauCeti.KleinBottle.singularHomologyZeroLinearEquiv`
({forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivNegOne_zero`). In degree
$`1` it is the geometric identification: the class of the edge of the minimum circle $`C_0`,
oriented by increasing $`t`, goes to the class of $`C_0`, and the class of the vertex of the maximum
circle $`C_1` to the class of the fibre circle, which for a reflection-invariant product metric is
the closure of the unstable manifold of a point of $`C_1`
({forward}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one`,
{forward}`circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero`). The
class of $`C_1` then corresponds to the edge of $`C_0` plus the vertex of $`C_1`
({forward}`circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one`). The
isomorphisms are not induced by chain maps between the model and singular chains. -/
noncomputable def circleMappingTorusSingularHomologyEquivNegOne :
    (k : ℕ) → (circleMappingTorusComplex ℤ (-1)).homology k ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of KleinBottle)
  | 0 => circleMappingTorusHomologyZeroEquiv ℤ (-1) ≪≫ₗ
      KleinBottle.singularHomologyZeroLinearEquiv.symm
  | 1 => circleMappingTorusHomologyOneEquivNegOne ≪≫ₗ circleMappingTorusCoordChange ≪≫ₗ
      KleinBottle.singularHomologyOneLinearEquiv.symm
  | n + 2 =>
    have h : IsZero ((circleMappingTorusComplex ℤ (-1)).homology ((n + 2 : ℕ) : ℤ)) := by
      rcases n with _ | n
      · exact isZero_homology_two_circleMappingTorusComplex_neg_one
      · exact isZero_homology_circleMappingTorusComplex _ (by omega) (by omega) (by omega)
    (h.iso (KleinBottle.isZero_singularHomology_of_two_le (by omega))).toLinearEquiv

/-- In degree $`0` the comparison with the singular homology of the Klein bottle is
{name}`TauCeti.BottChainData.circleMappingTorusHomologyZeroEquiv` followed by the inverse of
{name}`TauCeti.KleinBottle.singularHomologyZeroLinearEquiv`. -/
theorem circleMappingTorusSingularHomologyEquivNegOne_zero :
    circleMappingTorusSingularHomologyEquivNegOne 0 =
      circleMappingTorusHomologyZeroEquiv ℤ (-1) ≪≫ₗ
        KleinBottle.singularHomologyZeroLinearEquiv.symm :=
  (rfl)

/-- *The degree-one comparison in coordinates.* If a class of $`H_1` of the Klein bottle model has
coefficient $`a` on the edge of $`C_0` and coefficient $`b \bmod 2` on the vertex of $`C_1`
({name}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquivNegOne`), then its image in
$`H_1(K; \mathbb{Z})` has coordinates $`(-a, b + a \bmod 2)` under
{name}`TauCeti.KleinBottle.singularHomologyOneLinearEquiv`. -/
theorem singularHomologyOneLinearEquiv_circleMappingTorusSingularHomologyEquivNegOne_one
    (x : (circleMappingTorusComplex ℤ (-1)).homology 1) :
    KleinBottle.singularHomologyOneLinearEquiv (circleMappingTorusSingularHomologyEquivNegOne 1 x) =
      (-(circleMappingTorusHomologyOneEquivNegOne x).1,
        (circleMappingTorusHomologyOneEquivNegOne x).2 +
          ((circleMappingTorusHomologyOneEquivNegOne x).1 : ZMod 2)) := by
  simp [circleMappingTorusSingularHomologyEquivNegOne, circleMappingTorusCoordChange,
    LinearEquiv.skewProd_apply]

attribute [local instance] finrank_real_complex_fact'

/-- *The minimum circle $`C_0` is the edge of $`C_0`.* The class of the closed orbit through $`-1`,
the minimum circle $`C_0` of the height function, traversed {lean}`d` times in the direction of
increasing $`t`, corresponds to {lean}`d` times the edge of $`C_0` in the Klein bottle model. -/
theorem circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_neg_one {d : ℕ}
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph d (-1)) :
    (circleMappingTorusSingularHomologyEquivNegOne 1).symm
        (SmoothMappingTorus.closedOrbitHomologyClass hx) =
      circleMappingTorusHomologyOneEquivNegOne.symm ((d : ℤ), 0) :=
  (LinearEquiv.symm_apply_eq _).2 <| KleinBottle.singularHomologyOneLinearEquiv.injective <|
    (KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one hx).trans (by
      rw [singularHomologyOneLinearEquiv_circleMappingTorusSingularHomologyEquivNegOne_one,
        LinearEquiv.apply_symm_apply]
      simp)

/-- *The maximum circle $`C_1` is the edge of $`C_0` plus the vertex of $`C_1`.* The class of the
closed orbit through $`1`, the maximum circle $`C_1` of the height function, traversed {lean}`d`
times in the direction of increasing $`t`, corresponds in the Klein bottle model to {lean}`d` times
the edge of $`C_0` plus {lean}`d` times the vertex of $`C_1`. So $`C_0` and $`C_1` have the same
image in $`H_1(K; \mathbb{Z})` modulo torsion, and for odd {lean}`d` they differ by the nonzero
torsion class, the vertex of $`C_1`. -/
theorem circleMappingTorusSingularHomologyEquivNegOne_symm_closedOrbitHomologyClass_one {d : ℕ}
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph d 1) :
    (circleMappingTorusSingularHomologyEquivNegOne 1).symm
        (SmoothMappingTorus.closedOrbitHomologyClass hx) =
      circleMappingTorusHomologyOneEquivNegOne.symm ((d : ℤ), (d : ZMod 2)) :=
  (LinearEquiv.symm_apply_eq _).2 <| KleinBottle.singularHomologyOneLinearEquiv.injective <|
    (KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_one hx).trans (by
      rw [singularHomologyOneLinearEquiv_circleMappingTorusSingularHomologyEquivNegOne_one,
        LinearEquiv.apply_symm_apply]
      simp [CharTwo.add_self_eq_zero])

/-- *The fibre circle is the vertex of $`C_1`.* The image of $`y \in H_1(S^1; \mathbb{Z})` under the
inclusion of the fibre $`z \mapsto [0, z]` corresponds in the Klein bottle model to $`n \bmod 2`
times the vertex of the maximum circle $`C_1`, where $`n \in \mathbb{Z}` is the class of {lean}`y`
under $`H_1(S^1; \mathbb{Z}) \cong \mathbb{Z}`. -/
theorem circleMappingTorusSingularHomologyEquivNegOne_symm_singularHomologyMap_mk_zero (y) :
    (circleMappingTorusSingularHomologyEquivNegOne 1).symm
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨KleinBottle.mk 0,
            (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩)).hom y) =
      circleMappingTorusHomologyOneEquivNegOne.symm (0,
        (((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of ℤ ℤ)
          Complex.finrank_real_complex le_rfl).hom.hom y : ZMod 2)) :=
  (LinearEquiv.symm_apply_eq _).2 <| KleinBottle.singularHomologyOneLinearEquiv.injective <|
    (KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero y).trans (by
      rw [singularHomologyOneLinearEquiv_circleMappingTorusSingularHomologyEquivNegOne_one,
        LinearEquiv.apply_symm_apply]
      simp only [neg_zero, Int.cast_zero, add_zero])

variable (R) in
/-- *For a trivial negative line, $`H_1 = R^2`*: the differential $`d_2` vanishes. This is the case
of the torus, and it shows that the summand $`\mathbb{Z}/2` of the Klein bottle comes from the
monodromy $`-1` of the negative line of $`C_1`. The class of a cycle corresponds to its coefficients
on the edge of $`C_0` and the vertex of $`C_1`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyOneEquivOne_moduleCatKerHomologyClass`).
-/
noncomputable def circleMappingTorusHomologyOneEquivOne :
    (circleMappingTorusComplex R 1).homology 1 ≃ₗ[R] R × R :=
  circleMappingTorusHomologyOneEquiv R 1 ≪≫ₗ
    (LinearEquiv.refl R R).prodCongr (Submodule.quotEquivOfEqBot _ (by simp))

/-- For a trivial negative line, the class of a cycle of total degree $`1` in $`H_1 = R^2` is the
pair of its coefficients on the edge of $`C_0` and the vertex of $`C_1`. -/
@[simp]
theorem circleMappingTorusHomologyOneEquivOne_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 1 0).hom) :
    circleMappingTorusHomologyOneEquivOne R
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeOneEquiv 1 z := by
  -- As for `u = -1`, `simp` would first rewrite `1 - ↑1` in the type of the `H₁` equivalence.
  rw [circleMappingTorusHomologyOneEquivOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyOneEquiv_moduleCatKerHomologyClass]
  simp

variable (R) in
/-- *For a trivial negative line, $`H_2 = R`*, spanned by the edge of $`C_1`: the fundamental class
of the torus. The class of a cycle corresponds to its coefficient on the edge of $`C_1`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyTwoEquivOne_moduleCatKerHomologyClass`).
-/
noncomputable def circleMappingTorusHomologyTwoEquivOne :
    (circleMappingTorusComplex R 1).homology 2 ≃ₗ[R] R :=
  circleMappingTorusHomologyTwoEquiv R 1 ≪≫ₗ LinearEquiv.ofTop _ (by simp)

/-- For a trivial negative line, the class of a cycle of total degree $`2` in $`H_2 = R` is its
coefficient on the edge of $`C_1`. -/
@[simp]
theorem circleMappingTorusHomologyTwoEquivOne_moduleCatKerHomologyClass
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 2 1).hom) :
    circleMappingTorusHomologyTwoEquivOne R
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeTwoEquiv 1 z := by
  -- As for `H₁`, `simp` would first rewrite `1 - ↑1` in the type of the `H₂` equivalence.
  rw [circleMappingTorusHomologyTwoEquivOne, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply,
    coe_circleMappingTorusHomologyTwoEquiv_moduleCatKerHomologyClass]

end BottChainData

end TauCeti
