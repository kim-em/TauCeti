/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Generator
public import TauCeti.Order.Circular.CyclicSucc
import scripts.DocRoles

set_option doc.verso true

/-!
# The intersection data of two systems of circles

A pointed Heegaard diagram is drawn by two systems of attaching circles
$`\alpha_1, \ldots, \alpha_n` and $`\beta_1, \ldots, \beta_n` on a surface $`\Sigma`: the circles of
each system are pairwise disjoint, and each $`\alpha_i` meets each $`\beta_j` in finitely many
points. This file extracts from such a drawing the incidence data that the combinatorial Heegaard
Floer complexes are built on:

* the intersection points, each labelled by the $`\alpha`-circle and the $`\beta`-circle through it,
  which is a {name}`TauCeti.HeegaardIntersectionSystem`
  ({forward}`TauCeti.HeegaardCurveSystem.toHeegaardIntersectionSystem`);
* the successor maps along the circles, sending an intersection point to the next intersection point
  along its oriented $`\alpha`-circle or $`\beta`-circle
  ({forward}`TauCeti.HeegaardCurveSystem.alphaNext` and
  {forward}`TauCeti.HeegaardCurveSystem.betaNext`). The intersection points on each circle form a
  single cycle of its successor map, as the fields
  {forward (full := TauCeti.HeegaardCurveSystem.alphaNext_isCycleOn)}`alphaNext_isCycleOn` and
  {forward (full := TauCeti.HeegaardCurveSystem.betaNext_isCycleOn)}`betaNext_isCycleOn` of a
  {name (scope := "TauCeti.LowDimTopology.Heegaard.Domain")}`TauCeti.HeegaardRegionSystem` require;
* the generator bijection: the generators of the intersection data, which choose one intersection
  point on each circle, correspond to the points of $`T_{\alpha} \cap T_{\beta}`, where
  $`T_{\alpha} = \alpha_1 \times \cdots \times \alpha_n` and
  $`T_{\beta} = \beta_1 \times \cdots \times \beta_n` are the tori in the symmetric power
  $`\operatorname{Sym}^n(\Sigma)` ({forward}`TauCeti.HeegaardCurveSystem.generatorEquiv`). So the
  number of generators is the permanent of the matrix of intersection numbers
  $`\#(\alpha_i \cap \beta_j)` ({forward}`TauCeti.HeegaardCurveSystem.card_generator`).

Each circle is given by an injective parametrization $`C \to X` by a type $`C`. For the successor
maps $`C` carries a circular order, which orients the circles; the case to keep in mind is the
circle $`C = \operatorname{AddCircle}(p)` read in the positive direction, which for $`0 < p` carries
Mathlib's circular order
{name (scope := "Mathlib.Algebra.Order.ToIntervalMod")}`QuotientAddGroup.circularOrder`. The next
intersection point after $`\alpha_i(\theta)` is $`\alpha_i(\theta')`, where $`\theta'` is the cyclic
successor of $`\theta` among the parameters of the intersection points on $`\alpha_i`
({name}`Set.cyclicSucc`). The extraction uses no topology: continuity of the circles and
transversality of the intersections play no role in it. The tori $`T_{\alpha}` and $`T_{\beta}`
appear as the sets {name}`Sym.pi` of unordered tuples with one point on each circle, which are the
images of the parametrizations
$`(\theta_1, \ldots, \theta_n) \mapsto \{\alpha_1(\theta_1), \ldots, \alpha_n(\theta_n)\}`
({name}`Sym.range_ofFn_map`).

The material for one system of circles, the circle through a point, its parameter and the successor
among finitely many marked points, is {forward}`TauCeti.CircleSystem`.

The region labels of a
{name (scope := "TauCeti.LowDimTopology.Heegaard.Domain")}`TauCeti.HeegaardRegionSystem`, the
complementary regions on the two sides of each arc, depend on the surface and its orientation and
are not extracted here.

## Main definitions

* {forward}`TauCeti.CircleSystem`: $`n` pairwise disjoint injectively parametrized circles.
* {forward}`TauCeti.CircleSystem.next`: the successor along the circles among finitely many marked
  points.
* {forward}`TauCeti.HeegaardCurveSystem`: two systems of circles meeting in finitely many points.
* {forward}`TauCeti.HeegaardCurveSystem.toHeegaardIntersectionSystem`: their labelled intersection
  points.
* {forward}`TauCeti.HeegaardCurveSystem.alphaNext` and
  {forward}`TauCeti.HeegaardCurveSystem.betaNext`: the successors along the circles.
* {forward}`TauCeti.HeegaardCurveSystem.generatorEquiv`: the generators are the points of
  $`T_{\alpha} \cap T_{\beta}`.

## Main results

* {forward}`TauCeti.CircleSystem.isCycleOn_next` and
  {forward}`TauCeti.CircleSystem.coe_next_curve_eq_curve_iff`: the successor runs once through the
  marked points of each circle, and is the next marked point.
* {forward}`TauCeti.CircleSystem.coe_next_symm_curve_eq_curve_iff`: its inverse is the previous
  marked point.
* {forward}`TauCeti.HeegaardCurveSystem.alphaNext_isCycleOn` and
  {forward}`TauCeti.HeegaardCurveSystem.betaNext_isCycleOn`: the cycle conditions of a Heegaard
  region system.
* {forward}`TauCeti.HeegaardCurveSystem.card_generator`: the number of generators is the permanent
  of the matrix of intersection numbers.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (Heegaard diagrams, and the
  generators as the points of $`T_{\alpha} \cap T_{\beta}`).
-/

public section

open Set

namespace TauCeti

universe u v

/-- A system of {lean}`n` pairwise disjoint circles in a type {lean}`X`, each parametrized
injectively by a type {lean}`C`, such as the circle $`\operatorname{AddCircle}(p)`. -/
structure CircleSystem (n : ℕ) (C : Type u) (X : Type v) where
  /-- The parametrization of the $`i`-th circle. -/
  curve : Fin n → C → X
  /-- Each circle is parametrized injectively. -/
  curve_injective (i : Fin n) : Function.Injective (curve i)
  /-- Distinct circles are disjoint. -/
  pairwise_disjoint_range : Pairwise (Function.onFun Disjoint fun i => range (curve i))

namespace CircleSystem

variable {n : ℕ} {C : Type u} {X : Type v} (S : CircleSystem n C X)

/-- The points lying on one of the circles. -/
def support : Set X :=
  ⋃ i, range (S.curve i)

/-- A point lies in the support exactly when it lies on one of the circles. -/
@[simp]
theorem mem_support {x : X} : x ∈ S.support ↔ ∃ i, x ∈ range (S.curve i) :=
  mem_iUnion

/-- The points of the circles lie in the support. -/
theorem curve_mem_support (i : Fin n) (θ : C) : S.curve i θ ∈ S.support :=
  S.mem_support.2 ⟨i, θ, rfl⟩

/-- Every point of the support lies on one of the circles. -/
theorem exists_curve_eq (x : S.support) : ∃ i θ, S.curve i θ = x := by
  obtain ⟨i, θ, h⟩ := S.mem_support.1 x.property
  exact ⟨i, θ, h⟩

/-- The circle through a point of the support. -/
noncomputable def index (x : S.support) : Fin n :=
  (S.exists_curve_eq x).choose

/-- The parameter of a point of the support on the circle through it. -/
noncomputable def param (x : S.support) : C :=
  (S.exists_curve_eq x).choose_spec.choose

@[simp]
theorem curve_index_param (x : S.support) : S.curve (S.index x) (S.param x) = x :=
  (S.exists_curve_eq x).choose_spec.choose_spec

/-- A point of the support lies on the {lean}`i`-th circle exactly when its index is {lean}`i`. -/
theorem index_eq_iff {x : S.support} {i : Fin n} :
    S.index x = i ↔ (x : X) ∈ range (S.curve i) := by
  refine ⟨fun h => ⟨S.param x, h ▸ S.curve_index_param x⟩, fun hx => ?_⟩
  by_contra hne
  exact disjoint_left.1 (S.pairwise_disjoint_range hne) ⟨S.param x, S.curve_index_param x⟩ hx

@[simp]
theorem index_curve (i : Fin n) (θ : C) (h : S.curve i θ ∈ S.support) :
    S.index ⟨S.curve i θ, h⟩ = i :=
  S.index_eq_iff.2 ⟨θ, rfl⟩

@[simp]
theorem param_curve (i : Fin n) (θ : C) (h : S.curve i θ ∈ S.support) :
    S.param ⟨S.curve i θ, h⟩ = θ := by
  apply S.curve_injective i
  simpa only [S.index_curve] using S.curve_index_param ⟨S.curve i θ, h⟩

/-! ### Marked points on the circles -/

variable {P : Set X}

/-- The parameters on the {lean}`i`-th circle of the points of a set {lean}`P`. -/
def markedParams (P : Set X) (i : Fin n) : Set C :=
  S.curve i ⁻¹' P

@[simp]
theorem mem_markedParams {i : Fin n} {θ : C} : θ ∈ S.markedParams P i ↔ S.curve i θ ∈ P :=
  Iff.rfl

instance [Finite P] (i : Fin n) : Finite (S.markedParams P i) :=
  ((toFinite P).preimage (S.curve_injective i).injOn).to_subtype

/-- The points of a set {lean}`P` lying on the circles are the pairs of a circle and the parameter
of a point of {lean}`P` on it. -/
noncomputable def markedEquiv (hP : P ⊆ S.support) : P ≃ Σ i, S.markedParams P i where
  toFun x := ⟨S.index ⟨x, hP x.property⟩, S.param ⟨x, hP x.property⟩, by
    simp only [markedParams, mem_preimage, curve_index_param, Subtype.coe_prop]⟩
  invFun y := ⟨S.curve y.1 y.2, y.2.property⟩
  left_inv x := Subtype.ext (S.curve_index_param _)
  right_inv y := Sigma.subtype_ext (S.index_curve _ _ _) (S.param_curve _ _ _)

/-- The marked point with parameter {lean}`θ` on the {lean}`i`-th circle corresponds to the pair
$`(i, \theta)`. -/
@[simp]
theorem markedEquiv_curve (hP : P ⊆ S.support) {i : Fin n} {θ : C} (h : S.curve i θ ∈ P) :
    S.markedEquiv hP ⟨S.curve i θ, h⟩ = ⟨i, θ, S.mem_markedParams.2 h⟩ :=
  Sigma.subtype_ext (S.index_curve _ _ _) (S.param_curve _ _ _)

/-- The point corresponding to a pair $`(i, \theta)` is the point with parameter $`\theta` on the
$`i`-th circle. -/
@[simp]
theorem markedEquiv_symm_apply (hP : P ⊆ S.support) (y : Σ i, S.markedParams P i) :
    (S.markedEquiv hP).symm y = ⟨S.curve y.1 y.2, S.mem_markedParams.1 y.2.property⟩ :=
  Subtype.ext rfl

variable [CircularOrder C] [Finite P]

/-- The *successor along the circles* among finitely many marked points {lean}`P`: a point of
{lean}`P` on the $`i`-th circle goes to the next point of {lean}`P` along that circle, in the
direction of the circular order of the parameters. -/
noncomputable def next (hP : P ⊆ S.support) : Equiv.Perm P :=
  (S.markedEquiv hP).symm.permCongr
    (Equiv.sigmaCongrRight fun i => (S.markedParams P i).cyclicSucc)

/-- The successor of the marked point with parameter {lean}`θ` on the {lean}`i`-th circle is the
marked point whose parameter is the cyclic successor of {lean}`θ` among the marked parameters on
that circle. -/
@[simp]
theorem coe_next_curve (hP : P ⊆ S.support) {i : Fin n} {θ : C} (h : S.curve i θ ∈ P) :
    (S.next hP ⟨S.curve i θ, h⟩ : X) =
      S.curve i ((S.markedParams P i).cyclicSucc ⟨θ, S.mem_markedParams.2 h⟩) := by
  simp only [next, Equiv.permCongr_apply, Equiv.symm_symm, S.markedEquiv_curve hP h,
    Equiv.sigmaCongrRight_apply, markedEquiv_symm_apply]

/-- The predecessor of the marked point with parameter {lean}`θ` on the {lean}`i`-th circle is the
marked point whose parameter is the cyclic predecessor of {lean}`θ` among the marked parameters on
that circle.
-/
@[simp]
theorem coe_next_symm_curve (hP : P ⊆ S.support) {i : Fin n} {θ : C} (h : S.curve i θ ∈ P) :
    ((S.next hP).symm ⟨S.curve i θ, h⟩ : X) =
      S.curve i ((S.markedParams P i).cyclicSucc.symm ⟨θ, S.mem_markedParams.2 h⟩) := by
  set y := (S.markedParams P i).cyclicSucc.symm ⟨θ, S.mem_markedParams.2 h⟩
  have hy : S.next hP ⟨S.curve i y, S.mem_markedParams.1 y.property⟩ = ⟨S.curve i θ, h⟩ :=
    Subtype.ext (by rw [coe_next_curve, Equiv.apply_symm_apply])
  rw [← hy, Equiv.symm_apply_apply]

/-- The {lean}`k`-th iterate of the successor moves the parameter by the {lean}`k`-th iterate of the
cyclic successor. -/
theorem coe_next_pow_curve (hP : P ⊆ S.support) {i : Fin n} {θ : C} (h : S.curve i θ ∈ P)
    (k : ℕ) :
    ((S.next hP ^ k) ⟨S.curve i θ, h⟩ : X) =
      S.curve i (((S.markedParams P i).cyclicSucc ^ k) ⟨θ, S.mem_markedParams.2 h⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (S.next hP ^ k) ⟨S.curve i θ, h⟩ =
        ⟨S.curve i (((S.markedParams P i).cyclicSucc ^ k) ⟨θ, S.mem_markedParams.2 h⟩),
          S.mem_markedParams.1
            (((S.markedParams P i).cyclicSucc ^ k) ⟨θ, S.mem_markedParams.2 h⟩).property⟩ :=
      Subtype.ext ih
    rw [pow_succ', Equiv.Perm.mul_apply, hk, coe_next_curve, pow_succ', Equiv.Perm.mul_apply]

/-- *The successor is the next marked point.* The successor of the marked point with parameter
{lean}`θ` on the {lean}`i`-th circle is the point with parameter {lean}`φ` exactly when that point
is marked, no marked point of the circle lies strictly between {lean}`θ` and {lean}`φ`, and
$`\varphi \ne \theta` unless the circle carries at most one marked point. -/
theorem coe_next_curve_eq_curve_iff (hP : P ⊆ S.support) {i : Fin n} {θ φ : C}
    (h : S.curve i θ ∈ P) :
    (S.next hP ⟨S.curve i θ, h⟩ : X) = S.curve i φ ↔
      S.curve i φ ∈ P ∧ (φ = θ → (S.markedParams P i).Subsingleton) ∧
        ∀ ψ, S.curve i ψ ∈ P → ¬sbtw θ ψ φ := by
  rw [coe_next_curve, (S.curve_injective i).eq_iff]
  constructor
  · rintro rfl
    have hs := cyclicSucc_eq_iff.1
      (rfl : (S.markedParams P i).cyclicSucc ⟨θ, S.mem_markedParams.2 h⟩ = _)
    exact ⟨((S.markedParams P i).cyclicSucc ⟨θ, S.mem_markedParams.2 h⟩).property,
      fun hφ => hs.1 (Subtype.ext hφ), fun ψ hψ => hs.2 ψ hψ⟩
  · rintro ⟨hφ, hφθ, hb⟩
    exact congrArg Subtype.val ((cyclicSucc_eq_iff (y := ⟨φ, hφ⟩)).2
      ⟨fun e => hφθ (congrArg Subtype.val e), fun ψ hψ => hb ψ hψ⟩)

/-- *The predecessor is the previous marked point.* The predecessor of the marked point with
parameter {lean}`θ` on the {lean}`i`-th circle is the point with parameter {lean}`φ` exactly when
that point is marked, no marked point of the circle lies strictly between {lean}`φ` and {lean}`θ`,
and $`\varphi \ne \theta` unless the circle carries at most one marked point. -/
theorem coe_next_symm_curve_eq_curve_iff (hP : P ⊆ S.support) {i : Fin n} {θ φ : C}
    (h : S.curve i θ ∈ P) :
    ((S.next hP).symm ⟨S.curve i θ, h⟩ : X) = S.curve i φ ↔
      S.curve i φ ∈ P ∧ (φ = θ → (S.markedParams P i).Subsingleton) ∧
        ∀ ψ, S.curve i ψ ∈ P → ¬sbtw φ ψ θ := by
  rw [coe_next_symm_curve, (S.curve_injective i).eq_iff]
  constructor
  · rintro rfl
    have hs := cyclicSucc_symm_eq_iff.1
      (rfl : (S.markedParams P i).cyclicSucc.symm ⟨θ, S.mem_markedParams.2 h⟩ = _)
    exact ⟨((S.markedParams P i).cyclicSucc.symm ⟨θ, S.mem_markedParams.2 h⟩).property,
      fun hφ => hs.1 (Subtype.ext hφ), fun ψ hψ => hs.2 ψ hψ⟩
  · rintro ⟨hφ, hφθ, hb⟩
    exact congrArg Subtype.val ((cyclicSucc_symm_eq_iff (y := ⟨φ, hφ⟩)).2
      ⟨fun e => hφθ (congrArg Subtype.val e), fun ψ hψ => hb ψ hψ⟩)

/-- The successor of a marked point stays on its circle. -/
theorem index_next (hP : P ⊆ S.support) (x : P) :
    S.index ⟨S.next hP x, hP (S.next hP x).property⟩ = S.index ⟨x, hP x.property⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, θ, rfl⟩ := S.exists_curve_eq ⟨x, hP hx⟩
  rw [S.index_curve, S.index_eq_iff]
  exact ⟨_, (S.coe_next_curve hP hx).symm⟩

/-- *The marked points on each circle form a single cycle of the successor.* -/
theorem isCycleOn_next (hP : P ⊆ S.support) (i : Fin n) :
    (S.next hP).IsCycleOn {x | S.index ⟨x, hP x.property⟩ = i} := by
  have hmaps : MapsTo (S.next hP) {x | S.index ⟨x, hP x.property⟩ = i}
      {x | S.index ⟨x, hP x.property⟩ = i} := fun x hx =>
    (S.index_next hP x).trans hx
  refine ⟨((toFinite _).injOn_iff_bijOn_of_mapsTo hmaps).1 (S.next hP).injective.injOn,
    fun x hx y hy => ?_⟩
  obtain ⟨θ, hθ⟩ := S.index_eq_iff.1 hx
  obtain ⟨φ, hφ⟩ := S.index_eq_iff.1 hy
  obtain ⟨x, hxP⟩ := x
  obtain ⟨y, hyP⟩ := y
  subst hθ hφ
  obtain ⟨k, hk⟩ := exists_pow_cyclicSucc_apply_eq (s := S.markedParams P i) ⟨θ, hxP⟩ ⟨φ, hyP⟩
  refine ⟨k, Subtype.ext ?_⟩
  rw [zpow_natCast, S.coe_next_pow_curve hP hxP k, hk]

end CircleSystem

/-- Two systems of {lean}`n` circles in a type {lean}`X`, the $`\alpha`-circles and the
$`\beta`-circles, parametrized injectively by a type {lean}`C`, such that each $`\alpha`-circle
meets each $`\beta`-circle in finitely many points: the attaching circles of a Heegaard diagram on a
surface {lean}`X`, with {lean}`C` the circle $`\operatorname{AddCircle}(p)`. -/
structure HeegaardCurveSystem (n : ℕ) (C : Type u) (X : Type v) where
  /-- The $`\alpha`-circles. -/
  alpha : CircleSystem n C X
  /-- The $`\beta`-circles. -/
  beta : CircleSystem n C X
  /-- Each $`\alpha`-circle meets each $`\beta`-circle in finitely many points. -/
  finite_inter (i j : Fin n) : (range (alpha.curve i) ∩ range (beta.curve j)).Finite

namespace HeegaardCurveSystem

variable {n : ℕ} {C : Type u} {X : Type v} (D : HeegaardCurveSystem n C X)

/-- The intersection points of the $`\alpha`-circles with the $`\beta`-circles. -/
def intersectionPoints : Set X :=
  D.alpha.support ∩ D.beta.support

/-- A point is an intersection point exactly when it lies on an $`\alpha`-circle and on a
$`\beta`-circle. -/
@[simp]
theorem mem_intersectionPoints {x : X} :
    x ∈ D.intersectionPoints ↔ x ∈ D.alpha.support ∧ x ∈ D.beta.support :=
  Iff.rfl

/-- A point is an intersection point exactly when it lies on some $`\alpha`-circle $`\alpha_i` and
some $`\beta`-circle $`\beta_j`. -/
theorem mem_intersectionPoints_iff_exists {x : X} :
    x ∈ D.intersectionPoints ↔
      ∃ i j, x ∈ range (D.alpha.curve i) ∩ range (D.beta.curve j) := by
  simp only [mem_intersectionPoints, CircleSystem.mem_support, mem_inter_iff]
  exact ⟨fun ⟨⟨i, hi⟩, j, hj⟩ => ⟨i, j, hi, hj⟩, fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, j, hj⟩⟩

theorem intersectionPoints_eq_iUnion :
    D.intersectionPoints = ⋃ i, ⋃ j, range (D.alpha.curve i) ∩ range (D.beta.curve j) := by
  simp only [intersectionPoints, CircleSystem.support, iUnion_inter, inter_iUnion]
  exact iUnion_comm _

theorem finite_intersectionPoints : D.intersectionPoints.Finite := by
  rw [intersectionPoints_eq_iUnion]
  exact finite_iUnion fun i => finite_iUnion fun j => D.finite_inter i j

instance : Finite D.intersectionPoints :=
  D.finite_intersectionPoints.to_subtype

/-- The intersection points of the two systems of circles, each labelled by the $`\alpha`-circle and
the $`\beta`-circle through it. -/
noncomputable def toHeegaardIntersectionSystem :
    HeegaardIntersectionSystem n D.intersectionPoints where
  pointFintype := Fintype.ofFinite _
  alpha x := D.alpha.index ⟨x, x.property.1⟩
  beta x := D.beta.index ⟨x, x.property.2⟩

/-- An intersection point has $`\alpha`-label {lean}`i` exactly when it lies on the {lean}`i`-th
$`\alpha`-circle. -/
theorem toHeegaardIntersectionSystem_alpha_eq_iff {x : D.intersectionPoints} {i : Fin n} :
    D.toHeegaardIntersectionSystem.alpha x = i ↔ (x : X) ∈ range (D.alpha.curve i) :=
  D.alpha.index_eq_iff

/-- An intersection point has $`\beta`-label {lean}`j` exactly when it lies on the {lean}`j`-th
$`\beta`-circle. -/
theorem toHeegaardIntersectionSystem_beta_eq_iff {x : D.intersectionPoints} {j : Fin n} :
    D.toHeegaardIntersectionSystem.beta x = j ↔ (x : X) ∈ range (D.beta.curve j) :=
  D.beta.index_eq_iff

/-- The intersection point with parameter {lean}`θ` on the {lean}`i`-th $`\alpha`-circle has
$`\alpha`-label {lean}`i`. -/
@[simp]
theorem toHeegaardIntersectionSystem_alpha_curve {i : Fin n} {θ : C}
    (h : D.alpha.curve i θ ∈ D.intersectionPoints) :
    D.toHeegaardIntersectionSystem.alpha ⟨D.alpha.curve i θ, h⟩ = i :=
  D.toHeegaardIntersectionSystem_alpha_eq_iff.2 ⟨θ, rfl⟩

/-- The intersection point with parameter {lean}`θ` on the {lean}`j`-th $`\beta`-circle has
$`\beta`-label {lean}`j`. -/
@[simp]
theorem toHeegaardIntersectionSystem_beta_curve {j : Fin n} {θ : C}
    (h : D.beta.curve j θ ∈ D.intersectionPoints) :
    D.toHeegaardIntersectionSystem.beta ⟨D.beta.curve j θ, h⟩ = j :=
  D.toHeegaardIntersectionSystem_beta_eq_iff.2 ⟨θ, rfl⟩

/-- The intersection points with given $`\alpha`- and $`\beta`-labels are the points where the two
labelled circles meet. -/
def labelFiberEquiv (i j : Fin n) :
    ↥({x | D.toHeegaardIntersectionSystem.alpha x = i} ∩
        {x | D.toHeegaardIntersectionSystem.beta x = j}) ≃
      ↥(range (D.alpha.curve i) ∩ range (D.beta.curve j)) where
  toFun x := ⟨x.val, D.toHeegaardIntersectionSystem_alpha_eq_iff.1 x.property.1,
    D.toHeegaardIntersectionSystem_beta_eq_iff.1 x.property.2⟩
  invFun x := ⟨⟨x.val, D.mem_intersectionPoints.2
      ⟨D.alpha.mem_support.2 ⟨i, x.property.1⟩, D.beta.mem_support.2 ⟨j, x.property.2⟩⟩⟩,
    D.toHeegaardIntersectionSystem_alpha_eq_iff.2 x.property.1,
    D.toHeegaardIntersectionSystem_beta_eq_iff.2 x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_labelFiberEquiv_apply (i j : Fin n)
    (x : ↥({x | D.toHeegaardIntersectionSystem.alpha x = i} ∩
      {x | D.toHeegaardIntersectionSystem.beta x = j})) :
    (D.labelFiberEquiv i j x : X) = (x : D.intersectionPoints) :=
  (rfl)

/-- *The generators are the points of $`T_{\alpha} \cap T_{\beta}`.* A generator, a matching of the
circles with one intersection point on each, corresponds to the unordered tuple of its points, which
lies on the torus $`T_{\alpha}` of unordered tuples with one point on each $`\alpha`-circle and on
the torus $`T_{\beta}`. -/
noncomputable def generatorEquiv :
    D.toHeegaardIntersectionSystem.Generator ≃
      ↥(Sym.pi (fun i => range (D.alpha.curve i)) ∩ Sym.pi fun j => range (D.beta.curve j)) :=
  (Equiv.sigmaCongrRight fun σ : Equiv.Perm (Fin n) =>
      Equiv.piCongrRight fun i => D.labelFiberEquiv i (σ i)).trans
    (Sym.piInterEquiv D.alpha.pairwise_disjoint_range D.beta.pairwise_disjoint_range)

/-- The point of $`T_{\alpha} \cap T_{\beta}` of a generator is the unordered tuple of its
intersection points. -/
@[simp]
theorem coe_generatorEquiv_apply (g : D.toHeegaardIntersectionSystem.Generator) :
    (D.generatorEquiv g : Sym X n) = Sym.ofFn fun i => (((g.2 i : D.intersectionPoints)) : X) := by
  simp [generatorEquiv]

/-- *The number of generators is the permanent of the matrix of intersection numbers*
$`\#(\alpha_i \cap \beta_j)`. -/
theorem card_generator :
    Fintype.card D.toHeegaardIntersectionSystem.Generator =
      (Matrix.of fun i j => Nat.card ↥(range (D.alpha.curve i) ∩ range (D.beta.curve j))).permanent
    := by
  rw [Fintype.card_eq_nat_card, Nat.card_congr D.generatorEquiv]
  exact Sym.natCard_pi_inter_pi D.alpha.pairwise_disjoint_range D.beta.pairwise_disjoint_range
    D.finite_inter

variable [CircularOrder C]

/-- The successor along the $`\alpha`-circles: an intersection point goes to the next intersection
point along its $`\alpha`-circle, oriented by the circular order of {lean}`C`. -/
noncomputable def alphaNext : Equiv.Perm D.intersectionPoints :=
  D.alpha.next fun _ hx => hx.1

/-- The successor along the $`\beta`-circles: an intersection point goes to the next intersection
point along its $`\beta`-circle, oriented by the circular order of {lean}`C`. -/
noncomputable def betaNext : Equiv.Perm D.intersectionPoints :=
  D.beta.next fun _ hx => hx.2

/-- The successor of the intersection point with parameter {lean}`θ` on the {lean}`i`-th
$`\alpha`-circle has as parameter the cyclic successor of {lean}`θ` among the parameters of the
intersection points on that circle. -/
@[simp]
theorem coe_alphaNext_curve {i : Fin n} {θ : C} (h : D.alpha.curve i θ ∈ D.intersectionPoints) :
    (D.alphaNext ⟨D.alpha.curve i θ, h⟩ : X) =
      D.alpha.curve i ((D.alpha.markedParams D.intersectionPoints i).cyclicSucc
        ⟨θ, D.alpha.mem_markedParams.2 h⟩) :=
  D.alpha.coe_next_curve _ h

/-- The successor of the intersection point with parameter {lean}`θ` on the {lean}`j`-th
$`\beta`-circle has as parameter the cyclic successor of {lean}`θ` among the parameters of the
intersection points on that circle. -/
@[simp]
theorem coe_betaNext_curve {j : Fin n} {θ : C} (h : D.beta.curve j θ ∈ D.intersectionPoints) :
    (D.betaNext ⟨D.beta.curve j θ, h⟩ : X) =
      D.beta.curve j ((D.beta.markedParams D.intersectionPoints j).cyclicSucc
        ⟨θ, D.beta.mem_markedParams.2 h⟩) :=
  D.beta.coe_next_curve _ h

/-- The successor along the $`\alpha`-circles is the next intersection point along the circle: no
intersection point of the circle lies strictly between a point and its successor. -/
theorem coe_alphaNext_curve_eq_curve_iff {i : Fin n} {θ φ : C}
    (h : D.alpha.curve i θ ∈ D.intersectionPoints) :
    (D.alphaNext ⟨D.alpha.curve i θ, h⟩ : X) = D.alpha.curve i φ ↔
      D.alpha.curve i φ ∈ D.intersectionPoints ∧
        (φ = θ → (D.alpha.markedParams D.intersectionPoints i).Subsingleton) ∧
          ∀ ψ, D.alpha.curve i ψ ∈ D.intersectionPoints → ¬sbtw θ ψ φ :=
  D.alpha.coe_next_curve_eq_curve_iff _ h

/-- The successor along the $`\beta`-circles is the next intersection point along the circle: no
intersection point of the circle lies strictly between a point and its successor. -/
theorem coe_betaNext_curve_eq_curve_iff {j : Fin n} {θ φ : C}
    (h : D.beta.curve j θ ∈ D.intersectionPoints) :
    (D.betaNext ⟨D.beta.curve j θ, h⟩ : X) = D.beta.curve j φ ↔
      D.beta.curve j φ ∈ D.intersectionPoints ∧
        (φ = θ → (D.beta.markedParams D.intersectionPoints j).Subsingleton) ∧
          ∀ ψ, D.beta.curve j ψ ∈ D.intersectionPoints → ¬sbtw θ ψ φ :=
  D.beta.coe_next_curve_eq_curve_iff _ h

/-- The predecessor of the intersection point with parameter {lean}`θ` on the {lean}`i`-th
$`\alpha`-circle has as parameter the cyclic predecessor of {lean}`θ` among the parameters of the
intersection points on that circle. -/
@[simp]
theorem coe_alphaNext_symm_curve {i : Fin n} {θ : C}
    (h : D.alpha.curve i θ ∈ D.intersectionPoints) :
    (D.alphaNext.symm ⟨D.alpha.curve i θ, h⟩ : X) =
      D.alpha.curve i ((D.alpha.markedParams D.intersectionPoints i).cyclicSucc.symm
        ⟨θ, D.alpha.mem_markedParams.2 h⟩) :=
  D.alpha.coe_next_symm_curve _ h

/-- The predecessor of the intersection point with parameter {lean}`θ` on the {lean}`j`-th
$`\beta`-circle has as parameter the cyclic predecessor of {lean}`θ` among the parameters of the
intersection points on that circle. -/
@[simp]
theorem coe_betaNext_symm_curve {j : Fin n} {θ : C}
    (h : D.beta.curve j θ ∈ D.intersectionPoints) :
    (D.betaNext.symm ⟨D.beta.curve j θ, h⟩ : X) =
      D.beta.curve j ((D.beta.markedParams D.intersectionPoints j).cyclicSucc.symm
        ⟨θ, D.beta.mem_markedParams.2 h⟩) :=
  D.beta.coe_next_symm_curve _ h

/-- The predecessor along the $`\alpha`-circles is the previous intersection point along the circle:
no intersection point of the circle lies strictly between a point's predecessor and the point. -/
theorem coe_alphaNext_symm_curve_eq_curve_iff {i : Fin n} {θ φ : C}
    (h : D.alpha.curve i θ ∈ D.intersectionPoints) :
    (D.alphaNext.symm ⟨D.alpha.curve i θ, h⟩ : X) = D.alpha.curve i φ ↔
      D.alpha.curve i φ ∈ D.intersectionPoints ∧
        (φ = θ → (D.alpha.markedParams D.intersectionPoints i).Subsingleton) ∧
          ∀ ψ, D.alpha.curve i ψ ∈ D.intersectionPoints → ¬sbtw φ ψ θ :=
  D.alpha.coe_next_symm_curve_eq_curve_iff _ h

/-- The predecessor along the $`\beta`-circles is the previous intersection point along the circle:
no intersection point of the circle lies strictly between a point's predecessor and the point. -/
theorem coe_betaNext_symm_curve_eq_curve_iff {j : Fin n} {θ φ : C}
    (h : D.beta.curve j θ ∈ D.intersectionPoints) :
    (D.betaNext.symm ⟨D.beta.curve j θ, h⟩ : X) = D.beta.curve j φ ↔
      D.beta.curve j φ ∈ D.intersectionPoints ∧
        (φ = θ → (D.beta.markedParams D.intersectionPoints j).Subsingleton) ∧
          ∀ ψ, D.beta.curve j ψ ∈ D.intersectionPoints → ¬sbtw φ ψ θ :=
  D.beta.coe_next_symm_curve_eq_curve_iff _ h

/-- The intersection points on each $`\alpha`-circle form a single cycle of the successor along the
$`\alpha`-circles. -/
theorem alphaNext_isCycleOn (i : Fin n) :
    D.alphaNext.IsCycleOn {x | D.toHeegaardIntersectionSystem.alpha x = i} :=
  D.alpha.isCycleOn_next _ i

/-- The intersection points on each $`\beta`-circle form a single cycle of the successor along the
$`\beta`-circles. -/
theorem betaNext_isCycleOn (j : Fin n) :
    D.betaNext.IsCycleOn {x | D.toHeegaardIntersectionSystem.beta x = j} :=
  D.beta.isCycleOn_next _ j

end HeegaardCurveSystem

end TauCeti
