/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Homotopy.Punctured.StarConvex
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental group of a punctured star-convex set

Let $`V` be star-convex about $`p` in a real normed space, and let
$`\operatorname{sphere}(p, r) \subseteq V` with $`r > 0`. Since the inclusion of the sphere into
$`V \setminus \{p\}` is a homotopy equivalence ({name}`StarConvex.sphereHomotopyEquiv`), it induces
an isomorphism of fundamental groups at every point $`x` of the sphere. For
$`hV : \operatorname{StarConvex}(\mathbb{R}, p, V)`, $`hr : 0 < r` and
$`hS : \operatorname{sphere}(p, r) \subseteq V`, this isomorphism is
{name}`ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv` at $`x` of
{name}`StarConvex.sphereHomotopyEquiv` applied to $`hV`, $`hr` and $`hS`. It sends a loop class to
its image under the inclusion, so every loop of $`V \setminus \{p\}` based on the sphere is
homotopic to one on the sphere.

In $`\mathbb{C}` the sphere is a circle, so the fundamental group of $`V \setminus \{p\}` is
infinite cyclic. This is the computation that identifies the fundamental group of a punctured convex
domain in the plane, such as the half-plane {lean}`{z : ℂ | z.re < 1}` punctured at $`0`, with that
of a small circle about the puncture.

## Main declarations

* {forward}`StarConvex.isSimplyConnected_sdiff_singleton` and
  {forward}`TauCeti.isSimplyConnected_ball_sdiff_singleton`: in dimension greater than two the
  sphere is simply connected, so $`V \setminus \{p\}`, and in particular a punctured ball, is simply
  connected.
* {forward}`StarConvex.fundamentalGroupMulEquivInt`: for $`V \subseteq \mathbb{C}`,
  $`\pi_1(V \setminus \{p\}, x) \simeq_{*} \mathbb{Z}` at a point $`x` of the circle
  $`\operatorname{sphere}(p, r)`.
* {forward}`Complex.sphereLoop` and {forward}`StarConvex.fundamentalGroupMulEquivInt_sphereLoop`:
  the loop going once counterclockwise around $`\operatorname{sphere}(p, r)` from $`p + r` is sent
  to the generator $`\operatorname{ofAdd}(1)`, so its class generates
  $`\pi_1(V \setminus \{p\}, p + r)`.
* {forward}`StarConvex.fundamentalGroup_map_directionFrom_bijective`: the direction map
  {name}`Complex.directionFrom`, $`z \mapsto (z - p) / \|z - p\|` to the unit circle, induces a
  bijection of fundamental groups at every point of $`V \setminus \{p\}`, on the circle or off it.
  Composed with {name}`Circle.fundamentalGroupMulEquiv`, it identifies
  $`\pi_1(V \setminus \{p\}, z)` with $`\mathbb{Z}` by the degree of the direction of a loop.
* {forward}`Complex.degree_map_directionFrom_of_eq_circleMap`: a loop of $`V \setminus \{p\}` going
  once counterclockwise around a circle about $`p` has direction of degree one.
* {forward}`StarConvex.not_simplyConnectedSpace_diff_singleton` and
  {forward}`Complex.not_simplyConnectedSpace_units`: so $`V \setminus \{p\}`, and in particular
  $`\mathbb{C}^x`, is not simply connected.
* {forward}`StarConvex.isCyclic_fundamentalGroup_diff_singleton`: consequently
  $`\pi_1(V \setminus \{p\}, z)` is cyclic at every point $`z`.
* {forward}`StarConvex.fundamentalGroup_map_directionFrom_comp_snd_bijective`: for simply connected
  $`U`, the direction of the second coordinate induces a bijection of fundamental groups at every
  point of $`U \times (V \setminus \{p\})`. For a punctured ball, composing with
  {name}`Circle.fundamentalGroupMulEquiv` identifies the fundamental group with $`\mathbb{Z}`
  ({forward}`TauCeti.fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective`).
* {forward}`TauCeti.zpowers_loopAround_eq_top`: for simply connected $`U`, the loop
  $`t \mapsto (u, p + (z - p) e^{2\pi i t})` around the puncture ({name}`Complex.loopAround`)
  generates $`\pi_1(U \times (\operatorname{ball}(p, R) \setminus \{p\}), (u, z))`.

## References

Hatcher, _Algebraic Topology_, Proposition 1.18 (homotopy equivalences induce isomorphisms on
$`\pi_1`) and Theorem 1.7 ($`\pi_1(S^1) \cong \mathbb{Z}`).
-/

public section

noncomputable section

open Metric Set

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {p : E} {r : ℝ}

/-- *A punctured star-convex set is simply connected in dimension at least three.* If {lean}`V` is
star-convex about {lean}`p` and contains {lean}`sphere p r` with $`r > 0`, and {lean}`E` has
dimension greater than two, then {lean}`V \ {p}` is simply connected, being homotopy equivalent to
that sphere. -/
theorem _root_.StarConvex.isSimplyConnected_sdiff_singleton (h : 2 < Module.rank ℝ E)
    (hV : StarConvex ℝ p V) (hr : 0 < r) (hS : sphere p r ⊆ V) :
    IsSimplyConnected (V \ {p}) :=
  have := simplyConnectedSpace_sphere h p hr.le
  (hV.sphereHomotopyEquiv hr hS).symm.simplyConnectedSpace

/-- *A punctured ball is simply connected in dimension at least three.* -/
theorem isSimplyConnected_ball_sdiff_singleton (h : 2 < Module.rank ℝ E) (p : E) (hr : 0 < r) :
    IsSimplyConnected (ball p r \ {p}) :=
  ((convex_ball p r).starConvex (mem_ball_self hr)).isSimplyConnected_sdiff_singleton h
    (half_pos hr) (sphere_subset_ball (half_lt_self hr))

end NormedSpace

section Complex

variable {V : Set ℂ} {p : ℂ} {r : ℝ}

/-- *The fundamental group of a punctured star-convex subset of $`\mathbb{C}` is infinite cyclic.*
If {lean}`V` is star-convex about {lean}`p` and contains the circle {lean}`sphere p r` with
$`r > 0`, then $`\pi_1(V \setminus \{p\}, x) \simeq_{*} \mathbb{Z}` at every point {lean}`x` of that
circle. It is the inverse of the isomorphism induced by the inclusion of the circle, followed by the
parametrization $`w \mapsto (w - p) / r` of the circle by {name}`Circle` and the computation
{name}`Circle.fundamentalGroupMulEquiv`. -/
def _root_.StarConvex.fundamentalGroupMulEquivInt (hV : StarConvex ℝ p V) (hr : 0 < r)
    (hS : sphere p r ⊆ V) (x : sphere p r) :
    FundamentalGroup ↥(V \ {p}) (hV.sphereHomotopyEquiv hr hS x) ≃* Multiplicative ℤ :=
  ((hV.sphereHomotopyEquiv hr hS).fundamentalGroupMulEquiv x).symm.trans
    ((FundamentalGroup.homeomorphMulEquiv (sphereCircleHomeomorph p hr) x).trans
      (Circle.fundamentalGroupMulEquiv _))

/-- {name}`StarConvex.fundamentalGroupMulEquivInt` factors through the circle {lean}`sphere p r`. -/
theorem _root_.StarConvex.fundamentalGroupMulEquivInt_def (hV : StarConvex ℝ p V) (hr : 0 < r)
    (hS : sphere p r ⊆ V) (x : sphere p r) :
    hV.fundamentalGroupMulEquivInt hr hS x =
      ((hV.sphereHomotopyEquiv hr hS).fundamentalGroupMulEquiv x).symm.trans
        ((FundamentalGroup.homeomorphMulEquiv (sphereCircleHomeomorph p hr) x).trans
          (Circle.fundamentalGroupMulEquiv _)) :=
  (rfl)

/-- The loop $`t \mapsto p + r \exp(2\pi i t)` going once counterclockwise around the circle
{lean}`sphere p r`, based at $`p + r`. It is the image of {name}`Circle.expLoop` under the
parametrization of the circle by {name}`Circle`. -/
def _root_.Complex.sphereLoop (p : ℂ) (hr : 0 < r) :
    Path ((sphereCircleHomeomorph p hr).symm 1) ((sphereCircleHomeomorph p hr).symm 1) :=
  Circle.expLoop.map (sphereCircleHomeomorph p hr).symm.continuous

@[simp]
theorem _root_.Complex.coe_sphereLoop_apply (p : ℂ) (hr : 0 < r) (t : unitInterval) :
    (p.sphereLoop hr t : ℂ) = circleMap p r (2 * Real.pi * t) := by
  simp [Complex.sphereLoop, circleMap, mul_comm]

/-- *The counterclockwise circle generates the fundamental group of a punctured star-convex set.*
Under {name}`StarConvex.fundamentalGroupMulEquivInt`, the class in {lean}`V \ {p}` of the loop going
once counterclockwise around {lean}`sphere p r` is $`\operatorname{ofAdd}(1)`. -/
theorem _root_.StarConvex.fundamentalGroupMulEquivInt_sphereLoop (hV : StarConvex ℝ p V)
    (hr : 0 < r) (hS : sphere p r ⊆ V) :
    hV.fundamentalGroupMulEquivInt hr hS _
      (FundamentalGroup.map (hV.sphereHomotopyEquiv hr hS).toFun _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.sphereLoop hr)))) =
      Multiplicative.ofAdd 1 := by
  simp only [StarConvex.fundamentalGroupMulEquivInt_def, MulEquiv.trans_apply,
    ← ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_apply, MulEquiv.symm_apply_apply]
  rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl,
    FundamentalGroup.map_fromPath]
  -- The homeomorphism and its underlying continuous map give the same base point.
  refine (Circle.fundamentalGroupMulEquiv_fromPath _).trans (congrArg Multiplicative.ofAdd ?_)
  refine (Circle.degree_congr _ Circle.expLoop ?_).trans Circle.degree_expLoop
  -- By definition `sphereLoop` maps `expLoop` by the inverse homeomorphism.
  exact fun t ↦ (sphereCircleHomeomorph p hr).apply_symm_apply (Circle.expLoop t)

/-- A punctured star-convex subset of $`\mathbb{C}` containing a circle about the puncture is not
simply connected. -/
theorem _root_.StarConvex.not_simplyConnectedSpace_diff_singleton (hV : StarConvex ℝ p V)
    (hr : 0 < r) (hS : sphere p r ⊆ V) : ¬ SimplyConnectedSpace ↥(V \ {p}) :=
  let x : sphere p r := (sphereCircleHomeomorph p hr).symm 1
  haveI := (hV.fundamentalGroupMulEquivInt hr hS x).toEquiv.nontrivial
  not_simplyConnectedSpace_of_nontrivial_fundamentalGroup (hV.sphereHomotopyEquiv hr hS x)

/-- *The punctured complex plane is not simply connected*, in its guise as the unit group
$`\mathbb{C}^x`. -/
theorem _root_.Complex.not_simplyConnectedSpace_units : ¬ SimplyConnectedSpace ℂˣ := fun _ ↦
  -- `{z : ℂ // z ≠ 0}`, the codomain of `unitsHomeomorphNeZero`, is the subtype of `{0}ᶜ`.
  let e : ℂˣ ≃ₜ ↥((univ : Set ℂ) \ {0}) :=
    unitsHomeomorphNeZero.trans (Homeomorph.setCongr (compl_eq_univ_sdiff ({0} : Set ℂ)))
  (starConvex_univ 0).not_simplyConnectedSpace_diff_singleton one_pos (subset_univ _)
    e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- *The direction map of a punctured star-convex set is bijective on fundamental groups.* If
{lean}`V` is star-convex about {lean}`p` and contains a circle about {lean}`p`, then
$`z \mapsto (z - p) / \|z - p\|` induces a bijection
$`\pi_1(V \setminus \{p\}, z) \to \pi_1(\operatorname{Circle}, (z - p) / \|z - p\|)` at every point
{lean}`z`, not only on the circle. It is the forward map of the homotopy equivalence
{name}`StarConvex.sphereHomotopyEquiv`, inverted and followed by the parametrization of the circle
by {name}`Circle`. -/
theorem _root_.StarConvex.fundamentalGroup_map_directionFrom_bijective (hV : StarConvex ℝ p V)
    (hr : 0 < r) (hS : sphere p r ⊆ V) (z : ↥(V \ {p})) :
    Function.Bijective (FundamentalGroup.map (p.directionFrom V) z) := by
  have h : ((hV.sphereHomotopyEquiv hr hS).symm.trans
      (sphereCircleHomeomorph p hr).toHomotopyEquiv).toFun = p.directionFrom V := by
    ext z
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp
    field_simp
  rw [← h]
  exact ContinuousMap.HomotopyEquiv.fundamentalGroup_map_bijective _ z

/-- *The fundamental group of a punctured star-convex subset of $`\mathbb{C}` is cyclic* at every
point, on the circle about the puncture or off it, since the direction map embeds it in
$`\pi_1(\operatorname{Circle})`. -/
theorem _root_.StarConvex.isCyclic_fundamentalGroup_diff_singleton (hV : StarConvex ℝ p V)
    (hr : 0 < r) (hS : sphere p r ⊆ V) (z : ↥(V \ {p})) :
    IsCyclic (FundamentalGroup ↥(V \ {p}) z) :=
  have : IsCyclic (FundamentalGroup Circle (p.directionFrom V z)) :=
    isCyclic_of_injective (Circle.fundamentalGroupMulEquiv _).toMonoidHom
      (Circle.fundamentalGroupMulEquiv _).injective
  isCyclic_of_injective _ (hV.fundamentalGroup_map_directionFrom_bijective hr hS z).injective

/-- *A circle about {lean}`p` has winding number one around {lean}`p`.* A loop {lean}`ℓ` of
{lean}`V \ {p}` tracing $`s \mapsto p + r e^{i(\varphi + 2\pi s)}`
($`\operatorname{circleMap}(p, r, \varphi + 2\pi s)`), once counterclockwise around the circle of
radius $`|r|` about {lean}`p`, has direction {lean}`Complex.directionFrom p` of degree one. The
radius is not zero, since the loop avoids {lean}`p`. -/
theorem _root_.Complex.degree_map_directionFrom_of_eq_circleMap {φ : ℝ} {x₀ : ↥(V \ {p})}
    (ℓ : Path x₀ x₀) (hℓ : ∀ s : unitInterval, (ℓ s : ℂ) = circleMap p r (φ + 2 * Real.pi * s)) :
    Circle.degree (ℓ.map (p.directionFrom V).continuous) = 1 := by
  -- The radius is not zero, since `p` is not on the loop.
  have hr : r ≠ 0 := by
    rintro rfl
    exact (ℓ 0).property.2 ((hℓ 0).trans (congrFun (circleMap_zero_radius p) _))
  -- The unit complex number `r / |r|` is `e^{iψ}`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, (r : ℂ) / ‖(r : ℂ)‖ = Complex.exp (ψ * Complex.I) := by
    rcases hr.lt_or_gt with h | h
    · refine ⟨Real.pi, ?_⟩
      rw [Complex.exp_pi_mul_I, Complex.norm_real, Real.norm_of_nonpos h.le, Complex.ofReal_neg,
        div_neg, div_self (Complex.ofReal_ne_zero.2 hr)]
    · refine ⟨0, ?_⟩
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.norm_real,
        Real.norm_of_nonneg h.le, div_self (Complex.ofReal_ne_zero.2 hr)]
  refine Circle.degree_eq_of_sub_eq _ (θ := fun s ↦ ψ + (φ + 2 * Real.pi * s)) (by fun_prop)
    (fun s ↦ ?_) (by simp)
  apply Circle.ext
  rw [Path.map_coe, Function.comp_apply, Complex.coe_directionFrom_apply, hℓ, circleMap,
    add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_div_right_comm, hψ,
    ← Complex.exp_add, Circle.coe_exp]
  push_cast
  ring_nf

end Complex

section Product

variable {U : Type*} [TopologicalSpace U] [SimplyConnectedSpace U] {V : Set ℂ} {p : ℂ} {r R : ℝ}

/-- *Loops in a simply connected space times a punctured star-convex set are detected by the
direction of their second coordinate.* If {lean}`U` is simply connected and {lean}`V` is star-convex
about {lean}`p` and contains a circle about {lean}`p`, then $`(u, z) \mapsto (z - p) / \|z - p\|`
induces a bijection of fundamental groups at every point of $`U \times (V \setminus \{p\})`. -/
theorem _root_.StarConvex.fundamentalGroup_map_directionFrom_comp_snd_bijective
    (hV : StarConvex ℝ p V) (hr : 0 < r) (hS : sphere p r ⊆ V) (a : U × ↥(V \ {p})) :
    Function.Bijective
      (FundamentalGroup.map ((p.directionFrom V).comp ContinuousMap.snd) a) := by
  obtain ⟨u, z⟩ := a
  have : Unique (FundamentalGroup U u) := uniqueOfSubsingleton 1
  -- the first factor of `π₁(U × (V \ {p})) ≃* π₁(U) × π₁(V \ {p})` is trivial
  have hsnd : Function.Bijective
      (FundamentalGroup.map (ContinuousMap.snd : C(U × ↥(V \ {p}), _)) (u, z)) := by
    have h := (Equiv.uniqueProd _ _).bijective.comp (FundamentalGroup.prodMulEquiv u z).bijective
    simp only [Function.comp_def, FundamentalGroup.prodMulEquiv_apply] at h
    exact h
  have hcomp : ⇑(FundamentalGroup.map ((p.directionFrom V).comp ContinuousMap.snd) (u, z)) =
      FundamentalGroup.map (p.directionFrom V) z ∘ FundamentalGroup.map ContinuousMap.snd (u, z) :=
    funext fun γ => CategoryTheory.End.ext (FundamentalGroupoid.map_comp_map _ _ γ.asHom)
  rw [hcomp]
  exact (hV.fundamentalGroup_map_directionFrom_bijective hr hS z).comp hsnd

/-- *The degree of the direction identifies
$`\pi_1(U \times (\operatorname{ball}(p, R) \setminus \{p\}))` with $`\mathbb{Z}`.* For simply
connected {lean}`U`, the direction of the second coordinate followed by
{name}`Circle.fundamentalGroupMulEquiv` is a bijective homomorphism from
$`\pi_1(U \times (\operatorname{ball}(p, R) \setminus \{p\}), a)` to {lean}`Multiplicative ℤ`, at
every base point {lean}`a`. -/
theorem fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective
    (a : U × ↥(ball p R \ {p})) :
    Function.Bijective ((Circle.fundamentalGroupMulEquiv _).toMonoidHom.comp
      (FundamentalGroup.map ((p.directionFrom (ball p R)).comp ContinuousMap.snd) a)) := by
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_iff_norm.1 a.2.property.1)
  exact (Circle.fundamentalGroupMulEquiv _).bijective.comp
    (((convex_ball p R).starConvex
      (mem_ball_self hR)).fundamentalGroup_map_directionFrom_comp_snd_bijective (half_pos hR)
      (sphere_subset_ball (half_lt_self hR)) a)

/-- *The fundamental group of a simply connected space times a punctured disc is generated by the
loop around the puncture.* For simply connected {lean}`U`, the class of
$`t \mapsto (u, p + (z - p) e^{2\pi i t})` generates
$`\pi_1(U \times (\operatorname{ball}(p, R) \setminus \{p\}), (u, z))`. Its direction has degree
one, and the degree of the direction identifies the group with $`\mathbb{Z}`
({name}`TauCeti.fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective`). -/
@[simp]
theorem zpowers_loopAround_eq_top (u : U) (z : ↥(ball p R \ {p})) :
    Subgroup.zpowers (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((Path.refl u).prod (p.loopAround z)))) = ⊤ := by
  let d := (p.directionFrom (ball p R)).comp (ContinuousMap.snd : C(U × ↥(ball p R \ {p}), _))
  -- the degree of the direction, a bijective homomorphism to `ℤ`
  let W := (Circle.fundamentalGroupMulEquiv _).toMonoidHom.comp (FundamentalGroup.map d (u, z))
  have hW : Function.Bijective W :=
    fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective (u, z)
  set γ := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((Path.refl u).prod (p.loopAround z)))
  have hγ : W γ = Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupMulEquiv_fromPath _).trans (congrArg _ ?_)
    refine Circle.degree_eq_of_sub_eq _
      (θ := fun t => Complex.arg (p.directionFrom (ball p R) z) + 2 * Real.pi * t)
      (by fun_prop) (fun t => ?_) (by simp)
    ext
    rw [Circle.exp_add, Circle.coe_mul, Circle.exp_arg]
    simp [d, Complex.norm_exp, div_mul_eq_mul_div]
  exact (MulEquiv.ofBijective W hW).zpowers_eq_top_of_apply_eq_ofAdd_one hγ

end Product

end TauCeti
