/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Analysis.Complex.RootsOfUnity.Circle
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.PathComponent
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact homotopy sequence of the power maps of the circle

For $`n \ne 0` the power map $`z \mapsto z^n` of the unit circle {name}`Circle`
({forward}`Circle.powCover`) is an $`n`-fold covering ({name}`Circle.isQuotientCoveringMap_npow`),
hence a Serre fibration ({forward}`Circle.mem_serreFibrations_powCover`). Its fibre $`F` over a
point $`b` is the set of $`n`-th roots of $`b`, and the low end of its exact homotopy sequence is

$`0 = \pi_1(F) \to \pi_1(S^1, e) \to \pi_1(S^1, b) \to \pi_0(F) \to \pi_0(S^1) = \cdot`.

This file computes it. The middle map is multiplication by $`n` on $`\pi_1(S^1) \cong \mathbb{Z}`
({name}`Circle.fundamentalGroupMulEquiv_map_pow`). The fibre is discrete, so its path components are
its points, and they are the points $`e \cdot e^{2\pi i j/n}` for $`j \in \mathbb{Z}/n`, given a
point $`e` of the fibre ({forward}`Circle.powCoverFiberEquiv`). In these coordinates the boundary
map $`\pi_1(S^1, b) \to \pi_0(F)` is the reduction modulo $`n` of the degree
({forward}`Circle.fibrationBoundary_powCover`): a loop of degree $`k` lifts, from $`e`, to a path
ending at $`e \cdot e^{2\pi i k/n}`, since $`t \mapsto e \cdot \exp(i(\theta t - \theta 0)/n)` lifts
it for every continuous angle $`\theta` of the loop. Hence the kernel of the boundary map is
$`n\mathbb{Z}` ({forward}`Circle.fibrationBoundary_powCover_eq_const_iff`), which by exactness is
the image of the middle map ({forward}`Circle.mem_range_homotopyGroupMap_powCover_iff`).

For the double cover $`z \mapsto z^2` and the base point $`1`, the fibre is $`\{1, -1\}`, the class
of the loop $`t \mapsto e^{2\pi i t}` is sent to the component of $`-1`, the end point of its lift
$`t \mapsto e^{\pi i t}` ({forward}`Circle.pi0EquivZerothHomotopy_fibrationBoundary_sq_expLoop`),
and the kernel of the boundary map is $`2\mathbb{Z}`: the integers whose lift closes up.

## Main definitions

* {forward_lean}`Circle.powCover n`: the map $`z \mapsto z^n` of the circle, as a morphism of
  {name}`TopCat`.
* {forward_lean}`Circle.powCoverSphere n`: the same map with values in the unit circle of
  $`\mathbb{R}^2`, the base of the Serre spectral sequence of a fibration over a sphere.
* {forward}`Circle.powCoverFiberPointEquiv` $`e`: $`\mathbb{Z}/n \simeq F`,
  $`j \mapsto e \cdot e^{2\pi i j/n}`.
* {forward}`Circle.powCoverFiberEquiv` $`e`: $`\mathbb{Z}/n \simeq \pi_0(F)`,
  $`j \mapsto [e \cdot e^{2\pi i j/n}]`.

## Main results

* {forward}`Circle.natCard_preimage_powCover`: the fibres have $`n` points.
* {forward}`Circle.fibrationBoundary_powCover`: the boundary map is reduction modulo $`n` of the
  degree.
* {forward}`Circle.fibrationBoundary_powCover_eq_const_iff`: its kernel is $`n\mathbb{Z}`.
* {forward}`Circle.mem_range_homotopyGroupMap_powCover_iff`: the image of
  $`\pi_1(S^1, e) \to \pi_1(S^1, b)` is $`n\mathbb{Z}`.
* {forward}`Circle.pi0EquivZerothHomotopy_fibrationBoundary_sq_expLoop`: for the double cover, the
  generator of $`\pi_1(S^1, 1)` is sent to the component of $`-1`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 4.41 and
  Section 1.3.
-/

public section

noncomputable section

open CategoryTheory Real unitInterval
open scoped Topology

namespace Circle

variable {n : ℕ}

variable (n) in
/-- The power map $`z \mapsto z^n` of the circle, as a morphism of {name}`TopCat`. For $`n \ne 0` it
is the {lean}`n`-fold covering of the circle ({name}`Circle.isQuotientCoveringMap_npow`). -/
def powCover : TopCat.of Circle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨(· ^ n), continuous_pow n⟩

variable (n) in
@[simp]
theorem hom_powCover : (powCover n).hom = ⟨(· ^ n), continuous_pow n⟩ :=
  (rfl)

/-- For $`n \ne 0`, the power map $`z \mapsto z^n` of the circle is a Serre fibration. -/
theorem mem_serreFibrations_powCover [NeZero n] : TauCeti.TopCat.serreFibrations (powCover n) :=
  IsCoveringMap.mem_serreFibrations (isQuotientCoveringMap_npow n).isCoveringMap

variable (n) in
/-- The power map $`z \mapsto z^n` of the circle, with values in the unit circle of $`\mathbb{R}^2`,
the base of the Serre spectral sequence of a fibration over a sphere. For $`n \ne 0` it is an
{lean}`n`-fold covering ({forward}`Circle.isCoveringMap_powCoverSphere`). -/
def powCoverSphere :
    TopCat.of Circle ⟶ TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  powCover n ≫ TopCat.ofHom TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.toContinuousMap

variable (n) in
@[simp]
theorem powCoverSphere_apply (z : Circle) :
    powCoverSphere n z = TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (z ^ n) := by
  simp [powCoverSphere]

variable (n) in
/-- For $`n \ne 0`, the power map $`z \mapsto z^n` to the unit circle of $`\mathbb{R}^2` is a
covering map. -/
theorem isCoveringMap_powCoverSphere [NeZero n] : IsCoveringMap (powCoverSphere n) := by
  convert (isQuotientCoveringMap_npow n).isCoveringMap.homeomorph_comp
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm using 1
  exact funext (powCoverSphere_apply n)

variable (n) in
/-- For $`n \ne 0`, the power map $`z \mapsto z^n` to the unit circle of $`\mathbb{R}^2` is a Serre
fibration. -/
theorem mem_serreFibrations_powCoverSphere [NeZero n] :
    TauCeti.TopCat.serreFibrations (powCoverSphere n) :=
  IsCoveringMap.mem_serreFibrations (isCoveringMap_powCoverSphere n)

/-- For $`n \ne 0`, the fibres of $`z \mapsto z^n` with values in the unit circle of $`\mathbb{R}^2`
are discrete, as fibres of a covering map. -/
instance [NeZero n] (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    DiscreteTopology (powCoverSphere n ⁻¹' {x}) :=
  (isCoveringMap_powCoverSphere n x).discreteTopology_fiber

variable {b : Circle}

/-- A point of the fibre of $`z \mapsto z^n` over {lean}`b` is an {lean}`n`-th root of {lean}`b`. -/
theorem coe_fiber_pow (e : (powCover n).fiber b) : (e : Circle) ^ n = b := by
  simpa using e.property

/-- A point of the fibre of $`z \mapsto z^n` with values in the unit circle of $`\mathbb{R}^2` over
{lean}`x` is an {lean}`n`-th root of the point of {name}`Circle` corresponding to {lean}`x`. -/
theorem pow_eq_of_mem_preimage_powCoverSphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {z : Circle} (hz : z ∈ powCoverSphere n ⁻¹' {x}) :
    z ^ n = TauCeti.EuclideanSpace.sphereHomeomorphCircle x := by
  have hz' : powCoverSphere n z = x := hz
  rwa [powCoverSphere_apply, Homeomorph.symm_apply_eq] at hz'

/-- The antipode of a point of the fibre of $`z \mapsto z^2` with values in the unit circle of
$`\mathbb{R}^2` lies in the same fibre. -/
theorem neg_mem_preimage_powCoverSphere_two
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} {z : Circle}
    (hz : z ∈ powCoverSphere 2 ⁻¹' {x}) : -z ∈ powCoverSphere 2 ⁻¹' {x} := by
  rw [Set.mem_preimage, powCoverSphere_apply]
  simp [pow_eq_of_mem_preimage_powCoverSphere hz]

variable [NeZero n]

/-- Rotating a point of the fibre of $`z \mapsto z^n` with values in the unit circle of
$`\mathbb{R}^2` by an {lean}`n`-th root of unity $`e^{2\pi i j/n}` stays in the fibre. -/
theorem mul_toCircle_mem_preimage_powCoverSphere
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} {z : Circle}
    (hz : z ∈ powCoverSphere n ⁻¹' {x}) (j : ZMod n) :
    z * ZMod.toCircle j ∈ powCoverSphere n ⁻¹' {x} := by
  rw [Set.mem_preimage, powCoverSphere_apply]
  simp [mul_pow, ZMod.toCircle_pow_eq_one, pow_eq_of_mem_preimage_powCoverSphere hz]

/-- Rotating a point of the fibre of $`z \mapsto z^n` by an {lean}`n`-th root of unity
$`e^{2\pi i j/n}` stays in the fibre. -/
theorem mul_toCircle_mem_preimage_powCover (e : (powCover n).fiber b) (j : ZMod n) :
    (e : Circle) * ZMod.toCircle j ∈ powCover n ⁻¹' {b} := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hom_powCover, ContinuousMap.coe_mk, mul_pow,
    ZMod.toCircle_pow_eq_one, mul_one]
  exact coe_fiber_pow e

/-- For $`n \ne 0`, the fibres of $`z \mapsto z^n` are discrete, as fibres of a covering map. -/
instance : DiscreteTopology ((powCover n).fiber b) := by
  have hcov := (isQuotientCoveringMap_npow n).isCoveringMap
  exact (hcov b).discreteTopology_fiber

variable (b) in
/-- *The points of the fibre of $`z \mapsto z^n`.* Given a point {lean}`e` of the fibre over
{lean}`b`, the points of the fibre are the points $`e \cdot e^{2\pi i j/n}`, $`j \in \mathbb{Z}/n`:
the class of $`j` is sent to $`e` times {name}`ZMod.toCircle` $`j`. -/
def powCoverFiberPointEquiv (e : (powCover n).fiber b) : ZMod n ≃ (powCover n).fiber b :=
  .ofBijective (fun j ↦ ⟨e * ZMod.toCircle j, mul_toCircle_mem_preimage_powCover e j⟩) <| by
    constructor
    · intro j k h
      exact ZMod.injective_toCircle (mul_left_cancel (congrArg Subtype.val h))
    · intro w
      obtain ⟨j, hj⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one (n := n)
        (ζ := (e : Circle)⁻¹ * w) (by rw [mul_pow, inv_pow, coe_fiber_pow, coe_fiber_pow,
          inv_mul_cancel])
      exact ⟨j, Subtype.ext (by simp [hj])⟩

@[simp]
theorem coe_powCoverFiberPointEquiv (e : (powCover n).fiber b) (j : ZMod n) :
    (powCoverFiberPointEquiv b e j : Circle) = e * ZMod.toCircle j :=
  (rfl)

/-- *The fibres of the {lean}`n`-fold covering of the circle have {lean}`n` points.* -/
theorem natCard_preimage_powCover (b : Circle) : Nat.card (powCover n ⁻¹' {b}) = n := by
  obtain ⟨e, he⟩ := (isQuotientCoveringMap_npow n).surjective b
  exact (Nat.card_congr (powCoverFiberPointEquiv b ⟨e, he⟩)).symm.trans (Nat.card_zmod n)

/-- *The fibres of the {lean}`n`-fold covering $`z \mapsto z^n` of the unit circle of
$`\mathbb{R}^2` have {lean}`n` points.* -/
theorem natCard_preimage_powCoverSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Nat.card (powCoverSphere n ⁻¹' {x}) = n := by
  have : powCoverSphere n ⁻¹' {x} =
      powCover n ⁻¹' {TauCeti.EuclideanSpace.sphereHomeomorphCircle x} := by
    ext z
    rw [Set.mem_preimage, Set.mem_singleton_iff, powCoverSphere_apply,
      Homeomorph.symm_apply_eq]
    simp
  rw [this, natCard_preimage_powCover]

variable (b) in
/-- *The path components of the fibre of $`z \mapsto z^n`.* Given a point {lean}`e` of the fibre
over {lean}`b`, the path components of the fibre are the points $`e \cdot e^{2\pi i j/n}`,
$`j \in \mathbb{Z}/n` ({name}`Circle.powCoverFiberPointEquiv`): the class of $`j` is sent to the
component of $`e` times {name}`ZMod.toCircle` $`j`. -/
def powCoverFiberEquiv (e : (powCover n).fiber b) : ZMod n ≃ π_ 0 ((powCover n).fiber b) e :=
  .ofBijective (fun j ↦ HomotopyGroup.pi0EquivZerothHomotopy.symm
      (.mk (powCoverFiberPointEquiv b e j))) <|
    HomotopyGroup.pi0EquivZerothHomotopy.symm.bijective.comp <| Function.Bijective.comp
      ⟨ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace, ZerothHomotopy.mk_surjective⟩
      (powCoverFiberPointEquiv b e).bijective

@[simp]
theorem pi0EquivZerothHomotopy_powCoverFiberEquiv (e : (powCover n).fiber b) (j : ZMod n) :
    HomotopyGroup.pi0EquivZerothHomotopy (powCoverFiberEquiv b e j) =
      .mk (powCoverFiberPointEquiv b e j) :=
  HomotopyGroup.pi0EquivZerothHomotopy.apply_symm_apply (.mk (powCoverFiberPointEquiv b e j))

/-- The class of $`0` is the component of the base point {lean}`e`. -/
@[simp]
theorem powCoverFiberEquiv_zero (e : (powCover n).fiber b) :
    powCoverFiberEquiv b e 0 = ⟦GenLoop.const⟧ := by
  refine HomotopyGroup.pi0EquivZerothHomotopy.injective ?_
  rw [pi0EquivZerothHomotopy_powCoverFiberEquiv, HomotopyGroup.pi0EquivZerothHomotopy_mk]
  congr 1
  exact Subtype.ext (by rw [coe_powCoverFiberPointEquiv]; simp)

/-- *The boundary map of $`z \mapsto z^n` on path components.* The class of a loop {lean}`γ` at
{lean}`b` is sent to the component of $`e \cdot e^{2\pi i k/n}`, where $`k` is the degree of
{lean}`γ`: if $`\theta` is a continuous angle of {lean}`γ`, then
$`t \mapsto e \cdot \exp(i(\theta t - \theta 0)/n)` lifts {lean}`γ` from {lean}`e`. -/
private theorem pi0EquivZerothHomotopy_fibrationBoundary_powCover_fromPath
    (e : (powCover n).fiber b) (γ : Path b b) :
    HomotopyGroup.pi0EquivZerothHomotopy (TauCeti.TopCat.fibrationBoundary
        mem_serreFibrations_powCover e ((homotopyGroupEquivFundamentalGroupOfUnique
          (Option (Fin 0))).symm (FundamentalGroup.fromPath (.mk γ)))) =
      .mk (powCoverFiberPointEquiv b e (degree γ)) := by
  rw [TauCeti.TopCat.fibrationBoundary_eq_fiberMonodromy, Equiv.apply_symm_apply]
  obtain ⟨r, hr⟩ := exp_surjective b
  obtain ⟨θ, hθ, hθ0⟩ := isCoveringMap_exp.exists_path_lifts γ.toContinuousMap r
    (γ.source.trans hr.symm)
  have hθγ (t : I) : exp (θ t) = γ t := congrFun hθ t
  let Γ : C(I, Circle) := ⟨fun t ↦ e * exp ((θ t - θ 0) / n), by fun_prop⟩
  have hΓ : (powCover n : Circle → Circle) ∘ Γ = γ := by
    funext t
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    simp only [Function.comp_apply, hom_powCover, ContinuousMap.coe_mk, Γ, hθ0]
    rw [mul_pow, ← exp_natCast_mul, mul_div_cancel₀ _ hn, exp_sub, hθγ, hr, coe_fiber_pow,
      mul_div_cancel]
  refine TauCeti.HasHomotopyLiftingProperty.fiberMonodromy_mk _ γ hΓ (z := e) (by simp [Γ])
    (w := powCoverFiberPointEquiv b e (degree γ))
    (.trans ?_ (coe_powCoverFiberPointEquiv e _).symm)
  simp only [Γ, ContinuousMap.coe_mk, ZMod.toCircle_intCast_eq_circleExp,
    sub_eq_degree_mul γ θ.continuous hθγ]
  congr 2
  ring

/-- *The boundary map of $`z \mapsto z^n` is reduction modulo {lean}`n`.* Read through the degree
$`\pi_1(S^1, b) \cong \mathbb{Z}` and the identification $`\mathbb{Z}/n \simeq \pi_0(F)` of
{name}`Circle.powCoverFiberEquiv`, the boundary map $`\pi_1(S^1, b) \to \pi_0(F)` of the exact
homotopy sequence of $`z \mapsto z^n` sends a class of degree $`k` to the class of $`k` modulo
{lean}`n`. -/
theorem fibrationBoundary_powCover (e : (powCover n).fiber b) (g : FundamentalGroup Circle b) :
    TauCeti.TopCat.fibrationBoundary mem_serreFibrations_powCover e
        ((homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).symm g) =
      powCoverFiberEquiv b e ((fundamentalGroupMulEquiv b g).toAdd : ZMod n) := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  refine HomotopyGroup.pi0EquivZerothHomotopy.injective ?_
  rw [pi0EquivZerothHomotopy_powCoverFiberEquiv]
  exact (pi0EquivZerothHomotopy_fibrationBoundary_powCover_fromPath e γ).trans
    (by rw [fundamentalGroupMulEquiv_fromPath, toAdd_ofAdd])

/-- *The kernel of the boundary map of $`z \mapsto z^n` is $`n\mathbb{Z}`.* A class of
$`\pi_1(S^1, b)` is sent to the component of the base point exactly when its degree is divisible by
{lean}`n`. -/
theorem fibrationBoundary_powCover_eq_const_iff (e : (powCover n).fiber b)
    (g : FundamentalGroup Circle b) :
    TauCeti.TopCat.fibrationBoundary mem_serreFibrations_powCover e
        ((homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).symm g) =
      ⟦GenLoop.const⟧ ↔ (n : ℤ) ∣ (fundamentalGroupMulEquiv b g).toAdd := by
  rw [fibrationBoundary_powCover, ← powCoverFiberEquiv_zero,
    (powCoverFiberEquiv b e).apply_eq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- *The image of $`\pi_1(S^1, e) \to \pi_1(S^1, b)` under $`z \mapsto z^n` is $`n\mathbb{Z}`.* By
exactness of the homotopy sequence at $`\pi_1(S^1, b)`, a class comes from the total space exactly
when its boundary is trivial, that is, when its degree is divisible by {lean}`n`. -/
theorem mem_range_homotopyGroupMap_powCover_iff (e : (powCover n).fiber b)
    (a : HomotopyGroup (Option (Fin 0)) (TopCat.of Circle) b) :
    a ∈ Set.range (HomotopyGroup.map (powCover n).hom (Set.mem_singleton_iff.1 e.property)) ↔
      (n : ℤ) ∣ (fundamentalGroupMulEquiv b
        (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0)) a)).toAdd := by
  rw [TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq
    mem_serreFibrations_powCover, ← fibrationBoundary_powCover_eq_const_iff e,
    Equiv.symm_apply_apply]

/-- *The double cover of the circle sends the generator to $`-1`.* For $`z \mapsto z^2` and the base
point $`1`, whose fibre is $`\{1, -1\}`, the boundary map sends the class of the loop
$`t \mapsto e^{2\pi i t}` to the component of $`-1`, the end point of its lift
$`t \mapsto e^{\pi i t}` from $`1`. -/
theorem pi0EquivZerothHomotopy_fibrationBoundary_sq_expLoop :
    HomotopyGroup.pi0EquivZerothHomotopy (TauCeti.TopCat.fibrationBoundary
        (mem_serreFibrations_powCover (n := 2)) ⟨1, by simp⟩
        ((homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).symm
          (FundamentalGroup.fromPath (.mk expLoop)))) =
      .mk ⟨-1, by simp⟩ := by
  rw [fibrationBoundary_powCover, pi0EquivZerothHomotopy_powCoverFiberEquiv,
    fundamentalGroupMulEquiv_expLoop, toAdd_ofAdd]
  have h : ZMod.toCircle ((1 : ℤ) : ZMod 2) = -1 := by
    rw [ZMod.toCircle_intCast_eq_circleExp]
    convert exp_pi using 2
    push_cast
    ring
  congr 1
  exact Subtype.ext (by rw [coe_powCoverFiberPointEquiv]; simpa using h)

end Circle
