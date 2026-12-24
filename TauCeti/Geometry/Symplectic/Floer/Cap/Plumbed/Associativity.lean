/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Congr
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Flow
import scripts.DocRoles

set_option doc.verso true

/-!
# The class of a member of the associativity family

The associativity of the pair-of-pants product is proved with the family of Floer data
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`Hout`, $`G`, $`G'`, $`L` and
$`τ`, $`\tau \in \mathbb{R}`, on spheres with three moving input ends. The input end $`i` of the
member $`\tau` has center $`c_i(\tau)` and scale $`a_i(\tau)`
({forward_lean}`TauCeti.Floer.associativityCenter f τ`,
{forward_lean}`TauCeti.Floer.associativityScale f τ`, for the plumbing factor
$`f = \exp(-2\pi L) / 4` of the neck length $`L`), and is the image of the end lift
$`z \mapsto c_i(\tau) + a_i(\tau) \varphi_0(z)`; the output end is the end at $`\infty` of the pair
of pants. Members are counted by their class relative to caps of their asymptotic orbits, and the
boundary of a one-dimensional moduli space of the family, along which $`\tau` moves, is read class
by class. For the members $`\tau \le 0`, plumbed four-punctured spheres, this class is that of the
seamed four-holed sphere of {name}`TauCeti.Floer.plumbedSphereHomLeft`. This file defines the class
of every member and proves that it does not change along continuous families of members whose loops
along the ends converge locally uniformly in the parameter, the hypotheses stated below; paths in
such a moduli space are the intended application, and that they satisfy these hypotheses is not
proved here.

*The flow along the associativity path.* The flow $`\Phi_{\tau}` =
{forward_lean}`TauCeti.Floer.associativityFlow L τ` moving the input discs of the path from time
$`0` to time $`\tau` is a homeomorphism of $`\mathbb{C}` carrying the plumbed sphere
$`\mathbb{C} \setminus \{0, \psi(1), 1\}` of $`(x_1 x_2) x_3`, the sphere of the member $`0`, onto
the sphere of the member $`\tau`, the input ends of the member $`0` onto those of the member $`\tau`
point by point in the end coordinates, and fixing the output end (see
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Flow`).

*The class of a member.* Let $`u` be continuous on the sphere of the member $`\tau`, with loops
along its input ends $`i` converging to $`\gamma_1`, $`\gamma_2`, $`\gamma_3` and along its output
end to $`\gamma`. Then $`u \circ \Phi_{\tau}` is continuous on the plumbed sphere of
$`(x_1 x_2) x_3`, with the same loops along its ends. The cap of $`\gamma` glued from cap classes
$`q_1`, $`q_2`, $`q_3` along $`u` is the cap glued along the seamed four-holed sphere of
$`u \circ \Phi_{\tau}` ({forward}`TauCeti.Floer.SphericalCapClass.associativityGlue`), and the class
of $`u` relative to a cap class $`q_0` of $`\gamma` is the torsor difference of $`q_0` and the glued
cap {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue`.

* *Members that do not move.* For $`\tau \le 0`, $`\Phi_{\tau}` is the identity, and the glued cap
  is that of the seamed four-holed sphere of $`u` itself, {name}`TauCeti.Floer.plumbedSphereHomLeft`
  ({forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_of_nonpos`).
* *Continuous families.* Let $`\tau \mu` and maps $`u \mu`, $`\mu \in [0, 1]`, be continuous in
  $`\mu`, with $`u \mu` continuous on the sphere of the member $`\tau \mu` jointly in $`\mu` and the
  point, and with loops along the input ends at $`\tau \mu` and along the output end converging to
  fixed loops locally uniformly in $`\mu`. Then the maps $`u \mu \circ \Phi_{\tau \mu}` form such a
  family on the fixed plumbed sphere, and the constancy of the glued cap along it
  ({name}`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_eq_of_continuous`) gives the
  same glued cap for $`\mu = 0` and $`\mu = 1`
  ({forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_eq_of_continuous`).

So the class of the members is constant along every such continuous family, whether or not it
crosses the members $`0 < \tau < 1`, which are not plumbed; a path in a moduli space of the family
is the intended instance, once it is shown to meet these continuity and convergence hypotheses. The
members $`\tau \ge 1` are plumbed spheres of $`x_1 (x_2 x_3)`; that their class defined here is the
class of their seamed four-holed sphere {name}`TauCeti.Floer.plumbedSphereHomRight` is not proved
here.

## Main definitions

* {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue`: the cap of the output glued from
  caps of the inputs along a map of the sphere of a member of the associativity family.

## Main results

* {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_def`: the glued cap is the cap glued
  along the seamed four-holed sphere of $`u \circ \Phi_{\tau}`.
* {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_vadd_left`,
  {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_vadd_middle`,
  {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_vadd_right`: the glued cap is
  equivariant in each input cap class, so shifting an input cap class by a period $`g` changes the
  class the torsor difference of $`q_0` and the glued cap
  {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue` by $`-g`.
* {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_of_nonpos`: for the plumbed members
  $`\tau \le 0` the glued cap is that of the seamed four-holed sphere.
* {forward}`TauCeti.Floer.SphericalCapClass.associativityGlue_eq_of_continuous`: the glued cap is
  constant along continuous families of members.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

noncomputable section

open Filter Set Topology AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped Real unitInterval

namespace TauCeti.Floer

/-! ### The class of a member of the associativity family -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L τ : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y₂ y₃ y : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- *The cap glued along a member of the associativity family.* Let {lean}`u` be a map of the sphere
of the member {lean}`τ`, continuous off its centers, whose loops along the input ends $`0`, $`1`,
$`2` of the member converge to {lean}`γ₁`, {lean}`γ₂`, {lean}`γ₃`, and along the output end to
{lean}`γ`. Then $`u \circ \Phi_{\tau}`, for the flow $`\Phi_{\tau}` =
{forward_lean}`TauCeti.Floer.associativityFlow L τ`, is a map of the plumbed sphere of
$`(x_1 x_2) x_3` with the same loops along its ends, and the cap of {lean}`γ` glued from cap classes
{lean}`q₁`, {lean}`q₂`, {lean}`q₃` along {lean}`u` is the cap glued along the seamed four-holed
sphere of $`u \circ \Phi_{\tau}` ({name}`TauCeti.Floer.plumbedSphereHomLeft`). The class of
{lean}`u` relative to a cap class $`q_0` of {lean}`γ` is the torsor difference of $`q_0` and the
glued cap {name}`TauCeti.Floer.SphericalCapClass.associativityGlue` of {lean}`hL`, {lean}`hu`,
{lean}`hγ₁`, {lean}`hγ₂`, {lean}`hγ₃`, {lean}`hγ`, {lean}`q₁`, {lean}`q₂`, {lean}`q₃`. -/
def associativityGlue
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) : SphericalCapClass ω c γ :=
  have hL₀ : 0 ≤ L := by linarith
  have hv := continuousOn_comp_realChart_associativityFlow hL₀ hu
  have hv₁ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 0
    equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul (hγ₁ t)
  have hv₂ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 1
    equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul (hγ₂ t)
  have hv₃ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 2
    equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (hγ₃ t)
  have hvγ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_endChart_inf hL₀ (hγ t)
  glue₃ (plumbedSphereHomLeft hL hv hv₁ hv₂ hv₃ hvγ)
    (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₁).trans
      (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
    (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₂).trans
      (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
    (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hv₃ hvγ) q₃)

/-- *The cap glued along a member is the cap glued along the seamed four-holed sphere of the map
read on the plumbed sphere*, $`u \circ \Phi_{\tau}`, whose continuity and convergence along the ends
are transferred from those of {lean}`u` through the flow $`\Phi_{\tau}` =
{forward_lean}`TauCeti.Floer.associativityFlow L τ`. Any other proofs of these hypotheses give the
same cap ({name}`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_congr`). -/
theorem associativityGlue_def
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ =
      have hL₀ : 0 ≤ L := by linarith
      have hv := continuousOn_comp_realChart_associativityFlow hL₀ hu
      have hv₁ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 0
        equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul
          (hγ₁ t)
      have hv₂ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 1
        equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul
          (hγ₂ t)
      have hv₃ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 2
        equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (hγ₃ t)
      have hvγ := fun t : I ↦ tendsto_comp_realChart_associativityFlow_endChart_inf hL₀ (hγ t)
      glue₃ (plumbedSphereHomLeft hL hv hv₁ hv₂ hv₃ hvγ)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₁).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hv₂).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
        (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hv₃ hvγ)
          q₃) :=
  (rfl)

section Equivariance

variable [PathConnectedSpace X]
  (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
  (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- *The cap glued along a member of the associativity family is equivariant in the first
input.* -/
@[simp]
theorem associativityGlue_vadd_left (g : SphericalPeriodGroup ω c)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ (g +ᵥ q₁) q₂ q₃ =
      g +ᵥ associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ := by
  simp only [associativityGlue, transport_vadd, glue₃_vadd_left]

/-- *The cap glued along a member of the associativity family is equivariant in the second
input.* -/
@[simp]
theorem associativityGlue_vadd_middle (g : SphericalPeriodGroup ω c)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ (g +ᵥ q₂) q₃ =
      g +ᵥ associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ := by
  simp only [associativityGlue, transport_vadd, glue₃_vadd_middle]

/-- *The cap glued along a member of the associativity family is equivariant in the third
input.* -/
@[simp]
theorem associativityGlue_vadd_right (g : SphericalPeriodGroup ω c)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ (g +ᵥ q₃) =
      g +ᵥ associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ := by
  simp only [associativityGlue, transport_vadd, glue₃_vadd_right]

end Equivariance

/-- *The cap glued along a member of the associativity family is constant along continuous families
of members.* Let $`\tau \mu` and maps $`u \mu`, for $`\mu \in [0, 1]`, be continuous in $`\mu`, with
$`u \mu` continuous on the sphere of the member $`\tau \mu` jointly in $`\mu` and the point, and
with loops along the input ends $`0`, $`1`, $`2` of the member $`\tau \mu` converging to {lean}`γ₁`,
{lean}`γ₂`, {lean}`γ₃` and along the output end to {lean}`γ`, jointly with the angular coordinate
and locally uniformly in $`\mu`, as along a path in a moduli space of the associativity family,
along which the member moves. Then gluing cap classes of {lean}`γ₁`, {lean}`γ₂`, {lean}`γ₃` along
{lean}`u 0` and along {lean}`u 1` gives the same cap class of {lean}`γ`, so {lean}`u 0` and
{lean}`u 1` have the same class relative to any cap classes of their four loops. The continuity and
convergence of {lean}`u 0` and {lean}`u 1`, which follow from the joint hypotheses, are arguments
because the statement involves them. -/
theorem associativityGlue_eq_of_continuous {u : I → ℝ × ℝ → X} {τ : I → ℝ} (hτ : Continuous τ)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) {z : I × ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z.2 ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4)
        (τ z.1) i})
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 0 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ₂ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 1 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₂ t)))
    (Hγ₃ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ z.1) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ z.1) 2 * zero.cylindricalEndLift w)
          z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₃ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) i})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ₂ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₀γ₃ : ∀ t : I, Tendsto (u 0 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 0) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 0) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) i})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ₂ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₁γ₃ : ∀ t : I, Tendsto (u 1 ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ 1) 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ 1) 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu₀ h₀γ₁ h₀γ₂ h₀γ₃ h₀γ q₁ q₂ q₃ =
      associativityGlue hL hu₁ h₁γ₁ h₁γ₂ h₁γ₃ h₁γ q₁ q₂ q₃ := by
  have hL₀ : 0 ≤ L := by linarith
  rw [associativityGlue_def, associativityGlue_def]
  exact glue₃_plumbedSphereHomLeft_eq_of_continuous hL
    (u := fun μ ↦ u μ ∘ realChart (associativityFlow L (τ μ)))
    (continuousOn_comp_realChart_associativityFlow_family hL₀ hτ hU)
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 0
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul
        (Hγ₁ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 1
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul
        (Hγ₂ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_of_eq_family hL₀ 2
      equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (Hγ₃ μ t))
    (fun μ t ↦ tendsto_comp_realChart_associativityFlow_endChart_inf_family hL₀ (Hγ μ t))
    _ _ _ _ _ _ _ _ _ _ q₁ q₂ q₃

/-- *For the plumbed members $`\tau \le 0` the cap glued along a member is the cap glued along its
seamed four-holed sphere.* For $`\tau \le 0` the member {lean}`τ` of the associativity path is the
plumbed sphere of $`(x_1 x_2) x_3`, and the flow {lean}`TauCeti.Floer.associativityFlow L τ` is the
identity, so the cap glued along a map {lean}`u` of it as a member of the family
({name}`TauCeti.Floer.SphericalCapClass.associativityGlue`) is the cap glued along the seamed
four-holed sphere of {lean}`u` ({name}`TauCeti.Floer.plumbedSphereHomLeft`). The hypotheses on
{lean}`u` in the two forms are arguments because the statement involves them. -/
theorem associativityGlue_of_nonpos (hτ : τ ≤ 0)
    (hu : ContinuousOn u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu' : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁' : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂' : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃' : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    associativityGlue hL hu hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃ =
      glue₃ (plumbedSphereHomLeft hL hu' hγ₁' hγ₂' hγ₃' hγ)
        (transport ((plumbedInsertedSeam hu' (by decide) hL (by decide) hγ₁').trans
          (plumbedNeckSeam hu' (by decide) hL hγ)) q₁)
        (transport ((plumbedInsertedSeam hu' (by decide) hL (by decide) hγ₂').trans
          (plumbedNeckSeam hu' (by decide) hL hγ)) q₂)
        (transport (plumbedReceivingSeam hu' (by decide) hL (by decide) (by decide) hγ₃' hγ)
          q₃) := by
  have hL₀ : 0 ≤ L := by linarith
  have hv : u ∘ realChart (associativityFlow L τ) = u := funext fun z ↦ by
    rw [Function.comp_apply, realChart_apply, associativityFlow_of_nonpos hL₀ hτ,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [associativityGlue_def]
  exact glue₃_plumbedSphereHomLeft_congr hL hv _ _ _ _ _ _ _ _ _ _ q₁ q₂ q₃

end SphericalCapClass

end TauCeti.Floer
