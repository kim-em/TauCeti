/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Disc
public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Loop
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
import scripts.DocRoles

set_option doc.verso true

/-!
# The capped action of raw caps and cap classes

Let $`M` be a compact boundaryless manifold with a closed $`C^1` two-form $`\omega`, such as a
closed symplectic manifold, and let $`\gamma` be a loop based at $`x`. The capped action
$`A_H(\gamma, D) = \int D^* \omega + \int_0^1 H(t, \gamma(t))\,dt` of
{name}`TauCeti.cappedLoopAction` is defined for a differentiable disc $`D` bounding $`\gamma`, while
the cap API of capped Floer theory works with raw caps ({name}`TauCeti.Floer.RawCap` of
$`\gamma`): homotopy classes of continuous discs relative to their boundary, which form a torsor
under $`\pi_2(M, x)`. This file shows that the capped action is a function of the raw cap, with the
recapping law given by the actual integral {name}`TauCeti.sphereIntegral` of $`\omega` over
$`\pi_2(M, x)`.

A smooth disc $`D` bounding $`\gamma` ({name}`TauCeti.IsSmoothDisc`) has a raw cap
{forward}`TauCeti.IsSmoothDisc.rawCap`, its class as a path in the loop space from $`\gamma` to the
constant loop. For two smooth discs $`D` and $`D'` of $`\gamma`, the sphere
$`\operatorname{rawCap}(D') -_{v} \operatorname{rawCap}(D) \in \pi_2(M, x)` by which their raw caps
differ is the class of the double loop that runs from the centre of $`D` to $`\gamma` and back to
the centre of $`D'`, so by {name}`TauCeti.IsSmoothDisc.sphereIntegral_loopPath_symm_trans`

$`A_H(\gamma, D') - A_H(\gamma, D) = -\int_{\operatorname{rawCap}(D') -_{v} \operatorname{rawCap}(D)} \omega`

({forward}`TauCeti.IsSmoothDisc.cappedLoopAction_sub_cappedLoopAction_eq_neg_sphereIntegral`). In
particular smooth discs with the same raw cap have the same action. The sign is that of the
orientation conventions: a raw cap runs from the loop to its centre, the reverse of the disc of the
capped action, which runs from its centre to the loop. So gluing a sphere $`a` at the centre of the
raw cap glues the sphere $`a` run backwards in front of the disc, and changes the action by
$`-\int_a \omega`.

Consequently, once $`\gamma` bounds one smooth disc $`D_0`, the capped action for a closed $`C^1`
form $`\omega` descends to a function on all raw caps of $`\gamma`,
{forward}`TauCeti.IsSmoothDisc.rawCapAction`: it is $`A_H(\gamma, D)` on the raw cap of every smooth
disc $`D` ({forward}`TauCeti.IsSmoothDisc.rawCapAction_rawCap`), it obeys the recapping law
$`A(a +_{v} P) = A(P) - \int_a \omega` ({forward}`TauCeti.IsSmoothDisc.rawCapAction_vadd`), and it
does not depend on the reference disc $`D_0`
({forward}`TauCeti.IsSmoothDisc.rawCapAction_eq_rawCapAction`). That every raw cap of a smooth loop
is the raw cap of a smooth disc is not treated here.

The same action is also defined directly on the raw caps of a loop $`\gamma : \Omega M x` that has a
smooth based cap ({name}`TauCeti.Floer.IsSmoothBasedCap`), through the area of raw caps
({name}`TauCeti.Floer.RawCap.area`) and with a two-form $`\sigma`, and it descends to the cap
classes $`\operatorname{SphericalCapClass}(\omega, c, \gamma)`
({name}`TauCeti.Floer.SphericalCapClass`) of capped Hamiltonian Floer theory.

* *The action of a raw cap.* A raw cap $`D` is oriented from $`\gamma` to its centre, so the area
  term of the capped action is minus its area ({name}`TauCeti.Floer.RawCap.area`), and
  $`\operatorname{RawCap.action}(\sigma, H, h, D) = -\operatorname{RawCap.area}(\sigma, h, D) + \int_0^1 H(t, \gamma(t))\,dt`
  ({forward}`TauCeti.Floer.RawCap.action`). On the raw cap of a smooth
  based cap $`u` it is the capped action of $`\gamma` with the disc $`u` run backwards
  ({forward}`TauCeti.Floer.RawCap.action_homotopyClass`).
* *The recapping law.* Gluing a sphere $`a \in \pi_2(M, x)` to a raw cap, with the orientation of
  the cap, lowers the action by the integral of $`\sigma` over $`a`
  ({forward}`TauCeti.Floer.RawCap.action_vadd`), and two raw caps have actions differing by minus
  the integral over the sphere by which they differ
  ({forward}`TauCeti.Floer.RawCap.action_sub_action`). When $`\sigma` vanishes on spheres the action
  does not depend on the cap
  ({forward}`TauCeti.Floer.RawCap.action_eq_action_of_vanishesOnSpheres`).
* *Descent to cap classes.* Let $`\omega` and $`c` be homomorphisms on $`H_2(M; \mathbb{Z})`
  defining the period group $`\Gamma = \operatorname{SphericalPeriodGroup}(\omega, c)`, and suppose
  that $`\omega` is the integral of $`\sigma` on spherical classes: $`\omega` of the Hurewicz class
  of every sphere $`a` is $`\int_a \sigma`. Then the action descends to the cap classes of $`\gamma`
  ({forward}`TauCeti.Floer.SphericalCapClass.action`), and recapping a cap class by a class
  $`B \in \Gamma` lowers its action by the area of $`B`
  ({forward}`TauCeti.Floer.SphericalCapClass.action_vadd`). So the cap classes of finitely many
  orbits, with their actions, are generators with an equivariant potential for the periods
  {name (full := TauCeti.Floer.PeriodGroup.area)}`PeriodGroup.area`, in the sense of
  {name (scope := "TauCeti.RingTheory.NovikovModule.Basic")}`TauCeti.NovikovModule`. When the area
  is injective on $`\Gamma`, for instance when $`c` vanishes on spherical classes, a cap class is
  determined by its action ({forward}`TauCeti.Floer.SphericalCapClass.action_injective`). In general
  a cap class is determined by its action and the first Chern number of the class by which it
  differs from another
  ({forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_chern_vsub_eq_zero`).
* *The action and the area of a cap class.* The action of a cap class is minus its area
  {name}`TauCeti.Floer.SphericalCapClass.area`, the descent of the area of raw caps in
  {module}`TauCeti.Geometry.Symplectic.Floer.Cap.Area`, plus the Hamiltonian term
  ({forward}`TauCeti.Floer.SphericalCapClass.action_eq_neg_area_add`). Its recapping and gluing laws
  are those of the area.
* *Gluing a smooth cylinder or pair of pants.* Gluing a smooth based homotopy $`w` from $`\gamma_0`
  to $`\gamma` to a cap class of $`\gamma` adds the integral of $`\sigma` over $`w` to its area
  ({name}`TauCeti.Floer.SphericalCapClass.area_glue`), so it lowers the capped action by that
  integral, up to the change of the Hamiltonian term
  ({forward}`TauCeti.Floer.SphericalCapClass.action_glue`). Likewise, gluing cap classes to a smooth
  pair of pants gives the sum of their actions minus the integral of $`\sigma` over the pair of
  pants, up to the change of the Hamiltonian terms
  ({forward}`TauCeti.Floer.SphericalCapClass.action_pantsGlue`).
* *The seamed action of a based cap.* The action {name}`TauCeti.cylinderAction` of a loop $`\gamma`
  measured against a smooth based cap $`u`, which is the action of the Floer theory of the identity
  read through reference cylinders, is minus the capped action of the raw cap of $`u`
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.cylinderAction_eq_neg_action_homotopyClass`), and so of
  its cap class by {forward}`TauCeti.Floer.SphericalCapClass.action_mk`: the area terms measure $`u`
  with opposite orientations, and the Hamiltonian terms have opposite signs.
* *Reflection.* For the reflected Hamiltonian
  $`\operatorname{Ham}'(t) = -\operatorname{Ham}(1 - t)`, which is $`H^\vee_t = -H_{-t}` for a
  Hamiltonian of period one, the action of the reflected cap of the reversed loop is minus the
  action of the cap, $`A(H^\vee, \text{reflected cap}) = -A(H, \text{cap})`
  ({forward}`TauCeti.Floer.RawCap.action_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.action_reflect`): reflection negates the area and the
  Hamiltonian term. The action does not change when a cap class is read as a cap class of a loop
  with the same values based at an equal point
  ({forward}`TauCeti.Floer.SphericalCapClass.action_congrLoop`), as for the loop of the reflected
  orbit.

The sign in the recapping law comes from the orientation of the torsor of raw caps: $`a +_{v} D`
glues $`a` with the orientation of the cap, from $`\gamma` to its centre, while the capped action
measures the disc from its centre to $`\gamma`. With the orientation of the disc, gluing a sphere
$`B` to $`D` is $`(-B) +_{v} D`, and the law reads
$`A_H(\gamma, B \# D) = \omega(B) + A_H(\gamma, D)`.

The descent takes a homomorphism $`\omega` on $`H_2(M; \mathbb{Z})` together with its agreement with
the sphere integral {name}`TauCeti.sphereIntegralHom` as inputs. Such an $`\omega` exists for every
closed $`C^1` two-form, since the integral over spheres factors through their Hurewicz classes in
$`H_2(M; \mathbb{Z})`
({name (scope := "TauCeti.Geometry.Manifold.SmoothSingular.Sphere")}`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom`
in {module -checked}`TauCeti.Geometry.Manifold.SmoothSingular.Sphere`).

## Main definitions

* {forward}`TauCeti.IsSmoothDisc.isLoopCylinder`: a smooth disc is a disc of the capped action.
* {forward}`TauCeti.IsSmoothDisc.cappedLoopAction_apply_one`: the capped action of a disc may use
  the boundary loop $`t \mapsto D (1, t)` of a smooth disc $`D` of $`\gamma` in place of $`\gamma`.
* {forward}`TauCeti.IsSmoothDisc.rawCap`: the raw cap of a smooth disc.
* {forward}`TauCeti.IsSmoothDisc.rawCapAction`: the capped action as a function on raw caps.
* {forward}`TauCeti.Floer.RawCap.action`: the capped action of a loop with a raw cap.
* {forward}`TauCeti.Floer.SphericalCapClass.action`: the capped action of a loop with a cap class.

## Main results

* {forward}`TauCeti.IsSmoothDisc.sphereIntegral_rawCap_vsub_rawCap`: the integral of a closed form
  over the sphere by which the raw caps of two smooth discs differ.
* {forward}`TauCeti.IsSmoothDisc.cappedLoopAction_sub_cappedLoopAction_eq_neg_sphereIntegral`: the
  change of the capped action between two smooth discs is minus the area of that sphere.
* {forward}`TauCeti.IsSmoothDisc.cappedLoopAction_eq_of_rawCap_eq`: the capped action only depends
  on the raw cap.
* {forward}`TauCeti.IsSmoothDisc.rawCapAction_rawCap`,
  {forward}`TauCeti.IsSmoothDisc.rawCapAction_vadd`,
  {forward}`TauCeti.IsSmoothDisc.rawCapAction_eq_rawCapAction`: the descended action and its
  recapping law.
* {forward}`TauCeti.Floer.RawCap.action_homotopyClass`: the action of a smooth cap is the capped
  action.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.cylinderAction_eq_neg_action_homotopyClass`: the action
  of a loop measured against a smooth based cap is minus the capped action of its raw cap.
* {forward}`TauCeti.Floer.RawCap.action_vadd`,
  {forward}`TauCeti.Floer.SphericalCapClass.action_vadd`: the recapping laws.
* {forward}`TauCeti.Floer.SphericalCapClass.action_sub_action`: two cap classes have actions
  differing by minus the area of the class by which they differ.
* {forward}`TauCeti.Floer.SphericalCapClass.action_injective`: when the area is injective on the
  period group, a cap class is determined by its action.
* {forward}`TauCeti.Floer.SphericalCapClass.eq_iff_action_eq_and_chern_vsub_eq_zero`: a cap class is
  determined by its action and the Chern number of the class by which it differs from another.
* {forward}`TauCeti.Floer.SphericalCapClass.action_glue`,
  {forward}`TauCeti.Floer.SphericalCapClass.action_pantsGlue`: the gluing laws of the action of cap
  classes.
* {forward}`TauCeti.Floer.RawCap.action_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.action_reflect`: the action of the reflected cap for the
  reflected Hamiltonian is minus the action.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the action of capped loops and its recapping law.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  Section 11.1 (the symplectic area of spherical classes and capped loops).
-/

public section

noncomputable section

open CategoryTheory HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M}
  {γ : Path x x} {D D' : ℝ × ℝ → M}

namespace IsSmoothDisc

/-- A smooth disc is a disc in the sense of the capped action: a $`C^2` cylinder from the constant
loop at its centre to its loop $`t \mapsto D (1, t)` along $`s = 1`. -/
theorem isLoopCylinder (hD : IsSmoothDisc I γ D) :
    IsLoopCylinder I D (fun _ ↦ x) fun t ↦ D (1, t) where
  contMDiff := hD.contMDiff.of_le (by simp)
  apply_add_one := hD.apply_add_one
  apply_zero := hD.apply_zero_eq
  apply_one _ := rfl

/-- The capped action of a disc {lean}`D'` computed with the boundary loop $`t \mapsto D (1, t)` of
a smooth disc {lean}`D` of {lean}`γ`, as in {name}`TauCeti.IsSmoothDisc.isLoopCylinder`, is the one
computed with {lean}`γ`. -/
theorem cappedLoopAction_apply_one (hD : IsSmoothDisc I γ D) (ω : RoughForm I M ℝ 2)
    (H : ℝ → M → ℝ) (D' : ℝ × ℝ → M) :
    cappedLoopAction ω H (fun t ↦ D (1, t)) D' = cappedLoopAction ω H γ.extend D' :=
  cappedLoopAction_congr_loop ω H (fun t ht ↦ by
    simpa [Path.extend_apply _ ht] using hD.apply_one ⟨t, ht⟩) D'

/-- The *raw cap of a smooth disc*: the homotopy class of the disc, read as a path in the loop space
from the loop {lean}`γ` it bounds to the constant loop at its centre
({name}`IsSmoothDisc.loopPath`). -/
def rawCap (hD : IsSmoothDisc I γ D) : Floer.RawCap γ :=
  Path.Homotopic.Quotient.mk hD.loopPath

theorem rawCap_def (hD : IsSmoothDisc I γ D) :
    hD.rawCap = Path.Homotopic.Quotient.mk hD.loopPath :=
  (rfl)

/-- For smooth discs {lean}`D` and {lean}`D'` of {lean}`γ`, the sphere
$`\operatorname{rawCap}(D') -_{v} \operatorname{rawCap}(D)` by which their raw caps differ is the
class of the double loop $`D^{-1} \cdot D'`, which runs from the centre of {lean}`D` to {lean}`γ`
and back to the centre of {lean}`D'`. -/
theorem rawCap_vsub_rawCap (hD : IsSmoothDisc I γ D) (hD' : IsSmoothDisc I γ D') :
    hD'.rawCap -ᵥ hD.rawCap = Additive.ofMul (fundamentalGroupLoopSpaceMulEquiv
      (FundamentalGroup.fromPath (.mk (hD.loopPath.symm.trans hD'.loopPath)))) := by
  rw [Floer.RawCap.vsub_def]
  refine congrArg (fun g ↦ Additive.ofMul (fundamentalGroupLoopSpaceMulEquiv g)) (End.ext ?_)
  rw [End.sdiv_asHom, IsIso.inv_comp_eq, rawCap_def, rawCap_def, FundamentalGroupoid.comp_eq]
  -- `FundamentalGroup.fromPath p` is the endomorphism `End.of p`, with underlying morphism `p`.
  dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]

/-- *The area of the sphere between the raw caps of two discs.* For a closed $`C^1` two-form
{lean}`φ` and smooth discs {lean}`D`, {lean}`D'` bounding the same loop, the integral of {lean}`φ`
over the sphere $`\operatorname{rawCap}(D') -_{v} \operatorname{rawCap}(D)` is the integral of
{lean}`φ` over {lean}`D` minus its integral over {lean}`D'`. -/
theorem sphereIntegral_rawCap_vsub_rawCap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hD : IsSmoothDisc I γ D) (hD' : IsSmoothDisc I γ D') :
    sphereIntegral φ x (hD'.rawCap -ᵥ hD.rawCap).toMul =
      rectangleIntegral φ D (0, 0) (1, 1) - rectangleIntegral φ D' (0, 0) (1, 1) := by
  rw [rawCap_vsub_rawCap, toMul_ofMul, sphereIntegral_loopPath_symm_trans hφ hdφ hD hD']

variable {ω : RoughForm I M ℝ 2}

/-- *Two smooth discs give capped actions differing by the area of a sphere.* For a closed $`C^1`
two-form {lean}`ω` and smooth discs {lean}`D` and {lean}`D'` bounding the same loop,
$`A_H(\gamma, D') - A_H(\gamma, D)` is minus the integral of {lean}`ω` over the sphere
$`\operatorname{rawCap}(D') -_{v} \operatorname{rawCap}(D)` by which their raw caps differ. The loop
{lean}`ℓ` in the Hamiltonian term is arbitrary, since that term is the same for both discs. -/
theorem cappedLoopAction_sub_cappedLoopAction_eq_neg_sphereIntegral (hω : IsSmoothForm I 1 ω)
    (hdω : mextDeriv ω = 0) (H : ℝ → M → ℝ) (ℓ : ℝ → M) (hD : IsSmoothDisc I γ D)
    (hD' : IsSmoothDisc I γ D') :
    cappedLoopAction ω H ℓ D' - cappedLoopAction ω H ℓ D =
      -sphereIntegral ω x (hD'.rawCap -ᵥ hD.rawCap).toMul := by
  rw [sphereIntegral_rawCap_vsub_rawCap hω hdω hD hD', cappedLoopAction_def,
    cappedLoopAction_def]
  ring

/-- *The capped action only depends on the raw cap.* For a closed $`C^1` two-form {lean}`ω`, two
smooth discs bounding the same loop with the same raw cap have the same capped action. -/
theorem cappedLoopAction_eq_of_rawCap_eq (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0)
    (H : ℝ → M → ℝ) (ℓ : ℝ → M) (hD : IsSmoothDisc I γ D) (hD' : IsSmoothDisc I γ D')
    (h : hD.rawCap = hD'.rawCap) : cappedLoopAction ω H ℓ D = cappedLoopAction ω H ℓ D' := by
  have : Nonempty (Floer.RawCap γ) := ⟨hD.rawCap⟩
  have := cappedLoopAction_sub_cappedLoopAction_eq_neg_sphereIntegral hω hdω H ℓ hD hD'
  rw [h, vsub_self, toMul_zero, sphereIntegral_one hω hdω, neg_zero, sub_eq_zero] at this
  exact this.symm

variable {D₀ D₁ : ℝ × ℝ → M}

/-- The *capped action on raw caps* of a loop {lean}`γ` that bounds a smooth disc {lean}`D₀`:
$`A(P) = A_H(\gamma, D_0) - \int_{P -_{v} \operatorname{rawCap}(D_0)} \omega` for a raw cap
{lean}`P` of {lean}`γ`. When {lean}`ω` is a closed $`C^1` two-form, it is $`A_H(\gamma, D)` on the
raw cap of every smooth disc $`D` ({forward}`TauCeti.IsSmoothDisc.rawCapAction_rawCap`), and it does
not depend on {lean}`D₀` ({forward}`TauCeti.IsSmoothDisc.rawCapAction_eq_rawCapAction`). -/
def rawCapAction (hD₀ : IsSmoothDisc I γ D₀) (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ)
    (P : Floer.RawCap γ) : ℝ :=
  cappedLoopAction ω H γ.extend D₀ - sphereIntegral ω x (P -ᵥ hD₀.rawCap).toMul

theorem rawCapAction_def (hD₀ : IsSmoothDisc I γ D₀) (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ)
    (P : Floer.RawCap γ) :
    hD₀.rawCapAction ω H P =
      cappedLoopAction ω H γ.extend D₀ - sphereIntegral ω x (P -ᵥ hD₀.rawCap).toMul :=
  (rfl)

/-- For a closed $`C^1` two-form {lean}`ω`, the capped action on the raw cap of a smooth disc
{lean}`D` is $`A_H(\gamma, D)`. -/
@[simp]
theorem rawCapAction_rawCap (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0)
    (hD₀ : IsSmoothDisc I γ D₀) (H : ℝ → M → ℝ) (hD : IsSmoothDisc I γ D) :
    hD₀.rawCapAction ω H hD.rawCap = cappedLoopAction ω H γ.extend D := by
  have := cappedLoopAction_sub_cappedLoopAction_eq_neg_sphereIntegral hω hdω H γ.extend hD₀ hD
  rw [rawCapAction_def]
  linarith

/-- *The recapping law.* For a closed $`C^1` two-form {lean}`ω`, gluing a sphere
$`a \in \pi_2(M, x)` at the centre of a raw cap changes the capped action by minus the integral of
{lean}`ω` over {lean}`a`. -/
theorem rawCapAction_vadd (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0)
    (hD₀ : IsSmoothDisc I γ D₀) (H : ℝ → M → ℝ) (a : Additive (π_ 2 M x))
    (P : Floer.RawCap γ) :
    hD₀.rawCapAction ω H (a +ᵥ P) = hD₀.rawCapAction ω H P - sphereIntegral ω x a.toMul := by
  have : Nonempty (Floer.RawCap γ) := ⟨P⟩
  have h := (sphereIntegralHom x hω hdω).map_add a (P -ᵥ hD₀.rawCap)
  simp only [sphereIntegralHom_apply] at h
  rw [rawCapAction_def, rawCapAction_def, vadd_vsub_assoc, h]
  ring

/-- For a closed $`C^1` two-form {lean}`ω`, the capped action on raw caps does not depend on the
reference disc. -/
theorem rawCapAction_eq_rawCapAction (hω : IsSmoothForm I 1 ω) (hdω : mextDeriv ω = 0)
    (hD₀ : IsSmoothDisc I γ D₀) (hD₁ : IsSmoothDisc I γ D₁) (H : ℝ → M → ℝ) :
    hD₀.rawCapAction ω H = hD₁.rawCapAction ω H := by
  have : Nonempty (Floer.RawCap γ) := ⟨hD₀.rawCap⟩
  funext P
  rw [← vsub_vadd P hD₁.rawCap, rawCapAction_vadd hω hdω, rawCapAction_vadd hω hdω,
    rawCapAction_rawCap hω hdω, rawCapAction_rawCap hω hdω]

end IsSmoothDisc

end TauCeti

section CapClass

open Set

namespace TauCeti.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]

/-! ### The action of a raw cap -/

section Raw

open scoped ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {x : M} {γ : Ω M x} {σ : RoughForm I M ℝ 2}

namespace RawCap

/-- The *capped action* of a loop {lean}`γ` with a raw cap {lean}`D`, for a two-form {lean}`σ` and a
time-dependent Hamiltonian {lean}`Ham`: minus the area of {lean}`D` plus
$`\int_0^1 \operatorname{Ham}(t, \gamma(t))\,dt`. The raw cap is oriented from {lean}`γ` to its
centre, so minus its area is the area of the disc from its centre to {lean}`γ`, as in
{name}`TauCeti.cappedLoopAction`. It is defined for loops with a smooth based cap ({lean}`h`), like
{name}`TauCeti.Floer.RawCap.area`. -/
def action (σ : RoughForm I M ℝ 2) (Ham : ℝ → M → ℝ) (h : ∃ u, IsSmoothBasedCap I γ u)
    (D : RawCap γ) : ℝ :=
  -RawCap.area σ h D + ∫ t in 0..1, Ham t (γ.extend t)

/-- The defining equation of {name}`TauCeti.Floer.RawCap.action`. -/
theorem action_def (σ : RoughForm I M ℝ 2) (Ham : ℝ → M → ℝ) (h : ∃ u, IsSmoothBasedCap I γ u)
    (D : RawCap γ) :
    action σ Ham h D = -RawCap.area σ h D + ∫ t in 0..1, Ham t (γ.extend t) :=
  (rfl)

/-- *The action of a smooth cap.* For a closed $`C^1` two-form, the action of the raw cap of a
smooth based cap {lean}`u` is the capped action of {lean}`γ` with the disc {lean}`u` run backwards,
from its centre to {lean}`γ`. -/
theorem action_homotopyClass (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) (Ham : ℝ → M → ℝ)
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) :
    action σ Ham ⟨u, hu⟩ hu.homotopyClass =
      cappedLoopAction σ Ham (fun t ↦ u (0, t)) (u ∘ Prod.map (fun s ↦ 1 - s) id) := by
  rw [hu.cappedLoopAction_comp_prodMap_one_sub hσ hdσ, action_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [γ.extend_apply ht, hu.apply_zero ⟨t, ht⟩]

/-- *The recapping law.* Gluing a sphere $`a \in \pi_2(M, x)` to a raw cap, with the orientation of
the cap, lowers the action by the integral of a closed $`C^1` two-form over {lean}`a`. -/
theorem action_vadd (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) (Ham : ℝ → M → ℝ)
    (h : ∃ u, IsSmoothBasedCap I γ u) (a : Additive (π_ 2 M x)) (D : RawCap γ) :
    action σ Ham h (a +ᵥ D) = -sphereIntegralHom x hσ hdσ a + action σ Ham h D := by
  rw [action_def, action_def, RawCap.area_vadd hσ hdσ h]
  ring

/-- *Two raw caps differ by a sphere.* The actions of two raw caps of {lean}`γ` differ by minus the
integral of a closed $`C^1` two-form over the sphere by which they differ. -/
theorem action_sub_action (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) (Ham : ℝ → M → ℝ)
    (h : ∃ u, IsSmoothBasedCap I γ u) (D' D : RawCap γ) :
    action σ Ham h D' - action σ Ham h D = -sphereIntegralHom x hσ hdσ (D' -ᵥ D) := by
  rw [action_def, action_def, ← RawCap.area_sub_area hσ hdσ h]
  ring

/-- *The action does not depend on the cap when the form vanishes on spheres*, as for a
symplectically aspherical form. -/
theorem action_eq_action_of_vanishesOnSpheres (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hS : VanishesOnSpheres σ) (Ham : ℝ → M → ℝ) (h : ∃ u, IsSmoothBasedCap I γ u)
    (D' D : RawCap γ) : action σ Ham h D' = action σ Ham h D := by
  rw [← sub_eq_zero, action_sub_action hσ hdσ, sphereIntegralHom_apply,
    hS.sphereIntegral_eq_zero, neg_zero]

/-- *Normalization.* Adding a function {lean}`f` of time to the Hamiltonian adds $`\int_0^1 f` to
the action, for an integrable {lean}`f` and a Hamiltonian that is integrable along {lean}`γ`. -/
theorem action_add_const (σ : RoughForm I M ℝ 2) {Ham : ℝ → M → ℝ} {f : ℝ → ℝ}
    (hHam : IntervalIntegrable (fun t ↦ Ham t (γ.extend t)) MeasureTheory.volume 0 1)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) (h : ∃ u, IsSmoothBasedCap I γ u)
    (D : RawCap γ) :
    action σ (fun t y ↦ Ham t y + f t) h D = action σ Ham h D + ∫ t in 0..1, f t := by
  rw [action_def, action_def, intervalIntegral.integral_add hHam hf]
  ring

/-- *The action of the reflected cap.* Let {lean}`Ham'` be the reflected Hamiltonian,
$`\operatorname{Ham}'(t) = -\operatorname{Ham}(1 - t)`, which is $`H^\vee_t = -H_{-t}` for a
Hamiltonian {lean}`H` of period one in time. Then the action for {lean}`Ham'` of the reflected raw
cap {lean}`RawCap.reflect D` of the reversed loop {lean}`γ.symm` is minus the action for {lean}`Ham`
of {lean}`D`: both the area term ({name}`TauCeti.Floer.RawCap.area_reflect`) and the Hamiltonian
term change sign. -/
theorem action_reflect (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) {Ham Ham' : ℝ → M → ℝ}
    (hHam : ∀ t y, Ham' t y = -Ham (1 - t) y) (h : ∃ u, IsSmoothBasedCap I γ u)
    (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (D : RawCap γ) :
    action σ Ham' h' (reflect D) = -action σ Ham h D := by
  have hint : ∫ t in 0..1, Ham' t (γ.symm.extend t) = -∫ t in 0..1, Ham t (γ.extend t) := by
    simp_rw [hHam, Path.extend_symm_apply, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ Ham t (γ.extend t)) 1, sub_self,
      sub_zero]
  rw [action_def, action_def, RawCap.area_reflect hσ hdσ h h', hint]
  ring

end RawCap

namespace IsSmoothBasedCap

/-- *The seamed action of a smooth based cap is minus its capped action.* For a closed $`C^1`
two-form {lean}`σ` and a time-dependent Hamiltonian {lean}`Ham`, the action
$`A_H(\gamma, u) = \int_u \sigma - \int_0^1 \operatorname{Ham}(t, \gamma(t))\,dt` of a loop
{lean}`γ` measured against a smooth based cap {lean}`u` ({name}`TauCeti.cylinderAction`), the action
of the Floer theory of the identity read through reference cylinders, is minus the capped action
$`-\int_{[u]} \sigma + \int_0^1 \operatorname{Ham}(t, \gamma(t))\,dt` of the raw cap of {lean}`u`.
-/
theorem cylinderAction_eq_neg_action_homotopyClass (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (Ham : ℝ → M → ℝ) {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) :
    cylinderAction σ Ham u = -RawCap.action σ Ham ⟨u, hu⟩ hu.homotopyClass := by
  rw [RawCap.action_homotopyClass hσ hdσ Ham hu, hu.cappedLoopAction_comp_prodMap_one_sub hσ hdσ,
    RawCap.area_homotopyClass hσ hdσ hu, cylinderAction_def]
  ring

end IsSmoothBasedCap

end Raw

/-! ### The action of a cap class -/

namespace SphericalCapClass

open AlgebraicTopology

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] {x : M} {γ : Ω M x}
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- The *capped action* of a loop {lean}`γ` with a cap class, for a closed $`C^1` two-form
{lean}`σ`, a time-dependent Hamiltonian {lean}`Ham` and a homomorphism {lean}`ω` on
$`H_2(M; \mathbb{Z})` that agrees with the integral of {lean}`σ` on the Hurewicz classes of spheres
({lean}`hω`): minus the area {name}`TauCeti.Floer.SphericalCapClass.area` of the cap class plus
$`\int_0^1 \operatorname{Ham}(t, \gamma(t))\,dt`, as for raw caps in
{name}`TauCeti.Floer.RawCap.action`. It is the action of any raw cap in the class
({forward}`TauCeti.Floer.SphericalCapClass.action_mk`). -/
def action (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a) (Ham : ℝ → M → ℝ)
    (h : ∃ u, IsSmoothBasedCap I γ u) (q : SphericalCapClass ω c γ) : ℝ :=
  -area hσ hdσ hω h q + ∫ t in 0..1, Ham t (γ.extend t)

variable (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
  (Ham : ℝ → M → ℝ) (h : ∃ u, IsSmoothBasedCap I γ u)

/-- The capped action of a cap class is minus its area plus the Hamiltonian term. -/
theorem action_eq_neg_area_add (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω Ham h q = -area hσ hdσ hω h q + ∫ t in 0..1, Ham t (γ.extend t) :=
  (rfl)

/-- The action of the cap class of a raw cap is the action of the raw cap. -/
@[simp]
theorem action_mk (D : RawCap γ) :
    action hσ hdσ hω Ham h (mk ω c D) = RawCap.action σ Ham h D := by
  rw [action_eq_neg_area_add, area_mk, RawCap.action_def]

/-- *The constant cap class has action $`0` for the zero Hamiltonian.* The class of the constant cap
of the constant loop at {lean}`x` has area $`0`, the integral of {lean}`σ` over a constant map, and
the Hamiltonian term vanishes. -/
theorem action_zero_mk_refl
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a) :
    action hσ hdσ hω 0 ⟨_, isSmoothBasedCap_refl x⟩
      (mk ω c (isSmoothBasedCap_refl (I := I) x).homotopyClass) = 0 := by
  rw [action_eq_neg_area_add, area_mk, RawCap.area_homotopyClass hσ hdσ, rectangleIntegral_const]
  simp

/-- *Two cap classes differ by a class of the period group.* The actions of two cap classes of
{lean}`γ` differ by minus the area of the class by which they differ. -/
theorem action_sub_action (q' q : SphericalCapClass ω c γ) :
    action hσ hdσ hω Ham h q' - action hσ hdσ hω Ham h q = -PeriodGroup.area _ _ (q' -ᵥ q) := by
  rw [action_eq_neg_area_add, action_eq_neg_area_add, ← area_sub_area hω h]
  ring

/-- *A cap class is determined by its action and Chern number.* Two cap classes of {lean}`γ` are
equal exactly when they have the same capped action and the class of the period group by which they
differ has zero first Chern number. -/
theorem eq_iff_action_eq_and_chern_vsub_eq_zero {q' q : SphericalCapClass ω c γ} :
    q' = q ↔ action hσ hdσ hω Ham h q' = action hσ hdσ hω Ham h q ∧
      PeriodGroup.chern _ _ (q' -ᵥ q) = 0 := by
  rw [← SphericalCapClass.vsub_eq_zero_iff_eq, PeriodGroup.ext_iff, map_zero, map_zero,
    ← sub_eq_zero (a := action _ _ _ _ _ _), action_sub_action, neg_eq_zero]

/-- *Transport of the capped action along a smooth cylinder.* Gluing a smooth based homotopy
{lean}`w` from {lean}`γ₀` to {lean}`γ` to a cap class of {lean}`γ` changes its capped action by
minus the integral of {lean}`σ` over {lean}`w`, and by the change of the Hamiltonian term from
{lean}`γ` to {lean}`γ₀`. -/
theorem action_glue {γ₀ : Ω M x} {w : ℝ × ℝ → M} (hw : IsSmoothBasedHomotopy I γ₀ γ w)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω Ham h₀ (glue hw.homotopyClass q) =
      action hσ hdσ hω Ham h q - rectangleIntegral σ w (0, 0) (1, 1) +
        ((∫ t in 0..1, Ham t (γ₀.extend t)) - ∫ t in 0..1, Ham t (γ.extend t)) := by
  rw [action_eq_neg_area_add, action_eq_neg_area_add, area_glue hω h hw h₀]
  ring

/-- *The capped action of cap classes glued to a smooth pair of pants.* Let {lean}`w` be a smooth
based homotopy from {lean}`γ₀` to the collared concatenation of {lean}`γ₁` and {lean}`γ₂`. Gluing
cap classes {lean}`q₁` of {lean}`γ₁` and {lean}`q₂` of {lean}`γ₂` to it gives a cap class of
{lean}`γ₀` whose action, for the Hamiltonian {lean}`Ham₀` at the output, is the sum of the actions
of {lean}`q₁` and {lean}`q₂`, for the Hamiltonians {lean}`Ham₁` and {lean}`Ham₂` at the inputs,
minus the integral of {lean}`σ` over {lean}`w`, plus the change of the Hamiltonian terms. -/
theorem action_pantsGlue {γ₀ γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (Ham₀ Ham₁ Ham₂ : ℝ → M → ℝ)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    action hσ hdσ hω Ham₀ h₀
        (pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) q₁ q₂) =
      action hσ hdσ hω Ham₁ h₁ q₁ + action hσ hdσ hω Ham₂ h₂ q₂ -
          rectangleIntegral σ w (0, 0) (1, 1) +
        ((∫ t in 0..1, Ham₀ t (γ₀.extend t)) - (∫ t in 0..1, Ham₁ t (γ₁.extend t)) -
          ∫ t in 0..1, Ham₂ t (γ₂.extend t)) := by
  rw [action_eq_neg_area_add, action_eq_neg_area_add, action_eq_neg_area_add,
    area_pantsGlue hω hw h₀ h₁ h₂]
  ring

/-- *The action of the reflected cap class.* For the reflected Hamiltonian
$`\operatorname{Ham}'(t) = -\operatorname{Ham}(1 - t)`, the action of the reflected cap class of the
reversed loop {lean}`γ.symm` is minus the action of the cap class. -/
theorem action_reflect {Ham' : ℝ → M → ℝ} (hHam : ∀ t y, Ham' t y = -Ham (1 - t) y)
    (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω Ham' h' (reflect q) = -action hσ hdσ hω Ham h q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, action_mk, action_mk, RawCap.action_reflect hσ hdσ hHam h h']

/-- *The action of cap classes of equal loops.* The identification
{name}`TauCeti.Floer.SphericalCapClass.congrLoop` of the cap classes of {lean}`γ` with those of a
loop {lean}`γ'` with the same values, based at a propositionally equal point, preserves the capped
action. -/
theorem action_congrLoop {x' : M} (hx : x = x') {γ' : Ω M x'} (hγ : ∀ t, γ t = γ' t)
    (hω' : ∀ a, ω (hurewiczIntHom M x' 1 a) = sphereIntegralHom x' hσ hdσ a)
    (h' : ∃ u, IsSmoothBasedCap I γ' u) (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω' Ham h' (congrLoop hx hγ q) = action hσ hdσ hω Ham h q := by
  subst hx
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rw [congrLoop_refl]

variable [PathConnectedSpace M]

/-- *The recapping law on cap classes.* Recapping a cap class by a class {lean}`B` of the period
group lowers its action by the area of {lean}`B`. -/
@[simp]
theorem action_vadd (B : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω Ham h (B +ᵥ q) = -PeriodGroup.area _ _ B + action hσ hdσ hω Ham h q := by
  rw [action_eq_neg_area_add, action_eq_neg_area_add, area_vadd hω h]
  ring

/-- *A cap class is determined by its action when the area is injective on the period group*, as
when the first Chern number vanishes on spherical classes
({name}`TauCeti.Floer.PeriodGroup.area_injective_of_chern_eq_zero`). -/
theorem action_injective
    (hinj : Function.Injective (PeriodGroup.area _ _ : SphericalPeriodGroup ω c →+ ℝ)) :
    Function.Injective (action (c := c) hσ hdσ hω Ham h) := by
  have : Nonempty (RawCap γ) := ⟨h.choose_spec.homotopyClass⟩
  refine AddTorsor.injective_of_forall_vadd_eq_add (δ := -PeriodGroup.area _ _)
    (action_vadd hω Ham h) fun B B' hB ↦ hinj ?_
  simpa using hB

end SphericalCapClass

end TauCeti.Floer

end CapClass
