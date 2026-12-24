/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
public import TauCeti.Geometry.Symplectic.Floer.Cap.Loop
public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
public import TauCeti.Topology.PathSpace.CollaredTrans
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Topology.Homotopy.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic area of raw caps

Let $`M` be a compact boundaryless manifold, $`\varphi` a closed $`C^1` two-form on $`M`, for
instance the symplectic form of a closed symplectic manifold, and $`\gamma` a loop in $`M` based at
$`x`. The raw caps of $`\gamma` ($`\operatorname{RawCap}(\gamma)`) are homotopy classes of
continuous discs bounding $`\gamma`, and they form a torsor under $`\pi_2(M, x)`
({name}`TauCeti.Floer.RawCap.instAddTorsor`). The integral of $`\varphi` over the classes of
$`\pi_2(M, x)` is the homomorphism {name}`TauCeti.sphereIntegralHom`. This file defines the integral
of $`\varphi` over a raw cap and proves that it obeys the recapping law for this homomorphism, and
that gluing a smooth cylinder of loops, or a smooth pair of pants, to raw caps adds the integral of
$`\varphi` over the cylinder or the pair of pants.

A *smooth based cap* of $`\gamma` ({forward}`TauCeti.Floer.IsSmoothBasedCap`) is a smooth map
$`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, with $`u (0, t) = \gamma t`,
$`u(1, t) = x` and $`u(s, 0) = x` for $`s, t \in [0, 1]`: a disc bounding $`\gamma`, swept out from
$`\gamma` at $`s = 0` to its centre at $`s = 1` through loops based at $`x`. Periodicity makes two
smooth based caps of $`\gamma` agree along the whole line $`s = 0`, so that they glue smoothly. The
raw cap of a smooth based cap $`u` is its homotopy class
{forward (full := TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass)}`IsSmoothBasedHomotopy.homotopyClass`,
the class of the path $`s \mapsto u (s, \cdot)` in the loop space.

* *Two smooth caps differ by the sphere they bound.* For two smooth based caps $`u` and $`u'` of
  $`\gamma`, the sphere
  $`\operatorname{homotopyClass}(u') \mathbin{-_{\mathrm{v}}} \operatorname{homotopyClass}(u)` is
  represented by the concatenation of $`u` run backwards and $`u'`
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_vsub_homotopyClass_toMul`), which is
  smooth after the reparametrization of {name}`TauCeti.rectangleTrans`
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.contMDiff_rectangleTrans`). So the integral of
  $`\varphi` over this sphere is $`\int u'^* \varphi - \int u^* \varphi`, the integrals being over
  the unit square
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.sphereIntegral_homotopyClass_vsub_homotopyClass`), by
  {name}`TauCeti.sphereIntegral_mk_of_contMDiff`.
* *The area of a raw cap.* If $`\gamma` has a smooth based cap $`u_0` (witnessing $`h`), the area of
  a raw cap $`D` is
  $`\operatorname{RawCap.area}(\varphi, h, D) = \int u_0^* \varphi + \int_{D -_v u_0.\operatorname{homotopyClass}} \varphi`.
  The area is only defined for loops with a smooth based cap. It does not depend on $`u_0`: the
  area of the raw cap of every smooth based cap $`u` is $`\int u^* \varphi`
  ({forward}`TauCeti.Floer.RawCap.area_homotopyClass`).
* *The recapping law.* Gluing a sphere $`a \in \pi_2(M, x)` to a raw cap adds the integral of
  $`\varphi` over $`a` to its area,
  $`\operatorname{area}(a \mathbin{+_{\mathrm{v}}} D) = \int_a \varphi + \operatorname{area}(D)`
  ({forward}`TauCeti.Floer.RawCap.area_vadd`), and the areas of two raw caps differ by the integral
  over the sphere by which they differ ({forward}`TauCeti.Floer.RawCap.area_sub_area`).
* *The gluing law.* A *smooth based homotopy* from a loop $`\gamma_1` to a loop $`\gamma_2`
  ({forward}`TauCeti.Floer.IsSmoothBasedHomotopy`) is a smooth cylinder $`w`, $`1`-periodic in $`t`,
  from $`\gamma_1` at $`s = 0` to $`\gamma_2` at $`s = 1`, whose seam $`t = 0` stays at $`x`; a
  smooth based cap is one ending at the constant loop. Two smooth based homotopies glue to their
  concatenation
  {forward (full := TauCeti.Floer.IsSmoothBasedHomotopy.rectangleTrans)}`rectangleTrans`
  ({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleTrans`), whose homotopy class is the
  composite of theirs ({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass_rectangleTrans`).
  The homotopy class
  {forward (full := TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass)}`IsSmoothBasedHomotopy.homotopyClass`
  glues to raw caps $`D` of $`\gamma_2`, giving the raw caps
  $`\operatorname{homotopyClass}(w) \gg D` of $`\gamma_1`. On smooth caps $`u` of $`\gamma_2` this
  is the class of the concatenation
  {forward_lean (ns := TauCeti.Floer.IsSmoothBasedCap)}`rectangleTrans w u`, a smooth based cap of
  $`\gamma_1`, so gluing a cylinder to a cap adds its integral to the area,
  $`\operatorname{area}(w \gg D) = \int w^* \varphi + \operatorname{area}(D)`
  ({forward}`TauCeti.Floer.RawCap.area_homotopyClass_comp`), and cutting it off subtracts it
  ({forward}`TauCeti.Floer.RawCap.area_inv_homotopyClass_comp`). The energy identity of a Floer
  cylinder has the area $`\int w^* \omega` as its topological term; when the cylinder is a smooth
  based homotopy, this law rewrites that term as the difference
  $`\operatorname{area}(w \gg D) - \operatorname{area}(D)` of the areas of raw caps of its two ends,
  the form in which actions of capped orbits enter capped Floer theory.
* *The gluing law for pairs of pants.* The concatenation $`\gamma_1 \cdot \gamma_2` of two loops is
  not smooth where they meet, so a smooth pair of pants with inputs $`\gamma_1`, $`\gamma_2` and
  output $`\gamma_0` is taken to be a smooth based homotopy $`w` from $`\gamma_0` to their collared
  concatenation $`\operatorname{collaredTrans}(\gamma_1, \gamma_2)` ({name}`Path.collaredTrans`, in
  {module}`TauCeti.Topology.PathSpace.CollaredTrans`), the concatenation reparametrized to rest near
  its ends and its junction. Its class as a pair of pants
  $`\gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` is
  {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass` of $`w` followed by the inverse of
  the reparametrization class $`\operatorname{collaredTransHom}(\gamma_1, \gamma_2)`. Smooth based
  caps $`u_1`, $`u_2` of $`\gamma_1`, $`\gamma_2` placed side by side
  ({name}`TauCeti.loopwiseTrans`) form a smooth based cap of
  $`\operatorname{collaredTrans}(\gamma_1, \gamma_2)`
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.loopwiseTrans`), whose raw cap is the product of the raw
  caps of $`u_1` and $`u_2` in the H-space $`\Omega M x`, conjugated by
  {name}`Path.collaredTransHom`
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_loopwiseTrans`), and whose integral is the
  sum of theirs ({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleIntegral_loopwiseTrans`). So
  raw caps placed side by side along the reparametrization class add their areas
  ({forward}`TauCeti.Floer.RawCap.area_pantsGlue_inv_collaredTransHom`), and gluing raw caps $`D_1`,
  $`D_2` to the pair of pants with {name}`TauCeti.Floer.RawCap.pantsGlue` adds the integral of
  $`\varphi` over $`w` to the sum of their areas,
  $`\operatorname{area}(\operatorname{pantsGlue}(P, D_1, D_2)) = \int w^* \varphi + \operatorname{area}(D_1) + \operatorname{area}(D_2)`
  ({forward}`TauCeti.Floer.RawCap.area_pantsGlue`). For a smooth based pair of pants, this is the
  form the area term $`\int w^* \omega` takes in terms of the areas of caps of its three ends.
* *The reflected cap.* The raw cap of the reflected smooth cap $`(s, t) \mapsto u (s, -t)` of the
  reversed loop is the reflected raw cap
  ({forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_comp_prodMap_neg`), and reflection negates
  the area of raw caps ({forward}`TauCeti.Floer.RawCap.area_reflect`), since it reverses the
  orientation of the disc.
* *The area of a cap class.* Let $`\omega` and $`c` be homomorphisms on $`H_2(M; \mathbb{Z})`
  defining the period group $`\Gamma = \operatorname{SphericalPeriodGroup}(\omega, c)`, and suppose
  that $`\omega` of the Hurewicz class of every sphere $`a` is $`\int_a \sigma`, for a closed $`C^1`
  real two-form $`\sigma`. Then the area of raw caps descends to the cap classes
  $`\operatorname{SphericalCapClass}(\omega, c, \gamma)`
  ({forward}`TauCeti.Floer.SphericalCapClass.area`). Recapping by $`B \in \Gamma` adds the area of
  $`B` ({forward}`TauCeti.Floer.SphericalCapClass.area_vadd`), and gluing a smooth cylinder or a
  smooth pair of pants to cap classes adds its integral
  ({forward}`TauCeti.Floer.SphericalCapClass.area_glue`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_pantsGlue`), and reflecting it negates its area
  ({forward}`TauCeti.Floer.SphericalCapClass.area_reflect`).

The recapping law is the hypothesis of {name}`TauCeti.Floer.CapClass.lift`, with the area
homomorphism {name}`TauCeti.sphereIntegralHom` on the group $`\pi_2(M, x)` of spheres. The area is
measured with the cap oriented from $`\gamma` to its centre, as for {name}`TauCeti.capArea`; the
capped action {name}`TauCeti.cappedLoopAction` uses the disc oriented from its centre to $`\gamma`,
so for a smooth based cap $`hu : \operatorname{IsSmoothBasedCap}(I, \gamma, u)` its area term is
$`-\operatorname{RawCap.area}(\varphi, \langle u, hu \rangle, hu.\operatorname{homotopyClass})`
({forward}`TauCeti.Floer.IsSmoothBasedCap.cappedLoopAction_comp_prodMap_one_sub`).

## Main definitions

* $`\operatorname{IsSmoothBasedCap}(I, \gamma, u)`: $`u` is a smooth based cap of $`\gamma`.
* $`\operatorname{IsSmoothBasedHomotopy}(I, \gamma_1, \gamma_2, w)`: $`w` is a smooth based homotopy
  of loops from $`\gamma_1` to $`\gamma_2`.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass`: its class in the fundamental
  groupoid of the loop space; for a smooth based cap, its raw cap.
* {forward}`TauCeti.Floer.RawCap.area` $`(\varphi, h, D)`: the integral of $`\varphi` over a raw
  cap $`D` of a loop with a smooth based cap ($`h`).
* {forward}`TauCeti.Floer.SphericalCapClass.area`: the area of a loop with a cap class.

## Main results

* {forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_vsub_homotopyClass_toMul`: two smooth based
  caps differ by the sphere represented by their concatenation.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_genLoop_homotopyClass_vsub_homotopyClass`: a
  generalized loop representing the sphere bounded by two smooth based caps.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.sphereIntegral_homotopyClass_vsub_homotopyClass`: two
  smooth based caps differ by a sphere whose integral is the difference of their integrals.
* {forward}`TauCeti.Floer.RawCap.area_homotopyClass`: the area of the raw cap of a smooth based cap
  is its integral.
* {forward}`TauCeti.Floer.RawCap.area_vadd`: the recapping law.
* {forward}`TauCeti.Floer.RawCap.area_sub_area`: two raw caps have areas differing by the integral
  over the sphere by which they differ.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.comp_prodMap_neg`,
  {forward}`TauCeti.Floer.IsSmoothBasedCap.comp_prodMap_neg`: reversing the loop direction,
  $`(s, t) \mapsto w (s, -t)`, gives a smooth based homotopy of the reversed loops, and the
  reflected cap of the reversed loop.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_comp_prodMap_neg`: the raw cap of the
  reflected cap is the reflected raw cap.
* {forward}`TauCeti.Floer.RawCap.reflect_eq_vadd_homotopyClass`: the reflection of a raw cap,
  written against the raw cap of a smooth based cap.
* {forward}`TauCeti.Floer.RawCap.area_reflect`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_reflect`: reflection negates the area.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleTrans`,
  {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass_rectangleTrans`: two smooth based
  homotopies glue to a smooth based homotopy, whose homotopy class is the composite of theirs.
* {forward}`TauCeti.Floer.RawCap.area_homotopyClass_comp`,
  {forward}`TauCeti.Floer.RawCap.area_inv_homotopyClass_comp`: gluing a smooth based homotopy to a
  raw cap adds its integral to the area, and cutting it off subtracts it.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.loopwiseTrans`,
  {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass_loopwiseTrans`: two smooth based
  homotopies placed side by side form a smooth based homotopy between collared concatenations, whose
  class is the product of theirs in the H-space $`\Omega M x`, conjugated by
  {name}`Path.collaredTransHom`; {forward}`TauCeti.Floer.IsSmoothBasedCap.loopwiseTrans` and
  {forward}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_loopwiseTrans` for caps, and
  {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_collaredTrans`: the collared concatenation of two
  loops with smooth based caps has one.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleIntegral_loopwiseTrans`: the integral over
  smooth based homotopies placed side by side is the sum of their integrals.
* {forward}`TauCeti.Floer.RawCap.area_pantsGlue_inv_collaredTransHom`: raw caps placed side by side
  add their areas.
* {forward}`TauCeti.Floer.RawCap.area_pantsGlue`: gluing raw caps to a smooth pair of pants adds its
  integral to the sum of their areas.
* {forward}`TauCeti.Floer.SphericalCapClass.area_vadd`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_sub_area`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_glue`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_pantsGlue_inv_collaredTransHom`,
  {forward}`TauCeti.Floer.SphericalCapClass.area_pantsGlue`: the recapping and gluing laws of the
  area of cap classes.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the action of capped loops and its recapping law.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  Section 11.1 (the symplectic area of spherical classes and capped loops).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes and energy of pairs of pants relative to caps of their boundary orbits.
-/

public section

noncomputable section

open Set CategoryTheory HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : M} {γ : Ω M x}

/-! ### Smooth based homotopies of loops -/

variable (I) in
/-- A *smooth based homotopy* of loops from {lean}`γ₁` to {lean}`γ₂`, both based at {lean}`x`: a
smooth map $`w : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in its second coordinate, which
runs along {lean}`γ₁` for $`s = 0` and along {lean}`γ₂` for $`s = 1`, and sends the edge $`t = 0` of
the unit square to {lean}`x`. The loops $`w (s, \cdot)` are based at {lean}`x`, so
$`s \mapsto w (s, \cdot)` is a path in the loop space from {lean}`γ₁` to {lean}`γ₂`: a cylinder
whose seam stays at the base point. A smooth based cap is a smooth based homotopy to the constant
loop ({forward}`TauCeti.Floer.IsSmoothBasedCap`). -/
structure IsSmoothBasedHomotopy (γ₁ γ₂ : Ω M x) (w : ℝ × ℝ → M) : Prop where
  /-- A smooth based homotopy is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w
  /-- A smooth based homotopy is $`1`-periodic in its second coordinate. -/
  apply_add_one : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z
  /-- A smooth based homotopy starts at the first loop. -/
  apply_zero : ∀ t : unitInterval, w (0, t) = γ₁ t
  /-- A smooth based homotopy ends at the second loop. -/
  apply_one : ∀ t : unitInterval, w (1, t) = γ₂ t
  /-- The seam $`t = 0` stays at the base point. -/
  apply_seam : ∀ s : unitInterval, w (s, 0) = x

namespace IsSmoothBasedHomotopy

variable {γ₁ γ₂ γ₃ : Ω M x} {w v : ℝ × ℝ → M}

/-- The edge $`t = 1` of a smooth based homotopy stays at the base point. -/
theorem apply_seam_one (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (s : unitInterval) :
    w (s, 1) = x := by
  simpa using (hw.apply_add_one (s, 0)).trans (hw.apply_seam s)

/-- The path $`s \mapsto w (s, \cdot)` in the loop space of a smooth based homotopy {lean}`w`, from
{lean}`γ₁` to {lean}`γ₂`. -/
def toPath (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) : Path γ₁ γ₂ :=
  Path.ofContinuousFamily (fun s t : unitInterval ↦ w (s, t))
    (hw.contMDiff.continuous.comp (by fun_prop)) hw.apply_seam hw.apply_seam_one
    (fun t ↦ by rw [Icc.coe_zero, hw.apply_zero])
    (fun t ↦ by rw [Icc.coe_one, hw.apply_one])

@[simp]
theorem toPath_apply (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (s t : unitInterval) :
    hw.toPath s t = w (s, t) :=
  Path.ofContinuousFamily_apply _ _ _ _ _ _ s t

/-- The homotopy class of a smooth based homotopy: the class of its path in the loop space, a
morphism from {lean}`γ₁` to {lean}`γ₂` in the fundamental groupoid of {lean}`Ω M x`. It glues to raw
caps of {lean}`γ₂` to give raw caps {lean}`hw.homotopyClass` followed by $`D` of {lean}`γ₁`. -/
def homotopyClass (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    (⟨γ₁⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨γ₂⟩ :=
  Path.Homotopic.Quotient.mk hw.toPath

theorem homotopyClass_def (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    hw.homotopyClass = Path.Homotopic.Quotient.mk hw.toPath :=
  (rfl)

/-- The end $`s = 1` of a smooth based homotopy to {lean}`γ₂` agrees along the whole line with the
start of a smooth based homotopy from {lean}`γ₂`: both are the periodic extension of {lean}`γ₂`. -/
theorem apply_one_eq_apply_zero (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hv : IsSmoothBasedHomotopy I γ₂ γ₃ v) (t : ℝ) : w (1, t) = v (0, t) :=
  congrFun (Function.Periodic.eq_of_eqOn_Ico (f := fun t ↦ w (1, t)) (g := fun t ↦ v (0, t))
    (fun t ↦ hw.apply_add_one (1, t)) (fun t ↦ hv.apply_add_one (0, t)) one_pos 0 <| by
      rw [zero_add]
      exact fun t ht ↦
        (hw.apply_one ⟨t, ht.1, ht.2.le⟩).trans (hv.apply_zero ⟨t, ht.1, ht.2.le⟩).symm) t

/-- A smooth based homotopy from {lean}`γ₁` to {lean}`γ₂` run backwards is a smooth based homotopy
from {lean}`γ₂` to {lean}`γ₁`. -/
theorem comp_prodMap_one_sub (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    IsSmoothBasedHomotopy I γ₂ γ₁ (w ∘ Prod.map (fun s ↦ 1 - s) id) where
  contMDiff := hw.contMDiff.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff
  apply_add_one z := hw.apply_add_one (1 - z.1, z.2)
  apply_zero t := by simpa using hw.apply_one t
  apply_one t := by simpa using hw.apply_zero t
  apply_seam s := by simpa using hw.apply_seam (unitInterval.symm s)

/-- The path in the loop space of a smooth based homotopy run backwards is the reverse of its
path. -/
@[simp]
theorem toPath_comp_prodMap_one_sub (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    hw.comp_prodMap_one_sub.toPath = hw.toPath.symm :=
  Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦ by
    simp only [toPath_apply, Path.symm_apply, Function.comp_apply, Prod.map_apply, id_eq,
      unitInterval.coe_symm_eq]

/-- The homotopy class of a smooth based homotopy run backwards is the inverse of its homotopy
class. -/
@[simp]
theorem homotopyClass_comp_prodMap_one_sub (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    hw.comp_prodMap_one_sub.homotopyClass = inv hw.homotopyClass := by
  rw [homotopyClass_def, homotopyClass_def, toPath_comp_prodMap_one_sub, ← Groupoid.inv_eq_inv]
  -- In the fundamental groupoid, `Groupoid.inv ⟦P⟧` is `⟦P.symm⟧` by definition.
  rfl

/-- By periodicity, a smooth based homotopy takes the same value at $`(s, -t)` and $`(s, 1 - t)`. -/
theorem apply_neg (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (s t : ℝ) : w (s, -t) = w (s, 1 - t) := by
  rw [← hw.apply_add_one (s, -t), neg_add_eq_sub]

/-- A smooth based homotopy from {lean}`γ₁` to {lean}`γ₂` with its loop direction reversed,
$`(s, t) \mapsto w (s, -t)`, is a smooth based homotopy from the reversed loop {lean}`γ₁.symm` to
{lean}`γ₂.symm`. For a smooth based cap of a loop this is the reflected cap of the reflected loop
$`t \mapsto \gamma (-t)`. -/
theorem comp_prodMap_neg (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    IsSmoothBasedHomotopy I γ₁.symm γ₂.symm (w ∘ Prod.map id Neg.neg) where
  contMDiff := hw.contMDiff.comp (contDiff_id.prodMap contDiff_neg).contMDiff
  apply_add_one z :=
    (hw.apply_neg z.1 (z.2 + 1)).trans (congrArg (fun t ↦ w (z.1, t)) (by ring))
  apply_zero t := by simpa [hw.apply_neg, Path.symm_apply] using hw.apply_zero (unitInterval.symm t)
  apply_one t := by simpa [hw.apply_neg, Path.symm_apply] using hw.apply_one (unitInterval.symm t)
  apply_seam s := by simpa using hw.apply_seam s

/-- The loop at time {lean}`s` of a smooth based homotopy with its loop direction reversed is the
reverse of its loop at time {lean}`s`. -/
@[simp]
theorem toPath_comp_prodMap_neg_apply (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (s : unitInterval) :
    hw.comp_prodMap_neg.toPath s = (hw.toPath s).symm :=
  Path.ext <| funext fun t ↦ by
    simp only [toPath_apply, Path.symm_apply, Function.comp_apply, Prod.map_apply, id_eq,
      hw.apply_neg, unitInterval.coe_symm_eq]

/-- *Reversing the loop direction negates the integral.* Reversing the loop direction of a smooth
based homotopy {lean}`w` changes the sign of the integral of a two-form over the unit square. -/
theorem rectangleIntegral_comp_prodMap_neg (φ : RoughForm I M F 2)
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    rectangleIntegral φ (w ∘ Prod.map id Neg.neg) (0, 0) (1, 1) =
      -rectangleIntegral φ w (0, 0) (1, 1) := by
  -- By periodicity, `w (s, -t) = w (s, 1 - t)`.
  have h : w ∘ Prod.map id Neg.neg = w ∘ Prod.map id (fun t ↦ 1 - t) :=
    funext fun z ↦ hw.apply_neg z.1 z.2
  rw [h, rectangleIntegral_comp_prodMap_id_one_sub φ (hw.contMDiff.mdifferentiable (by simp))]

/-- The concatenation of the paths in the loop space of two smooth based homotopies {lean}`w` and
{lean}`v`, reparametrized by {lean}`Path.transReparam id id`, is the path of their concatenation
{forward_lean (ns := TauCeti.Floer.IsSmoothBasedCap)}`rectangleTrans w v`. -/
private theorem trans_reparam_apply (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hv : IsSmoothBasedHomotopy I γ₂ γ₃ v) (s t : unitInterval) :
    (hw.toPath.trans hv.toPath).reparam (Path.transReparam id id)
        Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
        (Path.transReparam_one le_rfl) s t =
      rectangleTrans w v ((s : ℝ), (t : ℝ)) := by
  rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply,
    rectangleTrans_apply_eq_ite (hw.apply_one_eq_apply_zero hv)]
  split_ifs <;> simp [toPath_apply]

/-- *Gluing smooth based homotopies.* The concatenation
{forward_lean (ns := TauCeti.Floer.IsSmoothBasedCap)}`rectangleTrans w v` of a smooth based homotopy
{lean}`w` from {lean}`γ₁` to {lean}`γ₂` and a smooth based homotopy {lean}`v` from {lean}`γ₂` to
{lean}`γ₃` is a smooth based homotopy from {lean}`γ₁` to {lean}`γ₃`. -/
theorem rectangleTrans (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hv : IsSmoothBasedHomotopy I γ₂ γ₃ v) :
    IsSmoothBasedHomotopy I γ₁ γ₃ (rectangleTrans w v) where
  contMDiff := _root_.TauCeti.contMDiff_rectangleTrans (n := ⊤) hw.contMDiff hv.contMDiff
    (hw.apply_one_eq_apply_zero hv)
  apply_add_one := rectangleTrans_apply_add_snd hw.apply_add_one hv.apply_add_one
  apply_zero t := by rw [rectangleTrans_apply_zero, hw.apply_zero]
  apply_one t := by rw [rectangleTrans_apply_one, hv.apply_one]
  apply_seam s := by
    rcases lt_or_ge (s : ℝ) (2 / 3) with hs | hs
    · rw [rectangleTrans_eq_left (hw.apply_one_eq_apply_zero hv) hs, Function.comp_apply,
        Prod.map_apply, ← unitInterval.coe_smoothTransition]
      exact hw.apply_seam _
    · rw [rectangleTrans_eq_right (hw.apply_one_eq_apply_zero hv) (by simp only; linarith),
        Function.comp_apply, Prod.map_apply, ← unitInterval.coe_smoothTransition]
      exact hv.apply_seam _

/-- *The homotopy class of a glued homotopy.* The homotopy class of the concatenation of two
smooth based homotopies is the composite of their homotopy classes. -/
theorem homotopyClass_rectangleTrans (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hv : IsSmoothBasedHomotopy I γ₂ γ₃ v) :
    (hw.rectangleTrans hv).homotopyClass = hw.homotopyClass ≫ hv.homotopyClass := by
  rw [homotopyClass_def, homotopyClass_def, homotopyClass_def, FundamentalGroupoid.comp_eq,
    ← Path.Homotopic.Quotient.mk_trans]
  -- The path of the glued homotopy reparametrizes the concatenation of the two paths.
  have hrep : (hw.rectangleTrans hv).toPath =
      (hw.toPath.trans hv.toPath).reparam (Path.transReparam id id)
        Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
        (Path.transReparam_one le_rfl) :=
    Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦
      (toPath_apply _ s t).trans (trans_reparam_apply hw hv s t).symm
  rw [hrep]
  exact Quotient.sound ⟨(Path.Homotopy.reparam (hw.toPath.trans hv.toPath) _
    Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
    (Path.transReparam_one le_rfl)).symm⟩

end IsSmoothBasedHomotopy

/-! ### Smooth based caps -/

variable (I) in
/-- A *smooth based cap* of a loop {lean}`γ` based at {lean}`x`: a smooth based homotopy from
{lean}`γ` to the constant loop. It is a smooth map $`u : \mathbb{R} \times \mathbb{R} \to M`,
$`1`-periodic in its second coordinate, which starts at {lean}`γ` for $`s = 0`, ends at {lean}`x`
for $`s = 1`, and sends the edge $`t = 0` of the unit square to {lean}`x`. The loops $`u (s, \cdot)`
are based at {lean}`x`, so $`s \mapsto u (s, \cdot)` is a path in the loop space from {lean}`γ` to
the constant loop, a disc bounding {lean}`γ` with its centre at $`s = 1`. Periodicity makes
$`u (0, \cdot)` the periodic extension of {lean}`γ`, which is how the one-periodic orbits of a
Hamiltonian are parametrized. -/
abbrev IsSmoothBasedCap (γ : Ω M x) (u : ℝ × ℝ → M) : Prop :=
  IsSmoothBasedHomotopy I γ (Path.refl x) u

/-- The constant map is a smooth based cap of the constant loop. -/
theorem isSmoothBasedCap_refl (x : M) : IsSmoothBasedCap I (Path.refl x) fun _ ↦ x :=
  ⟨contMDiff_const, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace IsSmoothBasedCap

variable {u u' : ℝ × ℝ → M}

/-- Two smooth based caps of the same loop agree along the whole line $`s = 0`, where both are the
periodic extension of the loop. -/
theorem apply_zero_eq_apply_zero (hu : IsSmoothBasedCap I γ u) (hu' : IsSmoothBasedCap I γ u')
    (t : ℝ) : u (0, t) = u' (0, t) := by
  simpa using hu.comp_prodMap_one_sub.apply_one_eq_apply_zero hu' t

/-- *The reflected cap.* For a smooth based cap {lean}`u` of a loop {lean}`γ`, the map
$`(s, t) \mapsto u (s, -t)` is a smooth based cap of the reversed loop {lean}`γ.symm`,
$`t \mapsto \gamma (1 - t)`, the reflection of {lean}`γ` read as a one-periodic loop. -/
theorem comp_prodMap_neg (hu : IsSmoothBasedCap I γ u) :
    IsSmoothBasedCap I γ.symm (u ∘ Prod.map id Neg.neg) := by
  -- The reverse of the constant loop is the constant loop.
  simpa only [Path.refl_symm] using IsSmoothBasedHomotopy.comp_prodMap_neg hu

/-- *The collared cap.* For a smooth based cap {lean}`u` of {lean}`γ`, the map
{lean}`fun (s, t) ↦ u (collaredSmoothTransition s, t)`, which rests at {lean}`γ` for $`s \le 1/4`
and at the centre for $`s \ge 3/4`, is a smooth based cap of {lean}`γ`
({name}`TauCeti.collaredSmoothTransition`). -/
theorem comp_prodMap_collaredSmoothTransition (hu : IsSmoothBasedCap I γ u) :
    IsSmoothBasedCap I γ (u ∘ Prod.map collaredSmoothTransition id) where
  contMDiff := hu.contMDiff.comp
    (contDiff_prodMap_collaredSmoothTransition_comp contDiff_id le_rfl).contMDiff
  apply_add_one z := hu.apply_add_one (collaredSmoothTransition z.1, z.2)
  apply_zero t := by
    simpa [collaredSmoothTransition_eq_zero_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)] using
      hu.apply_zero t
  apply_one t := by
    simpa [collaredSmoothTransition_eq_one_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)] using
      hu.apply_one t
  apply_seam s := by
    have h := hu.apply_seam (collaredSmoothTransitionUnit s)
    rwa [coe_collaredSmoothTransitionUnit_eq] at h

/-- *The raw cap of the reflected cap is the reflected raw cap.* The homotopy class of the reflected
cap $`(s, t) \mapsto u (s, -t)` of {lean}`γ.symm` is the reflection
{name}`TauCeti.Floer.RawCap.reflect` of the homotopy class of {lean}`u`. -/
@[simp]
theorem homotopyClass_comp_prodMap_neg (hu : IsSmoothBasedCap I γ u) :
    hu.comp_prodMap_neg.homotopyClass = RawCap.reflect hu.homotopyClass := by
  rw [IsSmoothBasedHomotopy.homotopyClass_def, IsSmoothBasedHomotopy.homotopyClass_def,
    RawCap.reflect_mk]
  refine congrArg _ (Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦ ?_)
  rw [Path.cast_coe, Path.map_coe]
  simp [hu.apply_neg, Path.symm_apply]

/-- The generalized loop of the reparametrized double loop of two smooth based caps restricts their
concatenation {name}`rectangleTrans` to the unit square. -/
private theorem fromDoubleLoop_trans_reparam_apply (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u') (y : Fin 2 → unitInterval) :
    GenLoop.fromDoubleLoop ((hu.toPath.symm.trans hu'.toPath).reparam (Path.transReparam id id)
        Path.continuous_transReparam_id_id (Path.transReparam_zero le_rfl)
        (Path.transReparam_one le_rfl)) y =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)) := by
  rw [GenLoop.fromDoubleLoop_apply, ← hu.toPath_comp_prodMap_one_sub,
    IsSmoothBasedHomotopy.trans_reparam_apply]

/-- The concatenation {lean}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` of two smooth
based caps {lean}`u` and {lean}`u'` of the same loop, {lean}`u` run backwards followed by
{lean}`u'`, is smooth. -/
theorem contMDiff_rectangleTrans (hu : IsSmoothBasedCap I γ u) (hu' : IsSmoothBasedCap I γ u') :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u') :=
  (hu.comp_prodMap_one_sub.rectangleTrans hu').contMDiff

/-- *The sphere bounded by two smooth caps.* For smooth based caps {lean}`u` and {lean}`u'` of the
same loop, the sphere by which their raw caps differ is the class of any generalized loop
restricting their concatenation {lean}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'`,
{lean}`u` run backwards followed by {lean}`u'`, to the unit square. This concatenation is smooth
({name}`contMDiff_rectangleTrans`). -/
theorem homotopyClass_vsub_homotopyClass_toMul (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u') {p : Ω^ (Fin 2) M x}
    (hp : ∀ y, p y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))) :
    (hu'.homotopyClass -ᵥ hu.homotopyClass).toMul = ⟦p⟧ := by
  set β := hu.toPath.symm.trans hu'.toPath
  -- The sphere is the class of the double loop `β`: `u` run backwards, then `u'`.
  have hβ : hu'.homotopyClass -ᵥ hu.homotopyClass =
      .ofMul (fundamentalGroupLoopSpaceMulEquiv
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))) := by
    -- In the fundamental groupoid, `inv ⟦P⟧ ≫ ⟦P'⟧` is `⟦P.symm.trans P'⟧` by definition of
    -- its inverse and composition.
    rw [RawCap.vsub_def]
    rfl
  -- Reparametrizing `β` does not change its class, and makes it the smooth concatenation.
  have hrep : Path.Homotopic.Quotient.mk β = Path.Homotopic.Quotient.mk
      (β.reparam (Path.transReparam id id) Path.continuous_transReparam_id_id
        (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl)) :=
    Quotient.sound ⟨Path.Homotopy.reparam β _ _ _ _⟩
  rw [hβ, toMul_ofMul, hrep, fundamentalGroupLoopSpaceMulEquiv_fromPath_mk]
  exact congrArg _ <| GenLoop.ext _ _ fun y ↦
    (fromDoubleLoop_trans_reparam_apply hu hu' y).trans (hp y).symm

/-- For smooth based caps {lean}`u` and {lean}`u'` of the same loop, some generalized loop restricts
their concatenation {lean}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` to the unit square,
and it represents the sphere by which their raw caps differ. -/
theorem exists_genLoop_homotopyClass_vsub_homotopyClass (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u') :
    ∃ p : Ω^ (Fin 2) M x,
      (∀ y, p y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))) ∧
        hu'.homotopyClass -ᵥ hu.homotopyClass = Additive.ofMul ⟦p⟧ :=
  ⟨_, fromDoubleLoop_trans_reparam_apply hu hu',
    hu.homotopyClass_vsub_homotopyClass_toMul hu' (fromDoubleLoop_trans_reparam_apply hu hu')⟩

/-- *Two smooth caps differ by the sphere they bound.* For smooth based caps {lean}`u` and
{lean}`u'` of the same loop, the integral of a closed $`C^1` two-form over the sphere by which their
raw caps differ is the difference of their integrals over the unit square. -/
theorem sphereIntegral_homotopyClass_vsub_homotopyClass [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u') :
    sphereIntegral φ x (hu'.homotopyClass -ᵥ hu.homotopyClass).toMul =
      rectangleIntegral φ u' (0, 0) (1, 1) - rectangleIntegral φ u (0, 0) (1, 1) := by
  rw [hu.homotopyClass_vsub_homotopyClass_toMul hu' (fromDoubleLoop_trans_reparam_apply hu hu'),
    sphereIntegral_mk_of_contMDiff hφ hdφ (hu.contMDiff_rectangleTrans hu')
      (fromDoubleLoop_trans_reparam_apply hu hu'),
    rectangleIntegral_rectangleTrans_comp_prodMap_one_sub (hφ.of_le (by simp))
      (hu.contMDiff.of_le (by simp)) (hu'.contMDiff.of_le (by simp))
      (hu.apply_zero_eq_apply_zero hu')]

end IsSmoothBasedCap

section Reflect

variable {u : ℝ × ℝ → M}

/-- *Reflecting against a smooth cap.* Writing a raw cap {lean}`D` as the sphere
{lean}`D -ᵥ hu.homotopyClass` glued to the raw cap of a smooth based cap {lean}`u`, its reflection
is the reversed sphere glued to the raw cap of the reflected cap $`(s, t) \mapsto u (s, -t)`. -/
theorem RawCap.reflect_eq_vadd_homotopyClass (D : RawCap γ) (hu : IsSmoothBasedCap I γ u) :
    RawCap.reflect D = -(D -ᵥ hu.homotopyClass) +ᵥ hu.comp_prodMap_neg.homotopyClass := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [hu.homotopyClass_comp_prodMap_neg, ← RawCap.reflect_vadd, vsub_vadd]

end Reflect

/-! ### Gluing smooth based homotopies to smooth based caps -/

namespace IsSmoothBasedHomotopy

variable {γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M}

/-- If {lean}`w` is a smooth based homotopy from {lean}`γ₁` to {lean}`γ₂` and {lean}`γ₂` has a
smooth based cap, then so has {lean}`γ₁`. -/
theorem exists_isSmoothBasedCap (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (h : ∃ u, IsSmoothBasedCap I γ₂ u) : ∃ u, IsSmoothBasedCap I γ₁ u :=
  let ⟨_, hu⟩ := h
  ⟨_, hw.rectangleTrans hu⟩

end IsSmoothBasedHomotopy

/-! ### Placing smooth based homotopies side by side -/

namespace IsSmoothBasedHomotopy

variable {γ₁ γ₁' γ₂ γ₂' γ γ' γ'' : Ω M x} {w w₁ w₂ : ℝ × ℝ → M}

/-- Reading a smooth based homotopy along {name}`Real.smoothTransition` in its first coordinate, it
stays at the base point along the whole line $`t = 0`. -/
private theorem apply_smoothTransition_seam (hw : IsSmoothBasedHomotopy I γ γ' w) (s : ℝ) :
    (w ∘ Prod.map Real.smoothTransition id) (s, 0) = x := by
  rw [Function.comp_apply, Prod.map_apply, id_eq, ← unitInterval.coe_smoothTransition]
  exact hw.apply_seam _

/-- Reading a smooth based homotopy along {name}`Real.smoothTransition` in its first coordinate, it
stays at the base point along the whole line $`t = 1`. -/
private theorem apply_smoothTransition_seam_one (hw : IsSmoothBasedHomotopy I γ γ' w) (s : ℝ) :
    (w ∘ Prod.map Real.smoothTransition id) (s, 1) = x := by
  rw [Function.comp_apply, Prod.map_apply, id_eq, ← unitInterval.coe_smoothTransition]
  exact hw.apply_seam_one _

/-- A smooth based homotopy read along {name}`Real.smoothTransition` in its first coordinate is
smooth. -/
private theorem contMDiff_comp_smoothTransition (hw : IsSmoothBasedHomotopy I γ γ' w) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (w ∘ Prod.map Real.smoothTransition id) :=
  hw.contMDiff.comp (Real.smoothTransition.contDiff.prodMap contDiff_id).contMDiff

/-- Two smooth based homotopies read along {name}`Real.smoothTransition` in their first coordinate
agree along the seams where they are placed side by side. -/
private theorem loopwiseTrans_seam (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) (s : ℝ) :
    (w₁ ∘ Prod.map Real.smoothTransition id) (s, 1) =
      (w₂ ∘ Prod.map Real.smoothTransition id) (s, 0) :=
  (apply_smoothTransition_seam_one hw₁ s).trans (apply_smoothTransition_seam hw₂ s).symm

/-- The loopwise concatenation of two smooth based homotopies, read along
{name}`Real.smoothTransition` in the first coordinate, runs at each {lean}`s` along the collared
concatenation of their loops. -/
private theorem loopwiseTrans_apply (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) (s : ℝ) (t : unitInterval) :
    TauCeti.loopwiseTrans (w₁ ∘ Prod.map Real.smoothTransition id)
        (w₂ ∘ Prod.map Real.smoothTransition id) (s, t) =
      (hw₁.toPath (unitInterval.smoothTransition s)).collaredTrans
        (hw₂.toPath (unitInterval.smoothTransition s)) t :=
  loopwiseTrans_eq_collaredTrans (fun _ ↦ by simp [unitInterval.coe_smoothTransition])
    (fun _ ↦ by simp [unitInterval.coe_smoothTransition]) t

/-- *Placing smooth based homotopies side by side.* For smooth based homotopies {lean}`w₁` from
{lean}`γ₁` to {lean}`γ₁'` and {lean}`w₂` from {lean}`γ₂` to {lean}`γ₂'`, their loopwise
concatenation, read along {name}`Real.smoothTransition` in the first coordinate, is a smooth based
homotopy from the collared concatenation of {lean}`γ₁` and {lean}`γ₂` to that of {lean}`γ₁'` and
{lean}`γ₂'`. -/
theorem loopwiseTrans (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) :
    IsSmoothBasedHomotopy I (γ₁.collaredTrans γ₂) (γ₁'.collaredTrans γ₂')
      (TauCeti.loopwiseTrans (w₁ ∘ Prod.map Real.smoothTransition id)
        (w₂ ∘ Prod.map Real.smoothTransition id)) where
  contMDiff := contMDiff_loopwiseTrans (contMDiff_comp_smoothTransition hw₁)
    (contMDiff_comp_smoothTransition hw₂) (loopwiseTrans_seam hw₁ hw₂) (loopwiseTrans_seam hw₂ hw₁)
  apply_add_one z := loopwiseTrans_apply_add_one _ _ z.1 z.2
  apply_zero t := by
    rw [loopwiseTrans_apply hw₁ hw₂, unitInterval.smoothTransition_zero, Path.source, Path.source]
  apply_one t := by
    rw [loopwiseTrans_apply hw₁ hw₂, unitInterval.smoothTransition_one, Path.target, Path.target]
  apply_seam s := by
    rw [loopwiseTrans_of_le _ _ le_rfl (by norm_num), mul_zero, zero_sub,
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact apply_smoothTransition_seam hw₁ s

/-- The path in the loop space of collared concatenations of the loops of two smooth based
homotopies at equal times: the pointwise concatenation of their paths, followed by
reparametrization of each loop by {name}`Path.collaredTransReparam`. -/
private def collaredTransPath (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) :
    Path (γ₁.collaredTrans γ₂) (γ₁'.collaredTrans γ₂') :=
  ((hw₁.toPath.prod hw₂.toPath).map (HSpace.hmul (X := Ω M x)).continuous).map
    (Path.continuous_reparam Path.continuous_collaredTransReparam Path.collaredTransReparam_zero
      Path.collaredTransReparam_one)

private theorem collaredTransPath_apply (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) (s : unitInterval) :
    collaredTransPath hw₁ hw₂ s = (hw₁.toPath s).collaredTrans (hw₂.toPath s) :=
  (rfl)

/-- The path in the loop space of the loopwise concatenation of two smooth based homotopies is the
path of collared concatenations of their loops, read along {name}`Real.smoothTransition`. -/
private theorem toPath_loopwiseTrans (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) :
    (hw₁.loopwiseTrans hw₂).toPath =
      (collaredTransPath hw₁ hw₂).reparam (fun s ↦ unitInterval.smoothTransition s)
        (unitInterval.continuous_smoothTransition.comp continuous_subtypeVal)
        unitInterval.smoothTransition_zero unitInterval.smoothTransition_one :=
  Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦ by
    rw [toPath_apply, loopwiseTrans_apply hw₁ hw₂, Path.coe_reparam, Function.comp_apply,
      collaredTransPath_apply]

/-- *The homotopy class of smooth based homotopies placed side by side.* The homotopy class of
the loopwise concatenation of two smooth based homotopies is the product of their homotopy
classes in the H-space {lean}`Ω M x`, conjugated by the classes joining concatenations to collared
concatenations. -/
theorem homotopyClass_loopwiseTrans (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) :
    (hw₁.loopwiseTrans hw₂).homotopyClass =
      inv (Path.collaredTransHom γ₁ γ₂) ≫ HSpace.pathHmul hw₁.homotopyClass hw₂.homotopyClass ≫
        Path.collaredTransHom γ₁' γ₂' := by
  set R : (⟨γ₁.collaredTrans γ₂⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨γ₁'.collaredTrans γ₂'⟩ :=
    Path.Homotopic.Quotient.mk (collaredTransPath hw₁ hw₂) with hR
  -- Reparametrizing the path does not change its class.
  have hrep : (hw₁.loopwiseTrans hw₂).homotopyClass = R := by
    rw [homotopyClass_def, toPath_loopwiseTrans hw₁ hw₂]
    exact Quotient.sound ⟨(Path.Homotopy.reparam _ _ _ _ _).symm⟩
  -- Naturality of the straight-line reparametrization along the path of pointwise concatenations.
  have hnat : HSpace.pathHmul hw₁.homotopyClass hw₂.homotopyClass ≫
      Path.collaredTransHom γ₁' γ₂' = Path.collaredTransHom γ₁ γ₂ ≫ R := by
    rw [homotopyClass_def, homotopyClass_def, HSpace.pathHmul_mk, Path.collaredTransHom_def,
      Path.collaredTransHom_def, hR, collaredTransPath]
    have h := Path.Homotopic.map_trans_evalAt (Path.reparamHomotopy Path.collaredTransReparam
      Path.continuous_collaredTransReparam Path.collaredTransReparam_zero
      Path.collaredTransReparam_one) ((hw₁.toPath.prod hw₂.toPath).map
        (HSpace.hmul (X := Ω M x)).continuous)
    simp only [ContinuousMap.coe_id, Path.map_id] at h
    -- Composition of classes is the class of the concatenation (`FundamentalGroupoid.comp_eq`,
    -- `Path.Homotopic.Quotient.mk_trans`). The middle objects `HSpace.hmul (γ₁', γ₂')` and
    -- `γ₁'.trans γ₂'` agree only by `Path.hmul_eq_trans`, so `exact` applies these two equations
    -- where `rw` cannot.
    exact Path.Homotopic.Quotient.eq.2 h
  rw [hrep, hnat, IsIso.inv_hom_id_assoc]

/-- *The integral over smooth based homotopies placed side by side.* The integral of a continuous
two-form over the loopwise concatenation of two smooth based homotopies, read along
{name}`Real.smoothTransition` in the first coordinate, is the sum of their integrals. -/
theorem rectangleIntegral_loopwiseTrans [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) (hw₁ : IsSmoothBasedHomotopy I γ₁ γ₁' w₁)
    (hw₂ : IsSmoothBasedHomotopy I γ₂ γ₂' w₂) :
    rectangleIntegral φ (TauCeti.loopwiseTrans (w₁ ∘ Prod.map Real.smoothTransition id)
        (w₂ ∘ Prod.map Real.smoothTransition id)) (0, 0) (1, 1) =
      rectangleIntegral φ w₁ (0, 0) (1, 1) + rectangleIntegral φ w₂ (0, 0) (1, 1) := by
  have hβ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  rw [TauCeti.rectangleIntegral_loopwiseTrans hφ
      ((contMDiff_comp_smoothTransition hw₁).of_le (by simp))
      ((contMDiff_comp_smoothTransition hw₂).of_le (by simp))
      (loopwiseTrans_seam hw₁ hw₂)
      (loopwiseTrans_seam hw₂ hw₁),
    rectangleIntegral_comp_prodMap_of_contDiff hφ (hw₁.contMDiff.of_le (by simp)) hβ,
    rectangleIntegral_comp_prodMap_of_contDiff hφ (hw₂.contMDiff.of_le (by simp)) hβ,
    Real.smoothTransition.zero, Real.smoothTransition.one]

/-- Changing the end loop of a smooth based homotopy along an equality of loops. -/
private theorem of_eq_target (hw : IsSmoothBasedHomotopy I γ γ' w) (h : γ' = γ'') :
    IsSmoothBasedHomotopy I γ γ'' w :=
  h ▸ hw

private theorem homotopyClass_of_eq_target (hw : IsSmoothBasedHomotopy I γ γ' w) (h : γ' = γ'') :
    (hw.of_eq_target h).homotopyClass = hw.homotopyClass ≫ eqToHom (congrArg _ h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

end IsSmoothBasedHomotopy

namespace IsSmoothBasedCap

variable {γ₁ γ₂ : Ω M x} {u₁ u₂ : ℝ × ℝ → M}

/-- *Placing smooth caps side by side.* For smooth based caps {lean}`u₁` of {lean}`γ₁` and
{lean}`u₂` of {lean}`γ₂`, their loopwise concatenation, read along {name}`Real.smoothTransition` in
the first coordinate, is a smooth based cap of the collared concatenation of {lean}`γ₁` and
{lean}`γ₂`. -/
theorem loopwiseTrans (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    IsSmoothBasedCap I (γ₁.collaredTrans γ₂)
      (TauCeti.loopwiseTrans (u₁ ∘ Prod.map Real.smoothTransition id)
        (u₂ ∘ Prod.map Real.smoothTransition id)) :=
  IsSmoothBasedHomotopy.of_eq_target (IsSmoothBasedHomotopy.loopwiseTrans hu₁ hu₂)
    (Path.collaredTrans_refl x)

/-- *Smooth caps of a collared concatenation.* If {lean}`γ₁` and {lean}`γ₂` have smooth based caps,
so does their collared concatenation: place the caps side by side
({name}`IsSmoothBasedCap.loopwiseTrans`). -/
theorem exists_collaredTrans (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) : ∃ u, IsSmoothBasedCap I (γ₁.collaredTrans γ₂) u :=
  let ⟨_, hu₁⟩ := h₁
  let ⟨_, hu₂⟩ := h₂
  ⟨_, hu₁.loopwiseTrans hu₂⟩

/-- *The raw cap of smooth caps placed side by side.* The raw cap of the loopwise concatenation of
smooth based caps {lean}`u₁` and {lean}`u₂` is obtained from the product of their raw caps in the
H-space {lean}`Ω M x` through the class joining the concatenation of {lean}`γ₁` and {lean}`γ₂` to
their collared concatenation. -/
theorem homotopyClass_loopwiseTrans (hu₁ : IsSmoothBasedCap I γ₁ u₁)
    (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    (hu₁.loopwiseTrans hu₂).homotopyClass =
      inv (Path.collaredTransHom γ₁ γ₂) ≫ HSpace.pathHmul hu₁.homotopyClass hu₂.homotopyClass ≫
        eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e) := by
  refine (IsSmoothBasedHomotopy.homotopyClass_of_eq_target
    (IsSmoothBasedHomotopy.loopwiseTrans hu₁ hu₂) (Path.collaredTrans_refl x)).trans ?_
  rw [IsSmoothBasedHomotopy.homotopyClass_loopwiseTrans hu₁ hu₂, Path.collaredTransHom_refl]
  simp only [Category.assoc, eqToHom_trans]

end IsSmoothBasedCap

/-! ### The area of a raw cap -/

section Area

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M F 2}

/-- The *area* of a raw cap {lean}`D` of a loop {lean}`γ` with a smooth based cap $`u_0`, for a
two-form {lean}`φ`: the integral of {lean}`φ` over $`u_0` plus its integral over the sphere
$`D \mathbin{-_{\mathrm{v}}} \operatorname{homotopyClass}(u_0)` by which {lean}`D` differs from the
raw cap of $`u_0`. It is defined only for loops that have a smooth based cap. For a closed $`C^1`
form it is the integral over the raw cap of any smooth based cap
({forward}`TauCeti.Floer.RawCap.area_homotopyClass`), so it does not depend on $`u_0`. The cap is
oriented from {lean}`γ` to its centre. -/
def RawCap.area (φ : RoughForm I M F 2) (h : ∃ u, IsSmoothBasedCap I γ u) (D : RawCap γ) : F :=
  rectangleIntegral φ h.choose (0, 0) (1, 1) +
    sphereIntegral φ x (D -ᵥ h.choose_spec.homotopyClass).toMul

/-- The defining equation of {name}`TauCeti.Floer.RawCap.area`, for an arbitrary two-form. -/
theorem RawCap.area_def (φ : RoughForm I M F 2) (h : ∃ u, IsSmoothBasedCap I γ u)
    (D : RawCap γ) :
    RawCap.area φ h D = rectangleIntegral φ h.choose (0, 0) (1, 1) +
      sphereIntegral φ x (D -ᵥ h.choose_spec.homotopyClass).toMul :=
  (rfl)

/-- *The area of a smooth cap.* For a closed $`C^1` two-form, the area of the raw cap of a smooth
based cap {lean}`u` is the integral of the form over {lean}`u` on the unit square. -/
theorem RawCap.area_homotopyClass (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) :
    RawCap.area φ ⟨u, hu⟩ hu.homotopyClass = rectangleIntegral φ u (0, 0) (1, 1) := by
  have h : ∃ u, IsSmoothBasedCap I γ u := ⟨u, hu⟩
  rw [RawCap.area_def, h.choose_spec.sphereIntegral_homotopyClass_vsub_homotopyClass hφ hdφ hu,
    add_sub_cancel]

/-- *The trivial cap of a constant loop has area zero.* For a closed $`C^1` two-form, the identity
raw cap of the constant loop at {lean}`x` is the raw cap of the constant smooth based cap, over
which every form integrates to zero. -/
@[simp]
theorem RawCap.area_id (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (h : ∃ u, IsSmoothBasedCap I (Path.refl x) u) :
    RawCap.area φ h (𝟙 _) = 0 := by
  have hu := isSmoothBasedCap_refl (I := I) x
  -- The path in the loop space of the constant cap is the constant path at the constant loop.
  have hid : hu.homotopyClass = 𝟙 _ := by
    rw [IsSmoothBasedHomotopy.homotopyClass_def, FundamentalGroupoid.id_eq_path_refl]
    exact congrArg _ (Path.ext (funext fun s ↦ Path.ext (funext fun t ↦ by simp)))
  rw [← hid, RawCap.area_homotopyClass hφ hdφ hu, rectangleIntegral_const]

/-- *The recapping law.* If {lean}`γ` has a smooth based cap, gluing a sphere $`a \in \pi_2(M, x)`
to a raw cap of {lean}`γ` adds the integral of a closed $`C^1` two-form over {lean}`a` to the area.
-/
theorem RawCap.area_vadd (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (h : ∃ u, IsSmoothBasedCap I γ u) (a : Additive (π_ 2 M x)) (D : RawCap γ) :
    RawCap.area φ h (a +ᵥ D) = sphereIntegralHom x hφ hdφ a + RawCap.area φ h D := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [RawCap.area_def, RawCap.area_def, vadd_vsub_assoc,
    ← sphereIntegralHom_apply hφ hdφ, ← sphereIntegralHom_apply hφ hdφ, map_add]
  abel

/-- *Two raw caps differ by a sphere.* If {lean}`γ` has a smooth based cap, the areas of two raw
caps of {lean}`γ` differ by the integral of a closed $`C^1` two-form over the sphere by which they
differ. -/
theorem RawCap.area_sub_area (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (h : ∃ u, IsSmoothBasedCap I γ u) (D' D : RawCap γ) :
    RawCap.area φ h D' - RawCap.area φ h D = sphereIntegralHom x hφ hdφ (D' -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  conv_lhs => rw [← vsub_vadd D' D, RawCap.area_vadd hφ hdφ h]
  exact add_sub_cancel_right _ _

/-- *Gluing a cylinder to a cap adds its area.* If {lean}`w` is a smooth based homotopy from
{lean}`γ₁` to {lean}`γ₂`, and {lean}`γ₁` and {lean}`γ₂` have smooth based caps, then gluing
{lean}`w` to a raw cap {lean}`D` of {lean}`γ₂` adds the integral of a closed $`C^1` two-form over
{lean}`w` to the area. The first cap ({lean}`h₁`) exists whenever the second ({lean}`h₂`) does
({name}`TauCeti.Floer.IsSmoothBasedHomotopy.exists_isSmoothBasedCap`). -/
theorem RawCap.area_homotopyClass_comp (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M} (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (D : RawCap γ₂) :
    RawCap.area φ h₁ (hw.homotopyClass ≫ D) =
      rectangleIntegral φ w (0, 0) (1, 1) + RawCap.area φ h₂ D := by
  obtain ⟨u, hu⟩ := h₂
  have : Nonempty (RawCap γ₂) := ⟨D⟩
  -- Write `D` as a sphere glued to the raw cap of `u`, and glue `w` to the smooth cap `u`.
  rw [← vsub_vadd D hu.homotopyClass, RawCap.comp_vadd, ← hw.homotopyClass_rectangleTrans hu,
    RawCap.area_vadd hφ hdφ, RawCap.area_vadd hφ hdφ, RawCap.area_homotopyClass hφ hdφ,
    RawCap.area_homotopyClass hφ hdφ, rectangleIntegral_rectangleTrans (hφ.of_le (by simp))
      (hw.contMDiff.of_le (by simp)) (hu.contMDiff.of_le (by simp))
      (hw.apply_one_eq_apply_zero hu)]
  abel

/-- *Cutting a cylinder off a cap subtracts its area.* If {lean}`w` is a smooth based homotopy from
{lean}`γ₁` to {lean}`γ₂`, and {lean}`γ₁` and {lean}`γ₂` have smooth based caps, then gluing the
inverse of {lean}`w` to a raw cap {lean}`D` of {lean}`γ₁` subtracts the integral of a closed $`C^1`
two-form over {lean}`w` from the area. -/
theorem RawCap.area_inv_homotopyClass_comp (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M} (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (D : RawCap γ₁) :
    RawCap.area φ h₂ (inv hw.homotopyClass ≫ D) =
      RawCap.area φ h₁ D - rectangleIntegral φ w (0, 0) (1, 1) := by
  have h := RawCap.area_homotopyClass_comp hφ hdφ hw h₁ h₂ (inv hw.homotopyClass ≫ D)
  rw [IsIso.hom_inv_id_assoc] at h
  exact eq_sub_of_add_eq' h.symm

/-- *The capped action of a smooth cap.* For a smooth based cap {lean}`u` of {lean}`γ` and a closed
real $`C^1` two-form {lean}`σ`, the capped action of {lean}`γ` with the disc {lean}`u` run
backwards, from its centre to {lean}`γ`, is minus the area of the raw cap of {lean}`u` plus the
Hamiltonian term. -/
theorem IsSmoothBasedCap.cappedLoopAction_comp_prodMap_one_sub {σ : RoughForm I M ℝ 2}
    (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) (Ham : ℝ → M → ℝ) {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) :
    cappedLoopAction σ Ham (fun t ↦ u (0, t)) (u ∘ Prod.map (fun s ↦ 1 - s) id) =
      -RawCap.area σ ⟨u, hu⟩ hu.homotopyClass + ∫ t in 0..1, Ham t (u (0, t)) := by
  rw [cappedLoopAction_def, rectangleIntegral_comp_prodMap_one_sub (hσ.of_le (by simp))
    (hu.contMDiff.of_le (by simp)), RawCap.area_homotopyClass hσ hdσ hu]

/-- *The area of the reflected cap.* For a closed $`C^1` two-form, the area of the reflected raw cap
{lean}`RawCap.reflect D` of the reversed loop {lean}`γ.symm` is minus the area of {lean}`D`:
reflecting the disc reverses its orientation. Both loops have smooth based caps once one does
({name}`TauCeti.Floer.IsSmoothBasedCap.comp_prodMap_neg`). -/
theorem RawCap.area_reflect (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (h : ∃ u, IsSmoothBasedCap I γ u) (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (D : RawCap γ) :
    RawCap.area φ h' (RawCap.reflect D) = -RawCap.area φ h D := by
  obtain ⟨u, hu⟩ := id h
  have : Nonempty (RawCap γ) := ⟨D⟩
  -- Reduce to the raw cap of `u`, whose reflection is the raw cap of the reflected cap.
  rw [← vsub_vadd D hu.homotopyClass, RawCap.reflect_vadd, RawCap.area_vadd hφ hdφ,
    RawCap.area_vadd hφ hdφ, ← hu.homotopyClass_comp_prodMap_neg,
    RawCap.area_homotopyClass hφ hdφ, RawCap.area_homotopyClass hφ hdφ, map_neg]
  -- By periodicity the reflected cap is `u` reversed in its second coordinate on `[0, 1]`.
  have hrefl : u ∘ Prod.map id Neg.neg = u ∘ Prod.map id (fun t ↦ 1 - t) :=
    funext fun z ↦ hu.apply_neg z.1 z.2
  rw [hrefl, rectangleIntegral_comp_prodMap_id_one_sub φ (hu.contMDiff.mdifferentiable (by simp))]
  abel

/-- *Caps placed side by side add their areas.* Gluing raw caps {lean}`D₁` of {lean}`γ₁` and
{lean}`D₂` of {lean}`γ₂` along the reparametrization class from the collared concatenation of
{lean}`γ₁` and {lean}`γ₂` to their concatenation gives a raw cap of the collared concatenation whose
area, for a closed $`C^1` two-form, is the sum of the areas of {lean}`D₁` and {lean}`D₂`. The first
cap ({lean}`h₁₂`) exists whenever the other two do
({name}`TauCeti.Floer.IsSmoothBasedCap.loopwiseTrans`). -/
theorem RawCap.area_pantsGlue_inv_collaredTransHom (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) {γ₁ γ₂ : Ω M x} (h₁₂ : ∃ u, IsSmoothBasedCap I (γ₁.collaredTrans γ₂) u)
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) :
    RawCap.area φ h₁₂ (RawCap.pantsGlue (inv (Path.collaredTransHom γ₁ γ₂)) D₁ D₂) =
      RawCap.area φ h₁ D₁ + RawCap.area φ h₂ D₂ := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  have : Nonempty (RawCap γ₁) := ⟨D₁⟩
  have : Nonempty (RawCap γ₂) := ⟨D₂⟩
  -- Reduce to the raw caps of `u₁` and `u₂`, by the equivariance of gluing.
  rw [← vsub_vadd D₁ hu₁.homotopyClass, ← vsub_vadd D₂ hu₂.homotopyClass,
    RawCap.pantsGlue_vadd_left, RawCap.pantsGlue_vadd_right, RawCap.area_vadd hφ hdφ,
    RawCap.area_vadd hφ hdφ, RawCap.area_vadd hφ hdφ, RawCap.area_vadd hφ hdφ]
  -- The caps `u₁` and `u₂` glue to the smooth cap `v` of the collared concatenation.
  set hv := hu₁.loopwiseTrans hu₂
  have hglue : RawCap.pantsGlue (inv (Path.collaredTransHom γ₁ γ₂)) hu₁.homotopyClass
      hu₂.homotopyClass = hv.homotopyClass := by
    rw [RawCap.pantsGlue_def, IsSmoothBasedCap.homotopyClass_loopwiseTrans hu₁ hu₂]
  rw [hglue, RawCap.area_homotopyClass hφ hdφ hv, RawCap.area_homotopyClass hφ hdφ hu₁,
    RawCap.area_homotopyClass hφ hdφ hu₂,
    IsSmoothBasedHomotopy.rectangleIntegral_loopwiseTrans (hφ.of_le (by simp)) hu₁ hu₂]
  abel

/-- *Gluing a pair of pants to caps adds its area.* Let {lean}`w` be a smooth based homotopy from
{lean}`γ₀` to the collared concatenation of {lean}`γ₁` and {lean}`γ₂`: a smooth pair of pants with
output {lean}`γ₀` and inputs {lean}`γ₁`, {lean}`γ₂`, whose seam $`t = 0` stays at the base point.
Its class as a pair of pants $`\gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` is
$`\operatorname{homotopyClass}(w) \gg \operatorname{collaredTransHom}(\gamma_1, \gamma_2)^{-1}`. If
{lean}`γ₀`, {lean}`γ₁` and {lean}`γ₂` have smooth based caps, then gluing raw caps {lean}`D₁` of
{lean}`γ₁` and {lean}`D₂` of {lean}`γ₂` to this pair of pants gives a raw cap of {lean}`γ₀` whose
area, for a closed $`C^1` two-form, is the integral of the form over {lean}`w` plus the areas of
{lean}`D₁` and {lean}`D₂`. The first cap ({lean}`h₀`) exists whenever the other two do. -/
theorem RawCap.area_pantsGlue (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₀ γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M} (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    RawCap.area φ h₀ (RawCap.pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂))
        D₁ D₂) =
      rectangleIntegral φ w (0, 0) (1, 1) + RawCap.area φ h₁ D₁ + RawCap.area φ h₂ D₂ := by
  have h₁₂ := IsSmoothBasedCap.exists_collaredTrans h₁ h₂
  rw [← RawCap.comp_pantsGlue, RawCap.area_homotopyClass_comp hφ hdφ hw h₀ h₁₂,
    RawCap.area_pantsGlue_inv_collaredTransHom hφ hdφ h₁₂ h₁ h₂, add_assoc]

end Area

end TauCeti.Floer

/-! ### The area of a cap class -/

namespace TauCeti.Floer.SphericalCapClass

open AlgebraicTopology

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] {x : M} {γ : Ω M x}
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- The *area* of a loop {lean}`γ` with a cap class, for a closed $`C^1` two-form {lean}`σ` and a
homomorphism {lean}`ω` on $`H_2(M; \mathbb{Z})` that agrees with the integral of {lean}`σ` on the
Hurewicz classes of spheres ({lean}`hω`): the area {name}`TauCeti.Floer.RawCap.area` of any raw cap
in the class. It is well defined because raw caps in the same class differ by a sphere whose
Hurewicz class has zero {lean}`ω`, hence zero integral. The cap is oriented from {lean}`γ` to its
centre. -/
def area (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u) : SphericalCapClass ω c γ → ℝ :=
  lift (PeriodGroup.area _ _) (RawCap.area σ h) fun a D ↦ by
    rw [RawCap.area_vadd hσ hdσ, SphericalPeriodGroup.area_ofHomotopyGroup, hω]

variable (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
  (h : ∃ u, IsSmoothBasedCap I γ u)

/-- The area of the cap class of a raw cap is the area of the raw cap. -/
@[simp]
theorem area_mk (D : RawCap γ) : area hσ hdσ hω h (mk ω c D) = RawCap.area σ h D :=
  lift_mk _ _ _ D

/-- *Two cap classes differ by a class of the period group.* The areas of two cap classes of
{lean}`γ` differ by the area of the class by which they differ. -/
theorem area_sub_area (q' q : SphericalCapClass ω c γ) :
    area hσ hdσ hω h q' - area hσ hdσ hω h q = PeriodGroup.area _ _ (q' -ᵥ q) := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [area_mk, area_mk, mk_vsub_mk, SphericalPeriodGroup.area_ofHomotopyGroup, hω,
      RawCap.area_sub_area hσ hdσ]

/-- *Gluing a smooth cylinder to a cap class adds its area.* Gluing a smooth based homotopy
{lean}`w` from {lean}`γ₀` to {lean}`γ` to a cap class of {lean}`γ` adds the integral of {lean}`σ`
over {lean}`w` to its area. -/
theorem area_glue {γ₀ : Ω M x} {w : ℝ × ℝ → M} (hw : IsSmoothBasedHomotopy I γ₀ γ w)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (q : SphericalCapClass ω c γ) :
    area hσ hdσ hω h₀ (glue hw.homotopyClass q) =
      rectangleIntegral σ w (0, 0) (1, 1) + area hσ hdσ hω h q := by
  induction q using induction_on with
  | h D => rw [glue_mk, area_mk, area_mk, RawCap.area_homotopyClass_comp hσ hdσ hw h₀ h]

/-- *Gluing cap classes to a smooth pair of pants adds its area.* Let {lean}`w` be a smooth based
homotopy from {lean}`γ₀` to the collared concatenation of {lean}`γ₁` and {lean}`γ₂`, a smooth pair
of pants with output {lean}`γ₀` and inputs {lean}`γ₁`, {lean}`γ₂`. Gluing cap classes {lean}`q₁` of
{lean}`γ₁` and {lean}`q₂` of {lean}`γ₂` to it gives a cap class of {lean}`γ₀` whose area is the
integral of {lean}`σ` over {lean}`w` plus the areas of {lean}`q₁` and {lean}`q₂`. -/
theorem area_pantsGlue {γ₀ γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u)
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    area hσ hdσ hω h₀ (pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) q₁ q₂) =
      rectangleIntegral σ w (0, 0) (1, 1) + area hσ hdσ hω h₁ q₁ + area hσ hdσ hω h₂ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, area_mk, area_mk, area_mk, RawCap.area_pantsGlue hσ hdσ hw h₀ h₁ h₂]

/-- *Cap classes placed side by side add their areas.* Gluing cap classes {lean}`q₁` of {lean}`γ₁`
and {lean}`q₂` of {lean}`γ₂` along the reparametrization class from the collared concatenation of
{lean}`γ₁` and {lean}`γ₂` to their concatenation gives a cap class of the collared concatenation
whose area is the sum of the areas of {lean}`q₁` and {lean}`q₂`. -/
theorem area_pantsGlue_inv_collaredTransHom {γ₁ γ₂ : Ω M x}
    (h₁₂ : ∃ u, IsSmoothBasedCap I (γ₁.collaredTrans γ₂) u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    area hσ hdσ hω h₁₂ (pantsGlue (inv (Path.collaredTransHom γ₁ γ₂)) q₁ q₂) =
      area hσ hdσ hω h₁ q₁ + area hσ hdσ hω h₂ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, area_mk, area_mk, area_mk,
      RawCap.area_pantsGlue_inv_collaredTransHom hσ hdσ h₁₂ h₁ h₂]

/-- *The area of the reflected cap class* of the reversed loop {lean}`γ.symm` is minus the area of
the cap class. -/
theorem area_reflect (h' : ∃ u, IsSmoothBasedCap I γ.symm u) (q : SphericalCapClass ω c γ) :
    area hσ hdσ hω h' (reflect q) = -area hσ hdσ hω h q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, area_mk, area_mk, RawCap.area_reflect hσ hdσ h h']

variable [PathConnectedSpace M]

/-- *The recapping law of the area.* Recapping a cap class by a class {lean}`B` of the period group
adds the area of {lean}`B`. -/
@[simp]
theorem area_vadd (B : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    area hσ hdσ hω h (B +ᵥ q) = PeriodGroup.area _ _ B + area hσ hdσ hω h q :=
  lift_vadd _ _ _ B q

end TauCeti.Floer.SphericalCapClass
