/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Tangent
public import TauCeti.Geometry.Manifold.Instances.Sphere.AxisRotation
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: stabilizers and orbit maps of the rotations of $`S^2` about an axis

Let a Lie group $`G` act smoothly on a manifold $`M`. The stabilizer $`G_x` of a point $`x` is an
embedded Lie subgroup whose Lie algebra is the isotropy algebra
$`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`), and the orbit map $`g \mapsto g \cdot x`
has constant rank $`\dim \mathfrak{g} - \dim \mathfrak{g}_x`
({name}`TauCeti.finrank_range_mfderiv_smul_const_add_finrank_isotropy`). This file computes all of
these for the simplest action with both fixed points and free orbits.

The circle $`S^1 = \mathbb{R} / 2\pi\mathbb{Z}`, written multiplicatively as a Lie group, acts on
the unit sphere $`S^2 \subseteq \mathbb{R}^3` by rotating about the first coordinate axis: the angle
$`\theta` fixes the coordinate $`x_0` and turns the point $`x_1 + i x_2` of the plane
$`\langle e_1, e_2\rangle` by $`e^{i\theta}` ({forward}`TauCeti.Examples.SphereRotation.coe_smul`).
The axis meets the sphere in the two *poles* $`\pm e_0`
({forward}`TauCeti.Examples.SphereRotation.poles`), the points with $`x_1 = x_2 = 0`.

* *Stabilizers.* A rotation by $`\theta` fixes $`x` exactly when $`\theta` is the identity angle or
  $`x` is a pole ({forward}`TauCeti.Examples.SphereRotation.smul_eq_self_iff`). So the stabilizer of
  a pole is the whole circle, and every other point has trivial stabilizer
  ({forward}`TauCeti.Examples.SphereRotation.stabilizer_eq_top_iff`,
  {forward}`TauCeti.Examples.SphereRotation.stabilizer_eq_bot_iff`).
* *Isotropy algebras.* The Lie algebra of the circle is the line $`\mathbb{R}`. At a pole the
  isotropy algebra is all of $`\mathbb{R}`, and so is the Lie algebra of the stabilizer; elsewhere
  both are zero ({forward}`TauCeti.Examples.SphereRotation.isotropy_eq_top_iff`,
  {forward}`TauCeti.Examples.SphereRotation.isotropy_eq_bot_iff`,
  {forward}`TauCeti.Examples.SphereRotation.finrank_lieSubalgebraOfSubgroup_stabilizer_of_mem_poles`,
  {forward}`TauCeti.Examples.SphereRotation.finrank_lieSubalgebraOfSubgroup_stabilizer_of_notMem_poles`).
* *Orbit maps.* At every point $`g` of the circle, the differential of the orbit map of a pole has
  rank $`0`, and that of every other point has rank $`1`
  ({forward}`TauCeti.Examples.SphereRotation.finrank_range_mfderiv_smul_const_of_mem_poles`,
  {forward}`TauCeti.Examples.SphereRotation.finrank_range_mfderiv_smul_const_of_notMem_poles`). So
  the rank is constant along each orbit but not on the sphere.
* *The global isotropy.* The kernel of the action is trivial
  ({forward}`TauCeti.Examples.SphereRotation.iInf_stabilizer_eq_bot`), and the intersection of all
  isotropy algebras, the Lie algebra $`\{\xi \mid \xi_M = 0 \text{ on all of } S^2\}` of that
  kernel, is zero ({forward}`TauCeti.Examples.SphereRotation.iInf_isotropy_eq_bot`). It is strictly
  smaller than the isotropy algebra at a pole
  ({forward}`TauCeti.Examples.SphereRotation.iInf_isotropy_lt_isotropy`), so it cannot replace the
  pointwise isotropy algebras.

The rotation by a unit complex number $`w` is the map {forward_lean}`TauCeti.axisRotate w`, and the
circle acts through {name}`AddCircle.toCircle`, the map
$`\mathbb{R}/2\pi\mathbb{Z} \to S^1 \subseteq \mathbb{C}`, which sends $`\theta` to $`e^{i\theta}`:
the action is the rotation action of {name}`Circle` on the sphere
({name}`TauCeti.SphereRotation.coe_smul`) pulled back along it.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 23.2 (stabilizers, isotropy algebras and orbits of a Lie group action).
* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in Mathematics
  218, Springer, 2013, Chapters 7 and 20 (the equivariant rank theorem and infinitesimal
  generators).
-/

public section

noncomputable section

open Metric Module
open scoped Manifold ContDiff TauCeti.SphereRotation

namespace TauCeti.Examples.SphereRotation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The circle `ℝ / 2πℤ`, written multiplicatively as a Lie group. -/
local notation "𝕋" => Multiplicative (AddCircle (2 * Real.pi))

local instance factFinrankEuclideanSpace : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩

/-! ### The action of the circle on the sphere -/

/-- The circle $`\mathbb{R} / 2\pi\mathbb{Z}` acts on the unit sphere of $`\mathbb{R}^3` by rotating
about the first axis: the angle $`\theta` acts as $`e^{i\theta}` of {name}`Circle`, that is, as
$`\operatorname{axisRotate}(e^{i\theta})`. -/
local instance circleMulAction : MulAction 𝕋 (sphere (0 : ℝ³) 1) :=
  MulAction.compHom _ (AddCircle.toCircle_addChar (T := 2 * Real.pi)).toMonoidHom

/-- The angle {lean}`θ` acts on the sphere as the element $`e^{i\theta}` of {name}`Circle`. This is
the defining equation of the action pulled back by {name}`MulAction.compHom`
({name}`MulAction.compHom_smul_def`). -/
theorem smul_def (θ : 𝕋) (x : sphere (0 : ℝ³) 1) :
    θ • x = AddCircle.toCircle_addChar.toMonoidHom θ • x :=
  MulAction.compHom_smul_def _ θ x

/-- The angle {lean}`θ` acts on the sphere as the rotation by $`e^{i\theta}` about the first axis.
-/
theorem coe_smul (θ : 𝕋) (x : sphere (0 : ℝ³) 1) :
    ((θ • x : sphere (0 : ℝ³) 1) : ℝ³) = axisRotate (AddCircle.toCircle θ.toAdd : ℂ) x := by
  rw [smul_def, TauCeti.SphereRotation.coe_smul, AddChar.toMonoidHom_apply,
    AddCircle.toCircle_addChar, AddChar.coe_mk]

/-- The rotation $`(\theta, x) \mapsto \theta \cdot x` of the sphere is jointly smooth: it is the
smooth rotation action of {name}`Circle` pulled back along the smooth homomorphism
$`\theta \mapsto e^{i\theta}`. -/
local instance circleContMDiffSMul : ContMDiffSMul 𝓘(ℝ) (𝓡 2) ∞ 𝕋 (sphere (0 : ℝ³) 1) :=
  MulAction.contMDiffSMul_compHom (f := AddCircle.toCircle_addChar.toMonoidHom)
    ((AddCircle.contMDiff_toCircle _ _).comp Multiplicative.contMDiff_toAdd)

/-! ### The poles -/

/-- The *poles* $`\pm e_0` of the sphere, where it meets the axis of rotation. -/
def poles : Set (sphere (0 : ℝ³) 1) :=
  {x | (x : ℝ³) = EuclideanSpace.single 0 1 ∨ (x : ℝ³) = -EuclideanSpace.single 0 1}

/-- A point of the sphere is a pole exactly when it is $`e_0` or $`-e_0`. -/
theorem mem_poles {x : sphere (0 : ℝ³) 1} :
    x ∈ poles ↔ (x : ℝ³) = EuclideanSpace.single 0 1 ∨ (x : ℝ³) = -EuclideanSpace.single 0 1 :=
  (Iff.rfl)

/-- A point of the sphere is a pole exactly when its coordinates $`x_1` and $`x_2` vanish. -/
theorem mem_poles_iff {x : sphere (0 : ℝ³) 1} :
    x ∈ poles ↔ (x : ℝ³) 1 = 0 ∧ (x : ℝ³) 2 = 0 := by
  rw [mem_poles]
  constructor
  · rintro (h | h) <;> simp [h]
  · rintro ⟨h₁, h₂⟩
    rcases abs_eq zero_le_one |>.1
        ((EuclideanSpace.apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere x.property).1
          ⟨h₁, h₂⟩) with h₀ | h₀
    · left
      ext i
      fin_cases i <;> simp [h₀, h₁, h₂]
    · right
      ext i
      fin_cases i <;> simp [h₀, h₁, h₂]

/-- The point $`e_1` of the sphere, on the equator. -/
private def equatorPoint : sphere (0 : ℝ³) 1 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- The point $`e_1` is not a pole. -/
private theorem equatorPoint_notMem_poles : equatorPoint ∉ poles := by
  simp [mem_poles_iff, equatorPoint]

/-! ### Stabilizers -/

/-- *The rotation by {lean}`θ` fixes {lean}`x` exactly when {lean}`θ` is the identity or {lean}`x`
is a pole.* -/
theorem smul_eq_self_iff {θ : 𝕋} {x : sphere (0 : ℝ³) 1} : θ • x = x ↔ θ = 1 ∨ x ∈ poles := by
  have hinj : Function.Injective (AddCircle.toCircle_addChar (T := 2 * Real.pi)).toMonoidHom :=
    (AddCircle.injective_toCircle Real.two_pi_pos.ne').comp Multiplicative.toAdd.injective
  rw [smul_def, mem_poles_iff,
    EuclideanSpace.apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere x.property,
    ← (injective_iff_map_eq_one' _).1 hinj θ]
  exact TauCeti.SphereRotation.smul_eq_self_iff (z := AddCircle.toCircle_addChar.toMonoidHom θ)

/-- *The stabilizer of a point is the whole circle exactly at the poles.* -/
theorem stabilizer_eq_top_iff {x : sphere (0 : ℝ³) 1} :
    MulAction.stabilizer 𝕋 x = ⊤ ↔ x ∈ poles := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · -- The circle is nontrivial, so some angle `θ ≠ 1` fixes `x`.
    obtain ⟨θ, hθ⟩ := exists_ne (1 : 𝕋)
    exact (smul_eq_self_iff.1 ((Subgroup.eq_top_iff' _).1 h θ)).resolve_left hθ
  · exact (Subgroup.eq_top_iff' _).2 fun θ ↦ smul_eq_self_iff.2 (.inr hx)

/-- *Every point other than the poles has trivial stabilizer.* -/
theorem stabilizer_eq_bot_iff {x : sphere (0 : ℝ³) 1} :
    MulAction.stabilizer 𝕋 x = ⊥ ↔ x ∉ poles := by
  refine ⟨fun h hx ↦ bot_ne_top (h.symm.trans (stabilizer_eq_top_iff.2 hx)), fun hx ↦ ?_⟩
  exact (Subgroup.eq_bot_iff_forall _).2 fun θ hθ ↦
      (smul_eq_self_iff.1 (MulAction.mem_stabilizer_iff.1 hθ)).resolve_right hx

/-- *The action is effective*: the kernel of the action, the intersection of all stabilizers,
is trivial. -/
theorem iInf_stabilizer_eq_bot : ⨅ x : sphere (0 : ℝ³) 1, MulAction.stabilizer 𝕋 x = ⊥ :=
  eq_bot_mono (iInf_le _ equatorPoint) (stabilizer_eq_bot_iff.2 equatorPoint_notMem_poles)

/-! ### Isotropy algebras and the ranks of the orbit maps -/

/-- The zero subalgebra of the Lie algebra of the circle is not the whole Lie algebra. -/
private theorem bot_ne_top_lieSubalgebra :
    (⊥ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ) 𝕋)) ≠ ⊤ := fun h ↦ by
  simpa [AddCircle.finrank_groupLieAlgebra_multiplicative] using
    congr_arg (fun K : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ) 𝕋) ↦ finrank ℝ K) h

/-- *The orbit map of a pole has rank $`0`* at every point of the circle: it is constant. -/
theorem finrank_range_mfderiv_smul_const_of_mem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles)
    (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) = 0 := by
  have hconst : (fun h : 𝕋 ↦ h • x) = fun _ ↦ x :=
    funext fun h ↦ smul_eq_self_iff.2 (.inr hx)
  rw [hconst, mfderiv_const]
  exact Submodule.finrank_eq_zero.2 (LinearMap.range_eq_bot.2 ContinuousLinearMap.toLinearMap_zero)

/-- The ranks of the orbit map and the isotropy algebra add up to the dimension $`1` of the
circle. -/
private theorem finrank_range_mfderiv_add_finrank_isotropy (x : sphere (0 : ℝ³) 1) (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) +
        finrank ℝ ((InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2)
          (sphere (0 : ℝ³) 1)).isotropy x) = 1 := by
  rw [finrank_range_mfderiv_smul_const_add_finrank_isotropy,
    AddCircle.finrank_groupLieAlgebra_multiplicative]

/-- The isotropy algebra of every point other than the poles is zero. -/
theorem isotropy_eq_bot_of_notMem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∉ poles) :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ :=
  Lie.isotropy_eq_bot_of_stabilizer_eq_bot (stabilizer_eq_bot_iff.2 hx)

/-- *The orbit map of a point other than the poles has rank $`1`* at every point of the circle:
it is an immersion. -/
theorem finrank_range_mfderiv_smul_const_of_notMem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∉ poles) (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) = 1 := by
  have h := finrank_range_mfderiv_add_finrank_isotropy x g
  rwa [isotropy_eq_bot_of_notMem_poles hx, LieSubalgebra.finrank_bot, add_zero] at h

/-- The isotropy algebra of a pole is the whole Lie algebra $`\mathbb{R}` of the circle. -/
theorem isotropy_eq_top_of_mem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles) :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊤ := by
  have h := finrank_range_mfderiv_add_finrank_isotropy x 1
  rw [finrank_range_mfderiv_smul_const_of_mem_poles hx, zero_add,
    ← LieSubalgebra.finrank_toSubmodule] at h
  rw [← LieSubalgebra.toSubmodule_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    (h.trans (AddCircle.finrank_groupLieAlgebra_multiplicative _).symm)

/-- *The isotropy algebra of a point is the whole Lie algebra $`\mathbb{R}` exactly at the poles.*
-/
theorem isotropy_eq_top_iff {x : sphere (0 : ℝ³) 1} :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊤ ↔
      x ∈ poles := by
  exact ⟨fun h ↦ by_contra fun hx ↦
    bot_ne_top_lieSubalgebra ((isotropy_eq_bot_of_notMem_poles hx).symm.trans h),
    isotropy_eq_top_of_mem_poles⟩

/-- *The isotropy algebra of a point is zero exactly away from the poles.* -/
theorem isotropy_eq_bot_iff {x : sphere (0 : ℝ³) 1} :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ ↔
      x ∉ poles := by
  exact ⟨fun h hx ↦ bot_ne_top_lieSubalgebra (h.symm.trans (isotropy_eq_top_of_mem_poles hx)),
    isotropy_eq_bot_of_notMem_poles⟩

/-- *The Lie algebra of the stabilizer of a pole is the line $`\mathbb{R}`.* -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_of_mem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∈ poles) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ)) (MulAction.stabilizer 𝕋 x)) = 1 := by
  rw [Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := 𝓡 2)
    BoundarylessManifold.isInteriorPoint, isotropy_eq_top_of_mem_poles hx,
    LieSubalgebra.finrank_top, AddCircle.finrank_groupLieAlgebra_multiplicative]

/-- *The Lie algebra of the stabilizer of a point other than the poles is zero.* -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_of_notMem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∉ poles) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ)) (MulAction.stabilizer 𝕋 x)) = 0 := by
  rw [Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := 𝓡 2)
    BoundarylessManifold.isInteriorPoint, isotropy_eq_bot_of_notMem_poles hx,
    LieSubalgebra.finrank_bot]

/-- *The global isotropy algebra vanishes.* The Lie algebra elements $`\xi` with $`\xi_M = 0` on all
of the sphere, the Lie algebra of the kernel of the action, form the zero subalgebra. -/
theorem iInf_isotropy_eq_bot :
    ⨅ x : sphere (0 : ℝ³) 1,
      (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ :=
  eq_bot_mono (iInf_le _ equatorPoint) (isotropy_eq_bot_of_notMem_poles equatorPoint_notMem_poles)

/-- *The global isotropy algebra misses the isotropy at the poles*: it is strictly smaller than
the isotropy algebra of a pole. -/
theorem iInf_isotropy_lt_isotropy {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles) :
    ⨅ y : sphere (0 : ℝ³) 1,
        (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy y <
      (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x := by
  rw [iInf_isotropy_eq_bot, isotropy_eq_top_of_mem_poles hx]
  exact bot_lt_iff_ne_bot.2 bot_ne_top_lieSubalgebra.symm

end TauCeti.Examples.SphereRotation
