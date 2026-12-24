/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level

import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the level data of the circle acting on $`\mathbb{C}`

Let the unit circle $`S^1 = \operatorname{Circle} \subseteq \mathbb{C}` act on $`\mathbb{C}` by
multiplication, $`g \cdot z = g z`, preserving the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}} = dx \wedge dy`
({name}`TauCeti.imInnerSymplecticForm`). Its group-level moment map is
$`\mu(z) = -\tfrac{1}{2} |z|^2 \psi_0`
({forward}`TauCeti.Examples.CircleLevel.isEquivariantMomentMap`, the case $`E = \mathbb{C}` of
{name}`TauCeti.hamiltonianTorusData_circle`), where $`\psi_0(\xi) = \operatorname{Im}(\iota_* \xi)`
is the functional on the Lie algebra of the circle that takes the value $`1` on the generator of
$`t \mapsto \exp(t i)` ({name}`TauCeti.imCircleLieAlgebra`). This file checks the shared level data
of symplectic reduction on the level $`S = \mu^{-1}(c)` at $`c = -\tfrac{1}{2} \psi_0`, the smallest
example in which all of it is visible.

* *The level is the unit circle.* $`\mu(z) = c` exactly when $`|z| = 1`
  ({forward}`TauCeti.Examples.CircleLevel.momentMap_eq_c₀_iff`, from
  {name}`TauCeti.mem_levelSubMulAction_circle_iff`), so the inclusion $`i : S^1 \to \mathbb{C}`
  parametrizes the level ({forward}`TauCeti.Examples.CircleLevel.range_inclusion`).
* *The level is an orbit.* The fundamental vector field of $`\xi` is $`z \mapsto \psi_0(\xi) i z`
  ({name}`TauCeti.InfinitesimalAction.fundamental_circle_apply`), so the orbit tangent space
  $`\mathfrak{g} \cdot z` is the real span of $`i z`
  ({name}`TauCeti.InfinitesimalAction.orbitTangent_fundamental_circle`), a line for $`z \ne 0`.
  There it is the kernel of $`d\mu_z`
  ({forward}`TauCeti.Examples.CircleLevel.ker_differential_eq_orbitTangent`, an instance of
  {name}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_eq_orbitTangent`). At a point $`p` of
  the circle, $`\ker d\mu_p` is the tangent image $`T_p S = di_p(T_p S^1)` of the level
  ({forward}`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`, from
  {name}`TauCeti.SmoothTwoForm.IsMomentMap.differential_mfderiv_eq_zero`), so
  $`T_x S = \mathfrak{g} \cdot x`.
* *The form vanishes on the level.* The circle is commutative, so $`\mathfrak{g}_c = \mathfrak{g}`
  ({name}`TauCeti.lieAnnihilator_eq_top`) and $`T_x S = \mathfrak{g}_c \cdot x`
  ({forward}`TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`). The null
  directions $`T_x S \cap (T_x S)^{\omega}` of $`\omega` on the level are therefore all of $`T_x S`
  ({forward}`TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`), and the kernel
  of $`i^* \omega` at every point is the whole tangent space
  ({forward}`TauCeti.Examples.CircleLevel.ker_bilinFormAt_mpullback_inclusion`), whose image in
  $`\mathbb{C}` is $`\mathfrak{g}_c \cdot x`
  ({forward}`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion_eq_map_lieAnnihilator`). So
  $`i^* \omega = 0` ({forward}`TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`).

These are the kernel formulas $`\ker d\mu_x \cap (\ker d\mu_x)^{\omega} = \mathfrak{g}_c \cdot x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`) and
$`\ker (i^* \omega)_p = (di_p)^{-1}(\mathfrak{g}_c \cdot x)`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback`) of the general level data,
evaluated where both sides are the whole tangent line of the circle. The quotient of the level by
$`G_c = S^1` is a point, of dimension
$`\dim M - \dim \mathfrak{g} - \dim \mathfrak{g}_c = 2 - 1 - 1 = 0`.

## Main results

* {forward}`TauCeti.Examples.CircleLevel.range_inclusion`: the level $`\mu^{-1}(c)` is the unit
  circle.
* {forward}`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`: $`T_x S = \ker d\mu_x`.
* {forward}`TauCeti.Examples.CircleLevel.ker_differential_eq_orbitTangent`,
  {forward}`TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`:
  $`\ker d\mu_x = \mathfrak{g} \cdot x = \mathfrak{g}_c \cdot x`.
* {forward}`TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`: the null
  directions of $`\omega` on $`\ker d\mu_x` are all of it.
* {forward}`TauCeti.Examples.CircleLevel.ker_bilinFormAt_mpullback_inclusion`,
  {forward}`TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`: the kernel of $`i^* \omega`
  is everything, and $`i^* \omega = 0`.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the circle action on $`\mathbb{C}^n` and the reduction theorem).
* E. Meinrenken, _Symplectic geometry_, lecture notes, University of Toronto, 2000, Section 8
  (the level data of the Marsden–Weinstein–Meyer theorem).
-/

public section

noncomputable section

open Complex Module Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti.Examples.CircleLevel

/-- The constant symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}} = dx \wedge dy` on
$`\mathbb{C}`, as a smooth two-form.
-/
abbrev planeForm : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  (imInnerSymplecticForm ℂ).constSmooth

/-- The moment map $`\mu(z) = -\tfrac{1}{2} |z|^2 \psi_0` of the circle acting on $`\mathbb{C}` by
multiplication. -/
abbrev momentMap (z : ℂ) : Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra

/-- The value $`c = -\tfrac{1}{2} \psi_0` of the moment map. -/
abbrev c₀ : Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-(1 / 2 : ℝ)) • imCircleLieAlgebra

/-- The infinitesimal action of the Lie algebra of the circle on $`\mathbb{C}` by fundamental vector
fields. -/
abbrev circleAction : InfinitesimalAction (GroupLieAlgebra (𝓡 1) Circle) 𝓘(ℝ, ℂ) ℂ :=
  InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ

/-- The inclusion $`i : S^1 \to \mathbb{C}` of the unit circle. -/
abbrev inclusion (w : Circle) : ℂ :=
  w

/-- The moment map $`\mu(z) = -\tfrac{1}{2} |z|^2 \psi_0` is a coadjoint-equivariant group-level
moment map of the circle acting on $`(\mathbb{C}, \omega)`. -/
theorem isEquivariantMomentMap : planeForm.IsEquivariantMomentMap momentMap :=
  hamiltonianTorusData_circle.toIsEquivariantMomentMap

/-! ### The level is the unit circle -/

/-- *The level of $`c = -\tfrac{1}{2} \psi_0` is the unit circle*: $`\mu(z) = c` exactly when
$`|z| = 1`. -/
@[simp]
theorem momentMap_eq_c₀_iff {z : ℂ} : momentMap z = c₀ ↔ ‖z‖ = 1 := by
  have h := mem_levelSubMulAction_circle_iff (h := isEquivariantMomentMap) (r := 1) (z := z)
  rw [isEquivariantMomentMap.mem_levelSubMulAction, one_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at h
  exact h

/-- The inclusion $`i : S^1 \to \mathbb{C}` parametrizes the level $`\mu^{-1}(c)`. -/
theorem range_inclusion : Set.range inclusion = momentMap ⁻¹' {c₀} := by
  -- `Circle` is by definition the unit sphere of `ℂ`, and `inclusion` its subtype coercion.
  have hrange : Set.range inclusion = sphere (0 : ℂ) 1 := Subtype.range_coe
  ext z
  simp [hrange]

/-- Every point of the circle lies on the level of $`c`. -/
@[simp]
theorem momentMap_inclusion (p : Circle) : momentMap (inclusion p) = c₀ :=
  momentMap_eq_c₀_iff.2 (Circle.norm_coe p)

/-! ### The tangent spaces of the level -/

/-- *The level tangent space is the orbit tangent space.* At every $`z \ne 0`, in particular on
the level of $`c`, $`\ker d\mu_z = \mathfrak{g} \cdot z`. -/
theorem ker_differential_eq_orbitTangent {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) = circleAction.orbitTangent z :=
  isEquivariantMomentMap.toIsMomentMap.ker_differential_eq_orbitTangent
    ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt z)
    (isEquivariantMomentMap.momentCocycle_eq_zero z) (TauCeti.lieAnnihilator_eq_top ℝ _ _)
    (by rw [InfinitesimalAction.finrank_orbitTangent_fundamental_circle hz,
      Complex.finrank_real_complex])

/-- *The tangent image of the circle is the level tangent space.* At a point {lean}`p` of the
circle, the tangent image $`di_p(T_p S^1)` of the inclusion is $`\ker d\mu_p`, the tangent space
$`T_p S` of the level. -/
theorem range_mfderiv_inclusion (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      LinearMap.ker (isEquivariantMomentMap.differential (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Circle.coe_ne_zero p
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact isEquivariantMomentMap.toIsMomentMap.differential_mfderiv_eq_zero momentMap_inclusion p v
  · -- The inclusion of the circle is the inclusion of the unit sphere of `ℂ`, an immersion.
    have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p) :=
      injective_mvfderiv_iff.mp (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p)
    rw [ker_differential_eq_orbitTangent hp,
      InfinitesimalAction.finrank_orbitTangent_fundamental_circle hp,
      LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_euclideanSpace_fin]

/-! ### The form on the level -/

/-- *The level tangent space is the stabilizer orbit direction*: at every $`z \ne 0`, in particular
on the level of $`c`, $`\ker d\mu_z = \mathfrak{g}_{\mu(z)} \cdot z`. -/
theorem ker_differential_eq_map_lieAnnihilator {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) (momentMap z)).toSubmodule.map
        (circleAction.eval z) := by
  -- The circle is commutative, so `𝔤_{μ(z)} = 𝔤`.
  simp [ker_differential_eq_orbitTangent hz, TauCeti.lieAnnihilator_eq_top,
    InfinitesimalAction.orbitTangent_eq_range]

/-- *The null directions of $`\omega` on the level are the whole level tangent space*: at a point of
the level, $`T_x S \cap (T_x S)^{\omega} = T_x S` for $`T_x S = \ker d\mu_x`. -/
theorem ker_differential_inf_orthogonal_eq_self {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) ⊓
        (planeForm.bilinFormAt z).orthogonal
          (LinearMap.ker (isEquivariantMomentMap.differential z)) =
      LinearMap.ker (isEquivariantMomentMap.differential z) := by
  rw [isEquivariantMomentMap.toIsMomentMap.ker_differential_inf_orthogonal
      ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt z)
      (isEquivariantMomentMap.momentCocycle_eq_zero z),
    ker_differential_eq_map_lieAnnihilator hz]

/-- *The tangent image of the level is $`\mathfrak{g}_c \cdot x`.* At a point {lean}`p` of the
circle, the tangent image of the inclusion is the stabilizer orbit direction
$`\mathfrak{g}_c \cdot p`. -/
theorem range_mfderiv_inclusion_eq_map_lieAnnihilator (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) c₀).toSubmodule.map
        (circleAction.eval (p : ℂ)) := by
  rw [range_mfderiv_inclusion, ker_differential_eq_map_lieAnnihilator (Circle.coe_ne_zero p),
    momentMap_inclusion]

/-- *The kernel of $`i^* \omega` is the whole tangent space* at every point of the circle: the
general kernel formula $`\ker (i^* \omega)_p = (di_p)^{-1}(\mathfrak{g}_c \cdot x)` with
$`\mathfrak{g}_c \cdot x = di_p(T_p S^1)`.
-/
theorem ker_bilinFormAt_mpullback_inclusion (p : Circle) :
    LinearMap.ker
        ((SmoothForm.mpullback inclusion
          -- Elaborated after the charted space of `Circle` is fixed; as a plain term,
          -- unification picks the sphere's instance first and fails.
          (by exact contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ inclusion)
          planeForm).bilinFormAt p) =
      ⊤ := by
  rw [isEquivariantMomentMap.toIsMomentMap.ker_bilinFormAt_mpullback _
      ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt _)
      (isEquivariantMomentMap.momentCocycle_eq_zero _) (range_mfderiv_inclusion p),
    momentMap_inclusion, ← range_mfderiv_inclusion_eq_map_lieAnnihilator]
  exact LinearMap.range_le_iff_comap.1 le_rfl

/-- *The form vanishes on the level*: $`i^* \omega = 0` for the inclusion $`i : S^1 \to \mathbb{C}`
of the level of $`c`. -/
@[simp]
theorem mpullback_inclusion_eq_zero :
    SmoothForm.mpullback inclusion
      -- Elaborated after the charted space of `Circle` is fixed, as above.
      (by exact contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ inclusion) planeForm = 0 :=
  -- A two-form on the one-dimensional circle vanishes.
  SmoothForm.eq_zero_of_finrank_lt (by simp) _

end TauCeti.Examples.CircleLevel
