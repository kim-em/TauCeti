/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Topology.Order.CylinderInclusion
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard ball map of a convex table on the closed cylinder

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). As $`\delta \to 0` the
ball leaves almost along the tangent and lands almost at once, and as $`\delta \to \pi` it lands
just short of $`\gamma(s + \mathcal{l})`. So the restriction of $`F` to the open strip
$`\mathbb{R} \times (0, \pi)` extends to a homeomorphism $`F'` of the closed strip
$`\mathbb{R} \times [0, \pi]` ({forward}`TauCeti.ConvexTable.closedBilliardLift`), equal to the
identity on $`\delta = 0` ({forward}`TauCeti.ConvexTable.closedBilliardLift_zero`) and to
$`(s, \pi) \mapsto (s + \mathcal{l}, \pi)` on $`\delta = \pi`
({forward}`TauCeti.ConvexTable.closedBilliardLift_pi`), whose first coordinate $`s_1(s, \cdot)` is
strictly increasing on $`[0, \pi]`
({forward}`TauCeti.ConvexTable.strictMono_closedBilliardLift_fst`), and which commutes with the deck
translation $`(s, \delta) \mapsto (s + \mathcal{l}, \delta)`
({forward}`TauCeti.ConvexTable.closedBilliardLift_add_period`). It agrees with the billiard lift on
the open strip ({forward}`TauCeti.ConvexTable.closedBilliardLift_of_mem_Ioo`) and on $`\delta = 0`
({name}`TauCeti.ConvexTable.billiardLift_zero`); on $`\delta = \pi` the billiard lift carries no
meaning.

Hence the billiard ball map $`T` extends to a homeomorphism $`T'` of the closed cylinder
$`\operatorname{AddCircle}(\ell) \times [0, \pi]`
({forward}`TauCeti.ConvexTable.closedBilliardHomeomorph`) fixing both boundary circles pointwise
({forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
{forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricting to $`T` on the phase
cylinder $`\operatorname{AddCircle}(\ell) \times (0, \pi)`, which is dense in it
({forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_cylinderInclusion`,
{name}`TauCeti.denseRange_cylinderInclusion`).

Both extensions are read off the underlying strictly convex billiard table through
$`\Psi'(s, \delta) = (s, \cos \delta)` ({name}`TauCeti.cosIccHomeomorph`):
$`F' = \Psi'^{-1} \circ B' \circ \Psi'`, where $`B'` is its next-collision map extended to the
closed strip $`\mathbb{R} \times [-1, 1]`
({name}`TauCeti.StrictConvexBilliardTable.closedNextCollisionHomeomorph`), and $`T'` is likewise its
billiard map extended to the closed cylinder $`\operatorname{AddCircle}(\ell) \times [-1, 1]`
({name}`TauCeti.StrictConvexBilliardTable.closedBilliardHomeomorph`) read through $`\Psi'`. The
statement is topological, and holds for every table of class $`C^1`.

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Function Set Complex
open scoped ComplexConjugate

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### The closed strip -/

/-- *The billiard lift on the closed strip* $`\mathbb{R} \times [0, \pi]`: the homeomorphism
$`F' = \Psi'^{-1} \circ B' \circ \Psi'`, where $`B'` is the extended next-collision map of the
underlying strictly convex billiard table and $`\Psi'(s, \delta) = (s, \cos \delta)`. It agrees with
the billiard lift on the open strip ({forward}`TauCeti.ConvexTable.closedBilliardLift_of_mem_Ioo`),
is the identity on $`\delta = 0` and the deck translation $`(s, \pi) \mapsto (s + \mathcal{l}, \pi)`
on $`\delta = \pi`. -/
def closedBilliardLift : ℝ × Icc 0 Real.pi ≃ₜ ℝ × Icc 0 Real.pi :=
  ((Homeomorph.refl ℝ).prodCongr cosIccHomeomorph).trans
    (T.toStrictConvexBilliardTable.closedNextCollisionHomeomorph.trans
      ((Homeomorph.refl ℝ).prodCongr cosIccHomeomorph).symm)

/-- The first coordinate of the extended lift is the exit parameter. -/
@[simp]
theorem closedBilliardLift_apply_fst (x : ℝ × Icc 0 Real.pi) :
    (T.closedBilliardLift x).1 = T.exitParam x.1 x.2 := by
  simp [closedBilliardLift, exitParam_def,
    StrictConvexBilliardTable.closedNextCollisionEquiv_apply]

/-- The second coordinate of the extended lift is the arccosine of the extended next tangential
component. -/
@[simp]
theorem coe_closedBilliardLift_apply_snd (x : ℝ × Icc 0 Real.pi) :
    ((T.closedBilliardLift x).2 : ℝ) =
      Real.arccos (T.toStrictConvexBilliardTable.closedNextTangential x.1 (Real.cos x.2)) := by
  simp [closedBilliardLift, StrictConvexBilliardTable.closedNextCollisionEquiv_apply]

/-- The first coordinate of the inverse of the extended lift: the state $`(s, \delta)` comes from
the parameter $`t - \mathcal{l}`, where $`t` is the extended exit parameter of $`(s, \pi - \delta)`.
-/
@[simp]
theorem closedBilliardLift_symm_apply_fst (x : ℝ × Icc 0 Real.pi) :
    (T.closedBilliardLift.symm x).1 = T.exitParam x.1 (Real.pi - x.2) - ℓ := by
  simp [closedBilliardLift, exitParam_def]

/-- The second coordinate of the inverse of the extended lift is the arccosine of minus the
extended next tangential component of $`(s, -\cos \delta)`. -/
@[simp]
theorem coe_closedBilliardLift_symm_apply_snd (x : ℝ × Icc 0 Real.pi) :
    ((T.closedBilliardLift.symm x).2 : ℝ) =
      Real.arccos (-T.toStrictConvexBilliardTable.closedNextTangential x.1 (-Real.cos x.2)) := by
  simp [closedBilliardLift]

/-- *The extended lift agrees with the billiard lift on the open strip.* -/
theorem closedBilliardLift_of_mem_Ioo (s : ℝ) {δ : Icc 0 Real.pi} (hδ : (δ : ℝ) ∈ Ioo 0 Real.pi) :
    ((T.closedBilliardLift (s, δ)).1, ((T.closedBilliardLift (s, δ)).2 : ℝ)) =
      T.billiardLift (s, δ) := by
  refine Prod.ext ?_ ?_
  · rw [closedBilliardLift_apply_fst, T.billiardLift_fst hδ]
  · have h := T.billiardLift_snd_mem_Ioo (s := s) hδ
    rw [coe_closedBilliardLift_apply_snd,
      StrictConvexBilliardTable.closedNextTangential_of_mem_Ioo _ (Real.mapsTo_cos_Ioo hδ),
      ← T.cos_billiardLift_snd hδ, Real.arccos_cos h.1.le h.2.le]

/-- The extended lift is the identity on the line $`\delta = 0`. -/
@[simp]
theorem closedBilliardLift_zero (s : ℝ) :
    T.closedBilliardLift (s, ⟨0, le_rfl, Real.pi_pos.le⟩) = (s, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simp [StrictConvexBilliardTable.closedNextTangential_one]

/-- The extended lift is the deck translation $`(s, \pi) \mapsto (s + \mathcal{l}, \pi)` on the line
$`\delta = \pi`. -/
@[simp]
theorem closedBilliardLift_pi (s : ℝ) :
    T.closedBilliardLift (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) =
      (s + ℓ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simp [StrictConvexBilliardTable.closedNextTangential_neg_one]

/-- The extended lift commutes with the deck translation
$`(s, \delta) \mapsto (s + \mathcal{l}, \delta)`. -/
theorem closedBilliardLift_add_period (x : ℝ × Icc 0 Real.pi) :
    T.closedBilliardLift (x.1 + ℓ, x.2) =
      ((T.closedBilliardLift x).1 + ℓ, (T.closedBilliardLift x).2) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simpa using congrArg Real.arccos
    (T.toStrictConvexBilliardTable.closedNextTangential_add_period x.1 (Real.cos x.2))

/-- The inverse of the extended lift commutes with the deck translation
$`(s, \delta) \mapsto (s + \mathcal{l}, \delta)`. -/
theorem closedBilliardLift_symm_add_period (x : ℝ × Icc 0 Real.pi) :
    T.closedBilliardLift.symm (x.1 + ℓ, x.2) =
      ((T.closedBilliardLift.symm x).1 + ℓ, (T.closedBilliardLift.symm x).2) := by
  refine T.closedBilliardLift.injective ?_
  rw [Homeomorph.apply_symm_apply]
  have h := T.closedBilliardLift_add_period (T.closedBilliardLift.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- *The extended exit parameter $`s_1(s, \cdot)` is strictly increasing on $`[0, \pi]`.* -/
theorem strictMono_closedBilliardLift_fst (s : ℝ) :
    StrictMono fun δ : Icc 0 Real.pi => (T.closedBilliardLift (s, δ)).1 := fun a b hab => by
  simpa using T.strictMonoOn_exitParam s a.property b.property hab

/-! ### The closed cylinder -/

/-- *The closed cylinder.* The billiard ball map extends to a homeomorphism $`T'` of the closed
cylinder $`\operatorname{AddCircle}(\ell) \times [0, \pi]`: the extended billiard map of the
underlying strictly convex billiard table read through
$`(\theta, \delta) \mapsto (\theta, \cos \delta)`. It fixes both boundary circles pointwise
({forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
{forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricts to the billiard ball map
on the phase cylinder ({forward}`TauCeti.ConvexTable.closedBilliardHomeomorph_cylinderInclusion`).
-/
def closedBilliardHomeomorph : AddCircle ℓ × Icc 0 Real.pi ≃ₜ AddCircle ℓ × Icc 0 Real.pi :=
  ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).trans
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph.trans
      ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm)

/-- The extended billiard map sends the class of $`(s, \delta)` to the class of its extended lift.
-/
@[simp]
theorem closedBilliardHomeomorph_coe (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardHomeomorph ((s : AddCircle ℓ), δ) =
      (((T.closedBilliardLift (s, δ)).1 : AddCircle ℓ), (T.closedBilliardLift (s, δ)).2) := by
  -- The middle factor acts on `AddCircle T.toStrictConvexBilliardTable.period`, which is `ℓ` only
  -- up to unfolding the table, so `simp` cannot split the composite; `change` exposes it instead.
  -- For the same reason `simp` cannot project out of the outer `Prod.map`, whose argument lives in
  -- `AddCircle` of that period, so both coordinates close by unfolding the period to `ℓ`: `rfl` for
  -- the class of the exit parameter and `coe_cosIccHomeomorph_symm_apply` for the angle.
  change ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph (s, cosIccHomeomorph δ)) = _
  rw [StrictConvexBilliardTable.coe_closedBilliardHomeomorph,
    StrictConvexBilliardTable.closedBilliardMap_coe]
  simp only [Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, coe_cosIccHomeomorph_apply]
  ext
  · simp only [closedBilliardLift_apply_fst, exitParam_def]
    rfl
  · simp only [coe_closedBilliardLift_apply_snd]
    exact coe_cosIccHomeomorph_symm_apply _

/-- The inverse of the extended billiard map sends the class of $`(s, \delta)` to the class of the
inverse of its extended lift. -/
@[simp]
theorem closedBilliardHomeomorph_symm_coe (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardHomeomorph.symm ((s : AddCircle ℓ), δ) =
      (((T.closedBilliardLift.symm (s, δ)).1 : AddCircle ℓ),
        (T.closedBilliardLift.symm (s, δ)).2) := by
  -- As in `closedBilliardHomeomorph_coe`, the middle factor acts on `AddCircle` of the table's
  -- period, which is `ℓ` only up to unfolding the table: `change` exposes the composite, and both
  -- coordinates close by unfolding the period to `ℓ`, the first through `AddCircle.coe_period ℓ`.
  change ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph.symm (s, cosIccHomeomorph δ)) = _
  rw [StrictConvexBilliardTable.coe_closedBilliardHomeomorph_symm,
    StrictConvexBilliardTable.closedBilliardMap_symm_coe]
  simp only [Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, coe_cosIccHomeomorph_apply]
  ext
  · simp only [closedBilliardLift_symm_apply_fst, exitParam_def, Real.cos_pi_sub,
      QuotientAddGroup.mk_sub]
    exact (sub_eq_self.2 (AddCircle.coe_period ℓ)).symm
  · simp only [coe_closedBilliardLift_symm_apply_snd]
    exact coe_cosIccHomeomorph_symm_apply _

/-- The extended billiard map fixes the boundary circle $`\delta = 0` pointwise. -/
@[simp]
theorem closedBilliardHomeomorph_zero (θ : AddCircle ℓ) :
    T.closedBilliardHomeomorph (θ, ⟨0, le_rfl, Real.pi_pos.le⟩) =
      (θ, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  rw [closedBilliardHomeomorph_coe, closedBilliardLift_zero]

/-- The extended billiard map fixes the boundary circle $`\delta = \pi` pointwise. -/
@[simp]
theorem closedBilliardHomeomorph_pi (θ : AddCircle ℓ) :
    T.closedBilliardHomeomorph (θ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) =
      (θ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) := by
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  rw [closedBilliardHomeomorph_coe, closedBilliardLift_pi, AddCircle.coe_add_period]

/-- *On the phase cylinder the extended billiard map is the billiard ball map.* -/
theorem closedBilliardHomeomorph_cylinderInclusion (x : AddCircle ℓ × Ioo 0 Real.pi) :
    T.closedBilliardHomeomorph (cylinderInclusion x) =
      cylinderInclusion (T.billiardHomeomorph x) := by
  obtain ⟨θ, δ⟩ := x
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  set δ' : Icc 0 Real.pi := inclusion Ioo_subset_Icc_self δ
  have h := T.closedBilliardLift_of_mem_Ioo s (δ := δ') δ.property
  have h₁ : (T.closedBilliardLift (s, δ')).1 = (T.billiardLift (s, δ)).1 := congrArg Prod.fst h
  have h₂ : ((T.closedBilliardLift (s, δ')).2 : ℝ) = (T.billiardLift (s, δ)).2 :=
    congrArg Prod.snd h
  rw [cylinderInclusion_apply, closedBilliardHomeomorph_coe, billiardHomeomorph_apply_mk,
    cylinderInclusion_apply]
  exact Prod.ext (congrArg ((↑) : ℝ → AddCircle ℓ) h₁) (Subtype.ext h₂)

/-- The inclusion of the phase cylinder semiconjugates the billiard ball map to its extension. -/
theorem semiconj_cylinderInclusion :
    Semiconj cylinderInclusion T.billiardHomeomorph T.closedBilliardHomeomorph :=
  fun x => (T.closedBilliardHomeomorph_cylinderInclusion x).symm

end ConvexTable

end TauCeti
