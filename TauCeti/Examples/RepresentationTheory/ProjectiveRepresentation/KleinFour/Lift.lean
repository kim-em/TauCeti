/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.ProjectiveRepresentation.KleinFour.Basic
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic
-- Non-public: `Matrix.GeneralLinearGroup.coe_mul_scalar` is used only in proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# The Klein-four subgroup of $`\operatorname{PGL}_2` has no linear lift, but its pullback to $`Q_8`
has one

Checks for lifting projective representations through the finite central isogenies
$`G_D \to \operatorname{PGL}_2`, where $`G_D = \{g \in \operatorname{GL}_2 \mid \det g \in D\}` for
a finite subgroup $`D` of $`k^x`. Every $`G_D` sits inside $`\operatorname{GL}_2`, so it suffices to
work with the quotient map $`\operatorname{GL}_2 \to \operatorname{PGL}_2`, whose kernel (the
nonzero scalars) is not finite. Let $`Q = C_2 \times C_2` and let the homomorphism $`q` from $`Q` to
$`\operatorname{PGL}_2(k)` send the generators to the images of $`A = \operatorname{diag}(1, -1)`
and of the coordinate swap $`B` ({forward}`TauCeti.Examples.KleinFour.q`, the map to
$`\operatorname{PGL}` of the projective representation {name}`TauCeti.Examples.KleinFour.ρ`); when
$`2 \ne 0` in $`k` its image is a Klein-four subgroup. Any two lifts of the images of $`a` and $`b`
to $`\operatorname{GL}_2(k)` are scalar multiples $`cA`, $`dB`, and these anticommute. Since $`Q` is
abelian, a homomorphism $`\sigma` from $`Q` to $`\operatorname{GL}_2(k)` lifting
{forward (full := TauCeti.Examples.KleinFour.q)}`q` would make them commute, which is impossible
when $`2 \ne 0` in $`k` ({forward}`TauCeti.Examples.KleinFour.not_exists_monoidHom_lift_q`). So
{forward (full := TauCeti.Examples.KleinFour.q)}`q` lifts through no
$`G_D = \{g \in \operatorname{GL}_2 \mid \det g \in D\}`, whatever $`D`.

Pulled back along the projection $`\pi : Q_8 \to C_2 \times C_2` ($`a \mapsto a`, $`x \mapsto b`),
the representation does lift, even into $`\operatorname{SL}_2(k)`, as soon as $`k` contains a square
root $`i` of $`-1`: send $`a` to $`I = iA = \operatorname{diag}(i, -i)` and $`x` to $`J = iB`, so
that $`I^4 = 1`, $`J^2 = I^2 = -1` and $`J^{-1} I J = I^{-1}`
({forward}`TauCeti.Examples.KleinFour.quaternionLift`, built with {name}`TauCeti.quaternionHom` from
$`I` and $`J` in $`\operatorname{SL}_2(k)`). Two homomorphisms out of $`Q_8` agree once they agree
on $`a` and $`x`, so it suffices to compare $`I` and $`J` with scalar multiples of $`A` and $`B`.

## Main definitions

* {forward}`TauCeti.Examples.KleinFour.q`: the homomorphism from $`C_2 \times C_2` to
  $`\operatorname{PGL}_2(k)` onto the images of $`A` and $`B`.
* {forward}`TauCeti.Examples.KleinFour.quaternionProj`: the projection from $`Q_8` to
  $`C_2 \times C_2`.
* {forward}`TauCeti.Examples.KleinFour.quaternionLift` applied to $`i` and a proof hi of
  $`i \cdot i = -1`: the representation from $`Q_8` to $`\operatorname{GL}_2(k)`.

## Main results

* {forward}`TauCeti.Examples.KleinFour.not_exists_monoidHom_lift_q`:
  {forward (full := TauCeti.Examples.KleinFour.q)}`q` has no lift to $`\operatorname{GL}_2(k)`.
* {forward}`TauCeti.Examples.KleinFour.mk_comp_quaternionLift`:
  {forward (full := TauCeti.Examples.KleinFour.quaternionLift)}`quaternionLift` lifts
  $`q \circ \pi`.
* {forward}`TauCeti.Examples.KleinFour.det_quaternionLift`: it takes values in
  $`\operatorname{SL}_2(k)`.
-/

public section

namespace TauCeti.Examples.KleinFour

open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

/-- *No lift of the Klein-four group.* If $`2 \ne 0` in {lean}`k`, no homomorphism from $`Q` to
$`\operatorname{GL}_2(k)` sends each $`g` to a scalar multiple of $`M(g)`: the images of {name}`a`
and {name}`b` would be multiples of $`A` and $`B`, which anticommute, while {name}`Q` is abelian. -/
theorem not_exists_monoidHom_smul_M [NeZero (2 : k)] :
    ¬ ∃ σ : Q →* GL (Fin 2) k,
      ∀ g, ∃ c : kˣ, (σ g : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k g := by
  rintro ⟨σ, hσ⟩
  obtain ⟨c, hc⟩ := hσ a
  obtain ⟨d, hd⟩ := hσ b
  have hcomm : (σ a : Matrix (Fin 2) (Fin 2) k) * σ b = σ b * σ a := by
    rw [← Units.val_mul, ← map_mul, mul_comm a b, map_mul, Units.val_mul]
  rw [hc, hd, M_a, M_b] at hcomm
  have h01 : (c : k) * d = -((d : k) * c) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcomm 0) 1
  have h2 : (2 : k) * ((c : k) * d) = 0 := by linear_combination h01
  simp [NeZero.ne] at h2

/-- The homomorphism from $`C_2 \times C_2` to $`\operatorname{PGL}_2(k)` sending {name}`a` and
{name}`b` to the images of $`A = \operatorname{diag}(1, -1)` and of the coordinate swap $`B`, as the
map to $`\operatorname{PGL}` of the projective representation {name}`ρ`. Its image is a Klein-four
subgroup when $`2 \ne 0` in {lean}`k`; in characteristic $`2`, $`A = 1`. -/
noncomputable def q : Q →* PGL(Fin 2, k) :=
  (isProjectiveRep_ρ k).toPGL (Pi.basisFun k (Fin 2))

/-- The matrix of $`\rho g` in the standard basis is $`M(g)`. -/
theorem coe_toGL_ρ (g : Q) :
    ((Pi.basisFun k (Fin 2)).toGL (ρ k g) : Matrix (Fin 2) (Fin 2) k) = M k g := by
  ext i j
  simp [ρ_apply]

/-- An element of $`\operatorname{GL}_2(k)` maps to {lean}`(q g : PGL(Fin 2, k))` in
$`\operatorname{PGL}_2(k)` exactly when it is a scalar multiple of $`M(g)`. -/
theorem mk_eq_q_iff (x : GL (Fin 2) k) (g : Q) :
    Matrix.ProjGenLinGroup.mk x = q g ↔
      ∃ c : kˣ, (x : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k g := by
  simp only [q, IsProjectiveRep.toPGL_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 hx
    refine ⟨u⁻¹, ?_⟩
    have := congr_arg (fun g : GL (Fin 2) k ↦ (g : Matrix (Fin 2) (Fin 2) k)) hu
    rw [Matrix.GeneralLinearGroup.coe_mul_scalar, coe_toGL_ρ] at this
    rw [← this, smul_smul]
    simp
  · refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.2 ⟨c⁻¹, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_mul_scalar, hc, coe_toGL_ρ, smul_smul]
    simp

/-- A homomorphism $`\sigma \colon G \to \operatorname{GL}_2(k)` lifts $`q \circ \pi` exactly when
every $`\sigma x` is a scalar multiple of $`M(\pi(x))`. -/
theorem mk_comp_eq_q_comp_iff {G : Type*} [Group G] (σ : G →* GL (Fin 2) k) (π : G →* Q) :
    Matrix.ProjGenLinGroup.mk.comp σ = q.comp π ↔
      ∀ x, ∃ c : kˣ, (σ x : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k (π x) := by
  simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, mk_eq_q_iff]

/-- *Check: the Klein-four subgroup of $`\operatorname{PGL}_2(k)` does not lift to
$`\operatorname{GL}_2(k)`* when $`2 \ne 0`. -/
theorem not_exists_monoidHom_lift_q [NeZero (2 : k)] :
    ¬ ∃ σ : Q →* GL (Fin 2) k, Matrix.ProjGenLinGroup.mk.comp σ = q := by
  rintro ⟨σ, hσ⟩
  exact not_exists_monoidHom_smul_M ⟨σ, (mk_comp_eq_q_comp_iff σ (MonoidHom.id Q)).1 hσ⟩

/-! ### The pullback to $`Q_8` -/

/-- The projection $`\pi` from $`Q_8` to $`C_2 \times C_2`, $`a^j \mapsto a^j` and
$`x a^j \mapsto a^j b`. -/
def quaternionProj : QuaternionGroup 2 →* Q :=
  quaternionHom (r := a) (s := b) (by decide) (by decide)

/-- $`\pi` sends $`a^j` to $`a^j`. -/
@[simp]
theorem quaternionProj_a (j : ZMod 4) :
    quaternionProj (.a j) = Multiplicative.ofAdd ((j.val : ZMod 2), 0) := by
  rw [quaternionProj, quaternionHom_a]
  revert j
  decide

/-- $`\pi` sends $`x a^j` to $`a^j b`. -/
@[simp]
theorem quaternionProj_xa (j : ZMod 4) :
    quaternionProj (.xa j) = Multiplicative.ofAdd ((j.val : ZMod 2), 1) := by
  rw [quaternionProj, quaternionHom_xa]
  revert j
  decide

/-- $`\pi` is surjective. -/
theorem quaternionProj_surjective : Function.Surjective quaternionProj := by
  have h : ∀ y : Q, ∃ j : ZMod 4,
      Multiplicative.ofAdd ((j.val : ZMod 2), 0) = y ∨
        Multiplicative.ofAdd ((j.val : ZMod 2), 1) = y := by
    decide
  intro y
  obtain ⟨j, hj | hj⟩ := h y
  exacts [⟨.a j, by rw [quaternionProj_a, hj]⟩, ⟨.xa j, by rw [quaternionProj_xa, hj]⟩]

/-- $`I = \operatorname{diag}(i, -i)` in $`\operatorname{SL}_2(k)`. -/
private def slI (i : k) (hi : i * i = -1) : SL(2, k) :=
  ⟨!![i, 0; 0, -i], by simp [det_fin_two_of, hi]⟩

/-- $`J = iB` in $`\operatorname{SL}_2(k)`. -/
private def slJ (i : k) (hi : i * i = -1) : SL(2, k) :=
  ⟨!![0, i; i, 0], by simp [det_fin_two_of, hi]⟩

private theorem slJ_sq (i : k) (hi : i * i = -1) : slJ i hi ^ 2 = slI i hi ^ 2 := by
  ext : 1
  simp only [sq, SpecialLinearGroup.coe_mul]
  simp [slI, slJ]

private theorem slJ_mul_slI_mul_inv (i : k) (hi : i * i = -1) :
    slJ i hi * slI i hi * (slJ i hi)⁻¹ = (slI i hi)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
  ext : 1
  simp only [SpecialLinearGroup.coe_mul]
  simp [slI, slJ, hi]

/-- *The standard representation of $`Q_8`* in $`\operatorname{GL}_2(k)`, for a square root
{lean}`i` of $`-1` in {lean}`k`: $`a^j \mapsto I^j` and $`x a^j \mapsto J I^j`, with
$`I = \operatorname{diag}(i, -i)` and $`J = iB`. -/
noncomputable def quaternionLift (i : k) (hi : i * i = -1) : QuaternionGroup 2 →* GL (Fin 2) k :=
  Matrix.SpecialLinearGroup.toGL.comp (quaternionHom (slJ_sq i hi) (slJ_mul_slI_mul_inv i hi))

/-- {name}`quaternionLift` sends {name}`a` to $`I = \operatorname{diag}(i, -i)`. -/
theorem coe_quaternionLift_a_one (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.a 1) : Matrix (Fin 2) (Fin 2) k) = !![i, 0; 0, -i] := by
  rw [quaternionLift, MonoidHom.comp_apply, quaternionHom_a,
    show ((1 : ZMod (2 * 2)).cast : ℤ) = 1 by decide, zpow_one,
    SpecialLinearGroup.coe_GL_coe_matrix]
  simp [slI]

/-- {name}`quaternionLift` sends $`x` to $`J = iB`. -/
theorem coe_quaternionLift_xa_zero (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.xa 0) : Matrix (Fin 2) (Fin 2) k) = !![0, i; i, 0] := by
  rw [quaternionLift, MonoidHom.comp_apply, quaternionHom_xa, ZMod.cast_zero, zpow_zero, mul_one,
    SpecialLinearGroup.coe_GL_coe_matrix]
  simp [slJ]

/-- {name}`quaternionLift` takes values in $`\operatorname{SL}_2(k)`. -/
@[simp]
theorem det_quaternionLift (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k).det = 1 :=
  Matrix.SpecialLinearGroup.det_coe _

/-- *Check: the pullback of {name}`q` to $`Q_8` lifts to $`\operatorname{GL}_2(k)`.* For a square
root {lean}`i` of $`-1` in {lean}`k`, {lean}`quaternionLift i hi` lifts $`q \circ \pi`; its values
lie in $`\operatorname{SL}_2(k)` by {name}`det_quaternionLift`. -/
theorem mk_comp_quaternionLift (i : k) (hi : i * i = -1) :
    Matrix.ProjGenLinGroup.mk.comp (quaternionLift i hi) = q.comp quaternionProj := by
  have hu : IsUnit i := IsUnit.of_mul_eq_one (-i) (by rw [mul_neg, hi, neg_neg])
  have h1 : ((1 : ZMod 4).val : ZMod 2) = 1 := by decide
  refine QuaternionGroup.monoidHom_ext ?_ ?_ <;> refine (mk_eq_q_iff _ _).2 ⟨hu.unit, ?_⟩
  · rw [coe_quaternionLift_a_one, quaternionProj_a, h1, M_a]
    ext x y
    fin_cases x <;> fin_cases y <;> simp
  · rw [coe_quaternionLift_xa_zero, quaternionProj_xa, ZMod.val_zero, Nat.cast_zero, M_b]
    ext x y
    fin_cases x <;> fin_cases y <;> simp

/-- Every {lean}`quaternionLift i hi g` is a scalar multiple of $`M(\pi(g))`. -/
theorem exists_quaternionLift_eq_smul (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    ∃ c : kˣ, (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k) =
      (c : k) • M k (quaternionProj g) :=
  (mk_comp_eq_q_comp_iff _ _).1 (mk_comp_quaternionLift i hi) g

end TauCeti.Examples.KleinFour
