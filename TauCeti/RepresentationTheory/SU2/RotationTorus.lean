/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Adjoint
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Fourier.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal tori of $`\operatorname{SU}(2)` and $`\operatorname{SO}(3)` under the double cover

The maximal torus of $`\operatorname{SU}(2)` is the circle
$`T = \{\operatorname{diag}(z, z^{-1})\}`, parametrized by {name}`TauCeti.SU2.torusHom`. Its image
under the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` ({name}`TauCeti.SU2.toSO3`)
is the circle of rotations about the axis $`e_3 = (0, 0, 1)`, which this file parametrizes by

{forward}`TauCeti.SU2.rotationTorusHom`
$`z = \begin{pmatrix} \operatorname{Re} z & \operatorname{Im} z & 0 \\ -\operatorname{Im} z & \operatorname{Re} z & 0 \\ 0 & 0 & 1 \end{pmatrix}`,

the rotation about $`e_3` by the angle $`-\arg z`. This parametrization is injective, so it is the
circle coordinate of the maximal torus $`T' = \operatorname{toSO3}(T)` of $`\operatorname{SO}(3)`,
which is also the stabilizer of $`e_3` ({forward}`TauCeti.SU2.mem_range_rotationTorusHom_iff`,
{forward}`TauCeti.SU2.range_rotationTorusHom`). In these two circle coordinates the double cover
restricted to the tori is the squaring map:

{forward_lean (ns := TauCeti.SU2)}`toSO3 (torusHom z) = rotationTorusHom (z ^ 2)`
({forward}`TauCeti.SU2.toSO3_torusHom`).

So, read in these circle coordinates, passing from $`\operatorname{SU}(2)` to
$`\operatorname{SO}(3) = \operatorname{SU}(2) / \{\pm 1\}` is the power map $`z \mapsto z^2` of the
circle, which changes its character and period lattices by index two.

* *Characters.* A continuous character $`z \mapsto z^m` of $`T` descends to a character of $`T'`,
  that is, takes equal values at torus elements with the same rotation, exactly when $`m` is even
  ({forward}`TauCeti.SU2.forall_apply_eq_of_toSO3_torusHom_eq_iff`). Equivalently, by
  {name}`ContinuousMonoidHom.exists_eq_comp_id_pow_iff` for $`n = 2`, the characters of $`T'` pull
  back to the sublattice $`2\mathbb{Z}` of the character lattice $`\mathbb{Z}` of $`T`.
* *Period lattices.* The kernel of the squaring map $`z \mapsto z^2` of the circle is $`\{\pm 1\}`,
  so its Lie map carries the period lattice of the circle onto a sublattice of index two
  ({name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Isogeny.Circle")}`TauCeti.relIndex_map_lieMap_id_circle_pow_periodLattice`
  for $`n = 2`). For the subgroups $`T` and $`T'` themselves, read inside the Lie algebras of
  $`\operatorname{SU}(2)` and $`\operatorname{SO}(3)` through the Lie map of
  {forward_lean (ns := TauCeti.SU2)}`toSO3`, the same index is
  {name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover")}`TauCeti.SU2.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_toSO3SmoothHom`,
  in the namespace {name}`TauCeti.SU2`
  ({module -checked}`TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover`). This file supplies two of
  its inputs: $`T'` is closed ({forward}`TauCeti.SU2.isClosed_range_rotationTorusHom`), and its
  preimage is the diagonal maximal torus
  ({forward}`TauCeti.SU2.comap_toSO3_range_rotationTorusHom`), which gives the commutativity and
  connectedness of $`T` that the index theorem needs.

## Main definitions

* {forward}`TauCeti.SU2.rotationTorusHom`: the circle parametrization of the rotations about $`e_3`.

## Main results

* {forward}`TauCeti.SU2.toSO3_torusHom`: on the maximal tori, the double cover is $`z \mapsto z^2`.
* {forward}`TauCeti.SU2.rotationTorusHom_injective`: the rotation parametrization is injective.
* {forward}`TauCeti.SU2.mem_range_rotationTorusHom_iff`: the rotations about $`e_3` are exactly the
  rotations fixing $`e_3`.
* {forward}`TauCeti.SU2.range_rotationTorusHom`: they form the image of the maximal torus of
  $`\operatorname{SU}(2)`.
* {forward}`TauCeti.SU2.isClosed_range_rotationTorusHom`: they form a closed subgroup of
  $`\operatorname{SO}(3)`.
* {forward}`TauCeti.SU2.comap_toSO3_range_rotationTorusHom`: their preimage in
  $`\operatorname{SU}(2)` is the maximal torus.
* {forward}`TauCeti.SU2.forall_apply_eq_of_toSO3_torusHom_eq_iff`: the characters of the maximal
  torus of $`\operatorname{SU}(2)` that descend to $`\operatorname{SO}(3)` are the even ones.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter I, § 6 (the example $`\operatorname{SU}(2) \to \operatorname{SO}(3)`) and Chapter V, § 7
  ($`\operatorname{SU}(2)` and $`\operatorname{SO}(3)`).
-/

public section

open Matrix

namespace TauCeti

namespace SU2

/-- The rotation about the axis $`e_3 = (0, 0, 1)` attached to a point {lean}`z` of the circle, by
the angle $`-\arg z`. -/
private noncomputable def rotationTorusMatrix (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]

private theorem coe_toSO3_torusHom_eq_rotationTorusMatrix (w : Circle) :
    (toSO3 (torusHom w) : Matrix (Fin 3) (Fin 3) ℝ) = rotationTorusMatrix (w ^ 2) := by
  rw [coe_toSO3_torusHom, rotationTorusMatrix, Circle.coe_pow]

private theorem rotationTorusMatrix_mem (z : Circle) :
    rotationTorusMatrix z ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  -- Write `z = w²`; the matrix is then the rotation `toSO3 (torusHom w)`.
  obtain ⟨w, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  rw [← coe_toSO3_torusHom_eq_rotationTorusMatrix]
  exact (toSO3 (torusHom w)).property

private theorem rotationTorusMatrix_mul (z z' : Circle) :
    rotationTorusMatrix (z * z') = rotationTorusMatrix z * rotationTorusMatrix z' := by
  obtain ⟨w, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
  obtain ⟨w', rfl⟩ := z'.exists_pow_nat_eq two_ne_zero
  rw [← mul_pow, ← coe_toSO3_torusHom_eq_rotationTorusMatrix,
    ← coe_toSO3_torusHom_eq_rotationTorusMatrix, ← coe_toSO3_torusHom_eq_rotationTorusMatrix,
    map_mul, map_mul, Submonoid.coe_mul]

/-- The circle parametrization
$`z \mapsto \begin{pmatrix} \operatorname{Re} z & \operatorname{Im} z & 0 \\ -\operatorname{Im} z & \operatorname{Re} z & 0 \\ 0 & 0 & 1 \end{pmatrix}`
of the rotations of $`\mathbb{R}^3` about the axis $`e_3 = (0, 0, 1)`, the rotation about $`e_3` by
the angle $`-\arg z`. It is the maximal torus of $`\operatorname{SO}(3)` read in its circle
coordinate ({forward}`TauCeti.SU2.range_rotationTorusHom`). -/
noncomputable def rotationTorusHom : Circle →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun z := ⟨rotationTorusMatrix z, rotationTorusMatrix_mem z⟩
  map_one' := Subtype.ext <| by
    have h := coe_toSO3_torusHom_eq_rotationTorusMatrix 1
    rw [one_pow, map_one, map_one] at h
    exact h.symm
  map_mul' z z' := Subtype.ext (rotationTorusMatrix_mul z z')

@[simp]
theorem coe_rotationTorusHom (z : Circle) :
    (rotationTorusHom z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1] :=
  (rfl)

theorem continuous_rotationTorusHom : Continuous rotationTorusHom := by
  refine continuous_induced_rng.2 ?_
  have hre : Continuous fun z : Circle ↦ (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtypeVal
  have him : Continuous fun z : Circle ↦ (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtypeVal
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [hre, him, continuous_const]

/-- The rotation parametrization of the maximal torus of $`\operatorname{SO}(3)` is injective: the
first row of the rotation recovers $`z`. -/
theorem rotationTorusHom_injective : Function.Injective rotationTorusHom := fun z w h ↦ by
  have h' := congrArg (fun R : specialOrthogonalGroup (Fin 3) ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ)) h
  simp only [coe_rotationTorusHom] at h'
  exact Circle.ext (Complex.ext (by simpa using congrFun (congrFun h' 0) 0)
    (by simpa using congrFun (congrFun h' 0) 1))

/-- *The double cover on the maximal tori is the squaring map.* The image of the torus element
$`\operatorname{diag}(z, z^{-1})` of $`\operatorname{SU}(2)` in $`\operatorname{SO}(3)` is the
rotation attached to $`z^2`. -/
@[simp]
theorem toSO3_torusHom (z : Circle) : toSO3 (torusHom z) = rotationTorusHom (z ^ 2) :=
  Subtype.ext (coe_toSO3_torusHom_eq_rotationTorusMatrix z)

/-- *The maximal torus of $`\operatorname{SO}(3)` is the stabilizer of $`e_3`.* A rotation of
$`\mathbb{R}^3` is a rotation about the axis $`e_3 = (0, 0, 1)` exactly when it fixes $`e_3`. -/
theorem mem_range_rotationTorusHom_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ rotationTorusHom.range ↔
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  rw [toSO3_mulVec_single_two_eq_self_iff, mem_torus_iff_exists_torusHom]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
    -- `torusHom w` and `g` have the same rotation, so `torusHom w * g⁻¹ = ±1`.
    set x := torusHom w * g⁻¹ with hx
    have hker : toSO3 x = 1 := by rw [hx, map_mul, map_inv, toSO3_torusHom, hz, mul_inv_cancel]
    have hxg : torusHom w = x * g := by rw [hx, inv_mul_cancel_right]
    rcases (toSO3_eq_one_iff x).1 hker with h | h
    · have hx1 : x = 1 := Subtype.ext h
      exact ⟨w, by rw [hxg, hx1, one_mul]⟩
    · -- Then `torusHom w = -g`, and `torusHom (-w) = -torusHom w = g`.
      have hwg : torusMatrix w = -g := by
        rw [← coe_torusHom, hxg, Submonoid.coe_mul, h, neg_one_mul]
      exact ⟨-w, Subtype.ext (by simp [hwg])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z ^ 2, (toSO3_torusHom z).symm⟩

/-- *The image of the maximal torus of $`\operatorname{SU}(2)`* under the double cover is the circle
of rotations about $`e_3`. -/
theorem range_rotationTorusHom : rotationTorusHom.range = torus.map toSO3 := by
  ext R
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := z.exists_pow_nat_eq two_ne_zero
    exact ⟨torusHom w, torusHom_mem_torus w, toSO3_torusHom w⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.1 hg
    exact ⟨z ^ 2, (toSO3_torusHom z).symm⟩

/-- *The maximal torus of $`\operatorname{SO}(3)` is closed*: it is the image of the compact circle
under the continuous parametrization {name}`TauCeti.SU2.rotationTorusHom`. -/
theorem isClosed_range_rotationTorusHom :
    IsClosed (rotationTorusHom.range : Set (specialOrthogonalGroup (Fin 3) ℝ)) := by
  rw [MonoidHom.coe_range]
  exact (isCompact_range continuous_rotationTorusHom).isClosed

/-- *The preimage of the maximal torus of $`\operatorname{SO}(3)` is the maximal torus of
$`\operatorname{SU}(2)`*: an element of $`\operatorname{SU}(2)` maps to a rotation about $`e_3`
exactly when it is diagonal. In particular the preimage contains the kernel $`\{\pm 1\}` of the
double cover. -/
theorem comap_toSO3_range_rotationTorusHom : rotationTorusHom.range.comap toSO3 = torus := by
  ext g
  rw [Subgroup.mem_comap, mem_range_rotationTorusHom_iff, toSO3_mulVec_single_two_eq_self_iff]

/-- *The characters of the maximal torus of $`\operatorname{SU}(2)` that descend to
$`\operatorname{SO}(3)` are the even ones.* A continuous character {lean}`χ` of the circle, read as
a character of the maximal torus of $`\operatorname{SU}(2)` through
$`\operatorname{diag}(z, z^{-1}) \mapsto z`, takes equal values at any two torus elements with the
same image in $`\operatorname{SO}(3)` exactly when it is $`z \mapsto z^{2k}` for an integer $`k`. -/
theorem forall_apply_eq_of_toSO3_torusHom_eq_iff (χ : Circle →ₜ* Circle) :
    (∀ z w : Circle, toSO3 (torusHom z) = toSO3 (torusHom w) → χ z = χ w) ↔
      ∃ k : ℤ, ∀ z : Circle, χ z = z ^ (2 * k) := by
  obtain ⟨m, hm, -⟩ := ContinuousMonoidHom.existsUnique_circle_eq_zpow χ
  simp only [toSO3_torusHom, rotationTorusHom_injective.eq_iff]
  constructor
  · intro h
    -- The torus elements `diag(-1, -1)` and `1` have the same rotation, so `(-1)ᵐ = 1`.
    have h1 := h (-1) 1 (by simp)
    rw [hm, hm, _root_.one_zpow] at h1
    obtain ⟨k, hk⟩ : Even m := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      exact Circle.neg_ne_self 1 (hodd.neg_one_zpow.symm.trans h1)
    exact ⟨k, fun z ↦ by rw [hm, hk, two_mul]⟩
  · rintro ⟨k, hk⟩ z w hzw
    rw [hk, hk, _root_.zpow_mul, _root_.zpow_mul]
    exact_mod_cast congrArg (· ^ k) hzw

end SU2

end TauCeti
