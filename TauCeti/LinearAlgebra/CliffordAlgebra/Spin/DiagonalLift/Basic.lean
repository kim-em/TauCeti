/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Prod
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.LowRank
import scripts.DocRoles

set_option doc.verso true

/-!
# The Spin lift of the diagonal $`A \mapsto A \oplus A`

For a quadratic form $`Q`, the diagonal homomorphism
$`\operatorname{SO}(Q) \to \operatorname{SO}(Q \oplus Q)`, $`A \mapsto A \oplus A`, lifts to a group
homomorphism

{forward}`CliffordAlgebra.diagSpinLift` applied to $`Q`, hQ and hsurj, a homomorphism from
$`\operatorname{SO}(Q)` to $`\operatorname{Spin}(Q \oplus Q)`.

If $`x \in \operatorname{Spin}(Q)` lies over $`A`, the lift of $`A` is the Clifford product of the
images of $`x` in the two orthogonal summands, $`\operatorname{spinGroupProd}(Q, Q, (x, x))`. The
other element over $`A` is $`-x`, and $`(-x, -x)` has the same image, since the two signs $`-1`
multiply to $`1`. So the lift is well defined without any choice. For a plane rotation of a real
positive-definite form, it is the product of the two half-angle rotations, one in each copy of the
plane; the two signs that each half-angle rotation picks up over a full turn cancel.

The construction assumes that $`\operatorname{Spin}(Q) \to \operatorname{SO}(Q)` is surjective. This
holds for real positive-definite forms
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic")}`CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef`),
the case of the compact groups $`\operatorname{SO}(k)`, and over separably closed fields
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Surjectivity")}`CliffordAlgebra.spinToSpecialOrthogonal_surjective`).

This is the group-level input of the distinguished spin structure on the ordered double
$`E \oplus E` of an oriented vector bundle $`E`, which needs no spin structure on $`E` itself.

By contrast, the one-block inclusion $`A \mapsto A \oplus 1` has no such lift as soon as $`Q`
contains an orthogonal pair $`u, w` with $`Q(u) \cdot Q(w) = 1`
({name}`CliffordAlgebra.not_exists_spinLift_prod_one` in
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Prod`).

## Main definitions

* {forward}`CliffordAlgebra.diagSpinLift` applied to $`Q`, hQ and hsurj: the lift from
  $`\operatorname{SO}(Q)` to $`\operatorname{Spin}(Q \oplus Q)` of $`A \mapsto A \oplus A`, for a
  finite-dimensional nondegenerate form whose Spin group surjects onto $`\operatorname{SO}(Q)`.

## Main results

* {forward}`CliffordAlgebra.diagSpinLift_spinToSpecialOrthogonal`: the lift of the image of
  $`x \in \operatorname{Spin}(Q)` is $`\operatorname{spinGroupProd}(Q, Q, (x, x))`.
* {forward}`CliffordAlgebra.diagSpinLift_spinToSpecialOrthogonal_eq_mul`: the lift of the image of
  $`x \in \operatorname{Spin}(Q)` multiplies its images under
  {name (scope := "Mathlib.Topology.MetricSpace.Isometry")}`Isometry.inl` and
  {name (scope := "Mathlib.Topology.MetricSpace.Isometry")}`Isometry.inr`.
* {forward}`CliffordAlgebra.spinToSpecialOrthogonal_diagSpinLift`,
  {forward}`CliffordAlgebra.spinToOrthogonal_diagSpinLift`, and
  {forward}`CliffordAlgebra.spinVectorAction_diagSpinLift`: it lifts $`A \mapsto A \oplus A` to
  $`\operatorname{SO}(Q \oplus Q)` and $`O(Q \oplus Q)` and acts diagonally on $`M \times M`.
* {forward}`CliffordAlgebra.diagSpinLift_injective` and
  {forward}`CliffordAlgebra.diagSpinLift_eq_one_of_finrank_le_one`: injectivity and low-rank
  triviality.
* {forward}`CliffordAlgebra.eq_diagSpinLift`: it is the unique homomorphism with the first property.
* {forward}`CliffordAlgebra.diagSpinLift_specialOrthogonalGroupCongr` and
  {forward}`CliffordAlgebra.spinGroupEquiv_prodComm_diagSpinLift`: naturality under isometric
  equivalences and invariance under swapping the two summands.
* {forward}`CliffordAlgebra.diagSpinLift_specialOrthogonalGroupProd`: the ordered direct-sum law;
  the lift for $`Q_1 \oplus Q_2` is the product of the lifts for $`Q_1` and $`Q_2`, transported
  along the block permutation
  $`(Q_1 \oplus Q_1) \oplus (Q_2 \oplus Q_2) \simeq (Q_1 \oplus Q_2) \oplus (Q_1 \oplus Q_2)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §2.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace CliffordAlgebra

variable {K M : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

variable (Q) in
/-- *The Spin lift of the diagonal $`A \mapsto A \oplus A`.* For a finite-dimensional nondegenerate
form whose Spin group surjects onto $`\operatorname{SO}(Q)`, the element
$`A \in \operatorname{SO}(Q)` lifts to
$`\operatorname{spinGroupProd}(Q, Q, (x, x)) \in \operatorname{Spin}(Q \oplus Q)` for any
$`x \in \operatorname{Spin}(Q)` over $`A`. -/
noncomputable def diagSpinLift (hQ : Q.Nondegenerate)
    (hsurj : Function.Surjective (spinToSpecialOrthogonal Q)) :
    specialOrthogonalGroup Q →* spinGroup (Q.prod Q) :=
  (spinToSpecialOrthogonal Q).liftOfSurjective hsurj
    ⟨(spinGroupProd Q Q).comp ((MonoidHom.id _).prod (MonoidHom.id _)),
      fun _ hx ↦ MonoidHom.mem_ker.mpr (spinGroupProd_self_eq_one_of_mem_ker hQ hx)⟩

variable (hQ : Q.Nondegenerate) (hsurj : Function.Surjective (spinToSpecialOrthogonal Q))

/-- *The Spin lift of the diagonal on the image of $`x \in \operatorname{Spin}(Q)`* is the product
of the images of {lean}`x` in the two orthogonal summands of $`Q \oplus Q`. -/
@[simp]
theorem diagSpinLift_spinToSpecialOrthogonal (x : spinGroup Q) :
    diagSpinLift Q hQ hsurj (spinToSpecialOrthogonal Q x) = spinGroupProd Q Q (x, x) :=
  MonoidHom.liftOfRightInverse_comp_apply ..

/-- *{name}`diagSpinLift` lifts the diagonal*: its image in $`\operatorname{SO}(Q \oplus Q)` is
$`A \oplus A`. -/
@[simp]
theorem spinToSpecialOrthogonal_diagSpinLift (A : specialOrthogonalGroup Q) :
    spinToSpecialOrthogonal (Q.prod Q) (diagSpinLift Q hQ hsurj A) =
      specialOrthogonalGroupProd Q Q (A, A) := by
  obtain ⟨x, rfl⟩ := hsurj A
  simp

/-- *Uniqueness of the Spin lift of the diagonal*: a homomorphism from $`\operatorname{SO}(Q)` to
$`\operatorname{Spin}(Q \oplus Q)` sending the image of every $`x \in \operatorname{Spin}(Q)` to
$`\operatorname{spinGroupProd}(Q, Q, (x, x))` is {name}`diagSpinLift`. -/
theorem eq_diagSpinLift (φ : specialOrthogonalGroup Q →* spinGroup (Q.prod Q))
    (hφ : ∀ x, φ (spinToSpecialOrthogonal Q x) = spinGroupProd Q Q (x, x)) :
    φ = diagSpinLift Q hQ hsurj :=
  MonoidHom.eq_liftOfRightInverse _ _ _ _ _ _ (MonoidHom.ext hφ)

/-- *Naturality of the Spin lift of the diagonal*: transporting {lean}`A` along an isometric
equivalence {lean}`e` and lifting agrees with lifting {lean}`A` and transporting along
$`e \oplus e`. -/
theorem diagSpinLift_specialOrthogonalGroupCongr {N : Type*} [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] {Q' : QuadraticForm K N} (hQ' : Q'.Nondegenerate)
    (hsurj' : Function.Surjective (spinToSpecialOrthogonal Q')) (e : Q.IsometryEquiv Q')
    (A : specialOrthogonalGroup Q) :
    diagSpinLift Q' hQ' hsurj' (e.specialOrthogonalGroupCongr A) =
      (e.prod e).spinGroupEquiv (diagSpinLift Q hQ hsurj A) := by
  obtain ⟨x, rfl⟩ := hsurj A
  rw [IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    diagSpinLift_spinToSpecialOrthogonal, diagSpinLift_spinToSpecialOrthogonal,
    spinGroupEquiv_prod_spinGroupProd]

/-- *The ordered direct-sum law for the Spin lift of the diagonal.* The lift of $`A_1 \oplus A_2`
for $`Q_1 \oplus Q_2` is the product of the lifts of {lean}`A₁` for {lean}`Q₁` and of {lean}`A₂` for
{lean}`Q₂`, transported along the block permutation
$`(Q_1 \oplus Q_1) \oplus (Q_2 \oplus Q_2) \simeq (Q_1 \oplus Q_2) \oplus (Q_1 \oplus Q_2)`. No sign
appears: Spin elements are even, so their images in orthogonal summands commute. -/
theorem diagSpinLift_specialOrthogonalGroupProd {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂} (hQ₁ : Q₁.Nondegenerate)
    (hsurj₁ : Function.Surjective (spinToSpecialOrthogonal Q₁)) (hQ₂ : Q₂.Nondegenerate)
    (hsurj₂ : Function.Surjective (spinToSpecialOrthogonal Q₂))
    (hsurj₁₂ : Function.Surjective (spinToSpecialOrthogonal (Q₁.prod Q₂)))
    (A₁ : specialOrthogonalGroup Q₁) (A₂ : specialOrthogonalGroup Q₂) :
    diagSpinLift (Q₁.prod Q₂) (hQ₁.prod hQ₂) hsurj₁₂ (specialOrthogonalGroupProd Q₁ Q₂ (A₁, A₂)) =
      (IsometryEquiv.prodProdProdComm Q₁ Q₁ Q₂ Q₂).spinGroupEquiv
        (spinGroupProd (Q₁.prod Q₁) (Q₂.prod Q₂)
          (diagSpinLift Q₁ hQ₁ hsurj₁ A₁, diagSpinLift Q₂ hQ₂ hsurj₂ A₂)) := by
  obtain ⟨x₁, rfl⟩ := hsurj₁ A₁
  obtain ⟨x₂, rfl⟩ := hsurj₂ A₂
  rw [← spinToSpecialOrthogonal_spinGroupProd Q₁ Q₂ (x₁, x₂), diagSpinLift_spinToSpecialOrthogonal,
    diagSpinLift_spinToSpecialOrthogonal, diagSpinLift_spinToSpecialOrthogonal]
  exact (spinGroupEquiv_prodProdProdComm_spinGroupProd Q₁ Q₁ Q₂ Q₂ x₁ x₁ x₂ x₂).symm

/-- Evaluating {name}`diagSpinLift` on the projection of $`x \in \operatorname{Spin}(Q)` multiplies
the images of {lean}`x` under the two orthogonal summand inclusions. -/
theorem diagSpinLift_spinToSpecialOrthogonal_eq_mul (x : spinGroup Q) :
    diagSpinLift Q hQ hsurj (spinToSpecialOrthogonal Q x) =
      (QuadraticMap.Isometry.inl Q Q).spinGroupMap x *
        (QuadraticMap.Isometry.inr Q Q).spinGroupMap x := by
  rw [diagSpinLift_spinToSpecialOrthogonal, spinGroupProd_apply]

/-- *The projection of {name}`diagSpinLift` to $`O(Q \oplus Q)`* is the diagonal embedding
$`A \mapsto (A, A)`. -/
@[simp]
theorem spinToOrthogonal_diagSpinLift (A : specialOrthogonalGroup Q) :
    spinToOrthogonal (Q.prod Q) (diagSpinLift Q hQ hsurj A) =
      orthogonalGroupProd Q Q
        (specialOrthogonalToOrthogonal Q A, specialOrthogonalToOrthogonal Q A) := by
  rw [← specialOrthogonalToOrthogonal_spinToSpecialOrthogonal,
    spinToSpecialOrthogonal_diagSpinLift,
    specialOrthogonalToOrthogonal_specialOrthogonalGroupProd]

/-- *{name}`diagSpinLift` acts diagonally on $`M \times M`*: {lean}`diagSpinLift Q hQ hsurj A` sends
$`(u, v)` to {lean}`((A : M ≃ₗ[K] M) u, (A : M ≃ₗ[K] M) v)`. -/
@[simp]
theorem spinVectorAction_diagSpinLift (A : specialOrthogonalGroup Q) (u v : M) :
    spinVectorAction (Q.prod Q) (diagSpinLift Q hQ hsurj A) (u, v) =
      ((A : M ≃ₗ[K] M) u, (A : M ≃ₗ[K] M) v) := by
  obtain ⟨x, rfl⟩ := hsurj A
  rw [diagSpinLift_spinToSpecialOrthogonal, spinVectorAction_spinGroupProd,
    coe_spinToSpecialOrthogonal_apply, coe_spinToSpecialOrthogonal_apply]

/-- *The diagonal Spin lift from $`\operatorname{SO}(Q)` to $`\operatorname{Spin}(Q \oplus Q)` is
injective.* -/
theorem diagSpinLift_injective : Function.Injective (diagSpinLift Q hQ hsurj) := by
  intro g₁ g₂ h
  have hSO := congrArg (spinToSpecialOrthogonal (Q.prod Q)) h
  rw [spinToSpecialOrthogonal_diagSpinLift, spinToSpecialOrthogonal_diagSpinLift] at hSO
  exact congrArg Prod.fst (specialOrthogonalGroupProd_injective Q Q hSO)

/-- When $`\dim M \le 1`, $`\operatorname{SO}(Q)` is trivial and {name}`diagSpinLift` is constantly
$`1`. -/
theorem diagSpinLift_eq_one_of_finrank_le_one (hM : Module.finrank K M ≤ 1)
    (A : specialOrthogonalGroup Q) : diagSpinLift Q hQ hsurj A = 1 := by
  have hsub : Subsingleton (specialOrthogonalGroup Q) := by
    rw [QuadraticMap.specialOrthogonalGroup_eq_bot_of_finrank_le_one Q hM]
    infer_instance
  rw [Subsingleton.elim A 1, map_one]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Swapping the two copies of {lean}`Q` fixes the diagonal Spin lift.* -/
theorem spinGroupEquiv_prodComm_diagSpinLift (A : specialOrthogonalGroup Q) :
    (IsometryEquiv.prodComm Q Q).spinGroupEquiv (diagSpinLift Q hQ hsurj A) =
      diagSpinLift Q hQ hsurj A := by
  obtain ⟨x, rfl⟩ := hsurj A
  rw [diagSpinLift_spinToSpecialOrthogonal, spinGroupEquiv_prodComm_spinGroupProd,
    Prod.swap_prod_mk]

end CliffordAlgebra
