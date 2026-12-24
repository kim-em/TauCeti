/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap
public import TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivariance defect of a shifted angular momentum

The rotation group $`\operatorname{SO}(3)` acts on $`T\cdot\mathbb{R}^3` by the cotangent lift of
its action on $`\mathbb{R}^3`. Its moment map $`\mu` is the angular momentum,
$`\mu(q, p) = \nu_{q \times_3 p}`
({name}`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq`), where $`\nu_m` is the
functional on the Lie algebra of $`\operatorname{SO}(3)` given by the vector $`m` through the dot
product ({name}`TauCeti.specialOrthogonalThreeDualEquiv`). In these coordinates the coadjoint action
of $`\operatorname{SO}(3)` is the rotation of $`\mathbb{R}^3`,
$`\operatorname{Ad}^*_g \nu_m = \nu_{g m}`
({name}`TauCeti.coadjointRepresentation_specialOrthogonalThreeDualEquiv`), and $`\mu` is
coadjoint-equivariant ({name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`).

This file computes the equivariance defect
$`\theta(g) = \mu'(g \cdot z) - \operatorname{Ad}^*_g \mu'(z)` ({name}`TauCeti.momentDefect`) of the
shifted moment map $`\mu' = \mu + \nu_m` for a constant $`m \in \mathbb{R}^3`. The computation only
uses that $`\mu` is coadjoint-equivariant, so it is done first for any coadjoint-equivariant moment
map $`\mu` of an action of $`\operatorname{SO}(3)` on a manifold with a two-form, in the namespace
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`, and then specialised to the angular momentum
of $`T\cdot\mathbb{R}^3`, in the namespace {name}`TauCeti.CotangentBundle`. The defect is the
coboundary

$`\theta(g) = \nu_m - \operatorname{Ad}^*_g \nu_m = \nu_{m - g m}`,

independent of the point $`z`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv)}`momentDefect_add_specialOrthogonalThreeDualEquiv`,
and
{forward (full := TauCeti.CotangentBundle.momentDefect_momentMap_specialOrthogonalGroup_add_const)}`momentDefect_momentMap_specialOrthogonalGroup_add_const`
on $`T\cdot\mathbb{R}^3`). So $`\mu + \nu_m` is coadjoint-equivariant exactly when $`m = 0`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_specialOrthogonalThreeDualEquiv_iff_eq_zero)}`add_specialOrthogonalThreeDualEquiv_iff_eq_zero`,
and
{forward (full := TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero)}`isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero`
on $`T\cdot\mathbb{R}^3`), although it is a moment map for every $`m`.

The defect satisfies the cocycle law $`\theta(g h) = \theta(g) + \operatorname{Ad}^*_g \theta(h)`
({name}`TauCeti.momentDefect_mul`), and not the additive law $`\theta(g h) = \theta(g) + \theta(h)`
of a homomorphism to $`\mathfrak{g}^*`. There is a rotation $`g` with $`g^2 = 1` reversing $`m`,
$`g m = -m`, for instance the rotation by $`\pi` about an axis orthogonal to $`m`
({name}`TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg`). For it the
defect is $`\theta(g) = \nu_{2 m}`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg)}`momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg`),
so the cocycle law gives $`\theta(g^2) = \nu_{2 m} + \nu_{-2 m} = 0 = \theta(1)`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg)}`momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg`),
while for $`m \ne 0` the additive law would give $`\theta(g) + \theta(g) = \nu_{4 m} \ne 0`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne)}`exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne`).
The $`T\cdot\mathbb{R}^3` forms of these three statements are the corresponding
{name}`TauCeti.CotangentBundle` lemmas
{forward (full := TauCeti.CotangentBundle.momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg)}`momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg`,
{forward (full := TauCeti.CotangentBundle.momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg)}`momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg`
and
{forward (full := TauCeti.CotangentBundle.exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne)}`exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv`:
  for an equivariant $`\operatorname{SO}(3)` moment map $`\mu`, the defect of $`\mu + \nu_m` is
  $`\theta(g) = \nu_{m - g m}`.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_specialOrthogonalThreeDualEquiv_iff_eq_zero`:
  for an equivariant $`\operatorname{SO}(3)` moment map $`\mu`, the shift $`\mu + \nu_m` is
  equivariant exactly when $`m = 0`.
* {forward (full := TauCeti.CotangentBundle.momentDefect_momentMap_specialOrthogonalGroup_add_const)}`momentDefect_momentMap_specialOrthogonalGroup_add_const`:
  the defect of the shifted angular momentum $`\mu + \nu_m` of $`T\cdot\mathbb{R}^3` is
  $`\theta(g) = \nu_{m - g m}`.
* {forward (full := TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero)}`isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero`:
  the shifted angular momentum is coadjoint-equivariant exactly when $`m = 0`.
* {forward (full := TauCeti.CotangentBundle.exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne)}`exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne`:
  for $`m \ne 0`, a half-turn $`g` has $`\theta(g^2) = 0 \ne \theta(g) + \theta(g)`.

## References

* E. Meinrenken, _Symplectic Geometry_, lecture notes, University of Toronto, 2000, Remark 7.13
  (the equivariance defect of a moment map and its cocycle law).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.3 (angular momentum and the
  nonequivariance cocycle of shifted momentum maps).
-/

public section

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction SO₃ M] [ContMDiffSMul I₃ I' ∞ SO₃ M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I₃ SO₃)}

/-- *The equivariance defect of a shifted $`\operatorname{SO}(3)` moment map.* For a
coadjoint-equivariant moment map {lean}`μ` of an action of $`\operatorname{SO}(3)`, the shift
$`\mu + \nu_m` by a constant $`m \in \mathbb{R}^3` has defect
$`\theta(g) = \nu_m - \operatorname{Ad}^*_g \nu_m = \nu_{m - g m}` at every point. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv (h : σ.IsEquivariantMomentMap μ)
    (m : Fin 3 → ℝ) (g : SO₃) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x =
      specialOrthogonalThreeDualEquiv (m - (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) := by
  rw [momentDefect_add_const, momentDefect_eq_zero_iff.2 (h.apply_smul g x), zero_add,
    coadjointRepresentation_specialOrthogonalThreeDualEquiv, map_sub]

/-- *A shifted $`\operatorname{SO}(3)` moment map is equivariant only without shift.* For a
coadjoint-equivariant moment map {lean}`μ` of an action of $`\operatorname{SO}(3)` on a nonempty
manifold, the shift $`\mu + \nu_m` by a constant $`m \in \mathbb{R}^3` is coadjoint-equivariant
exactly when $`m = 0`: for $`m \ne 0` a half-turn reverses {lean}`m`, so $`\nu_m` is not
coadjoint-invariant. -/
theorem add_specialOrthogonalThreeDualEquiv_iff_eq_zero [Nonempty M]
    (h : σ.IsEquivariantMomentMap μ) (m : Fin 3 → ℝ) :
    σ.IsEquivariantMomentMap (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) ↔ m = 0 := by
  rw [h.add_const_iff]
  simp only [coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.eq_iff]
  refine ⟨fun hm ↦ ?_, fun hm g ↦ by rw [hm, mulVec_zero]⟩
  obtain ⟨g, -, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  rw [hm g] at hg
  exact self_eq_neg.1 hg

/-- *The defect of a shifted $`\operatorname{SO}(3)` moment map at a rotation reversing the shift.*
For a coadjoint-equivariant moment map {lean}`μ` of an action of $`\operatorname{SO}(3)` and a
rotation {lean}`g` reversing {lean}`m`, $`g m = -m`, the shift $`\mu + \nu_m` has defect
$`\theta(g) = \nu_{2 m}`. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} {g : SO₃}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x =
      specialOrthogonalThreeDualEquiv ((2 : ℝ) • m) := by
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv, hg, sub_neg_eq_add, two_smul]

/-- *The defect of a shifted $`\operatorname{SO}(3)` moment map at the square of a rotation
reversing the shift.* For a coadjoint-equivariant moment map {lean}`μ` of an action of
$`\operatorname{SO}(3)` and a rotation {lean}`g` reversing {lean}`m`, $`g^2` fixes {lean}`m`, and
the shift $`\mu + \nu_m` has defect $`\theta(g^2) = 0`, in accordance with the cocycle law
$`\theta(g^2) = \theta(g) + \operatorname{Ad}^*_g \theta(g) = \nu_{2 m} + \nu_{-2 m}`. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} {g : SO₃}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) (g * g) x = 0 := by
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv, Submonoid.coe_mul, ← mulVec_mulVec,
    hg, mulVec_neg, hg, neg_neg, sub_self, map_zero]

/-- *The defect of a shifted $`\operatorname{SO}(3)` moment map is not additive.* For a
coadjoint-equivariant moment map {lean}`μ` of an action of $`\operatorname{SO}(3)` and $`m \ne 0`,
there is a rotation $`g` with $`g^2 = 1` for which the shift $`\mu + \nu_m` has
$`\theta(g) + \theta(g) \ne \theta(g^2)`: the defect obeys the cocycle law
$`\theta(g h) = \theta(g) + \operatorname{Ad}^*_g \theta(h)` and not the additive law
$`\theta(g h) = \theta(g) + \theta(h)`. The witness is a rotation reversing {lean}`m`, such as the
half-turn about an axis orthogonal to {lean}`m`, for which
$`\theta(g) + \theta(g) = \nu_{4 m} \ne 0 = \theta(g^2)`. -/
theorem exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} (hm : m ≠ 0) (x : M) :
    ∃ g : SO₃, g * g = 1 ∧
      momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x +
          momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x ≠
        momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) (g * g) x := by
  obtain ⟨g, hgg, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  refine ⟨g, hgg, ?_⟩
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg hg,
    h.momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg hg, ← map_add, Ne,
    specialOrthogonalThreeDualEquiv.map_eq_zero_iff, ← add_smul, smul_eq_zero]
  norm_num [hm]

end SmoothTwoForm.IsEquivariantMomentMap

namespace CotangentBundle

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- *The equivariance defect of a shifted angular momentum.* For the cotangent lift of the rotations
of $`\mathbb{R}^3` to $`T\cdot\mathbb{R}^3`, with moment map the angular momentum
$`\mu(q, p) = \nu_{q \times_3 p}`, the shift $`\mu + \nu_m` by a constant $`m \in \mathbb{R}^3` has
defect $`\theta(g) = \nu_m - \operatorname{Ad}^*_g \nu_m = \nu_{m - g m}` at every point. This is
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv`
applied to {name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const (m : Fin 3 → ℝ) (g : SO₃)
    (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv (m - (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) :=
  isEquivariantMomentMap_momentMap.momentDefect_add_specialOrthogonalThreeDualEquiv m g z

/-- *A shifted angular momentum is equivariant only without shift.* The shift $`\mu + \nu_m` of the
angular momentum of $`T\cdot\mathbb{R}^3` by a constant $`m \in \mathbb{R}^3` is a
coadjoint-equivariant moment map of the cotangent-lifted rotations exactly when $`m = 0`: for
$`m \ne 0` a half-turn reverses {lean}`m`, so $`\nu_m` is not coadjoint-invariant. -/
theorem isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero
    (m : Fin 3 → ℝ) :
    (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsEquivariantMomentMap
        (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) ↔ m = 0 :=
  have : Nonempty T*ℝ³ := ⟨⟨(0 : Fin 3 → ℝ), 0⟩⟩
  isEquivariantMomentMap_momentMap.add_specialOrthogonalThreeDualEquiv_iff_eq_zero m

/-- *The defect of a shifted angular momentum at a rotation reversing the shift.* If the rotation
{lean}`g` reverses {lean}`m`, $`g m = -m`, the shifted angular momentum $`\mu + \nu_m` has defect
$`\theta(g) = \nu_{2 m}`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg {m : Fin 3 → ℝ}
    {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv ((2 : ℝ) • m) :=
  isEquivariantMomentMap_momentMap.momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg
    hg z

/-- *The defect of a shifted angular momentum at the square of a rotation reversing the shift.* If
the rotation {lean}`g` reverses {lean}`m`, then $`g^2` fixes {lean}`m`, and the shifted angular
momentum $`\mu + \nu_m` has defect $`\theta(g^2) = 0`, in accordance with the cocycle law
$`\theta(g^2) = \theta(g) + \operatorname{Ad}^*_g \theta(g) = \nu_{2 m} + \nu_{-2 m}`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg
    {m : Fin 3 → ℝ} {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) (g * g) z =
      0 :=
  isEquivariantMomentMap_momentMap
    |>.momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg hg z

/-- *The defect of a shifted angular momentum is not additive.* For $`m \ne 0`, there is a rotation
$`g` with $`g^2 = 1` for which the shifted angular momentum $`\mu + \nu_m` has
$`\theta(g) + \theta(g) \ne \theta(g^2)`: the defect obeys the cocycle law
$`\theta(g h) = \theta(g) + \operatorname{Ad}^*_g \theta(h)` and not the additive law
$`\theta(g h) = \theta(g) + \theta(h)`. The witness is a rotation reversing {lean}`m`, such as the
half-turn about an axis orthogonal to {lean}`m`, for which
$`\theta(g) + \theta(g) = \nu_{4 m} \ne 0 = \theta(g^2)`. -/
theorem exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne
    {m : Fin 3 → ℝ} (hm : m ≠ 0) (z : T*ℝ³) :
    ∃ g : SO₃, g * g = 1 ∧
      momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z +
          momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z ≠
        momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m)
          (g * g) z :=
  isEquivariantMomentMap_momentMap
    |>.exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne hm z

end CotangentBundle

end TauCeti
