/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Shifted moment maps of the orthogonal group of a plane

For a connected Lie group acting by symplectomorphisms, that is, preserving the two-form $`\sigma`,
a moment map is coadjoint-equivariant as soon as its cocycle vanishes
({name}`TauCeti.SmoothTwoForm.IsMomentMap.isEquivariantMomentMap_iff_forall_momentCocycle_eq_zero`).
For a group with several connected components acting by symplectomorphisms this fails, and
equivariance needs in addition one element of each component acting equivariantly (the lemma
{name (full := TauCeti.SmoothTwoForm.IsMomentMap.isEquivariantMomentMap_iff_forall_momentCocycle_eq_zero_and_apply_smul)}`isEquivariantMomentMap_iff_forall_momentCocycle_eq_zero_and_apply_smul`
of {name}`TauCeti.SmoothTwoForm.IsMomentMap`). This file shows that the component condition cannot
be dropped, already for the orthogonal group $`O(2)` of a two-dimensional real inner product space
$`V`, whose two components are the rotations $`\operatorname{SO}(2)` and the reflections.

The coadjoint representation of $`O(2)` is the determinant: rotations act trivially on $`so(2)^*`
and reflections act by $`-1`
({name}`TauCeti.coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`). Let $`\mu` be a
coadjoint-equivariant moment map of a smooth action of $`O(2)` on a manifold with a two-form
$`\sigma`, for instance the moment map of the cotangent lift of the rotations and reflections of
$`V` to $`T\cdot V`. Then $`\mu(g \cdot x) = \det g \cdot \mu(x)`: rotations preserve $`\mu` and
reflections negate it
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_smul_eq_det_smul_of_finrank_eq_two`).
Shift $`\mu` by a constant $`\nu \in so(2)^*`. The shifted map $`\mu + \nu` is again a moment map,
and:

* it is equivariant under an element $`g` exactly when $`g` is a rotation or $`\nu = 0`, since
  $`\operatorname{Ad}^*_g \nu = \nu` for a rotation and $`\operatorname{Ad}^*_g \nu = -\nu` for a
  reflection ({name}`TauCeti.coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two`);
* in particular it is equivariant under the identity component $`\operatorname{SO}(2)`, an open
  subgroup, so its cocycle vanishes at every point;
* but it is coadjoint-equivariant only for $`\nu = 0`.

The last two statements are
{forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_add_const_eq_zero_of_finrank_eq_two`
and {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_const_iff_eq_zero_of_finrank_eq_two`.

So for $`\nu \ne 0` the shift $`\mu + \nu` is infinitesimally equivariant and equivariant on the
identity component, and it is the equivariance of a reflection, the component condition, that fails.
For the cotangent lift to $`T\cdot V` this is
{forward}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap_add_const_iff_eq_zero_of_finrank_eq_two`.

## References

* E. Meinrenken, _Symplectic Geometry_, lecture notes, University of Toronto, 2000, Remark 7.13
  (equivariance of moment maps for connected and disconnected groups).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §12.3 (the nonequivariance cocycle and shifted momentum maps).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "O(" V ")" => unitary (V →L[ℝ] V)

local notation "𝔬(" V ")" => GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction O(V) M]
  [ContMDiffSMul (Unitary.model (V →L[ℝ] V)) I' ∞ O(V) M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ 𝔬(V)}

/-- *Equivariant moment maps of $`O(2)` transform by the determinant.* For a two-dimensional real
inner product space {lean}`V` and a coadjoint-equivariant moment map {lean}`μ` of an action of
$`O(V)`, $`\mu(g \cdot x) = \det g \cdot \mu(x)`: rotations preserve {lean}`μ` and reflections
negate it, since $`O(V)` acts on $`so(V)^*` by the determinant. -/
theorem apply_smul_eq_det_smul_of_finrank_eq_two (h : σ.IsEquivariantMomentMap μ)
    (hV : finrank ℝ V = 2) (g : O(V)) (x : M) :
    μ (g • x) = (g : V →L[ℝ] V).det • μ x := by
  rw [h.apply_smul, coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV]

/-- *A shifted moment map of $`O(2)` has vanishing cocycle.* For a two-dimensional real inner
product space {lean}`V`, a coadjoint-equivariant moment map {lean}`μ` of an action of $`O(V)` and
any constant $`\nu \in so(V)^*`, the cocycle of the moment map $`\mu + \nu` vanishes at every point:
$`\mu + \nu` is equivariant under the rotations, an open subgroup. -/
theorem momentCocycle_add_const_eq_zero_of_finrank_eq_two (h : σ.IsEquivariantMomentMap μ)
    (hV : finrank ℝ V = 2) (ν : Module.Dual ℝ 𝔬(V)) (x : M) :
    σ.momentCocycle (InfinitesimalAction.fundamental (Unitary.model (V →L[ℝ] V)) O(V) I' M)
      (fun y ↦ μ y + ν) x = 0 :=
  (h.toIsMomentMap.add_const ν).momentCocycle_eq_zero_of_eventually_apply_smul <|
    Filter.eventually_of_mem (isOpen_specialOrthogonalGroup.mem_nhds (one_mem _)) fun g hg ↦ by
      rw [h.apply_smul, map_add,
        (coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two hV (ν := ν)).2 (Or.inl hg)]

/-- *A shifted moment map of $`O(2)` is equivariant only without shift.* For a two-dimensional real
inner product space {lean}`V`, a coadjoint-equivariant moment map {lean}`μ` of an action of $`O(V)`
on a nonempty manifold and a constant $`\nu \in so(V)^*`, the shift $`\mu + \nu` is
coadjoint-equivariant exactly when $`\nu = 0`, because a reflection acts on $`so(V)^*` by $`-1`,
even though by
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_add_const_eq_zero_of_finrank_eq_two`
its cocycle vanishes for every {lean}`ν`. -/
theorem add_const_iff_eq_zero_of_finrank_eq_two [Nonempty M] (h : σ.IsEquivariantMomentMap μ)
    (hV : finrank ℝ V = 2) (ν : Module.Dual ℝ 𝔬(V)) :
    σ.IsEquivariantMomentMap (fun x ↦ μ x + ν) ↔ ν = 0 := by
  rw [h.add_const_iff]
  refine ⟨fun hν ↦ ?_, fun hν g ↦ by rw [hν, map_zero]⟩
  obtain ⟨r, hr⟩ := Unitary.exists_det_eq_neg_one (V := V) (by omega)
  refine ((coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two hV).1
    (hν r)).resolve_left fun hrs ↦ ?_
  rw [mem_specialOrthogonalGroup_iff, hr] at hrs
  norm_num at hrs

end SmoothTwoForm.IsEquivariantMomentMap

namespace CotangentBundle

/-- Each orthogonal transformation acts on {lean}`V` by a smooth map, so $`O(V)` acts on $`T\cdot V`
by the cotangent lift. -/
local instance contMDiffConstSMulUnitary : ContMDiffConstSMul 𝓘(ℝ, V) ∞ O(V) V :=
  ContMDiffSMul.contMDiffConstSMul (Unitary.model (V →L[ℝ] V))

/-- *Shifted cotangent moment maps of $`O(2)`.* For a two-dimensional real inner product space
{lean}`V`, the moment map $`\mu` of the cotangent lift to $`T\cdot V` of the action of $`O(V)` on
{lean}`V`, shifted by a constant $`\nu \in so(V)^*`, is coadjoint-equivariant exactly when
$`\nu = 0`, although its cocycle vanishes for every {lean}`ν`. This is
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_const_iff_eq_zero_of_finrank_eq_two` applied
to {name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`. -/
theorem isEquivariantMomentMap_momentMap_add_const_iff_eq_zero_of_finrank_eq_two
    (hV : finrank ℝ V = 2) (ν : Module.Dual ℝ 𝔬(V)) :
    (symplecticForm 𝓘(ℝ, V) V).IsEquivariantMomentMap
        (fun z ↦ momentMap (Unitary.model (V →L[ℝ] V)) O(V) z + ν) ↔ ν = 0 :=
  have : Nonempty (CotangentBundle 𝓘(ℝ, V) V) := ⟨⟨(0 : V), 0⟩⟩
  isEquivariantMomentMap_momentMap.add_const_iff_eq_zero_of_finrank_eq_two hV ν

end CotangentBundle

end TauCeti
