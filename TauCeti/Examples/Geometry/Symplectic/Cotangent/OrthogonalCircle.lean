/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Orthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the orthogonal group of the plane acting on the cotangent bundle of the circle

Let $`V` be a two-dimensional real inner product space and $`S^1 \subseteq V` its unit circle. The
orthogonal group $`O(2) = O(V)` acts smoothly on $`S^1`
({name}`TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`), and its cotangent lift acts on the
cylinder $`T\cdot S^1 = S^1 \times \mathbb{R}` preserving the canonical symplectic form
$`\omega = -d\lambda`, with coadjoint-equivariant moment map

$`\langle\mu(x, p), \xi\rangle = p(\xi_{S^1}(x))`  ({name}`TauCeti.CotangentBundle.momentMap`).

The Lie algebra $`\operatorname{so}(2)` is spanned by the quarter turn $`J`, whose fundamental
vector field is the unit tangent field $`x \mapsto J x` of the circle, so
$`\langle\mu(x, p), J\rangle` is the angular momentum $`p(J x)`. This Hamiltonian action of the
disconnected group $`O(2)` shows that the equivariance of a moment map is not determined by its
infinitesimal behaviour. Unqualified names below are declared in this file, in its namespace
for the orthogonal cotangent circle.

* *Rotations preserve the angular momentum, reflections negate it.* Since $`O(2)` acts on $`so(2)^*`
  by the determinant, $`\mu(g \cdot z) = \mu(z)` for a rotation $`g`
  ({forward (full := TauCeti.Examples.OrthogonalCotangentCircle.momentMap_smul_of_mem_specialOrthogonalGroup)}`momentMap_smul_of_mem_specialOrthogonalGroup`)
  and $`\mu(r \cdot z) = -\mu(z)` for a reflection $`r`
  ({forward (full := TauCeti.Examples.OrthogonalCotangentCircle.momentMap_smul_of_det_eq_neg_one)}`momentMap_smul_of_det_eq_neg_one`).
* *Shifts have vanishing cocycle.* For a constant $`\nu \in so(2)^*` the shifted map $`\mu + \nu` is
  again a moment map, equivariant under the rotations, so its cocycle vanishes at every point
  ({forward (full := TauCeti.Examples.OrthogonalCotangentCircle.momentCocycle_momentMap_add_const_eq_zero)}`momentCocycle_momentMap_add_const_eq_zero`).
* *Only the unshifted map is equivariant.* Under a reflection $`r`,
  $`(\mu + \nu)(r \cdot z) = -\mu(z) + \nu`, while
  $`\operatorname{Ad}^*_r((\mu + \nu)(z)) = -\mu(z) - \nu`, so $`\mu + \nu` is coadjoint-equivariant
  exactly when $`\nu = 0`
  ({forward (full := TauCeti.Examples.OrthogonalCotangentCircle.isEquivariantMomentMap_momentMap_add_const_iff)}`isEquivariantMomentMap_momentMap_add_const_iff`).

So for $`\nu \ne 0` the moment map $`\mu + \nu` is infinitesimally equivariant and equivariant under
the identity component $`\operatorname{SO}(2)`, but not under $`O(2)`: a group with several
components needs, besides the vanishing cocycle, the equivariance of one element of each component,
and here it is exactly this condition that fails at a reflection. The same holds for the cotangent
lift to the plane $`T\cdot V`
({name (full := TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap_add_const_iff_eq_zero_of_finrank_eq_two)}`isEquivariantMomentMap_momentMap_add_const_iff_eq_zero_of_finrank_eq_two`
in the namespace {name}`TauCeti.CotangentBundle`), whose base $`V` is not a homogeneous space of
$`O(2)`; on the circle, $`O(2)` acts transitively and $`T\cdot S^1` is the cotangent bundle of the
orbit itself.

## References

* E. Meinrenken, _Symplectic Geometry_, lecture notes, University of Toronto, 2000, Remark 7.13
  (equivariance of moment maps for connected and disconnected groups).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §12.1 (momentum maps of cotangent lifts) and §12.3 (the nonequivariance cocycle).
-/

public section

noncomputable section

open Metric Module TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Examples.OrthogonalCotangentCircle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 1 + 1)]

local notation "O(" V ")" => unitary (V →L[ℝ] V)

local notation "𝔬(" V ")" => GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))

local notation "S¹" => sphere (0 : V) 1

local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 1

private theorem finrank_eq_two : finrank ℝ V = 2 := Fact.out

/-- *Rotations preserve the angular momentum.* A rotation $`g \in \operatorname{SO}(2)` of the plane
{lean}`V` preserves the moment map of the cotangent-lifted action of $`O(2)` on $`T\cdot S^1`:
$`\mu(g \cdot z) = \mu(z)`. -/
theorem momentMap_smul_of_mem_specialOrthogonalGroup {g : O(V)}
    (hg : g ∈ specialOrthogonalGroup V) (z : CotangentBundle (𝓡 1) S¹) :
    momentMap (Unitary.model (V →L[ℝ] V)) O(V) (g • z) =
      momentMap (Unitary.model (V →L[ℝ] V)) O(V) z := by
  rw [isEquivariantMomentMap_momentMap.apply_smul_eq_det_smul_of_finrank_eq_two
      finrank_eq_two g z, (mem_specialOrthogonalGroup_iff.1 hg), one_smul]

/-- *Reflections negate the angular momentum.* A reflection {lean}`r` of the plane {lean}`V`, an
orthogonal map of determinant $`-1`, negates the moment map of the cotangent-lifted action of
$`O(2)` on $`T\cdot S^1`: $`\mu(r \cdot z) = -\mu(z)`. -/
theorem momentMap_smul_of_det_eq_neg_one {r : O(V)} (hr : (r : V →L[ℝ] V).det = -1)
    (z : CotangentBundle (𝓡 1) S¹) :
    momentMap (Unitary.model (V →L[ℝ] V)) O(V) (r • z) =
      -momentMap (Unitary.model (V →L[ℝ] V)) O(V) z := by
  rw [isEquivariantMomentMap_momentMap.apply_smul_eq_det_smul_of_finrank_eq_two
      finrank_eq_two r z, hr]
  exact neg_one_smul ℝ (momentMap (Unitary.model (V →L[ℝ] V)) O(V) z)

/-- *Shifted moment maps on $`T\cdot S^1` have vanishing cocycle.* For every constant
$`\nu \in so(2)^*`, the cocycle of the shifted moment map $`\mu + \nu` of the cotangent-lifted
action of $`O(2)` on $`T\cdot S^1` vanishes at every point. -/
theorem momentCocycle_momentMap_add_const_eq_zero (ν : Module.Dual ℝ 𝔬(V))
    (z : CotangentBundle (𝓡 1) S¹) :
    (symplecticForm (𝓡 1) S¹).momentCocycle
      (InfinitesimalAction.fundamental (Unitary.model (V →L[ℝ] V)) O(V)
        ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) (CotangentBundle (𝓡 1) S¹))
      (fun y ↦ momentMap (Unitary.model (V →L[ℝ] V)) O(V) y + ν) z = 0 :=
  isEquivariantMomentMap_momentMap.momentCocycle_add_const_eq_zero_of_finrank_eq_two
    finrank_eq_two ν z

/-- *Only the unshifted moment map on $`T\cdot S^1` is equivariant.* The moment map $`\mu` of the
cotangent-lifted action of $`O(2)` on $`T\cdot S^1`, shifted by a constant $`\nu \in so(2)^*`, is
coadjoint-equivariant exactly when $`\nu = 0`, although its cocycle vanishes for every {lean}`ν`
({name}`momentCocycle_momentMap_add_const_eq_zero`): a reflection sends $`\mu + \nu` to
$`-\mu + \nu` but acts on $`so(2)^*` by $`-1`. -/
theorem isEquivariantMomentMap_momentMap_add_const_iff (ν : Module.Dual ℝ 𝔬(V)) :
    (symplecticForm (𝓡 1) S¹).IsEquivariantMomentMap
        (fun z ↦ momentMap (Unitary.model (V →L[ℝ] V)) O(V) z + ν) ↔ ν = 0 :=
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 1 + 1)
  have : Nonempty S¹ := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty (CotangentBundle (𝓡 1) S¹) := ⟨⟨Classical.arbitrary S¹, 0⟩⟩
  isEquivariantMomentMap_momentMap.add_const_iff_eq_zero_of_finrank_eq_two finrank_eq_two ν

end TauCeti.Examples.OrthogonalCotangentCircle
