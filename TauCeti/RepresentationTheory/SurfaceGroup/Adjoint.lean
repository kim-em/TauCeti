/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# Surface group cohomology with coefficients in the adjoint representation of a compact group

Let $`G` be a compact Lie group with Lie algebra $`\mathfrak{g}`, let $`\pi = S^+(g, 0)` be the
fundamental group of the closed orientable surface of genus $`g`
({forward_lean}`TauCeti.SurfaceGroup.Orientable g 0`), and let $`\rho : \pi \to G` be a
homomorphism, the holonomy of a flat $`G`-bundle over the surface. This file computes the dimensions
of the one-cocycles $`Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho})` and of the first cohomology
$`H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho})` of $`\pi` with coefficients in the adjoint
representation $`\operatorname{Ad} \circ \rho`, in terms of the centre $`\mathfrak{z}` and the
derived algebra $`[\mathfrak{g}, \mathfrak{g}]` of $`\mathfrak{g}`.

The Lie algebra of a compact group splits as
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`, and {name}`TauCeti.Lie.Ad`
preserves both summands, so the fixed vectors of $`\operatorname{Ad} \circ \rho` split as
$`\mathfrak{g}^{\pi} = \mathfrak{z}^{\pi} \oplus [\mathfrak{g}, \mathfrak{g}]^{\pi}`
({name}`TauCeti.Lie.finrank_invariants_adjointRepresentation_comp`). An
{name}`TauCeti.Lie.Ad`-invariant inner product on $`\mathfrak{g}` makes
$`\mathfrak{g}_{\operatorname{Ad} \rho}` self-dual, so the Fox calculus count of
{module}`TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup` gives

$`\dim Z^1 = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}^{\pi} + \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`,
$`\dim H^1 = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}^{\pi} + 2 \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`

({forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank`,
{forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank`),
written without subtraction. When $`G` is connected, $`G` acts trivially on $`\mathfrak{z}`, so
$`\mathfrak{z}^{\pi} = \mathfrak{z}`
({name}`TauCeti.Lie.center_le_invariants_adjointRepresentation_comp`).

On the *regular semisimple locus*, where $`\rho` fixes no nonzero vector of
$`[\mathfrak{g}, \mathfrak{g}]`, only the centre contributes:

$`\dim Z^1 = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}^{\pi}`,
$`\dim H^1 = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}^{\pi}`

({forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot`,
{forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot`),
which for connected $`G` are $`(2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}` and
$`(2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}`
({forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot`,
{forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`).
For $`G = U(1)` the derived algebra vanishes, every $`\rho` is regular, and $`\dim H^1 = 2g`. These
are the group-cohomological forms of the dimension
$`(2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}` of the moduli space of flat $`G`-connections
near a connection whose holonomy has no infinitesimal centralizer in
$`[\mathfrak{g}, \mathfrak{g}]`, and of the dimension
$`(2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}` of the framed moduli space there.

## Main results

All declarations are in the namespace TauCeti.Lie.

* {forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank`,
  {forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank`:
  the dimensions of $`Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho})` and
  $`H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho})` for a compact group, through the fixed vectors
  in $`\mathfrak{z}` and in $`[\mathfrak{g}, \mathfrak{g}]`.
* {forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace`,
  {forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace`:
  the same for a connected group, with all of $`\mathfrak{z}` fixed.
* {forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot`,
  {forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot`:
  the dimensions on the regular semisimple locus.
* {forward (full := TauCeti.Lie.finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot)}`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot`,
  {forward (full := TauCeti.Lie.finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot)}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`:
  the same for a connected group, $`(2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}` and
  $`(2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}`.

## References

* W. M. Goldman, _The symplectic nature of fundamental groups of surfaces_, Advances in Mathematics
  54 (1984), 200–225, §1 (the Zariski tangent space
  $`Z^1(\pi; \mathfrak{g}_{\operatorname{Ad} \rho})` and the dimension of the representation variety
  at a point with small centralizer).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke
  Mathematical Journal 80 (1995), 737–756, Theorem 2.33 (the regular part of the moduli space and
  its dimension).
-/

public section

open LieAlgebra Module groupCohomology TauCeti.SurfaceGroup
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {g : ℕ} (ρ : Orientable g 0 →* G)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The adjoint representation along a homomorphism into a compact Lie group has a nondegenerate
invariant form: the restriction of an {name}`Ad`-invariant inner product. -/
private theorem exists_isInvariantForm_adjointRepresentation_comp_nondegenerate :
    ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
      Representation.IsInvariantForm ((adjointRepresentation ℝ I G).comp ρ) B ∧
        B.Nondegenerate := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨B, hB, hsymm, -, hsep⟩ :=
    exists_bilinForm_isInvariantForm_adjointRepresentation (I := I) (G := G)
  exact ⟨B, hB.comp ρ, hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hsep⟩

/-- *The dimension of the one-cocycles of a surface group in the adjoint representation of a compact
group*:
$`\dim Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}^{\pi} + \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`,
written without subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨B, hB, hB'⟩ := exists_isInvariantForm_adjointRepresentation_comp_nondegenerate (I := I) ρ
  rw [Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm _ hB hB',
    finrank_invariants_adjointRepresentation_comp, add_assoc]

/-- *The Euler formula for a surface group in the adjoint representation of a compact group*:
$`\dim H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}^{\pi} + 2 \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`,
written without subtraction. -/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨B, hB, hB'⟩ := exists_isInvariantForm_adjointRepresentation_comp_nondegenerate (I := I) ρ
  rw [Representation.finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm _ hB hB',
    finrank_invariants_adjointRepresentation_comp]
  ring

/-- *The dimension of the one-cocycles on the regular semisimple locus*: if {lean}`ρ` fixes no
nonzero vector of $`[\mathfrak{g}, \mathfrak{g}]`, then
$`\dim Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}^{\pi}`,
written without subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) := by
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank, h, finrank_bot, add_zero]

/-- *The dimension of the first cohomology on the regular semisimple locus*: if {lean}`ρ` fixes no
nonzero vector of $`[\mathfrak{g}, \mathfrak{g}]`, then
$`\dim H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}^{\pi}`,
written without subtraction. For connected {lean}`G`, $`\mathfrak{z}^{\pi} = \mathfrak{z}`
({name}`TauCeti.Lie.center_le_invariants_adjointRepresentation_comp`), and this is
$`(2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}`
({forward}`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`).
-/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) := by
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank, h, finrank_bot, mul_zero,
    add_zero]

section Connected

variable [PreconnectedSpace G]

/-- *The dimension of the one-cocycles for a connected compact group*:
$`\dim Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z} + \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`,
written without subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

/-- *The Euler formula for a connected compact group*:
$`\dim H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z} + 2 \dim [\mathfrak{g}, \mathfrak{g}]^{\pi}`,
written without subtraction. -/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

/-- *The dimension of the one-cocycles on the regular semisimple locus of a connected compact
group*: if {lean}`ρ` fixes no nonzero vector of $`[\mathfrak{g}, \mathfrak{g}]`, then
$`\dim Z^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 1) \dim \mathfrak{g} + \dim \mathfrak{z}`,
written without subtraction. -/
theorem
    finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace, h,
    finrank_bot, add_zero]

/-- *The dimension of the first cohomology on the regular semisimple locus of a connected compact
group*: if {lean}`ρ` fixes no nonzero vector of $`[\mathfrak{g}, \mathfrak{g}]`, then
$`\dim H^1(\pi, \mathfrak{g}_{\operatorname{Ad} \rho}) = (2g - 2) \dim \mathfrak{g} + 2 \dim \mathfrak{z}`,
written without subtraction. -/
theorem
    finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace, h,
    finrank_bot, mul_zero, add_zero]

end Connected

end TauCeti.Lie
