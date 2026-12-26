/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.CupPairing
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GroupCohomology
import TauCeti.Algebra.Lie.Unitary.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Goldman's symplectic form on the deformation cohomology of the $`\operatorname{SU}(r)` relation

Let $`x = (A_1, B_1, \ldots, A_g, B_g)` be a point of the twisted relation set
{forward_lean}`TauCeti.relationSet r ζ g`, $`[A_1, B_1] \cdots [A_g, B_g] = \zeta \cdot 1`. Its
first deformation cohomology {forward_lean}`TauCeti.SpecialUnitaryDeformation.SurfaceH1 x`, the
first-order deformations of $`x` preserving the relation modulo infinitesimal conjugation, is the
first cohomology of the closed surface group $`S^+(g, 0)` with coefficients in $`\mathfrak{su}(r)`
twisted by the adjoint action of $`x` ({name}`TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`).
The invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^H) = -\operatorname{Re} \operatorname{tr}(X Y)`
on $`\mathfrak{su}(r)` is invariant for this action
({forward}`TauCeti.SpecialUnitaryDeformation.isInvariantForm_reTraceForm_adjointRepresentation`), so
the cup product pairing of {name}`Representation.orientableH1Pairing` gives a bilinear form on
{forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`SurfaceH1 x`: Goldman's symplectic form
({forward}`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm`), the form on the tangent spaces of
the moduli space of flat connections, here twisted by the central element $`\zeta \cdot 1`.

By Poincaré duality for the surface group it is nondegenerate
({forward}`TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm`), and it is
alternating ({forward}`TauCeti.SpecialUnitaryDeformation.isAlt_surfaceGoldmanForm`), at every point
of every twisted relation set. So
{forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`SurfaceH1 x` is a symplectic vector space;
for a primitive $`r`-th root of unity $`\zeta` its dimension is $`(2g - 2)(r^2 - 1)`
({name}`TauCeti.SpecialUnitaryDeformation.finrank_surfaceH1`). Rescaling the metric by a positive
constant, for instance to the normalization $`-tr(X Y) / (4\pi^2)`, rescales the form by the same
constant and changes neither statement.

## Main definitions

* {forward_lean}`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm x`: Goldman's form on
  {forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`SurfaceH1 x`.

## Main results

* {forward}`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm_mk_mk`: on classes of deformations
  it is the cup product pairing of the corresponding one-cocycles of the surface group.
* {forward}`TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm`: it is
  nondegenerate.
* {forward}`TauCeti.SpecialUnitaryDeformation.isAlt_surfaceGoldmanForm`: it is alternating.

## References

* W. M. Goldman, _The symplectic nature of fundamental groups of surfaces_, Advances in
  Mathematics 54 (1984), 200–225, §1.
* K. Wehrheim and C. T. Woodward, _Floer field theory for coprime rank and degree_,
  arXiv:1601.04924, §3 (the symplectic form on the moduli space, Remark 3.2.2).
-/

public section

open Matrix groupCohomology TauCeti.SurfaceGroup

namespace TauCeti

namespace SpecialUnitaryDeformation

variable {r g : ℕ} {ζ : ℂ}

/-- *The invariant metric is invariant for the adjoint representation of the surface group.* The
form $`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^H)` on $`\mathfrak{su}(r)` is
preserved by the action of $`S^+(g, 0)` through the adjoint action of {lean}`x`, the generators
acting by conjugation by the inverses of the entries of {lean}`x`: $`a_j` by
$`Y \mapsto A_j^{-1} Y A_j` and $`b_j` by $`Y \mapsto B_j^{-1} Y B_j`. -/
theorem isInvariantForm_reTraceForm_adjointRepresentation (x : relationSet r ζ g) :
    Representation.IsInvariantForm (adjointRepresentation x)
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm := by
  rw [Representation.isInvariantForm_iff_of_closure_eq_top (PresentedGroup.closure_range_of _)]
  rintro _ ⟨s, rfl⟩ X Y
  rcases s with j | j | j
  · rw [← Orientable.a_def, adjointRepresentation_a]
    exact (isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation _).apply X Y
  · rw [← Orientable.b_def, adjointRepresentation_b]
    exact (isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation _).apply X Y
  · exact j.elim0

/-- *Goldman's symplectic form on the first deformation cohomology.* For a point {lean}`x` of a
twisted relation set, the cup product pairing on the first cohomology of the surface group with
coefficients in $`\mathfrak{su}(r)`, for the invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^H)`, transported to
{lean}`SurfaceH1 x` by {name}`TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`.

Normalization: on $`\mathfrak{su}(r)` the metric is
$`\operatorname{Re} \operatorname{tr}(X Y^H) = -\operatorname{tr}(X Y)`, the basic inner product of
Wehrheim–Woodward (_Floer field theory for coprime rank and degree_, §3), with no factor
$`1 / (4\pi^2)`. Building the form from the rescaled metric $`-tr(X Y) / (4\pi^2)` instead divides
it by the positive constant $`4\pi^2`; this changes neither nondegeneracy nor alternation, but it
does change the cohomology class of the resulting symplectic form. -/
noncomputable def surfaceGoldmanForm (x : relationSet r ζ g) :
    LinearMap.BilinForm ℝ (SurfaceH1 x) :=
  LinearMap.BilinForm.congr (surfaceH1Equiv x).symm <|
    Representation.orientableH1Pairing (adjointRepresentation x)
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm
      (isInvariantForm_reTraceForm_adjointRepresentation x)

/-- On the classes of two deformations, Goldman's form is the cup product pairing of the
corresponding one-cocycles of the surface group. -/
@[simp]
theorem surfaceGoldmanForm_mk_mk (x : relationSet r ζ g) (w w' : surfaceCocycles x) :
    surfaceGoldmanForm x (Submodule.Quotient.mk w) (Submodule.Quotient.mk w') =
      Representation.orientableCocyclesPairing (adjointRepresentation x)
        (specialUnitaryLieAlgebra (Fin r)).reTraceForm (surfaceCocyclesEquiv x w)
        (surfaceCocyclesEquiv x w') := by
  rw [surfaceGoldmanForm, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm,
    surfaceH1Equiv_mk, surfaceH1Equiv_mk, Representation.orientableH1Pairing_H1π]

/-- *Goldman's form is nondegenerate*, at every point of every twisted relation set: this is
Poincaré duality for the first cohomology of the surface group. -/
theorem nondegenerate_surfaceGoldmanForm (x : relationSet r ζ g) :
    (surfaceGoldmanForm x).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_congr_iff _).2 <|
    Representation.nondegenerate_orientableH1Pairing _ (LieSubalgebra.nondegenerate_reTraceForm _)

/-- *Goldman's form is alternating*, so together with
{name}`TauCeti.SpecialUnitaryDeformation.nondegenerate_surfaceGoldmanForm` it makes the first
deformation cohomology a symplectic vector space. -/
theorem isAlt_surfaceGoldmanForm (x : relationSet r ζ g) : (surfaceGoldmanForm x).IsAlt :=
  fun w ↦ by
    rw [surfaceGoldmanForm, LinearMap.BilinForm.congr_apply]
    exact Representation.isAlt_orientableH1Pairing (.of_ne_zero two_ne_zero) _
      (LieSubalgebra.isSymm_reTraceForm _) _

end SpecialUnitaryDeformation

end TauCeti
