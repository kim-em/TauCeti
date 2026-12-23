/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemann–Roch without a rational point

On a geometrically integral proper curve with discrete valuation stalks, every divisor $`D`
satisfies $`\dim H^0(\mathcal{O}_X(D)) - \dim H^1(\mathcal{O}_X(D)) = \deg D + 1 - g`. Here the
degree is the residue-degree-weighted divisor degree and the genus is $`\dim H^1(\mathcal{O}_X)`.

No rational point or perfectness assumption on the ground field is needed. Finiteness of the
cohomology follows from properness and the divisor-sheaf finiteness theorems. Geometric
integrality supplies the constant term $`1`, through the bijectivity of the canonical map to
global functions. Consequently every divisor of degree at least the genus is linearly
equivalent to an effective divisor, even on a curve without a rational point. This is the
point-free effectivity input for Abel maps from spaces of effective divisors.

The constant term is a statement about every universally closed geometrically integral scheme $`X`
over $`k`: $`\dim H^0(X, \mathcal{O}_X) = 1`, so $`\chi(\mathcal{O}_X) = 1 - g`
({name (full := TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral)}`eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral`
in {module}`TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral`), and therefore every
line bundle $`L` satisfies $`\chi(L) = \deg L + 1 - g` for the Euler-characteristic degree
$`\deg L = \chi(L) - \chi(\mathcal{O}_X)`. Here $`\chi` is the truncation $`\dim H^0 - \dim H^1`. On
a proper curve, where cohomology vanishes above degree one, this is the Riemann–Roch theorem for
line bundles. It applies to every smooth proper geometrically connected curve, which is
geometrically integral by
{name (scope := "TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic")}`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`.

The divisor-degree formula
{name (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.eulerCharBelow_sheaf_eq_relativeDegree_add)}`SchemeWeilDivisor.eulerCharBelow_sheaf_eq_relativeDegree_add`
relates the Euler characteristics of a divisor sheaf and the structure sheaf.
{name (full := AlgebraicGeometry.Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral)}`Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral`
identifies global functions with the ground field.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_geometricallyIntegral)}`InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_geometricallyIntegral`:
  Riemann–Roch $`\chi(L) = \deg L + 1 - g` for line bundles without a rational point;
* in the namespace
  {forward_lean (ns := TauCeti.AlgebraicGeometry.InvertibleSheaf)}`SchemeWeilDivisor`, without a
  rational point:
  * {forward (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf_of_geometricallyIntegral)}`finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf_of_geometricallyIntegral`:
    Riemann–Roch $`\dim H^0(\mathcal{O}_X(D)) - \dim H^1(\mathcal{O}_X(D)) = \deg D + 1 - g` for
    divisor sheaves;
  * {forward (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree_add_one_sub_genus_le_finrank_cohomology_zero_sheaf_of_geometricallyIntegral)}`relativeDegree_add_one_sub_genus_le_finrank_cohomology_zero_sheaf_of_geometricallyIntegral`:
    Riemann's inequality $`\deg D + 1 - g \le \dim H^0(\mathcal{O}_X(D))`;
  * {forward (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.nonempty_completeLinearSystem_of_genus_le_relativeDegree_of_geometricallyIntegral)}`nonempty_completeLinearSystem_of_genus_le_relativeDegree_of_geometricallyIntegral`:
    every divisor of degree at least the genus is linearly equivalent to an effective divisor.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter IV, Theorem 1.3 and Corollary 1.3.2.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Chapter 7, Theorem 3.17.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

section ConstantTerm

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [UniversallyClosed (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- *The Riemann–Roch theorem for line bundles, without a rational point.* On a universally closed
geometrically integral scheme over a field {lean}`k` with finite-dimensional
$`H^1(X, \mathcal{O}_X)`, every line bundle {lean}`L` satisfies $`\chi(L) = \deg L + 1 - g`. Here
$`\chi(L) = \dim H^0(X, L) - \dim H^1(X, L)`, $`\deg L = \chi(L) - \chi(\mathcal{O}_X)` is the
Euler-characteristic degree and $`g` is the genus. For instance, this holds on every smooth proper
geometrically connected curve over any field. -/
theorem InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_geometricallyIntegral
    (L : InvertibleSheaf X) :
    Scheme.Modules.eulerCharBelow k X L.obj 2 = L.eulerDegree k + 1 - X.genus k := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  exact InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_surjective k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective L

end ConstantTerm

namespace SchemeWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (hdim : topologicalKrullDim X = 1)

include hdim

/-- Riemann–Roch on a geometrically integral proper curve with discrete valuation stalks,
without a rational point. Both cohomology groups are finite dimensional under these hypotheses.
The genus is written as a dimension so callers need not supply a finiteness instance. -/
theorem finrank_cohomology_zero_sheaf_sub_finrank_cohomology_one_sheaf_of_geometricallyIntegral
    (D : SchemeWeilDivisor X) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    (finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) -
        (finrank k (Scheme.Modules.Cohomology (sheaf D) 1) : ℤ) =
      relativeDegree (X ↘ Spec (.of k)) D + 1 -
        finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  let _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hcoheight (x : X) : coheight x ≤ 1 := by
    exact_mod_cast (coheight_le_topologicalKrullDim x).trans hdim.le
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  rw [← Scheme.Modules.eulerCharBelow_two,
    eulerCharBelow_sheaf_eq_relativeDegree_add k hcoheight D,
    eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral k, Scheme.genus_def]
  ring

/-- Riemann's inequality on a geometrically integral proper curve, without assuming a rational
point: a divisor has at least $`\deg D + 1 - g` independent global sections. -/
theorem relativeDegree_add_one_sub_genus_le_finrank_cohomology_zero_sheaf_of_geometricallyIntegral
    (D : SchemeWeilDivisor X) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    relativeDegree (X ↘ Spec (.of k)) D + 1 -
        finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) ≤
      (finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) := by
  let _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hcoheight (x : X) : coheight x ≤ 1 := by
    exact_mod_cast (coheight_le_topologicalKrullDim x).trans hdim.le
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  simpa only [Scheme.genus_def] using
    relativeDegree_add_one_sub_genus_le_finrank_cohomology_zero_sheaf k hcoheight
      (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective D

/-- Every divisor of degree at least the genus on a geometrically integral proper curve with
discrete valuation stalks is linearly equivalent to an effective divisor. A rational point is
not required. -/
theorem nonempty_completeLinearSystem_of_genus_le_relativeDegree_of_geometricallyIntegral
    {D : SchemeWeilDivisor X}
    (hD : (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) ≤
      relativeDegree (X ↘ Spec (.of k)) D) :
    letI : IsNoetherian X :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
        toCompactSpace := compactSpace_of_universallyClosed (X ↘ Spec (.of k)) }
    ((WeilDivisor.OrderSystem.ofScheme X).completeLinearSystem D).Nonempty := by
  let _ : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      toCompactSpace := compactSpace_of_universallyClosed (X ↘ Spec (.of k)) }
  have hcoheight (x : X) : coheight x ≤ 1 := by
    exact_mod_cast (coheight_le_topologicalKrullDim x).trans hdim.le
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  exact nonempty_completeLinearSystem_of_genus_le_relativeDegree k hcoheight
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
    ((Scheme.genus_def k X).symm ▸ hD)

end SchemeWeilDivisor

end TauCeti.AlgebraicGeometry
