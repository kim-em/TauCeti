/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.Topology.KrullDimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing of the cohomology of line bundles on a curve above degree one

On a Noetherian integral scheme whose codimension-one points are closed and have discrete valuation
rings as local rings, the sheaf $`\mathcal{O}_X(D)` of a Weil divisor has the flasque resolution
$`0 \longrightarrow \mathcal{O}_X(D) \longrightarrow \mathcal{K}_X \longrightarrow \mathcal{K}_X / \mathcal{O}_X(D) \longrightarrow 0`
of {module}`TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Basic`. Flasque sheaves are
acyclic, so the long exact cohomology sequence gives $`H^i(X, \mathcal{O}_X(D)) = 0` for $`i \ge 2`.
Since every line bundle on a curve is isomorphic to some $`\mathcal{O}_X(D)`, the same holds for
every line bundle.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.subsingleton_cohomology_sheaf_add_two)}`SchemeWeilDivisor.subsingleton_cohomology_sheaf_add_two`:
  $`H^{n+2}(X, \mathcal{O}_X(D)) = 0` when the codimension-one points are closed;
* {forward (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.subsingleton_cohomology_add_two_of_invertibleSheaf)}`SchemeWeilDivisor.subsingleton_cohomology_add_two_of_invertibleSheaf`:
  $`H^{n+2}(X, L) = 0` for every invertible sheaf $`L` on a Noetherian integral scheme of dimension
  at most one whose codimension-one local rings are discrete valuation rings.

In degree one the same resolution identifies $`H^1(X, \mathcal{O}_X(D))` with the cokernel of
$`H^0(X, \mathcal{K}_X) \longrightarrow H^0(X, \mathcal{K}_X / \mathcal{O}_X(D))`, by
{name (full := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque)}`Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque`
applied to
{name (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.principalPartsShortComplex_shortExact)}`SchemeWeilDivisor.principalPartsShortComplex_shortExact`.

The acyclicity of flasque sheaves is
{name (full := AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_isFlasque)}`Scheme.Modules.subsingleton_cohomology_succ_of_isFlasque`,
the long exact sequence is {module}`TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence`, and the
comparison of line bundles with divisor sheaves is
{name (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.exists_nonempty_iso_sheaf)}`SchemeWeilDivisor.exists_nonempty_iso_sheaf`.

## References

* R. Hartshorne, _Algebraic Geometry_, III, Proposition 2.5 (flasque sheaves are acyclic) and
  Theorem 2.7 (Grothendieck vanishing, of which the statements here are a special case).
* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter II, §5.
-/

public section

open CategoryTheory Order TopologicalSpace AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace SchemeWeilDivisor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- *The sheaf of a Weil divisor has no cohomology above degree one* on a Noetherian integral scheme
whose codimension-one points are closed and have discrete valuation rings as local rings: the
flasque resolution
$`0 \longrightarrow \mathcal{O}_X(D) \longrightarrow \mathcal{K}_X \longrightarrow \mathcal{K}_X / \mathcal{O}_X(D) \longrightarrow 0`
has length one. -/
theorem subsingleton_cohomology_sheaf_add_two
    (hclosed : ∀ x : CodimensionOnePoint X, IsClosed ({(x : X)} : Set X))
    (D : SchemeWeilDivisor X) (n : ℕ) :
    Subsingleton (Scheme.Modules.Cohomology (sheaf D) (n + 2)) :=
  have : (principalPartsShortComplex D).X₂.presheaf.IsFlasque :=
    principalPartsShortComplex_X₂ D ▸
      inferInstanceAs (Scheme.rationalFunctions X).presheaf.IsFlasque
  have : (principalPartsShortComplex D).X₃.presheaf.IsFlasque :=
    principalPartsShortComplex_X₃ D ▸
      inferInstanceAs (principalParts D).presheaf.IsFlasque
  principalPartsShortComplex_X₁ D ▸
    Scheme.Modules.subsingleton_cohomology_X₁ (principalPartsShortComplex_shortExact hclosed D)
      (n + 1) (n + 2) rfl inferInstance inferInstance

/-- *Line bundles on a curve have no cohomology above degree one.* On a Noetherian integral
scheme of dimension at most one whose codimension-one local rings are discrete valuation rings,
$`H^i(X, L) = 0` for every invertible sheaf {lean}`L` and every $`i \ge 2`. -/
theorem subsingleton_cohomology_add_two_of_invertibleSheaf (hX : ∀ y : X, coheight y ≤ 1)
    (L : InvertibleSheaf X) (n : ℕ) : Subsingleton (Scheme.Modules.Cohomology L.obj (n + 2)) := by
  obtain ⟨D, ⟨e⟩⟩ := exists_nonempty_iso_sheaf hX L
  have : Subsingleton ((Scheme.Modules.cohomologyFunctor X (n + 2)).obj (sheaf D)) :=
    subsingleton_cohomology_sheaf_add_two
      (fun x ↦ isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX x.property) D n
  exact ((Scheme.Modules.cohomologyFunctor X (n + 2)).mapIso e).addCommGroupIsoToAddEquiv.injective
    |>.subsingleton

end SchemeWeilDivisor

end AlgebraicGeometry

end TauCeti
