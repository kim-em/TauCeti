/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus and the Euler characteristic of the structure sheaf

For a scheme $`X` over a field $`k` with finite-dimensional $`H^1(X, \mathcal{O}_X)`, the genus is
$`g = \dim_k H^1(X, \mathcal{O}_X)`. For a smooth proper curve this is the usual genus.

The constant term $`1` of that formula is $`\dim_k H^0(X, \mathcal{O}_X)`. This file proves that it
is $`1` on an integral scheme that is universally closed (for instance proper) over $`k` and has a
$`k`-rational point: the global functions are then the constants
({name (full := TauCeti.AlgebraicGeometry.appTop_bijective_of_section)}`appTop_bijective_of_section`).
Consequently the Euler characteristic of the structure sheaf is $`\chi(\mathcal{O}_X) = 1 - g`.

As in {module -checked}`TauCeti.AlgebraicGeometry.LineBundle.Degree`, the structure sheaf is written
as the trivial line bundle
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`(InvertibleSheaf.trivial X).obj`, and Euler
characteristics are the degree-$`2` truncations
$`\operatorname{eulerCharBelow}(k, X, M, 2) = \dim H^0(X, M) - \dim H^1(X, M)`. These are the Euler
characteristics of a curve once cohomology above degree one is known to vanish. This file requires
finite-dimensionality of $`H^1(X, \mathcal{O}_X)` when defining the genus; proving that finiteness
for proper schemes is a separate prerequisite.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.genus` of $`k` and $`X`, the genus
  $`\dim_k H^1(X, \mathcal{O}_X)` of a scheme, and its defining formula
  {forward}`AlgebraicGeometry.Scheme.genus_def`;
* {forward}`TauCeti.AlgebraicGeometry.genus_eq_of_isIso`: the genus is invariant under isomorphisms
  over $`k`;
* {forward}`TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`:
  $`\chi(\mathcal{O}_X) = 1 - g` when all global functions are constants;
* {forward}`TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus`: for an integral
  scheme universally closed over $`k` with a $`k`-rational point, $`\chi(\mathcal{O}_X) = 1 - g`.

## References

* R. Hartshorne, _Algebraic Geometry_, Exercise III.5.3 (the arithmetic genus).
* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter II, §3.
-/

public section

open AlgebraicGeometry CategoryTheory
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k]

/-- The genus $`\dim_k H^1(X, \mathcal{O}_X)` of a scheme {lean}`X` over a field {lean}`k`, assuming
this cohomology group is finite-dimensional. The finite-dimensionality instance {lean}`_fd` does not
occur in the value — it guards the definition, so that {name}`finrank` is never read as a genus $`0`
coming from its junk value on an infinite-dimensional space. -/
def _root_.AlgebraicGeometry.Scheme.genus (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [_fd : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    ℕ :=
  finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)

/-- The genus is the dimension of the first cohomology of the structure sheaf. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.genus_def (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    X.genus k = finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  Scheme.genus.eq_def k X

/-- *The genus is invariant under isomorphisms over the base field.* No properness is needed: an
isomorphism over {lean}`k` identifies the cohomology of the structure sheaves as {lean}`k`-vector
spaces, so finite-dimensionality of $`H^1` transports from {lean}`X₁` to {lean}`X₂`. -/
theorem genus_eq_of_isIso {X₁ X₂ : Scheme.{u}} [X₁.Over (Spec (.of k))] [X₂.Over (Spec (.of k))]
    (f : X₁ ⟶ X₂) [IsIso f] [f.IsOver (Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X₁).obj 1)] :
    letI : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X₂).obj 1) :=
      (f.cohomologyTrivialBaseLinearEquivOfIsIso k 1).finiteDimensional
    X₁.genus k = X₂.genus k := by
  rw [Scheme.genus_def, Scheme.genus_def]
  exact f.finrank_cohomology_trivial_of_isIso k 1

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- *The Euler characteristic of the structure sheaf.* On a nonempty scheme over a field {lean}`k`
all of whose global functions are constants, $`\chi(\mathcal{O}_X) = 1 - g`, where $`\chi` is the
degree-$`2` truncation $`\dim H^0 - \dim H^1` and $`g` is the genus. -/
theorem eulerCharBelow_trivial_eq_one_sub_genus_of_surjective [Nonempty X]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - X.genus k := by
  rw [Scheme.Modules.eulerCharBelow_two, finrank_cohomology_zero_trivial_eq_one_of_surjective k hφ,
    Scheme.genus_def, Nat.cast_one]

/-- On an integral scheme universally closed over a field {lean}`k` with a {lean}`k`-rational point,
$`\chi(\mathcal{O}_X) = 1 - g`: the global functions are the constants
({name}`eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`). -/
theorem eulerCharBelow_trivial_eq_one_sub_genus [IsIntegral X]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    [UniversallyClosed (X ↘ Spec (.of k))]
    {s : Spec (.of k) ⟶ X}
    (hs : s ≫ X ↘ Spec (.of k) = 𝟙 (Spec (.of k))) :
    Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - X.genus k :=
  have : Nonempty X := ⟨s (Classical.arbitrary (Spec (.of k)))⟩
  eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k (by
    rw [funext (Scheme.Modules.baseRingToGlobalSections_apply k X)]
    exact (appTop_bijective_of_section hs).2.comp
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)

end

end AlgebraicGeometry

end TauCeti
