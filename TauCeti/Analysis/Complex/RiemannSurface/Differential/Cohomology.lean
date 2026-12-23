/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
public import TauCeti.Topology.Sheaves.Cech.Colimit
import TauCeti.Analysis.Complex.RiemannSurface.Differential.FiniteDimensional
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sphere
import TauCeti.Topology.Sheaves.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of differential sheaves

Let $`\omega` be a $`1`-form on a compact Riemann surface $`X` which is meromorphic and of finite
order everywhere, and let $`K = \operatorname{div}(\omega)`. Division by $`\omega` identifies the
sheaf $`\Omega_D` of meromorphic $`1`-forms with divisor at least $`-D` with the divisor sheaf
$`\mathcal{O}_{D + K}` ({name}`TauCeti.RiemannSurface.differentialSheafIsoDivisorSheafAdd`). Čech
cohomology is a functor of the coefficient presheaf, so this isomorphism of sheaves induces
isomorphisms $`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + K})` in every degree $`n`
({forward}`TauCeti.RiemannSurface.differentialSheafCechCohomologyIso`). These are the
identifications through which Serre duality $`H^1(X, \mathcal{O}_D)^* \cong H^0(X, \Omega_{-D})` and
$`h^0(K) = \dim H^1(X, \mathcal{O})` pass between differentials and divisor sheaves.

In degree $`0` the isomorphism is the map of global sections $`\eta \mapsto \eta / \omega`, read
through the identification of degree $`0` Čech cohomology of a sheaf with its global sections; this
is {name}`TauCeti.Topology.cechCohomologyZeroIso_hom_naturality` after rewriting with
{forward}`TauCeti.RiemannSurface.differentialSheafCechCohomologyIso_hom`. In particular
$`H^0(X, \Omega_D)` is finite-dimensional on a compact connected surface, with no nonzero
meromorphic $`1`-form assumed to exist
({forward}`TauCeti.RiemannSurface.finiteDimensional_cechCohomology_zero_differentialSheaf`). That a
nonzero meromorphic $`1`-form exists is not proved here, so $`\omega` is a hypothesis of
{forward}`TauCeti.RiemannSurface.differentialSheafCechCohomologyIso`.

Only the existence of a $`1`-form which is meromorphic and of finite order everywhere, that is, of a
canonical divisor ({name}`TauCeti.RiemannSurface.IsCanonicalDivisor`), is needed for the existence
of the comparison: for every canonical divisor $`K` the cohomology of $`\Omega_D` is isomorphic to
that of $`\mathcal{O}_{D + K}`
({forward (full := TauCeti.RiemannSurface.nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor)}`nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor`);
on the Riemann sphere, $`\operatorname{div}(dz) = -2[\infty]`, so $`\Omega_D` has the cohomology of
$`\mathcal{O}_{D - 2[\infty]}`
({forward (full := TauCeti.RiemannSurface.nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_neg_two_infty)}`nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_neg_two_infty`).
These statements only assert that an isomorphism exists; the isomorphisms induced by different
choices of $`\omega` are not compared here. A finite holomorphic map to the Riemann sphere supplies
a canonical divisor, by pulling back $`dz` (see
{module -checked}`TauCeti.Analysis.Complex.RiemannSurface.Differential.RiemannHurwitz`).

## Main definitions

* {forward}`TauCeti.RiemannSurface.differentialSheafCechCohomologyIso`:
  $`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + K})`.

## Main results

* {forward}`TauCeti.RiemannSurface.finiteDimensional_cechCohomology_zero_differentialSheaf`:
  $`H^0(X, \Omega_D)` is finite-dimensional on a compact connected surface.
* {forward (full := TauCeti.RiemannSurface.nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor)}`nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor`:
  $`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + K})` for every canonical divisor $`K` of a
  compact surface.
* {forward (full := TauCeti.RiemannSurface.IsCanonicalDivisor.finrank_differentialSections_eq)}`IsCanonicalDivisor.finrank_differentialSections_eq`:
  $`h^0(\Omega_D) = h^0(\mathcal{O}_{D + K})` for every canonical divisor $`K`.
* {forward (full := TauCeti.RiemannSurface.nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_neg_two_infty)}`nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_neg_two_infty`:
  $`H^n(\mathbb{P}^1, \Omega_D) \cong H^n(\mathbb{P}^1, \mathcal{O}_{D - 2[\infty]})` on the Riemann
  sphere.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §17 (the sheaves $`\Omega_D`, $`\Omega_D \cong \mathcal{O}_{D + K}` and their cohomology).
-/

public noncomputable section

open CategoryTheory
open scoped Manifold

namespace TauCeti.RiemannSurface

open _root_.TauCeti.AlgebraicGeometry (WeilDivisor)

universe u

section Iso

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X]

/-- *$`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + \operatorname{div}(\omega)})`.* On a compact
Riemann surface, a $`1`-form {lean}`ω` which is meromorphic and of finite order everywhere
identifies the degree {lean}`n` Čech cohomology of the sheaf $`\Omega_D` with that of the divisor
sheaf of $`D + \operatorname{div}(\omega)`. It is the map induced on Čech cohomology by division by
{lean}`ω` ({name}`TauCeti.RiemannSurface.differentialSheafIsoDivisorSheafAdd`). -/
def differentialSheafCechCohomologyIso (ω : OneForm X) (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (D : WeilDivisor X) (n : ℕ) :
    (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).obj (differentialSheaf D).obj ≅
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).obj
        (divisorSheaf (D + ω.divisor)).obj :=
  (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (differentialSheafIsoDivisorSheafAdd ω hω hω₀ D))

variable {ω : OneForm X} (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
  (D : WeilDivisor X)

/-- The isomorphism $`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + \operatorname{div}(\omega)})`
is the map induced on Čech cohomology by the isomorphism of sheaves
$`\Omega_D \cong \mathcal{O}_{D + \operatorname{div}(\omega)}`. -/
@[simp]
theorem differentialSheafCechCohomologyIso_hom (n : ℕ) :
    (differentialSheafCechCohomologyIso ω hω hω₀ D n).hom =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).map
        (differentialSheafIsoDivisorSheafAdd ω hω hω₀ D).hom.hom :=
  (rfl)

/-- The inverse of $`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + \operatorname{div}(\omega)})` is
the map induced on Čech cohomology by multiplication by {lean}`ω`, the inverse of
$`\Omega_D \cong \mathcal{O}_{D + \operatorname{div}(\omega)}`. -/
@[simp]
theorem differentialSheafCechCohomologyIso_inv (n : ℕ) :
    (differentialSheafCechCohomologyIso ω hω hω₀ D n).inv =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).map
        (differentialSheafIsoDivisorSheafAdd ω hω hω₀ D).inv.hom :=
  (rfl)

/-- *$`H^0(X, \Omega_D)` is finite-dimensional.* On a compact connected Riemann surface the degree
$`0` Čech cohomology of $`\Omega_D` is finite-dimensional for every divisor {lean}`D`, since it is
the space of global sections of $`\Omega_D`. No nonzero meromorphic $`1`-form is assumed to exist.
-/
instance finiteDimensional_cechCohomology_zero_differentialSheaf [ConnectedSpace X] :
    FiniteDimensional ℂ
      ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) 0).obj
        (differentialSheaf D).obj) :=
  Module.Finite.equiv (Topology.cechCohomologyZeroIso (differentialSheaf D)).toLinearEquiv

end Iso

section Canonical

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X]

/-- *$`H^n(X, \Omega_D) \cong H^n(X, \mathcal{O}_{D + K})` for every canonical divisor {lean}`K`.*
On a compact Riemann surface, if {lean}`K` is the divisor of some $`1`-form meromorphic and of
finite order everywhere, the degree {lean}`n` Čech cohomology of $`\Omega_D` is isomorphic to that
of the divisor sheaf of $`D + K`. -/
theorem nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor
    {K : WeilDivisor X} (hK : IsCanonicalDivisor K) (D : WeilDivisor X) (n : ℕ) :
    Nonempty ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).obj
        (differentialSheaf D).obj ≅
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).obj
        (divisorSheaf (D + K)).obj) := by
  obtain ⟨ω, hω, hω₀, rfl⟩ := hK.exists_divisor_eq
  exact ⟨differentialSheafCechCohomologyIso ω hω hω₀ D n⟩

/-- On a compact Riemann surface, the global sections of $`\Omega_D` have the dimension of the
global sections of $`\mathcal{O}_{D + K}` for every canonical divisor {lean}`K`. -/
theorem IsCanonicalDivisor.finrank_differentialSections_eq {K : WeilDivisor X}
    (hK : IsCanonicalDivisor K) (D : WeilDivisor X) :
    Module.finrank ℂ (differentialSections D ⊤) =
      Module.finrank ℂ ((divisorSheaf (D + K)).obj.obj (Opposite.op ⊤)) := by
  obtain ⟨ω, hω, hω₀, rfl⟩ := hK.exists_divisor_eq
  exact (differentialSheafSectionsEquiv D ⊤).finrank_eq.symm.trans
    (Topology.finrank_obj_top_eq_of_iso (differentialSheafIsoDivisorSheafAdd ω hω hω₀ D))

end Canonical

open OnePoint in
/-- *$`H^n(\mathbb{P}^1, \Omega_D) \cong H^n(\mathbb{P}^1, \mathcal{O}_{D - 2[\infty]})`.* Since
$`\operatorname{div}(dz) = -2[\infty]`, the sheaf $`\Omega_D` on the Riemann sphere
{lean}`OnePoint ℂ` has the Čech cohomology of the divisor sheaf of $`D - 2[\infty]` in every degree.
-/
theorem nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_neg_two_infty
    (D : WeilDivisor (OnePoint ℂ)) (n : ℕ) :
    Nonempty ((Topology.cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) n).obj
        (differentialSheaf D).obj ≅
      (Topology.cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) n).obj
        (divisorSheaf (D + (-2 : ℤ) • WeilDivisor.ofPoint (∞ : OnePoint ℂ))).obj) :=
  nonempty_iso_cechCohomology_differentialSheaf_divisorSheaf_add_of_isCanonicalDivisor
    isCanonicalDivisor_neg_two_infty D n

end TauCeti.RiemannSurface
