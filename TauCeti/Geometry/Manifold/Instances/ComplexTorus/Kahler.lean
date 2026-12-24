/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.Quotient.Lattice
import TauCeti.Geometry.Symplectic.ExistsCompatible
import scripts.DocRoles

set_option doc.verso true

/-!
# The flat Kähler forms of a complex torus

Let $`L` be a discrete subgroup of a finite-dimensional complex vector space $`E`, for instance a
full lattice, so that $`E / L` (Tau Ceti's orbit space {name}`AddAction.orbitRel.Quotient` of the
action of $`L` on $`E`) is a complex torus. Its complex manifold structure has the local inverses of
the projection $`\pi : E \to E / L` as charts ({name}`Submodule.instLieAddGroupOrbitRelQuotient`).

A real symplectic form $`\sigma` on $`E`, regarded as a constant two-form, is invariant under the
translations by $`L`, so it descends to a symplectic form
$`\operatorname{orbitRelQuotientSymplecticForm}_L(\sigma)` on $`E / L`, the unique two-form whose
pullback along $`\pi` is $`\sigma` ({name}`Submodule.eq_orbitRelQuotientSymplecticForm_iff`), which
is the constant form $`\sigma` in the quotient charts
({name}`Submodule.eval₂_orbitRelQuotientSymplecticForm_mk`). It is a *Kähler form exactly when
$`\sigma` is compatible with multiplication by $`i`*
({forward}`Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`), that is, when $`\sigma` is the
imaginary part $`\sigma = \operatorname{Im} h` of a positive definite Hermitian form $`h` on $`E`,
$`h(u, v) = \sigma(u, i v) + i \sigma(u, v)`
({name (scope := "TauCeti.Geometry.Symplectic.Hermitian")}`TauCeti.SymplecticForm.complexAssociatedForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Hermitian")}`TauCeti.SymplecticForm.Compatible.hermitianCore`).
These are the *flat Kähler metrics* of the complex torus, given by the constant positive Hermitian
forms (Demailly, Chapter VI, (4.5)). For a complex inner product space $`E` the form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` is one of them
({forward}`Submodule.isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm`), and since
every finite-dimensional complex vector space carries a positive definite Hermitian form
({name}`TauCeti.AlmostComplexStructure.exists_compatible`), *every complex torus is Kähler*
({forward}`Submodule.exists_isKahler_orbitRelQuotient`).

None of these statements needs $`L` to be a full lattice, or $`E / L` to be compact: the cylinder
$`\mathbb{C} / \mathbb{Z}` carries flat Kähler forms in the same way.

## Main results

* {forward}`Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`: the descent of $`\sigma` is
  Kähler for the complex structure of $`E / L` exactly when $`\sigma` is compatible with
  multiplication by $`i`.
* {forward}`Submodule.isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm`: the form
  $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` of a complex inner product space
  descends to a Kähler form.
* {forward}`Submodule.exists_isKahler_orbitRelQuotient`: every complex torus is a Kähler manifold.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter VI, (4.5) (complex tori
  and their flat Kähler metrics).
* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Section 3.1 (examples of Kähler manifolds).
-/

public section

noncomputable section

open Function TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace Submodule

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- *The flat Kähler forms of a complex torus.* The form induced on $`E / L` by a symplectic form
{lean}`σ` on {lean}`E` is Kähler for the complex structure of $`E / L` exactly when {lean}`σ` is
compatible with multiplication by $`i`: invariant under it and positive on complex lines, that is,
the imaginary part of a positive definite Hermitian form on {lean}`E`. -/
theorem isKahler_orbitRelQuotientSymplecticForm_iff (σ : SymplecticForm E) :
    (L.orbitRelQuotientSymplecticForm σ).IsKahler
        (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) ↔
      σ.Compatible (AlmostComplexStructure.ofComplexModule E) := by
  rw [← isLocalDiffeomorph_addQuotientMk.isKahler_mpullback_ofComplexManifold_iff
      _root_.Quotient.mk_surjective
      ((isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, E)) (n := ⊤)).contMDiff.mdifferentiable
        (by simp)),
    mpullback_mk_orbitRelQuotientSymplecticForm, ofComplexManifold_self_eq_constSmooth,
    SymplecticForm.isKahler_constSmooth_iff]

/-- *Every complex torus is Kähler*: the quotient of a finite-dimensional complex vector space by
a discrete subgroup carries a Kähler form, induced by a constant positive definite Hermitian
form. -/
theorem exists_isKahler_orbitRelQuotient :
    ∃ κ : SmoothTwoForm 𝓘(ℝ, E) (AddAction.orbitRel.Quotient L E),
      κ.IsKahler (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) :=
  have ⟨σ, hσ⟩ := (AlmostComplexStructure.ofComplexModule E).exists_compatible
  ⟨L.orbitRelQuotientSymplecticForm σ, (L.isKahler_orbitRelQuotientSymplecticForm_iff σ).2 hσ⟩

end Complex

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- On a complex inner product space, the form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` descends to a Kähler form on
$`E / L`. Its metric $`\omega(\cdot, i \cdot)` is the real inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}` in the quotient charts
({name}`TauCeti.imInnerSymplecticForm_associatedBilinForm_apply`). -/
theorem isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm :
    (L.orbitRelQuotientSymplecticForm (imInnerSymplecticForm E)).IsKahler
      (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) :=
  (L.isKahler_orbitRelQuotientSymplecticForm_iff _).2 imInnerSymplecticForm_compatible

end InnerProductSpace

end Submodule
