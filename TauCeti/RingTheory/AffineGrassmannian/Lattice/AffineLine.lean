/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.Patching.Lattice
public import TauCeti.RingTheory.Patching.Polynomial
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattices over the affine line

Let $`R` be a commutative ring and $`\iota` a finite type. This file proves the Beauville–Laszlo
description of the loop Grassmannian of $`\operatorname{GL}_{\iota}`: base change along
$`R[X] \to R[\![X]\!]` ({name}`TauCeti.ProjectiveLattice.baseChange`) is a bijection

{forward}`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv` :
$`\operatorname{ProjectiveLattice}(R[X], R[T;T^{-1}], \iota \to R[T;T^{-1}]) \simeq \operatorname{ProjectiveLattice}(R[\![X]\!], R(\!(X)\!), \iota \to R(\!(X)\!))`

from the finite projective $`R[X]`-lattices in $`R[T;T^{-1}]^{\iota}` to the finite projective
$`R[\![X]\!]`-lattices in $`R(\!(X)\!)^{\iota}`. A lattice of the first kind is a vector bundle on
the affine line over $`R` with a trivialization off the zero section, so an $`R`-point of the loop
Grassmannian is such a bundle.

This is the Beauville–Laszlo theorem for lattices along a glueing pair,
{name}`TauCeti.GlueingPair.latticeEquiv`, applied to the glueing pair $`(R[X] \to R[\![X]\!], X)`
({name}`TauCeti.glueingPair_powerSeries_X`), whose localizations away from $`X` are $`R[T;T^{-1}]`
and $`R(\!(X)\!)`. The inverse sends a lattice $`\Lambda` to $`\Lambda \cap R[T;T^{-1}]^{\iota}`,
the vectors of Laurent polynomials whose image lies in $`\Lambda`.

The bijection sends the standard lattice to the standard lattice, the diagonal lattice
$`X^a R[X]^{\iota}` to $`X^a R[\![X]\!]^{\iota}`, and commutes with the action of
$`\operatorname{GL}_{\iota}(R[T;T^{-1}])` through its image in
$`\operatorname{GL}_{\iota}(R(\!(X)\!))`. The ring $`R` is arbitrary: it may be nonreduced or
non-noetherian. For $`\iota` empty both sides have exactly one element (the {name}`Unique` instance
of lattices in the zero module). Over a field $`F` and for {forward_lean}`ι = Fin 1`, the lattices
on both sides are exactly the diagonal lattices $`X^a F[X]` and $`X^a F[\![X]\!]` with
$`a \in \mathbb{Z}`.

The Laurent series carry Mathlib's $`R[\![X]\!]`-algebra structure, which makes $`R(\!(X)\!)` the
localization of $`R[\![X]\!]` away from $`X`, and the $`R[T;T^{-1}]`-algebra structure of
{name}`LaurentPolynomial.toLaurentSeries`.

## Main declarations

* {forward}`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv`: base change from lattices over $`R[X]`
  to lattices over $`R[\![X]\!]` is a bijection.
* {forward}`TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`: the inverse is the
  intersection with $`R[T;T^{-1}]^{\iota}`.
* {forward}`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_standard`,
  {forward}`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_diagonal`,
  {forward}`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_GL_smul`: compatibility with the standard
  lattice, the diagonal lattices and the action of the general linear group.
* {forward}`TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_polynomial`: in rank one over a
  field, every lattice over $`F[X]` is $`X^a F[X]` for exactly one $`a \in \mathbb{Z}`, transported
  from the same statement over $`F[\![X]\!]`,
  {name}`TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_powerSeries`.

## References

* A. Beauville, Y. Laszlo, _Un lemme de descente_, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
* X. Zhu, _An introduction to affine Grassmannians and the geometric Satake equivalence_, §1.1
  and Lemma 1.1.5.
* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI),
  Theorem 15.92.16.
-/

public section

universe u v

open Polynomial
open scoped PowerSeries LaurentSeries LaurentPolynomial

namespace TauCeti

namespace ProjectiveLattice

variable {R : Type u} [CommRing R]

section Equiv

variable {ι : Type v} [Finite ι]

variable (R ι) in
/-- *The Beauville–Laszlo description of the loop Grassmannian of $`\operatorname{GL}_{\iota}`.*
Base change along {lean}`R[X] → R⟦X⟧` is a bijection from the finite projective $`R[X]`-lattices in
$`R[T;T^{-1}]^{\iota}` to the finite projective {lean}`R⟦X⟧`-lattices in $`R(\!(X)\!)^{\iota}`: the
bijection {name}`TauCeti.GlueingPair.latticeEquiv` of the glueing pair $`(R[X] \to R[\![X]\!], X)`.
Its inverse sends $`\Lambda` to the vectors of Laurent polynomials whose image lies in $`\Lambda`
({forward}`TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`). -/
noncomputable def beauvilleLaszloEquiv :
    ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) ≃ ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  (glueingPair_powerSeries_X R).latticeEquiv R[T;T⁻¹] R⸨X⸩ ι

/-- The Beauville–Laszlo bijection is base change along {lean}`R[X] → R⟦X⟧`. -/
theorem beauvilleLaszloEquiv_apply (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι L =
      L.baseChange R⟦X⟧ (Submonoid.powers X) (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) :=
  (glueingPair_powerSeries_X R).latticeEquiv_apply L

/-- The inverse of the Beauville–Laszlo bijection sends a lattice {lean}`Λ` to the vectors of
Laurent polynomials whose image in $`R(\!(X)\!)^{\iota}` lies in {lean}`Λ`. -/
@[simp]
theorem mem_beauvilleLaszloEquiv_symm_apply {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    {v : ι → R[T;T⁻¹]} :
    v ∈ (beauvilleLaszloEquiv R ι).symm Λ ↔ (fun i ↦ algebraMap R[T;T⁻¹] R⸨X⸩ (v i)) ∈ Λ :=
  (glueingPair_powerSeries_X R).mem_latticeEquiv_symm_apply

variable (R ι) in
/-- The Beauville–Laszlo bijection sends the standard lattice $`R[X]^{\iota}` to the standard
lattice $`R[\![X]\!]^{\iota}`. -/
@[simp]
theorem beauvilleLaszloEquiv_standard :
    beauvilleLaszloEquiv R ι (standard R[X] R[T;T⁻¹] ι) = standard R⟦X⟧ R⸨X⸩ ι :=
  (glueingPair_powerSeries_X R).latticeEquiv_standard _ _ ι

variable (R ι) in
/-- The inverse of the Beauville–Laszlo bijection sends the standard lattice to the standard
lattice. -/
@[simp]
theorem beauvilleLaszloEquiv_symm_standard :
    (beauvilleLaszloEquiv R ι).symm (standard R⟦X⟧ R⸨X⸩ ι) = standard R[X] R[T;T⁻¹] ι :=
  (glueingPair_powerSeries_X R).latticeEquiv_symm_standard _ _ ι

end Equiv

section GeneralLinearGroup

open Matrix

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The Beauville–Laszlo bijection commutes with the action of {lean}`GL ι R[T;T⁻¹]`, which acts on
lattices over {lean}`R⟦X⟧` through its image in {lean}`GL ι R⸨X⸩`. -/
theorem beauvilleLaszloEquiv_GL_smul (g : GL ι R[T;T⁻¹])
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι (g • L) =
      GeneralLinearGroup.map (algebraMap R[T;T⁻¹] R⸨X⸩) g • beauvilleLaszloEquiv R ι L :=
  (glueingPair_powerSeries_X R).latticeEquiv_GL_smul g L

/-- The Beauville–Laszlo bijection sends the diagonal lattice $`X^k R[X]^{\iota}` of a cocharacter
$`k : \iota \to \mathbb{Z}` to the diagonal lattice $`X^k R[\![X]\!]^{\iota}`. -/
@[simp]
theorem beauvilleLaszloEquiv_diagonal (k : ι → ℤ) :
    beauvilleLaszloEquiv R ι
        (diagonal k (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹]))) =
      diagonal k (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) := by
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, beauvilleLaszloEquiv_GL_smul,
    beauvilleLaszloEquiv_standard]
  -- The unit `X` of `R[T;T⁻¹]` maps to the unit `X` of `R⸨X⸩`.
  have hu : Units.map (algebraMap R[T;T⁻¹] R⸨X⸩ : R[T;T⁻¹] →* R⸨X⸩)
      (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹])).unit =
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)).unit :=
    Units.ext (by simp)
  simp only [map_diagGL, map_zpow, hu]

end GeneralLinearGroup

/-- Over a field {lean}`F`, every lattice over $`F[X]` in the one-dimensional space {lean}`F[T;T⁻¹]`
is $`X^a F[X]` for exactly one integer $`a`. -/
theorem existsUnique_diagonal_eq_polynomial (F : Type*) [Field F]
    (L : ProjectiveLattice F[X] F[T;T⁻¹] (Fin 1 → F[T;T⁻¹])) :
    ∃! a : ℤ, diagonal (fun _ : Fin 1 ↦ a)
      (IsLocalization.Away.algebraMap_isUnit (X : F[X]) (S := F[T;T⁻¹])) = L := by
  simpa only [← (beauvilleLaszloEquiv F (Fin 1)).apply_eq_iff_eq, beauvilleLaszloEquiv_diagonal]
    using existsUnique_diagonal_eq_powerSeries F (beauvilleLaszloEquiv F (Fin 1) L)

end ProjectiveLattice

end TauCeti
