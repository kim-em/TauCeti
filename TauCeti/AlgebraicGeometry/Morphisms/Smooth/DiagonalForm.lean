/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.MvPolynomial.DiagonalForm
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.RingTheory.RegularLocalRing.DiagonalForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Anisotropic forms over the function field of a variety

Let $`X` be an integral scheme over a field $`k`, smooth at a point $`x`, with function field $`K`.
A diagonal form $`\langle a\rangle_n` with coefficients in the local ring at $`x` whose reduction to
the residue field at $`x` has no nontrivial zero stays anisotropic over $`K`, even after
multiplication by the Pfister form $`\langle\langle t\rangle\rangle_n` of part of a regular system
of parameters $`t` at $`x`. The residue field at $`x` need not be separable over $`k`.

This is how a smooth closed point on a variety of dimension $`d` gives an anisotropic form with $`d`
Pfister slots over its function field.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.anisotropic_diagonalForm_mul_pfisterCoeff_of_mem_smoothLocus`

## References

* B. Poonen, _Uniform first-order definitions in finitely generated fields_, Duke Math. J. 138
  (2007), 1–21, Appendix A, Lemma A.5 (numbering of the first arXiv version),
  where the coefficients lie in $`k`.
-/

public section

open CategoryTheory IsLocalRing TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- *Anisotropy at a smooth point.* Let {lean}`X` be an integral scheme locally of finite
presentation over a field {lean}`k` and smooth at {lean}`x`, and let $`t(j)` be part of a regular
system of parameters of the local ring at {lean}`x`: elements of its maximal ideal $`\mathfrak{m}`
with linearly independent classes in $`\mathfrak{m} / \mathfrak{m}^2`. If the diagonal form
$`\langle a\rangle_n` over the local ring has no nontrivial zero over the residue field at
{lean}`x`, then $`\langle a\rangle_n \otimes \langle\langle t\rangle\rangle_n` has no nontrivial
zero over the function field. -/
theorem anisotropic_diagonalForm_mul_pfisterCoeff_of_mem_smoothLocus {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f]
    {x : X} (hx : x ∈ f.smoothLocus) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {a : ι → X.presheaf.stalk x}
    (h : (diagonalForm n fun i ↦ IsLocalRing.residue (X.presheaf.stalk x) (a i)).Anisotropic)
    {t : κ → maximalIdeal (X.presheaf.stalk x)}
    (ht : LinearIndependent (ResidueField (X.presheaf.stalk x)) fun j ↦
      (maximalIdeal (X.presheaf.stalk x)).toCotangent (t j)) :
    (diagonalForm n fun p : ι × (κ → Fin n) ↦
      algebraMap (X.presheaf.stalk x) X.functionField (a p.1) *
        pfisterCoeff n (fun j ↦ algebraMap (X.presheaf.stalk x) X.functionField (t j))
          p.2).Anisotropic := by
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    mem_regularLocus.mp (f.mem_regularLocus_of_mem_smoothLocus hx
      (mem_regularLocus.mpr (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec _ _)))
  exact anisotropic_diagonalForm_mul_pfisterCoeff_of_residue X.functionField h ht

end AlgebraicGeometry.Scheme.Hom
