/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection formula for intersection numbers

Let $`k` be a field, $`C` an integral proper curve over $`k` with finite-dimensional
$`H^0(C, \mathcal{O}_C)` and $`H^1(C, \mathcal{O}_C)`, possibly singular, and
$`g : C' \longrightarrow C` a finite flat morphism over $`k` of constant rank $`n`, where
$`H^0(C', \mathcal{O}_{C'})` and $`H^1(C', \mathcal{O}_{C'})` are finite-dimensional. Pulling back
along $`g` multiplies degrees by $`n`
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq)}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`),
and by $`[K(C') : K(C)]` for a finite dominant $`g` from an integral scheme
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant)}`LineBundleClass.eulerDegree_pullback_of_isDominant`).

For intersection numbers this is the *projection formula*. Let $`\iota : C \longrightarrow X` be a
curve on a scheme $`X`, for instance a component of the special fibre of a regular model, and let
$`\iota' : C' \longrightarrow X'` be a curve on a scheme $`X'` with a morphism
$`f : X' \longrightarrow X` carrying $`C'` onto $`C` by $`g`, that is $`\iota' \gg f = g \gg \iota`.
Then for every line-bundle class $`a` on $`X`,

$`(f^* a \cdot C') = n \cdot (a \cdot C)`,

the intersection number of $`a` with the cycle $`f_* C' = n C`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_finrank_eq)}`LineBundleClass.intersectionNumber_pullback_of_finrank_eq`
and
{forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_isDominant)}`LineBundleClass.intersectionNumber_pullback_of_isDominant`).
Curves contracted by $`f` are treated by
{name (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_zero_of_eq_comp)}`LineBundleClass.intersectionNumber_eq_zero_of_eq_comp`.
For a finite modification $`g`, such as the normalization of a singular curve, the factor is one:
intersection numbers with $`C` may be computed on $`C'`
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isModification)}`LineBundleClass.intersectionNumber_comp_of_isModification`).

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_finrank_eq)}`LineBundleClass.intersectionNumber_comp_of_finrank_eq`:
  $`(a \cdot (g \gg \iota)) = n \cdot (a \cdot \iota)`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isModification)}`LineBundleClass.intersectionNumber_comp_of_isModification`:
  $`(a \cdot (g \gg \iota)) = (a \cdot \iota)` for a finite modification $`g`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_finrank_eq)}`LineBundleClass.intersectionNumber_pullback_of_finrank_eq`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_isDominant)}`LineBundleClass.intersectionNumber_pullback_of_isDominant`:
  the projection formula $`(f^* a \cdot C') = n \cdot (a \cdot C)`.

## References

* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 9.2 (the projection formula on
  arithmetic surfaces).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable (k : Type u) [Field k] {C C' : Scheme.{u}} [C.Over (Spec (.of k))]
  [C'.Over (Spec (.of k))] (g : C' ⟶ C) [g.IsOver (Spec (.of k))] [IsFinite g]
  [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

variable {X X' : Scheme.{u}} (ι : C ⟶ X)

/-- *Intersection numbers with a finite flat cover of a curve.* If $`g : C' \longrightarrow C` is
finite flat of constant rank {lean}`n` onto a curve $`\iota : C \longrightarrow X` as in
{name}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`, then the intersection number of a class
{lean}`a` on {lean}`X` with {lean}`C'`, mapping to {lean}`X` by $`g \gg \iota`, is {lean}`n` times
its intersection number with {lean}`C`. -/
theorem intersectionNumber_comp_of_finrank_eq [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (a : LineBundleClass X) :
    intersectionNumber k (g ≫ ι) a = n * intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_finrank_eq k g hg]

/-- *Intersection numbers with a finite modification of a curve.* If $`g : C' \longrightarrow C` is
a finite modification over {lean}`k` from an integral scheme onto a curve
$`\iota : C \longrightarrow X`, as in
{name}`LineBundleClass.eulerDegree_pullback_of_isModification`, for instance the normalization of
{lean}`C`, then every class {lean}`a` on {lean}`X` has the same intersection number with {lean}`C'`,
mapping to {lean}`X` by $`g \gg \iota`, as with {lean}`C`. -/
theorem intersectionNumber_comp_of_isModification [IsIntegral C'] [IsModification g]
    (a : LineBundleClass X) : intersectionNumber k (g ≫ ι) a = intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isModification k g]

/-- *The projection formula.* Let $`\iota : C \longrightarrow X` and
$`\iota' : C' \longrightarrow X'` be curves, $`f : X' \longrightarrow X` a morphism and
$`g : C' \longrightarrow C` a finite flat morphism of constant rank {lean}`n` with
$`\iota' \gg f = g \gg \iota`, where {lean}`C` and {lean}`C'` are as in
{name}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`. Then
$`(f^* a \cdot C') = n \cdot (a \cdot C)` for every line-bundle class {lean}`a` on {lean}`X`: the
pullback of {lean}`a` meets {lean}`C'` as {lean}`a` meets the pushforward $`f_* C' = n C`. -/
theorem intersectionNumber_pullback_of_finrank_eq [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (f : X' ⟶ X) {ι' : C' ⟶ X'} (w : ι' ≫ f = g ≫ ι) (a : LineBundleClass X) :
    intersectionNumber k ι' (pullback f a) = n * intersectionNumber k ι a := by
  rw [intersectionNumber_pullback, w, intersectionNumber_comp_of_finrank_eq k g ι hg]

/-- *The projection formula for a finite dominant morphism.* Let $`\iota : C \longrightarrow X` and
$`\iota' : C' \longrightarrow X'` be curves, $`f : X' \longrightarrow X` a morphism and
$`g : C' \longrightarrow C` a finite dominant morphism with $`\iota' \gg f = g \gg \iota`, where
{lean}`C` and {lean}`C'` are as in {name}`LineBundleClass.eulerDegree_pullback_of_isDominant`. Then
$`(f^* a \cdot C') = [K(C') : K(C)] \cdot (a \cdot C)` for every line-bundle class {lean}`a` on
{lean}`X`. The curve {lean}`C` may be singular and {lean}`g` need not be flat. -/
theorem intersectionNumber_pullback_of_isDominant [IsIntegral C'] [IsDominant g] (f : X' ⟶ X)
    {ι' : C' ⟶ X'} (w : ι' ≫ f = g ≫ ι) (a : LineBundleClass X) :
    intersectionNumber k ι' (pullback f a) =
      Module.finrank g.functionFieldMap.hom.fieldRange C'.functionField *
        intersectionNumber k ι a := by
  rw [intersectionNumber_pullback, w, intersectionNumber_def, intersectionNumber_def,
    ← pullback_comp, eulerDegree_pullback_of_isDominant k g]

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
