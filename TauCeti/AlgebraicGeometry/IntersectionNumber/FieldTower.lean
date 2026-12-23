/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersection numbers over a tower of base fields

Let $`\kappa / k` be an extension of fields and let $`C` be a scheme over $`\kappa`, regarded as a
scheme over $`k` through $`\operatorname{Spec} \kappa \longrightarrow \operatorname{Spec} k`. The
Euler-characteristic degree of a line bundle on $`C` over $`k` is $`[\kappa : k]` times its degree
over $`\kappa`
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_eq_finrank_mul)}`LineBundleClass.eulerDegree_eq_finrank_mul`),
because every cohomology dimension over $`k` is $`[\kappa : k]` times the corresponding dimension
over $`\kappa`
({name (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_mul)}`Scheme.Modules.finrank_cohomology_eq_finrank_mul`).
Hence the intersection number of a line-bundle class with a curve $`\iota : C \longrightarrow X`
over $`k` is $`[\kappa : k]` times the intersection number over $`\kappa`, and in particular
$`[\kappa : k]` divides it.

This is the divisibility axiom of the numerical type of a regular model. Let $`C_i` be a component
of the special fibre of a regular model of a curve over a discrete valuation ring with residue field
$`k`, and let $`\kappa_i = H^0(C_i, \mathcal{O}_{C_i})` be its constant field, so that $`C_i` is a
curve over $`\kappa_i` compatibly with its structure over $`k`. Its weight is
$`w_i = [\kappa_i : k]` and the intersection numbers $`a_{ij} = (C_j \cdot C_i)` are degrees over
$`k` of line bundles on $`C_i`, so $`w_i \mid a_{ij}`. This is the condition
{name (scope := "TauCeti.NumericalType")}`TauCeti.NumericalType.weight_dvd` of an abstract numerical
type.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_eq_finrank_mul)}`LineBundleClass.intersectionNumber_eq_finrank_mul`:
  the intersection number over $`k` is $`[\kappa : k]` times the intersection number over $`\kappa`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.finrank_dvd_intersectionNumber)}`LineBundleClass.finrank_dvd_intersectionNumber`:
  $`[\kappa : k]` divides every intersection number with a curve over $`\kappa`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.finrank_cohomology_zero_trivial_dvd_intersectionNumber)}`LineBundleClass.finrank_cohomology_zero_trivial_dvd_intersectionNumber`:
  when the global functions $`\kappa = H^0(C, \mathcal{O}_C)` of the curve form a field,
  $`[\kappa : k] = \dim_k H^0(C, \mathcal{O}_C)` divides every intersection number with $`C`.

## References

* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C9U), where the
  numerical type of a regular model has the weights $`w_i = [\kappa_i : k]` of the components of its
  special fibre, and these divide the intersection numbers.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Section 9.1, on intersection numbers of
  divisors with vertical curves on arithmetic surfaces.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

namespace LineBundleClass

section IntersectionNumber

variable {X C : Scheme.{u}} [C.Over (Spec (.of k))] [C.Over (Spec (.of κ))] (ι : C ⟶ X)

/-- *Intersection numbers over a tower of fields.* If the curve {lean}`C` lies over {lean}`κ`,
compatibly with its structure over {lean}`k`, then the intersection number over {lean}`k` of a
line-bundle class with $`\iota : C \longrightarrow X` is $`[\kappa : k]` times the intersection
number over {lean}`κ`. -/
theorem intersectionNumber_eq_finrank_mul
    (h : (C ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (C ↘ Spec (.of k))) (a : LineBundleClass X) :
    intersectionNumber k ι a = finrank k κ * intersectionNumber κ ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, eulerDegree_eq_finrank_mul h]

/-- *The weight of a curve divides its intersection numbers.* If the curve {lean}`C` lies over
{lean}`κ`, compatibly with its structure over {lean}`k`, then $`[\kappa : k]` divides the
intersection number over {lean}`k` of every line-bundle class with $`\iota : C \longrightarrow X`.
For a component $`C_i` of the special fibre of a regular model and its constant field
$`\kappa_i = H^0(C_i, \mathcal{O}_{C_i})`, this is the divisibility $`w_i \mid a_{ij}` of the
intersection numbers by the weight. -/
theorem finrank_dvd_intersectionNumber
    (h : (C ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (C ↘ Spec (.of k))) (a : LineBundleClass X) :
    (finrank k κ : ℤ) ∣ intersectionNumber k ι a :=
  ⟨_, intersectionNumber_eq_finrank_mul ι h a⟩

variable (k) in
/-- *The weight of a curve divides its intersection numbers*, stated with the constant field. If the
global functions of the curve {lean}`C` over {lean}`k` form a field
$`\kappa = H^0(C, \mathcal{O}_C)`, then $`[\kappa : k] = \dim_k H^0(C, \mathcal{O}_C)` divides the
intersection number over {lean}`k` of every line-bundle class with $`\iota : C \longrightarrow X`.
No structure of {lean}`C` over $`\operatorname{Spec} \kappa` has to be chosen. -/
theorem finrank_cohomology_zero_trivial_dvd_intersectionNumber (hC : IsField Γ(C, ⊤))
    (a : LineBundleClass X) :
    (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) : ℤ) ∣
      intersectionNumber k ι a := by
  rw [intersectionNumber_def]
  exact finrank_cohomology_zero_trivial_dvd_eulerDegree k hC _

end IntersectionNumber

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
