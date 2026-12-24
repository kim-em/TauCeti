/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.RingTheory.Flat.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech complexes of presheaves with flat values

Let $`\alpha` be a meet-semilattice with a top element, for instance the opens of a topological
space, let $`U : \iota \to \alpha` be a finite family and let $`P` be a presheaf of $`R`-modules on
$`\alpha`. The degree $`n` term of the Čech complex $`\check{C}(U, P)` is the product, over
$`a : \operatorname{Fin}(n + 1) \to \iota`, of the values of $`P` on the intersections
$`U(a(0)) \sqcap \cdots \sqcap U(a(n))`. As $`\iota` is finite this is a finite product, so when
$`P` takes flat values on the nonempty finite intersections of $`U`, every term of
$`\check{C}(U, P)` is a flat $`R`-module
({forward}`TauCeti.CategoryTheory.flat_cechComplexFunctor_obj_X`).

For a quasi-coherent sheaf $`M` on a scheme over $`R` and a cover $`U` with affine finite
intersections, take $`P` the presheaf of $`R`-modules of sections of $`M`. When the sections of $`M`
over the nonempty finite intersections of $`U` are flat $`R`-modules, for instance when its sections
over affine opens are, this gives the complex of flat modules computing the cohomology of every base
change of $`M` ({module -checked}`TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange`), as in the
proof of Hartshorne's Proposition III.12.2.

## Main results

* {forward}`TauCeti.CategoryTheory.flat_cechComplexFunctor_obj_X`: the terms of $`\check{C}(U, P)`
  are flat $`R`-modules when the values of $`P` on the nonempty finite intersections of $`U` are.

## References

* R. Hartshorne, _Algebraic Geometry_, the Čech complex in the proof of Proposition III.12.2.
-/

public section

open CategoryTheory Limits Opposite

universe u v w

namespace TauCeti.CategoryTheory

variable {R : Type u} [CommRing R] {α : Type w} [SemilatticeInf α] [OrderTop α]

/-- *The Čech complex of a presheaf with flat values consists of flat modules.* Let {lean}`P` be a
presheaf of {lean}`R`-modules on a meet-semilattice with a top element and {lean}`U` a finite family
such that the value of {lean}`P` on every nonempty finite intersection of {lean}`U` is a flat
{lean}`R`-module. Then every term of the Čech complex of {lean}`P` for {lean}`U` is a flat
{lean}`R`-module. -/
theorem flat_cechComplexFunctor_obj_X {ι : Type v} [Finite ι] (U : ι → α)
    (P : αᵒᵖ ⥤ ModuleCat.{v} R)
    (hP : ∀ s : Finset ι, s.Nonempty → Module.Flat R (P.obj (op (s.inf U)))) (n : ℕ) :
    Module.Flat R (((cechComplexFunctor U).obj P).X n) := by
  have (a : Fin (n + 1) → ι) : Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf (p := fun W ↦ Module.Flat R (P.obj (op W)))
      U hP a
  let e := cechXIso U P n
  exact Module.Flat.of_linearEquiv
    (e ≪≫ ModuleCat.piIsoPi fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))).toLinearEquiv

end TauCeti.CategoryTheory
