/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of regular proper curves from function-field embeddings

For regular proper curves $`X` and $`Y` over a field $`k`, a $`k`-embedding
$`\varphi : k(Y) \to k(X)` determines a unique dominant $`k`-morphism $`X \longrightarrow Y`. The
local rings of $`X` are valuation rings and $`Y` is proper, so the morphism through the generic
point extends to $`X`.

{forward (full := TauCeti.AlgebraicGeometry.RegularProperCurveCat.homOfAlgHom)}`RegularProperCurveCat.homOfAlgHom`
constructs this morphism for arbitrary regular proper curves, as
{name}`AlgebraicGeometry.Scheme.homOfFunctionFieldAlgHom`. The lemmas
{forward (full := TauCeti.AlgebraicGeometry.RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom)}`functionFieldAlgHom_homOfAlgHom`
and
{forward (full := TauCeti.AlgebraicGeometry.RegularProperCurveCat.homOfAlgHom_functionFieldAlgHom)}`homOfAlgHom_functionFieldAlgHom`
show that this construction and pullback of rational functions are inverse. The two-chart model
construction and anti-equivalence are in
{module -checked}`TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Corollary I.6.12.
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Oxford University Press, 2002, Section 7.3.
-/

public section

open CategoryTheory Opposite _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

namespace RegularProperCurveCat

variable {k}
variable {X Y Z : RegularProperCurveCat k}

/-! ### Morphisms from embeddings of function fields -/

/-- *The morphism of regular proper curves induced by a {lean}`k`-embedding*
$`\varphi : k(Y) \to k(X)` of function fields: the unique dominant {lean}`k`-morphism
$`X \longrightarrow Y` whose pullback of rational functions is {lean}`φ`
({forward}`functionFieldAlgHom_homOfAlgHom`, {forward}`homOfAlgHom_functionFieldAlgHom`). -/
noncomputable def homOfAlgHom (φ : Y.toScheme.functionField →ₐ[k] X.toScheme.functionField) :
    X ⟶ Y :=
  ⟨Scheme.homOfFunctionFieldAlgHom (Scheme.IsCurveOver.valuationRing_stalk k X.toScheme) φ⟩

/-- *The pullback of rational functions along {lean}`homOfAlgHom φ` is {lean}`φ`.* -/
@[simp]
theorem functionFieldAlgHom_homOfAlgHom
    (φ : Y.toScheme.functionField →ₐ[k] X.toScheme.functionField) :
    (homOfAlgHom φ).hom.functionFieldAlgHom k = φ :=
  Scheme.functionFieldAlgHom_homOfFunctionFieldAlgHom ..

/-- *A dominant {lean}`k`-morphism is induced by its pullback of rational functions*:
$`f : X \longrightarrow Y` is {name}`homOfAlgHom` of $`f^* : k(Y) \to k(X)`, that is
{lean}`f.hom.functionFieldAlgHom k`. -/
@[simp]
theorem homOfAlgHom_functionFieldAlgHom (f : X ⟶ Y) :
    homOfAlgHom (f.hom.functionFieldAlgHom k) = f :=
  hom_ext (Scheme.homOfFunctionFieldAlgHom_functionFieldAlgHom ..)

/-- A dominant {lean}`k`-morphism of regular proper curves is determined by its pullback of rational
functions. -/
theorem functionFieldAlgHom_injective :
    Function.Injective fun f : X ⟶ Y ↦ f.hom.functionFieldAlgHom k := fun f g h ↦ by
  rw [← homOfAlgHom_functionFieldAlgHom f, ← homOfAlgHom_functionFieldAlgHom g]
  exact congrArg homOfAlgHom h

end RegularProperCurveCat

end TauCeti.AlgebraicGeometry
