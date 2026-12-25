/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.FiniteExtension
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Generic points over finite extensions of $`\operatorname{Breve} E_0`

Let $`E_0` be a nonarchimedean local field of characteristic zero, for instance $`\mathbb{Q}_p`, and
let $`\operatorname{Breve} E_0` be its completed maximal unramified extension. For a finite
extension $`E` of $`E_0` and an integral scheme $`X` locally of finite type over $`E`, such as a
flag variety, the generic point of $`X` is the image of a morphism
$`\operatorname{Spec} K \longrightarrow X` over an $`E_0`-embedding $`E \to K`, for some finite
field extension $`K` of $`\operatorname{Breve} E_0`
({forward}`TauCeti.MaxUnramifiedCompletion.exists_Spec_finite_genericPoint`).

This holds because $`\operatorname{Breve} E_0` has infinite transcendence degree over $`E_0`
({name}`TauCeti.MaxUnramifiedCompletion.transcendenceDegree_infinite`), so the general statement
{name}`TauCeti.AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint` applies. Applied to a flag
variety, such a point is a generic Hodge filtration, defined over a finite extension of
$`\operatorname{Breve} \mathbb{Q}_p`, of the kind used to define filtered isocrystals in the generic
admissibility theorem of Gleason, Lim and Xu.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 5.10.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.MaxUnramifiedCompletion

/-- Let {lean}`E₀` be a nonarchimedean local field of characteristic zero, {lean}`E` a finitely
generated {lean}`E₀`-algebra (for instance a finite extension of {lean}`E₀`), and {lean}`X` an
integral scheme locally of finite type over {lean}`E`. Then there are a finite field extension $`K`
of {lean}`Breve E₀`, a ring map $`\iota : E \to K` over {lean}`E₀`, and a morphism
$`\operatorname{Spec} K \longrightarrow X` over $`\iota` whose image is the generic point of
{lean}`X`. -/
theorem exists_Spec_finite_genericPoint {E₀ E : Type u} [Field E₀] [ValuativeRel E₀]
    [TopologicalSpace E₀] [IsNonarchimedeanLocalField E₀] [CharZero E₀] [CommRing E]
    [Algebra E₀ E] [Algebra.FiniteType E₀ E] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra (Breve E₀) K) (_ : Module.Finite (Breve E₀) K)
      (ι : E →+* K) (g : Spec (.of K) ⟶ X),
      ι.comp (algebraMap E₀ E) = (algebraMap (Breve E₀) K).comp (algebraMap E₀ (Breve E₀)) ∧
      g ≫ f = Spec.map (CommRingCat.ofHom ι) ∧ ∀ z, g z = genericPoint X :=
  AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint (transcendenceDegree_infinite E₀) f

end TauCeti.MaxUnramifiedCompletion
