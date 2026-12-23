/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegenerate left actions on Hilbert C⋆-modules

A left action of $`B` on a Hilbert $`A`-module $`F` is a $`\star`-homomorphism $`\varphi` from $`B`
to {name}`TauCeti.AdjointableMap` of $`A`, $`F`, $`F` (non-unital and $`\mathbb{C}`-linear); with
it, $`(F, \varphi)` is a $`B`–$`A` correspondence. The action is _nondegenerate_ when the vectors
$`\varphi b y` span a dense subspace of $`F`. This is the Hilbert-module counterpart of
{name (scope := "TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate")}`NonUnitalStarAlgHom.IsNondegenerate`
for representations on a Hilbert space.

## Main declarations

* {forward}`NonUnitalStarAlgHom.IsNondegenerateAction`: the span of the $`\varphi b y` is dense in
  $`F`, with
  {forward (full := NonUnitalStarAlgHom.isNondegenerateAction_iff_dense)}`isNondegenerateAction_iff_dense`
  and {forward (full := NonUnitalStarAlgHom.isNondegenerateAction_iff)}`isNondegenerateAction_iff`
  for the closure form.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open TauCeti

namespace NonUnitalStarAlgHom

variable {A B F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- A left action {lean}`φ` of {lean}`B` on a Hilbert {lean}`A`-module {lean}`F` is _nondegenerate_
when the vectors $`\varphi b y` span a dense subspace of {lean}`F`. -/
def IsNondegenerateAction (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F)

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

/-- Unfolding lemma: nondegeneracy is density of the span of the vectors $`\varphi b y`. -/
theorem isNondegenerateAction_iff_dense :
    φ.IsNondegenerateAction ↔
      Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F) :=
  Iff.rfl

/-- A left action is nondegenerate exactly when the closed span of the vectors $`\varphi b y` is the
whole module. -/
theorem isNondegenerateAction_iff :
    φ.IsNondegenerateAction ↔
      (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top

end NonUnitalStarAlgHom
