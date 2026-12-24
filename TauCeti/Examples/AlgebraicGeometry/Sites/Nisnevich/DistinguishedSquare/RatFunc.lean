/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare.EmptyOpen
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.FieldTheory.RatFunc.Transcendental
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: $`K(t) \to K(u)`, $`t \mapsto u^2`, is not distinguished with empty open part

For a field $`K`, the map of rational function fields $`K(t) \to K(u)` sending $`t` to $`u^2` has
degree two: its image is the intermediate field $`K(u^2)` of $`K(u)`, and $`[K(u) : K(u^2)] = 2`
({name}`TauCeti.RatFunc.finrank_adjoin_X_pow`). The two spectra are isomorphic as abstract schemes
(both are the spectrum of a rational function field in one variable over $`K`), but the specified
morphism $`\operatorname{Spec} K(u) \longrightarrow \operatorname{Spec} K(t)` is not an isomorphism.
So no elementary distinguished square over $`\operatorname{Spec} K(t)` with empty open part has $`p`
isomorphic over $`\operatorname{Spec} K(t)` to it
({forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareRatFuncExample.isEmpty_iso_SpecMap_squareHom)}`isEmpty_iso_SpecMap_squareHom`),
and the same holds over $`\operatorname{Spec} K(u^2)` for the inclusion $`K(u^2) \to K(u)`
({forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareRatFuncExample.isEmpty_iso_SpecMap_adjoinXSq)}`isEmpty_iso_SpecMap_adjoinXSq`).
For $`K = \mathbb{Q}` this gives the example $`\mathbb{Q}(t) \to \mathbb{Q}(u)`, $`t \mapsto u^2`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.DistinguishedSquareRatFuncExample

open TauCeti.AlgebraicGeometry.Scheme

universe u

variable (K : Type u) [Field K]

/-- The intermediate field $`K(u^2)` of the rational function field $`K(u)`. -/
noncomputable abbrev adjoinXSq : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ 2}

/-- $`u^2` is transcendental over {lean}`K` in $`K(u)`. -/
theorem transcendental_X_sq : Transcendental K (RatFunc.X ^ 2 : RatFunc K) :=
  RatFunc.transcendental_X.pow two_pos

/-- The $`K(t)`-algebra structure on $`K(u)` in which $`t` acts as $`u^2`
({name}`TauCeti.ratFuncAlgebraOfTranscendental`). -/
noncomputable abbrev squareAlgebra : Algebra (RatFunc K) (RatFunc K) :=
  ratFuncAlgebraOfTranscendental (transcendental_X_sq K)

/-- The ring map $`K(t) \to K(u)` sending $`t` to $`u^2`: the structure map of
{name}`squareAlgebra`. -/
noncomputable def squareHom : RatFunc K →+* RatFunc K :=
  letI := squareAlgebra K
  algebraMap (RatFunc K) (RatFunc K)

/-- {name}`squareHom` is the structure map of {name}`squareAlgebra`. -/
theorem squareHom_def :
    letI := squareAlgebra K
    squareHom K = algebraMap (RatFunc K) (RatFunc K) := by
  unfold squareHom
  rfl

@[simp]
theorem squareHom_X : squareHom K RatFunc.X = RatFunc.X ^ 2 := by
  rw [squareHom_def]
  exact algebraMap_ratFuncAlgebraOfTranscendental_X _

/-- {name}`squareHom` fixes the constants from {lean}`K`. -/
theorem squareHom_algebraMap (a : K) :
    squareHom K (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) a := by
  let _ := squareAlgebra K
  have := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_X_sq K)
  rw [squareHom_def]
  exact (IsScalarTower.algebraMap_apply K (RatFunc K) (RatFunc K) a).symm

@[simp]
theorem squareHom_C (a : K) : squareHom K (RatFunc.C a) = RatFunc.C a := by
  simpa using squareHom_algebraMap K a

/-- *The inclusion $`K(u^2) \to K(u)` is not distinguished with empty $`U`.* -/
theorem isEmpty_iso_SpecMap_adjoinXSq
    (Q : ElementaryDistinguishedSquare (Spec (.of (adjoinXSq K)))) [IsEmpty Q.U] :
    IsEmpty (Over.mk Q.p ≅ Over.mk (Spec.algebraMap (adjoinXSq K) (RatFunc K))) :=
  DistinguishedSquareEmptyOpenExample.isEmpty_iso_SpecMap_of_finrank_ne_one _ _ (by simp) Q

/-- *$`K(t) \to K(u)`, $`t \mapsto u^2`, is not distinguished with empty $`U`.* No elementary
distinguished square over $`\operatorname{Spec} K(t)` with empty open part has $`p` isomorphic over
$`\operatorname{Spec} K(t)` to the morphism
$`\operatorname{Spec} K(u) \longrightarrow \operatorname{Spec} K(t)` of {name}`squareHom`, although
source and target are the same scheme. -/
theorem isEmpty_iso_SpecMap_squareHom
    (Q : ElementaryDistinguishedSquare (Spec (.of (RatFunc K)))) [IsEmpty Q.U] :
    IsEmpty (Over.mk Q.p ≅ Over.mk (Spec.map (CommRingCat.ofHom (squareHom K)))) := by
  let _ := squareAlgebra K
  have := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_X_sq K)
  rw [squareHom_def]
  refine DistinguishedSquareEmptyOpenExample.isEmpty_iso_SpecMap_of_finrank_ne_one _ _ ?_ Q
  rw [← finrank_adjoin_algebraMap_X (k := K), algebraMap_ratFuncAlgebraOfTranscendental_X,
    RatFunc.finrank_adjoin_X_pow]
  decide

/-- The case `ℚ(t) → ℚ(u)`, `t ↦ u²`. -/
example (Q : ElementaryDistinguishedSquare (Spec (.of (RatFunc ℚ)))) [IsEmpty Q.U] :
    IsEmpty (Over.mk Q.p ≅ Over.mk (Spec.map (CommRingCat.ofHom (squareHom ℚ)))) :=
  isEmpty_iso_SpecMap_squareHom ℚ Q

end TauCeti.AlgebraicGeometry.DistinguishedSquareRatFuncExample
