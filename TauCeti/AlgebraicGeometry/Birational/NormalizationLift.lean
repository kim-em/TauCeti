/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Conjugation
public import TauCeti.AlgebraicGeometry.Birational.Graph.Map
public import TauCeti.AlgebraicGeometry.Normalization.Modification
import scripts.DocRoles

set_option doc.verso true

/-!
# The lift of a rational self-map to the normalization

Let $`X` be an integral scheme whose normalization $`\nu : X^{\nu} \longrightarrow X` in its
function field, along $`\operatorname{Spec} k(X) \longrightarrow X`, is finite, for instance an
integral scheme locally of finite type over a field
({name (full := TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType)}`isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType`,
in {module}`TauCeti.AlgebraicGeometry.Normalization.Finite`). Then $`\nu` is a modification
({name}`TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint`), an
isomorphism over a dense open of $`X`, so it has a birational inverse
$`\nu^{-1} : X \dashrightarrow X^{\nu}`. A dominant rational self-map $`f : X \dashrightarrow X`
lifts to the dominant rational self-map $`f^{\nu} = \nu^{-1} \circ f \circ \nu` of $`X^{\nu}`, the
conjugate of $`f` by $`\nu^{-1}`. It is the unique dominant rational map with
$`\nu \circ f^{\nu} = f \circ \nu`, as is the lift along any modification
({name}`TauCeti.AlgebraicGeometry.IsModification.eq_partialIso_symm_conj_iff`).

Lifting commutes with composition, so $`(f^n)^{\nu} = (f^{\nu})^n`, and the lift of an $`S`-rational
map is an $`S`-rational map for the structure morphism $`s_X \circ \nu` of $`X^{\nu}`. On graphs,
$`\nu \times \nu` maps $`\Gamma_{f^{\nu}}` onto $`\Gamma_f`: when $`X` is proper over a separated
base $`S`, locally Noetherian, and $`f` is an $`S`-rational map, the induced morphism
$`\Gamma_{f^{\nu}} \longrightarrow \Gamma_f` is a modification, so proper, birational and
surjective. This is the input for comparing intersection numbers on the two graphs, such as the
degrees of $`f` and of $`f^{\nu}`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.normalizationLift`: the lift
  $`f^{\nu} = \nu^{-1} \circ f \circ \nu`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.normalizationLift_compHom` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.eq_normalizationLift_iff`: $`f^{\nu}` is the unique
  dominant rational map with $`\nu \circ f^{\nu} = f \circ \nu`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.normalizationLift_comp` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.normalizationLift_iterate`:
  $`(g \circ f)^{\nu} = g^{\nu} \circ f^{\nu}` and $`(f^n)^{\nu} = (f^{\nu})^n`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isOver_normalizationLift`: the lift of an
  $`S`-rational map is $`S`-rational.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap_normalizationLift` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.surjective_graphMap_normalizationLift`:
  $`\nu \times \nu` maps $`\Gamma_{f^{\nu}}` onto $`\Gamma_f` by a modification.

## References

* N.-B. Dang, _Degrees of iterates of rational maps on normal projective varieties_, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), which reduces the
  degrees of rational maps of projective varieties to normal ones by lifting to the
  normalization.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X : Scheme.{u}} [IsIntegral X]
  [IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization]

/-- The lift $`f^{\nu} = \nu^{-1} \circ f \circ \nu` of a dominant rational self-map {lean}`f` of an
integral scheme {lean}`X` to its normalization $`\nu : X^{\nu} \longrightarrow X` in its function
field, when $`\nu` is finite. It is the conjugate of {lean}`f` by the inverse of the partial
isomorphism of the modification $`\nu`. -/
def normalizationLift (f : X ⤏ X) [f.IsDominant] :
    (X.fromSpecStalk (genericPoint X)).normalization ⤏
      (X.fromSpecStalk (genericPoint X)).normalization :=
  (IsModification.partialIso (X.fromSpecStalk (genericPoint X)).fromNormalization).symm.conj f

theorem normalizationLift_def (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift = (IsModification.partialIso
      (X.fromSpecStalk (genericPoint X)).fromNormalization).symm.conj f := (rfl)

/-- The lift of a dominant rational self-map to the normalization is dominant. -/
instance isDominant_normalizationLift (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift.IsDominant := by
  rw [normalizationLift_def]
  infer_instance

/-- *The lift lies over the map*: $`\nu \circ f^{\nu} = f \circ \nu`. -/
@[simp]
theorem normalizationLift_compHom (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift.compHom (X.fromSpecStalk (genericPoint X)).fromNormalization =
      (X.fromSpecStalk (genericPoint X)).fromNormalization.toRationalMap.comp f := by
  rw [normalizationLift_def]
  exact IsModification.partialIso_symm_conj_compHom _ f

/-- *Characterization of the lift to the normalization*: $`f^{\nu}` is the unique dominant rational
self-map {lean}`g` of the normalization $`\nu : X^{\nu} \longrightarrow X` with
$`\nu \circ g = f \circ \nu`. -/
theorem eq_normalizationLift_iff (f : X ⤏ X) [f.IsDominant]
    (g : (X.fromSpecStalk (genericPoint X)).normalization ⤏
      (X.fromSpecStalk (genericPoint X)).normalization) [g.IsDominant] :
    g = f.normalizationLift ↔ g.compHom (X.fromSpecStalk (genericPoint X)).fromNormalization =
      (X.fromSpecStalk (genericPoint X)).fromNormalization.toRationalMap.comp f := by
  rw [normalizationLift_def]
  exact IsModification.eq_partialIso_symm_conj_iff _ f g

/-- The lift of the identity is the identity. -/
@[simp]
theorem normalizationLift_id :
    (RationalMap.id X).normalizationLift =
      RationalMap.id (X.fromSpecStalk (genericPoint X)).normalization := by
  rw [normalizationLift_def, PartialIso.conj_id]

/-- *Lifting commutes with composition*: $`(g \circ f)^{\nu} = g^{\nu} \circ f^{\nu}`. -/
@[simp]
theorem normalizationLift_comp (f : X ⤏ X) [f.IsDominant] (g : X ⤏ X) [g.IsDominant] :
    (f.comp g).normalizationLift = f.normalizationLift.comp g.normalizationLift := by
  simp only [normalizationLift_def, PartialIso.conj_comp]

/-- *Lifting commutes with iteration*: $`(f^n)^{\nu} = (f^{\nu})^n`. -/
@[simp]
theorem normalizationLift_iterate (f : X ⤏ X) [f.IsDominant] (n : ℕ) :
    (f.iterate n).normalizationLift = f.normalizationLift.iterate n := by
  simp only [normalizationLift_def, PartialIso.conj_iterate]

/-- *The lift of an {lean}`S`-rational map is {lean}`S`-rational*, the normalization
$`\nu : X^{\nu} \longrightarrow X` lying over {lean}`S` through $`s_X \circ \nu`. -/
instance isOver_normalizationLift {S : Scheme.{u}} (sX : X ⟶ S) (f : X ⤏ X) [f.IsDominant]
    [f.IsOver sX sX] :
    f.normalizationLift.IsOver ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
      ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) := by
  rw [normalizationLift_def]
  exact IsModification.isOver_partialIso_symm_conj _ sX f

variable {S : Scheme.{u}} (sX : X ⟶ S) [S.IsSeparated] [IsProper sX] [IsLocallyNoetherian X]
  (f : X ⤏ X) [f.IsDominant] [f.IsOver sX sX]

include sX in
/-- *The graph of the lift maps birationally onto the graph.* Let {lean}`X` be an integral locally
Noetherian scheme, proper over a separated base {lean}`S`, with finite normalization
$`\nu : X^{\nu} \longrightarrow X`, and {lean}`f` a dominant {lean}`S`-rational self-map of
{lean}`X`. Then $`\nu \times \nu` maps the graph $`\Gamma_{f^{\nu}}` of the lift to the graph
$`\Gamma_f` by a modification: a proper morphism that is an isomorphism over a dense open of
$`\Gamma_f` with dense preimage. -/
theorem isModification_graphMap_normalizationLift :
    IsModification (graphMap f.normalizationLift f
      (X.fromSpecStalk (genericPoint X)).fromNormalization
      (X.fromSpecStalk (genericPoint X)).fromNormalization (normalizationLift_compHom f)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    (X.fromSpecStalk (genericPoint X)).fromNormalization
  exact isModification_graphMap ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
    ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) sX sX _

include sX in
/-- *The graph of the lift maps onto the graph*: under the hypotheses of
{name}`AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap_normalizationLift`, the morphism
$`\Gamma_{f^{\nu}} \longrightarrow \Gamma_f` induced by $`\nu \times \nu` is surjective. -/
theorem surjective_graphMap_normalizationLift :
    Surjective (graphMap f.normalizationLift f
      (X.fromSpecStalk (genericPoint X)).fromNormalization
      (X.fromSpecStalk (genericPoint X)).fromNormalization (normalizationLift_compHom f)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    (X.fromSpecStalk (genericPoint X)).fromNormalization
  exact surjective_graphMap ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
    ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) sX sX _

end AlgebraicGeometry.Scheme.RationalMap
