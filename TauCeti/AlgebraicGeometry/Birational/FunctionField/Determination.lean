/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.FunctionField.BaseAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Dominant rational maps are determined by their pullback of function fields

Let $`k` be a commutative ring and $`X`, $`Y` integral $`k`-schemes with $`Y` locally of finite type
over $`k`. Every $`k`-algebra homomorphism $`\varphi : k(Y) \to k(X)` is the pullback of rational
functions along a dominant $`k`-rational map $`X \dashrightarrow Y`, namely
{forward}`AlgebraicGeometry.Scheme.RationalMap.ofFunctionFieldAlgHom` applied to $`k` and
$`\varphi`, and that map is unique
({forward}`AlgebraicGeometry.Scheme.RationalMap.eq_of_functionFieldAlgHom_eq`). So $`f \mapsto f^*`
is a bijection between dominant $`k`-rational maps $`X \dashrightarrow Y` and $`k`-algebra maps
$`k(Y) \to k(X)` ({forward}`AlgebraicGeometry.Scheme.RationalMap.equivFunctionFieldAlgHom`).

The rational map is Mathlib's
{name (full := AlgebraicGeometry.Scheme.RationalMap.ofFunctionField)}`Scheme.RationalMap.ofFunctionField`
of the $`k`-morphism $`\operatorname{Spec} \varphi \gg (\operatorname{Spec} k(Y) \longrightarrow Y)`
from $`\operatorname{Spec} k(X)`, which is defined because $`Y` is locally of finite type. It is
dominant because it sends the generic point of $`X` into the image of
$`\operatorname{Spec} k(Y) \longrightarrow Y`, whose only point is the generic point of $`Y`
({name}`AlgebraicGeometry.Scheme.RationalMap.isDominant_of_fromFunctionField_eq`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.ofFunctionFieldAlgHom`: the dominant $`k`-rational
  map whose pullback of rational functions is a given $`k`-algebra map $`k(Y) \to k(X)`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.equivFunctionFieldAlgHom`: *determination*, the
  bijection $`f \mapsto f^*` between dominant $`k`-rational maps $`X \dashrightarrow Y` and
  $`k`-algebra maps $`k(Y) \to k(X)`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.eq_of_functionFieldAlgHom_eq`: a dominant
  $`k`-rational map is determined by its $`k`-algebra pullback.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.functionFieldAlgHom_ofFunctionFieldAlgHom` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.ofFunctionFieldAlgHom_functionFieldAlgHom`: the
  construction is inverse to the pullback, and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.eq_ofFunctionFieldAlgHom_iff` characterizes it.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.ofFunctionFieldAlgHom_id` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.ofFunctionFieldAlgHom_comp`: functoriality.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.existsUnique_functionFieldAlgHom_eq`: every
  $`k`-algebra map of function fields is the pullback along exactly one dominant $`k`-rational map.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem I.4.4.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsIntegral X]
  [IsIntegral Y]

/-- *A dominant {lean}`k`-rational map is determined by its {lean}`k`-algebra pullback*: dominant
{lean}`k`-rational maps $`f, g : X \dashrightarrow Y` of integral {lean}`k`-schemes with
$`f^* = g^*` are equal. -/
theorem RationalMap.eq_of_functionFieldAlgHom_eq {f g : X ⤏ Y} [f.IsDominant] [g.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    [g.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    (h : f.functionFieldAlgHom k = g.functionFieldAlgHom k) : f = g :=
  eq_of_functionFieldMap_eq <| CommRingCat.hom_ext <| RingHom.ext fun a ↦ by
    simpa only [functionFieldAlgHom_apply] using congr($h a)

variable [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- *The rational map induced by a map of function fields*: for integral {lean}`k`-schemes {lean}`X`
and {lean}`Y` with {lean}`Y` locally of finite type over {lean}`k`, the dominant {lean}`k`-rational
map {lean}`X ⤏ Y` whose pullback of rational functions is the {lean}`k`-algebra map
$`\varphi : k(Y) \to k(X)` ({forward}`RationalMap.functionFieldAlgHom_ofFunctionFieldAlgHom`). It is
Mathlib's {name}`RationalMap.ofFunctionField` of
$`\operatorname{Spec} \varphi \gg (\operatorname{Spec} k(Y) \longrightarrow Y)`. -/
noncomputable def RationalMap.ofFunctionFieldAlgHom (φ : Y.functionField →ₐ[k] X.functionField) :
    X ⤏ Y :=
  ofFunctionField (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y))
    (specMap_comp_fromSpecStalk_genericPoint_comp_over k _ φ.commutes)

variable (φ : Y.functionField →ₐ[k] X.functionField)

/-- On $`\operatorname{Spec} K(X)`, {lean}`RationalMap.ofFunctionFieldAlgHom k φ` is
$`\operatorname{Spec} \varphi \gg (\operatorname{Spec} K(Y) \longrightarrow Y)`. -/
theorem RationalMap.fromFunctionField_ofFunctionFieldAlgHom :
    (ofFunctionFieldAlgHom k φ).fromFunctionField =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y) :=
  fromFunctionField_ofFunctionField ..

/-- {lean}`RationalMap.ofFunctionFieldAlgHom k φ` is dominant. -/
instance : (RationalMap.ofFunctionFieldAlgHom k φ).IsDominant :=
  RationalMap.isDominant_of_fromFunctionField_eq _ _
    (RationalMap.fromFunctionField_ofFunctionFieldAlgHom k φ)

/-- {lean}`RationalMap.ofFunctionFieldAlgHom k φ` is a rational map over {lean}`k`. -/
instance :
    (RationalMap.ofFunctionFieldAlgHom k φ).IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) := by
  -- `ofFunctionField` is the rational map of Mathlib's partial map `ofFromSpecStalk`, which is
  -- over `k` by `ofFromSpecStalk_comp`
  unfold RationalMap.ofFunctionFieldAlgHom RationalMap.ofFunctionField
  exact ⟨⟨_, ⟨PartialMap.ofFromSpecStalk_comp _ _ _ _⟩, rfl⟩⟩

/-- *The pullback of rational functions along {lean}`RationalMap.ofFunctionFieldAlgHom k φ` is
{lean}`φ`.* -/
@[simp]
theorem RationalMap.functionFieldMap_ofFunctionFieldAlgHom :
    (ofFunctionFieldAlgHom k φ).functionFieldMap = CommRingCat.ofHom φ.toRingHom :=
  ((eq_functionFieldMap_iff _ _).mpr (fromFunctionField_ofFunctionFieldAlgHom k φ).symm).symm

/-- *The pullback of rational functions along {lean}`RationalMap.ofFunctionFieldAlgHom k φ` is
{lean}`φ`*, as a {lean}`k`-algebra map. -/
@[simp]
theorem RationalMap.functionFieldAlgHom_ofFunctionFieldAlgHom :
    (ofFunctionFieldAlgHom k φ).functionFieldAlgHom k = φ := by
  ext a
  simp

/-- *A dominant {lean}`k`-rational map is induced by its pullback of rational functions*: a dominant
{lean}`k`-rational map {lean}`f : X ⤏ Y` is {name}`RationalMap.ofFunctionFieldAlgHom` of
$`f^* : k(Y) \to k(X)`. -/
@[simp]
theorem RationalMap.ofFunctionFieldAlgHom_functionFieldAlgHom (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    ofFunctionFieldAlgHom k (f.functionFieldAlgHom k) = f :=
  eq_of_functionFieldAlgHom_eq k (functionFieldAlgHom_ofFunctionFieldAlgHom k _)

/-- A dominant {lean}`k`-morphism $`g : X \longrightarrow Y` is induced by its pullback of rational
functions: {name}`RationalMap.ofFunctionFieldAlgHom` of $`g^* : k(Y) \to k(X)` is the rational map
of {lean}`g`. -/
@[simp]
theorem Hom.ofFunctionFieldAlgHom_functionFieldAlgHom (g : X ⟶ Y) [IsDominant g]
    [g.IsOver (Spec (.of k))] :
    RationalMap.ofFunctionFieldAlgHom k (g.functionFieldAlgHom k) = g.toRationalMap := by
  rw [← Hom.functionFieldAlgHom_toRationalMap,
    RationalMap.ofFunctionFieldAlgHom_functionFieldAlgHom]

/-- *Characterization of {name}`RationalMap.ofFunctionFieldAlgHom`*: a dominant {lean}`k`-rational
map {lean}`f : X ⤏ Y` is {lean}`RationalMap.ofFunctionFieldAlgHom k φ` exactly when
$`f^* = \varphi`. -/
theorem RationalMap.eq_ofFunctionFieldAlgHom_iff (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    f = ofFunctionFieldAlgHom k φ ↔ f.functionFieldAlgHom k = φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_functionFieldAlgHom_eq k
    (h.trans (functionFieldAlgHom_ofFunctionFieldAlgHom k φ).symm)⟩
  subst h
  exact functionFieldAlgHom_ofFunctionFieldAlgHom k φ

/-- The identity of $`k(Y)` induces the identity rational map of {lean}`Y`. -/
@[simp]
theorem RationalMap.ofFunctionFieldAlgHom_id :
    ofFunctionFieldAlgHom k (AlgHom.id k Y.functionField) = RationalMap.id Y :=
  ((eq_ofFunctionFieldAlgHom_iff k _ _).mpr (functionFieldAlgHom_id k)).symm

/-- *Functoriality of {name}`RationalMap.ofFunctionFieldAlgHom`*: {lean}`k`-algebra maps
$`k(Z) \to k(Y) \to k(X)` induce the composite $`X \dashrightarrow Y \dashrightarrow Z`. -/
theorem RationalMap.ofFunctionFieldAlgHom_comp {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [IsIntegral Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    (ψ : Z.functionField →ₐ[k] Y.functionField) :
    (ofFunctionFieldAlgHom k φ).comp (ofFunctionFieldAlgHom k ψ) =
      ofFunctionFieldAlgHom k (φ.comp ψ) := by
  have := isOver_comp (sX := X ↘ Spec (.of k)) (sY := Y ↘ Spec (.of k))
    (sZ := Z ↘ Spec (.of k)) (ofFunctionFieldAlgHom k φ) inferInstance
    (ofFunctionFieldAlgHom k ψ) inferInstance
  exact (eq_ofFunctionFieldAlgHom_iff k _ _).mpr (by simp)

/-- *Determination.* For integral {lean}`k`-schemes {lean}`X` and {lean}`Y` with {lean}`Y` locally
of finite type over {lean}`k`, $`f \mapsto f^*` is a bijection between dominant {lean}`k`-rational
maps {lean}`X ⤏ Y` and {lean}`k`-algebra maps $`k(Y) \to k(X)`, with inverse
{name}`RationalMap.ofFunctionFieldAlgHom`. -/
noncomputable def RationalMap.equivFunctionFieldAlgHom :
    {f : X ⤏ Y // f.IsDominant ∧ f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))} ≃
      (Y.functionField →ₐ[k] X.functionField) where
  toFun f := haveI := f.property.left; haveI := f.property.right; f.val.functionFieldAlgHom k
  invFun φ := ⟨ofFunctionFieldAlgHom k φ, inferInstance, inferInstance⟩
  left_inv f := by
    obtain ⟨f, _, _⟩ := f
    exact Subtype.ext (ofFunctionFieldAlgHom_functionFieldAlgHom k f)
  right_inv := functionFieldAlgHom_ofFunctionFieldAlgHom k

/-- {lean}`RationalMap.equivFunctionFieldAlgHom (X := X) (Y := Y) k` sends a dominant
{lean}`k`-rational map to its {lean}`k`-algebra pullback of rational functions. -/
@[simp]
theorem RationalMap.equivFunctionFieldAlgHom_apply (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    equivFunctionFieldAlgHom k ⟨f, ‹_›, ‹_›⟩ = f.functionFieldAlgHom k :=
  (rfl)

/-- The inverse of {lean}`RationalMap.equivFunctionFieldAlgHom (X := X) (Y := Y) k` is
{lean}`RationalMap.ofFunctionFieldAlgHom (X := X) (Y := Y) k`. -/
@[simp]
theorem RationalMap.equivFunctionFieldAlgHom_symm_apply_coe :
    ((equivFunctionFieldAlgHom k).symm φ : X ⤏ Y) = ofFunctionFieldAlgHom k φ :=
  (rfl)

/-- *Determination, with uniqueness.* For integral {lean}`k`-schemes {lean}`X` and {lean}`Y` with
{lean}`Y` locally of finite type over {lean}`k`, every {lean}`k`-algebra map
$`\varphi : k(Y) \to k(X)` is the pullback of rational functions along exactly one dominant
{lean}`k`-rational map {lean}`X ⤏ Y`. -/
theorem RationalMap.existsUnique_functionFieldAlgHom_eq :
    ∃! f : X ⤏ Y, ∃ (_ : f.IsDominant) (_ : f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))),
      f.functionFieldAlgHom k = φ :=
  ⟨ofFunctionFieldAlgHom k φ,
    ⟨inferInstance, inferInstance, functionFieldAlgHom_ofFunctionFieldAlgHom k φ⟩,
    fun f ⟨_, _, hφ⟩ ↦ (eq_ofFunctionFieldAlgHom_iff k φ f).mpr hφ⟩

end AlgebraicGeometry.Scheme
