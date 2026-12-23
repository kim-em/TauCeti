/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Map
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of two-chart models are embeddings of function fields

Let $`F / k` and $`F' / k` be algebraic function fields, and $`x \in F`, $`x' \in F'` transcendental
over $`k`. The two-chart models $`X = \operatorname{twoChartModel}(hF, hx)` and
$`X' = \operatorname{twoChartModel}(hF', hx')` are regular proper curves over $`k` with function
fields $`F` and $`F'`. This file proves that the dominant $`k`-morphisms $`X' \longrightarrow X` are
exactly the $`k`-embeddings $`F \to F'`, with no compatibility between $`x` and $`x'` required.

Every $`k`-embedding $`\varphi` from $`F` to $`F'` gives a $`k`-morphism
$`\operatorname{Spec} F' \longrightarrow X` from the generic point of $`X'`, through the generic
point of $`X`. The local rings of $`X'` are valuation rings
({name}`TauCeti.AlgebraicGeometry.twoChartModel.valuationRing_stalk`) and $`X` is proper over $`k`,
so this morphism extends uniquely to a $`k`-morphism
$`\operatorname{homOfAlgHom}(\varphi) : X' \longrightarrow X`
({name}`AlgebraicGeometry.Scheme.homOfFunctionFieldAlgHom`). Its pullback of rational functions is
$`\varphi`, and since $`X` is separated, a dominant $`k`-morphism is determined by its pullback of
rational functions: the construction is a bijection, and it is functorial. In particular a
$`k`-isomorphism $`F \simeq F'` gives an isomorphism of the models, so *the two-chart model does not
depend on the choice of the transcendental function*:
$`\operatorname{twoChartModel}(hF, hx) \cong \operatorname{twoChartModel}(hF, hy)` for any two
transcendental $`x, y \in F`. When the embedding carries $`x` to $`x'`, the morphism is the one
glued from the chart maps ({name}`TauCeti.AlgebraicGeometry.twoChartModel.map`).

This is the morphism half of the anti-equivalence between function fields of one variable and
regular projective curves.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom`: the morphism of two-chart models
  induced by a $`k`-embedding of function fields.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.isoOfAlgEquiv`: the isomorphism of two-chart
  models induced by a $`k`-isomorphism of function fields.

## Main results

* the instances $`\operatorname{homOfAlgHom}(\dots)` is over $`\operatorname{Spec} k` and
  {name}`AlgebraicGeometry.IsDominant` for
  {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom)}`homOfAlgHom`.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv_functionFieldMap_homOfAlgHom`:
  the pullback of rational functions along $`\operatorname{homOfAlgHom}(\varphi)` is $`\varphi`.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.eq_homOfAlgHom_iff`: a dominant morphism is
  $`\operatorname{homOfAlgHom}(\varphi)` exactly when its pullback of rational functions is
  $`\varphi`.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_id` and
  {forward}`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp`: functoriality.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.map_eq_homOfAlgHom`: the morphism glued from the
  chart maps is {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom)}`homOfAlgHom`
  of the algebra map.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition I.6.8 and
  Corollary I.6.12.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  (hF : IsFunctionField k F) (hF' : IsFunctionField k F') {x : F} (hx : x ≠ 0) {x' : F'}
  (hx' : x' ≠ 0) {hxt : Transcendental k x} {hx't : Transcendental k x'}

variable {hF hF' hx hx'} in
/-- The {lean}`k`-algebra map $`k(X) \to k(X')` of function fields corresponding to
{lean}`φ : F →ₐ[k] F'` under the identifications $`k(X) \simeq F` and $`k(X') \simeq F'`. -/
private noncomputable def functionFieldAlgHom (hxt : Transcendental k x)
    (hx't : Transcendental k x') (φ : F →ₐ[k] F') :
    (twoChartModel hF hx).functionField →ₐ[k] (twoChartModel hF' hx').functionField :=
  ((functionFieldEquiv hx't).symm.toAlgHom.comp φ).comp (functionFieldEquiv hxt).toAlgHom

/-- *The morphism of two-chart models induced by a {lean}`k`-embedding {lean}`φ : F →ₐ[k] F'`* of
function fields, for transcendental $`x \in F` and $`x' \in F'`: the unique dominant
{lean}`k`-morphism {lean}`twoChartModel hF' hx' ⟶ twoChartModel hF hx` whose pullback of rational
functions is {lean}`φ` ({forward}`eq_homOfAlgHom_iff`). No relation between {lean}`x` and {lean}`x'`
is required. -/
noncomputable def homOfAlgHom (hxt : Transcendental k x) (hx't : Transcendental k x')
    (φ : F →ₐ[k] F') : twoChartModel hF' hx' ⟶ twoChartModel hF hx :=
  Scheme.homOfFunctionFieldAlgHom valuationRing_stalk (functionFieldAlgHom hxt hx't φ)

variable (φ : F →ₐ[k] F')

/-- $`\operatorname{homOfAlgHom}(\varphi)` is a morphism over {lean}`k`. -/
instance : (homOfAlgHom hF hF' hx hx' hxt hx't φ).IsOver (Spec (.of k)) := by
  rw [homOfAlgHom]
  infer_instance

/-- $`\operatorname{homOfAlgHom}(\varphi)` is dominant: it sends the generic point to the generic
point. -/
instance : IsDominant (homOfAlgHom hF hF' hx hx' hxt hx't φ) := by
  rw [homOfAlgHom]
  infer_instance

/-- The pullback of rational functions along $`\operatorname{homOfAlgHom}(\varphi)` is the map of
function fields given by {lean}`φ`. -/
private theorem functionFieldMap_homOfAlgHom :
    (homOfAlgHom hF hF' hx hx' hxt hx't φ).functionFieldMap =
      CommRingCat.ofHom (functionFieldAlgHom hxt hx't φ).toRingHom := by
  exact Scheme.functionFieldMap_homOfFunctionFieldAlgHom ..

/-- *The pullback of rational functions along $`\operatorname{homOfAlgHom}(\varphi)` is {lean}`φ`*:
under the identifications $`k(X) \simeq F` and $`k(X') \simeq F'` of the function fields of the two
models, the pullback along $`\operatorname{homOfAlgHom}(\varphi) : X' \longrightarrow X` is
{lean}`φ`. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap_homOfAlgHom (z : F) :
    functionFieldEquiv hx't ((homOfAlgHom hF hF' hx hx' hxt hx't φ).functionFieldMap
      ((functionFieldEquiv hxt).symm z)) = φ z := by
  rw [functionFieldMap_homOfAlgHom]
  simp [functionFieldAlgHom]

/-- *A dominant morphism of two-chart models is determined by its pullback of rational functions*: a
dominant morphism $`f : X' \longrightarrow X` is $`\operatorname{homOfAlgHom}(\varphi)` exactly
when, under the identifications $`k(X) \simeq F` and $`k(X') \simeq F'`, its pullback of rational
functions is {lean}`φ`. -/
theorem eq_homOfAlgHom_iff (f : twoChartModel hF' hx' ⟶ twoChartModel hF hx)
    [IsDominant f] :
    f = homOfAlgHom hF hF' hx hx' hxt hx't φ ↔
      ∀ z, functionFieldEquiv hx't (f.functionFieldMap ((functionFieldEquiv hxt).symm z)) =
        φ z := by
  rw [homOfAlgHom, Scheme.eq_homOfFunctionFieldAlgHom_iff]
  refine ⟨fun h z ↦ by simp [h, functionFieldAlgHom], fun h a ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (functionFieldEquiv hxt).symm.surjective a
  refine (functionFieldEquiv hx't).injective ?_
  simp [h, functionFieldAlgHom]

/-! ### Functoriality -/

variable {hF hx} in
/-- The identity of {lean}`F` induces the identity of $`k(X)`. -/
private theorem functionFieldAlgHom_id :
    functionFieldAlgHom (hF := hF) (hF' := hF) (hx := hx) (hx' := hx) hxt hxt (AlgHom.id k F) =
      AlgHom.id k _ := by
  ext a
  simp [functionFieldAlgHom]

/-- The identity of {lean}`F` induces the identity of {lean}`twoChartModel hF hx`. -/
@[simp]
theorem homOfAlgHom_id : homOfAlgHom hF hF hx hx hxt hxt (AlgHom.id k F) = 𝟙 _ := by
  rw [homOfAlgHom, functionFieldAlgHom_id, Scheme.homOfFunctionFieldAlgHom_id]

variable {F'' : Type u} [Field F''] [Algebra k F''] (hF'' : IsFunctionField k F'') {x'' : F''}
  (hx'' : x'' ≠ 0) {hx''t : Transcendental k x''}

variable {hF hF' hF'' hx hx' hx''} in
/-- {lean}`k`-embeddings $`F \to F' \to F''` induce the composite maps of function fields. -/
private theorem functionFieldAlgHom_comp (φ' : F' →ₐ[k] F'') :
    (functionFieldAlgHom (hF := hF') (hF' := hF'') (hx := hx') (hx' := hx'') hx't hx''t φ').comp
        (functionFieldAlgHom (hF := hF) (hF' := hF') (hx := hx) (hx' := hx') hxt hx't φ) =
      functionFieldAlgHom hxt hx''t (φ'.comp φ) := by
  ext a
  simp [functionFieldAlgHom]

/-- {lean}`k`-embeddings $`F \to F' \to F''` induce the composite of the morphisms of two-chart
models. -/
@[reassoc]
theorem homOfAlgHom_comp (φ' : F' →ₐ[k] F'') :
    homOfAlgHom hF' hF'' hx' hx'' hx't hx''t φ' ≫ homOfAlgHom hF hF' hx hx' hxt hx't φ =
      homOfAlgHom hF hF'' hx hx'' hxt hx''t (φ'.comp φ) := by
  rw [homOfAlgHom, homOfAlgHom, homOfAlgHom, Scheme.homOfFunctionFieldAlgHom_comp,
    functionFieldAlgHom_comp]

/-- *The isomorphism of two-chart models induced by a {lean}`k`-isomorphism {lean}`e : F ≃ₐ[k] F'`*
of function fields, for transcendental $`x \in F` and $`x' \in F'`. For $`F' = F` and {lean}`e` the
identity, this says that the two-chart model does not depend on the choice of the transcendental
function. -/
noncomputable def isoOfAlgEquiv (e : F ≃ₐ[k] F') :
    twoChartModel hF' hx' ≅ twoChartModel hF hx :=
  Scheme.isoOfFunctionFieldAlgEquiv valuationRing_stalk valuationRing_stalk
    (((functionFieldEquiv hxt).trans e).trans (functionFieldEquiv hx't).symm)

variable {hF hF' hx hx'} in
/-- For a {lean}`k`-isomorphism {lean}`e`, the map of function fields is the composite of the
identifications $`k(X) \simeq F` and $`k(X') \simeq F'` with {lean}`e`. -/
private theorem functionFieldAlgHom_algEquiv (e : F ≃ₐ[k] F') :
    functionFieldAlgHom (hF := hF) (hF' := hF') (hx := hx) (hx' := hx') hxt hx't e =
      (((functionFieldEquiv hxt).trans e).trans (functionFieldEquiv hx't).symm).toAlgHom := by
  ext a
  simp [functionFieldAlgHom]

variable {hF hF' hx hx'} in
/-- For a {lean}`k`-isomorphism {lean}`e`, the map of function fields given by {lean}`e.symm` is the
inverse of the one given by {lean}`e`. -/
private theorem functionFieldAlgHom_algEquiv_symm (e : F ≃ₐ[k] F') :
    functionFieldAlgHom (hF := hF') (hF' := hF) (hx := hx') (hx' := hx) hx't hxt e.symm =
      (((functionFieldEquiv hxt).trans e).trans (functionFieldEquiv hx't).symm).symm.toAlgHom := by
  ext a
  simp [functionFieldAlgHom]

/-- The forward morphism of $`\operatorname{isoOfAlgEquiv}(e)` is the morphism induced by {lean}`e`.
-/
@[simp]
theorem isoOfAlgEquiv_hom (e : F ≃ₐ[k] F') :
    (isoOfAlgEquiv hF hF' hx hx' e (hxt := hxt) (hx't := hx't)).hom =
      homOfAlgHom hF hF' hx hx' hxt hx't e := by
  rw [isoOfAlgEquiv, Scheme.isoOfFunctionFieldAlgEquiv_hom, homOfAlgHom,
    functionFieldAlgHom_algEquiv]

/-- The inverse morphism of $`\operatorname{isoOfAlgEquiv}(e)` is the morphism induced by
{lean}`e.symm`. -/
@[simp]
theorem isoOfAlgEquiv_inv (e : F ≃ₐ[k] F') :
    (isoOfAlgEquiv hF hF' hx hx' e (hxt := hxt) (hx't := hx't)).inv =
      homOfAlgHom hF' hF hx' hx hx't hxt e.symm := by
  rw [isoOfAlgEquiv, Scheme.isoOfFunctionFieldAlgEquiv_inv, homOfAlgHom,
    functionFieldAlgHom_algEquiv_symm]

/-! ### Comparison with the morphism glued from the chart maps -/

/-- *The morphism glued from the chart maps is {name}`homOfAlgHom` of the algebra map*: for an
integral extension $`F' / F` carrying {lean}`x` to {lean}`x'`, the morphism {name}`map` of two-chart
models is the morphism induced by the {lean}`k`-embedding $`F \to F'`. -/
theorem map_eq_homOfAlgHom [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    (h : algebraMap F F' x = x') :
    map hF hF' hx hx' h = homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F') :=
  (eq_homOfAlgHom_iff hF hF' hx hx' _ _).mpr fun z ↦
    functionFieldEquiv_functionFieldMap_map hF hF' hx hx' h hxt z

end TauCeti.AlgebraicGeometry.twoChartModel
