/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc
import TauCeti.FieldTheory.RatFunc.TensorProduct
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor presentations over an extended parameter field

Let $`F' = F \cdot K` be a linearly disjoint extension of constants of $`F/k`, and let $`C` be an
intermediate field with $`F/C` algebraic. Multiplication identifies $`(C \cdot K) \otimes_{C} F`
with $`F'`, as algebras over $`C \cdot K`. More generally, for any external subfield $`E` of $`F`
over $`k` with $`F/E` algebraic and any field $`E'` with $`E' = E \cdot K` mapping compatibly into
$`F'`, multiplication gives an $`E'`-algebra isomorphism
$`E' \otimes_{E} F \simeq_{E'\text{-alg}} F'` and transports $`E`-bases of $`F` to $`E'`-bases of
$`F'`. In particular, when $`F/k` is algebraic over $`\operatorname{RatFunc}(k)`, this presents
$`F'` (or any specified fraction field $`Q` of $`F \otimes_{k} K`) as
$`\operatorname{RatFunc}(K) \otimes_{\operatorname{RatFunc}(k)} F`, proves
$`[Q : \operatorname{RatFunc}(K)] = [F : \operatorname{RatFunc}(k)]`, shows that
$`\operatorname{RatFunc}(K) \otimes_{\operatorname{RatFunc}(k)} F` is a domain whenever
$`F \otimes_{k} K` is a domain (and a field when $`F / \operatorname{RatFunc}(k)` is moreover
algebraic), and shows that {name}`AlgHom.fractionRingTensorMap` acts as $`id \otimes g` for every
$`\operatorname{RatFunc}(k)`-algebra map $`g` from $`F_1` to $`F_2`.

The extension $`K/k` can be transcendental. The original extension $`F/C` (or $`F/E`) need
only be algebraic, and need not be separable or finite. It does not assert that the
original tensor product $`F \otimes_{k} K` is itself a field.

The construction uses {name}`TauCeti.constantExtensionBasisOfLinearDisjoint` for basis transport and
{name}`AlgHom.liftEquiv_bijective_of_basis` (built from Mathlib's {name}`Module.Basis.baseChange`
and {name}`AlgHom.liftEquiv`) for the tensor algebra.

## Main declarations

* {forward}`TauCeti.constantExtensionParameterBasis`,
  {forward}`IntermediateField.fractionFieldParameterBasis`: transport a $`C`-basis of $`F` to a
  $`(C \cdot K)`-basis of $`F'`.
* {forward}`TauCeti.constantExtensionTensorEquiv`,
  {forward}`IntermediateField.fractionFieldParameterEquiv`: the $`(C \cdot K)`-algebra isomorphism
  $`(C \cdot K) \otimes_{C} F \simeq_{(C \cdot K)\text{-alg}} F'`.
* {forward}`TauCeti.constantExtensionTowerBasis`,
  {forward}`TauCeti.constantExtensionTowerTensorEquiv`,
  {forward}`TauCeti.finrank_eq_of_linearDisjoint_tower`: external-base counterparts
  $`E' \otimes_{E} F \simeq_{E'\text{-alg}} F'` and $`[F' : E'] = [F : E]`.
* {forward}`TauCeti.fractionFieldTowerBasis`, {forward}`TauCeti.fractionFieldTowerTensorEquiv`,
  {forward}`TauCeti.finrank_fractionRing_tensorProduct_eq`,
  {forward}`TauCeti.isField_tensorProduct_of_isFractionRing_tensorProduct`: specialization to
  specified fraction fields $`Q_1` of $`E \otimes_{k} K` and $`Q_2` of $`F \otimes_{k} K`, together
  with naturality ({forward}`TauCeti.fractionRingTowerAlgHom`,
  {forward}`TauCeti.fractionRingTensorMap_fractionFieldTowerTensorEquiv`).
* {forward}`TauCeti.constantExtensionRatFuncTensorEquiv`: the $`\operatorname{RatFunc}(K)`-algebra
  isomorphism
  $`\operatorname{RatFunc}(K) \otimes_{\operatorname{RatFunc}(k)} F \simeq_{\operatorname{RatFunc}(K)\text{-alg}} F'`
  for a linearly disjoint compositum $`F' = F \cdot K`.
* {forward}`TauCeti.isDomain_ratFunc_tensorProduct_of_linearDisjoint`,
  {forward}`TauCeti.isDomain_ratFunc_tensorProduct_of_isDomain_tensorProduct`:
  $`\operatorname{RatFunc}(K) \otimes_{\operatorname{RatFunc}(k)} F` is a domain, without
  algebraicity of $`F / \operatorname{RatFunc}(k)`.
* {forward}`TauCeti.ratFuncFractionFieldBasis`, {forward}`TauCeti.ratFuncFractionFieldTensorEquiv`,
  {forward}`TauCeti.isField_ratFunc_tensorProduct`,
  {forward}`TauCeti.isFractionRing_ratFunc_tensorProduct_tensorProduct`,
  {forward}`TauCeti.ratFuncFractionRingAlgHom`,
  {forward}`TauCeti.fractionRingTensorMap_ratFuncFractionFieldTensorEquiv`: rational-parameter
  specializations for $`E = \operatorname{RatFunc}(k)` and $`Q_1 = \operatorname{RatFunc}(K)`.

## References

* S. Lang, _Algebra_, the theory of linearly disjoint field extensions.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, second edition, Section III.6.
-/

public section

open scoped TensorProduct IntermediateField

namespace TauCeti

section Compositum

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F']

/-- A {lean}`C`-basis of an algebraic extension $`F/C` transported to a $`(C \cdot K)`-basis of the
linearly disjoint constant compositum $`F' = F \cdot K`. -/
noncomputable def constantExtensionParameterBasis
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] {ι : Type*} (b : Module.Basis ι C F) :
    Module.Basis ι (constantCompositum C K F') F' :=
  (constantExtensionBasisOfLinearDisjoint H h C b).mapCoeffs
    (RingEquiv.subfieldCongr (constantCompositum_toSubfield_eq_adjoin_toSubfield C K F').symm)
    (fun _ _ ↦ rfl)

/-- {name}`TauCeti.constantExtensionParameterBasis` maps each index {lean}`i` to
{lean}`algebraMap F F' (b i)`. -/
@[simp]
theorem constantExtensionParameterBasis_apply
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] {ι : Type*} (b : Module.Basis ι C F) (i : ι) :
    constantExtensionParameterBasis H h C b i = algebraMap F F' (b i) :=
  ((constantExtensionBasisOfLinearDisjoint H h C b).mapCoeffs_apply
    (RingEquiv.subfieldCongr (constantCompositum_toSubfield_eq_adjoin_toSubfield C K F').symm)
    (fun _ _ ↦ rfl) i).trans (constantExtensionBasisOfLinearDisjoint_apply H h C b i)

/-- Multiplication over the enlarged intermediate field is bijective. -/
private theorem bijective_parameterLift
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] :
    Function.Bijective
      (AlgHom.liftEquiv C (constantCompositum C K F') F F'
        (IsScalarTower.toAlgHom C F F')) := by
  let b := Module.Basis.ofVectorSpace C F
  exact AlgHom.liftEquiv_bijective_of_basis _ b (constantExtensionParameterBasis H h C b) fun i ↦
    (constantExtensionParameterBasis_apply H h C b i).trans (by simp)

/-- *The tensor presentation over an extended intermediate field.* If $`F' = F \cdot K` linearly
disjointly over {lean}`k`, and $`F/C` is algebraic, multiplication gives an algebra isomorphism
$`(C \cdot K) \otimes_{C} F \simeq_{(C \cdot K)\text{-alg}} F'`. For a function field and
$`C = k(t)`, this presents the extended field as a finite algebra over $`K(t)`. -/
noncomputable def constantExtensionTensorEquiv
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] :
    (constantCompositum C K F') ⊗[C] F ≃ₐ[constantCompositum C K F'] F' :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv C (constantCompositum C K F') F F' (IsScalarTower.toAlgHom C F F'))
    (bijective_parameterLift H h C)

/-- On pure tensors the presentation is multiplication in the ambient field. -/
@[simp]
theorem constantExtensionTensorEquiv_tmul
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (a : constantCompositum C K F') (f : F) :
    constantExtensionTensorEquiv H h C (a ⊗ₜ[C] f) = (a : F') * algebraMap F F' f := by
  simp [constantExtensionTensorEquiv, AlgHom.liftEquiv_tmul, Algebra.smul_def]

/-- The inverse presentation sends a product of the two scalar images to a pure tensor. -/
@[simp]
theorem constantExtensionTensorEquiv_symm_mul
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (a : constantCompositum C K F') (f : F) :
    (constantExtensionTensorEquiv H h C).symm ((a : F') * algebraMap F F' f) = a ⊗ₜ[C] f := by
  apply (constantExtensionTensorEquiv H h C).injective
  simp

/-- On the enlarged intermediate field $`C \cdot K`, the inverse sends {lean}`a` to $`a \otimes 1`.
-/
@[simp]
theorem constantExtensionTensorEquiv_symm_coe
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (a : constantCompositum C K F') :
    (constantExtensionTensorEquiv H h C).symm (a : F') = a ⊗ₜ[C] 1 := by
  simpa using constantExtensionTensorEquiv_symm_mul H h C a 1

/-- On the original field {lean}`F`, the inverse sends {lean}`algebraMap F F' f` to $`1 \otimes f`.
-/
@[simp]
theorem constantExtensionTensorEquiv_symm_algebraMap
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (f : F) :
    (constantExtensionTensorEquiv H h C).symm (algebraMap F F' f) = 1 ⊗ₜ[C] f := by
  simpa using constantExtensionTensorEquiv_symm_mul H h C 1 f

end Compositum

section CompositumTower

variable {k K E E' F F' : Type*} [Field k] [Field K] [Field E] [Field E'] [Field F] [Field F']
  [Algebra k K] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
  [Algebra k F'] [Algebra K F'] [Algebra F F'] [IsScalarTower k K F'] [IsScalarTower k F F']
  [Algebra K E'] [Algebra E E'] [Algebra E' F'] [IsScalarTower K E' F']

omit [Algebra k K] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
/-- When $`E' = E \cdot K` and $`E \to E' \to F'` agrees with $`E \to F \to F'`, the image of
{lean}`E'` in {lean}`F'` has the same underlying subfield as $`(\text{image of } E) \cdot K`. -/
private theorem fieldRange_toSubfield_eq_constantCompositum
    (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e)) :
    (IsScalarTower.toAlgHom K E' F').fieldRange.toSubfield =
      (constantCompositum (IsScalarTower.toAlgHom k E F).fieldRange K F').toSubfield := by
  set C := (IsScalarTower.toAlgHom k E F).fieldRange
  set C' := (IsScalarTower.toAlgHom K E' F').fieldRange
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    let M : IntermediateField E E' :=
      ((constantCompositum C K F').toSubfield.comap (algebraMap E' F')).toIntermediateField
        fun e ↦ by
          rw [Subfield.mem_comap, hcomm e]
          exact (constantCompositum C K F').algebraMap_mem ⟨algebraMap E F e, ⟨e, rfl⟩⟩
    have hle : constantCompositum E K E' ≤ M :=
      (constantCompositum_le_iff E K E' (K := M)).mpr fun c ↦ by
        rw [← IntermediateField.mem_toSubfield]
        simp only [M, Subfield.toIntermediateField_toSubfield, Subfield.mem_comap,
          ← IsScalarTower.algebraMap_apply K E' F']
        exact algebraMap_mem_constantCompositum C K F' c
    exact hle (hE' ▸ IntermediateField.mem_top)
  · rw [constantCompositum_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨⟨_, ⟨e, rfl⟩⟩, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨algebraMap E E' e, hcomm e⟩
    · exact ⟨algebraMap K E' c, (IsScalarTower.algebraMap_apply K E' F' c).symm⟩

omit [Algebra k K] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
/-- Ring isomorphism identifying {lean}`E'` with the compositum $`(\text{image of } E) \cdot K`
inside {lean}`F'`. -/
private noncomputable def towerCompositumRingEquiv
    (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e)) :
    E' ≃+* constantCompositum (IsScalarTower.toAlgHom k E F).fieldRange K F' :=
  (IsScalarTower.toAlgHom K E' F').equivFieldRange.toRingEquiv.trans
    (RingEquiv.subfieldCongr (fieldRange_toSubfield_eq_constantCompositum hE' hcomm))

omit [Algebra k K] [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'] in
/-- Coercing {name}`towerCompositumRingEquiv` to {lean}`F'` recovers {lean}`algebraMap E' F'`: both
{name}`RingEquiv.subfieldCongr` (via {name}`Equiv.subtypeEquivProp`) and
{name}`AlgHom.equivFieldRange` (whose forward map is {name}`AlgHom.rangeRestrict`) preserve
underlying {lean}`F'` values definitionally. -/
private theorem coe_towerCompositumRingEquiv_apply
    (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    (y : E') :
    (towerCompositumRingEquiv (k := k) hE' hcomm y : F') = algebraMap E' F' y :=
  rfl

/-- Transport an {lean}`E`-basis of an algebraic extension $`F/E` to an {lean}`E'`-basis of
$`F' = F \cdot K` when $`E' = E \cdot K` maps compatibly into {lean}`F'`. -/
noncomputable def constantExtensionTowerBasis [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    {ι : Type*} (b : Module.Basis ι E F) : Module.Basis ι E' F' :=
  let fE := IsScalarTower.toAlgHom k E F
  let C := fE.fieldRange
  let eC := fE.equivFieldRange
  let _ : Algebra E C := eC.toRingHom.toAlgebra
  have : IsScalarTower E C F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic C F := Algebra.IsAlgebraic.tower_top (K := E) (L := C) (A := F)
  let bC : Module.Basis ι C F := b.mapCoeffs eC.toRingEquiv fun _ _ ↦ by
    simp [Algebra.smul_def, eC, fE, AlgHom.equivFieldRange_apply_coe]
  (constantExtensionParameterBasis H h C bC).mapCoeffs
    (towerCompositumRingEquiv (k := k) hE' hcomm).symm fun a x ↦ by
      obtain ⟨y, rfl⟩ := (towerCompositumRingEquiv (k := k) hE' hcomm).surjective a
      simp [Algebra.smul_def, coe_towerCompositumRingEquiv_apply]

/-- {name}`TauCeti.constantExtensionTowerBasis` sends {lean}`i` to {lean}`algebraMap F F' (b i)`. -/
@[simp]
theorem constantExtensionTowerBasis_apply [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    {ι : Type*} (b : Module.Basis ι E F) (i : ι) :
    constantExtensionTowerBasis H h hE' hcomm b i = algebraMap F F' (b i) := by
  simp [constantExtensionTowerBasis]

/-- Linearly disjoint constant extension preserves the degree over any algebraic base field
{lean}`E`: if $`F' = F \cdot K` and $`E' = E \cdot K` compatibly, then $`[F' : E'] = [F : E]`. -/
theorem finrank_eq_of_linearDisjoint_tower [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e)) :
    Module.finrank E' F' = Module.finrank E F := by
  let b := Module.Basis.ofVectorSpace E F
  exact (Module.finrank_eq_nat_card_basis (constantExtensionTowerBasis H h hE' hcomm b)).trans
    (Module.finrank_eq_nat_card_basis b).symm

/-- *External-base tensor presentation of a linearly disjoint constant extension.* If $`F/E` is
algebraic, $`F' = F \cdot K` linearly disjointly over {lean}`k`, and $`E' = E \cdot K` maps
compatibly into {lean}`F'`, multiplication gives an {lean}`E'`-algebra isomorphism
{lean}`E' ⊗[E] F ≃ₐ[E'] F'`. -/
noncomputable def constantExtensionTowerTensorEquiv [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e)) :
    E' ⊗[E] F ≃ₐ[E'] F' :=
  let _ : Algebra E F' := ((algebraMap E' F').comp (algebraMap E E')).toAlgebra
  have : IsScalarTower E E' F' := .of_algebraMap_eq fun _ ↦ rfl
  let φ : F →ₐ[E] F' :=
    { toRingHom := algebraMap F F'
      commutes' := fun e ↦ (hcomm e).symm }
  AlgEquiv.ofBijective (AlgHom.liftEquiv E E' F F' φ) <| by
    let b := Module.Basis.ofVectorSpace E F
    let b' := constantExtensionTowerBasis H h hE' hcomm b
    let e := (b.baseChange E').equiv b' (Equiv.refl _)
    have he : (AlgHom.liftEquiv E E' F F' φ).toLinearMap = e.toLinearMap := by
      apply (b.baseChange E').ext
      intro i
      calc
        _ = algebraMap F F' (b i) := by simp [φ]
        _ = b' i := (constantExtensionTowerBasis_apply H h hE' hcomm b i).symm
        _ = e ((b.baseChange E') i) := ((b.baseChange E').equiv_apply i b' (Equiv.refl _)).symm
    have hb : Function.Bijective (AlgHom.liftEquiv E E' F F' φ).toLinearMap := by
      rw [he]
      exact e.bijective
    exact hb

/-- On pure tensors {name}`constantExtensionTowerTensorEquiv` multiplies the two images in
{lean}`F'`. -/
@[simp]
theorem constantExtensionTowerTensorEquiv_tmul [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    (a : E') (f : F) :
    constantExtensionTowerTensorEquiv H h hE' hcomm (a ⊗ₜ[E] f) =
      algebraMap E' F' a * algebraMap F F' f :=
  Algebra.smul_def a (algebraMap F F' f)

/-- The inverse of {name}`constantExtensionTowerTensorEquiv` sends a product of images to a pure
tensor. -/
@[simp]
theorem constantExtensionTowerTensorEquiv_symm_mul [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    (a : E') (f : F) :
    (constantExtensionTowerTensorEquiv H h hE' hcomm).symm
        (algebraMap E' F' a * algebraMap F F' f) = a ⊗ₜ[E] f := by
  apply (constantExtensionTowerTensorEquiv H h hE' hcomm).injective
  simp

/-- On {lean}`E'`, the inverse of {name}`constantExtensionTowerTensorEquiv` sends
{lean}`algebraMap E' F' a` to $`a \otimes 1`. -/
theorem constantExtensionTowerTensorEquiv_symm_algebraMap_left [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    (a : E') :
    (constantExtensionTowerTensorEquiv H h hE' hcomm).symm (algebraMap E' F' a) = a ⊗ₜ[E] 1 := by
  simp

/-- On {lean}`F`, the inverse of {name}`constantExtensionTowerTensorEquiv` sends
{lean}`algebraMap F F' f` to $`1 \otimes f`. -/
@[simp]
theorem constantExtensionTowerTensorEquiv_symm_algebraMap_right [Algebra.IsAlgebraic E F]
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤) (hE' : constantCompositum E K E' = ⊤)
    (hcomm : ∀ e : E, algebraMap E' F' (algebraMap E E' e) = algebraMap F F' (algebraMap E F e))
    (f : F) :
    (constantExtensionTowerTensorEquiv H h hE' hcomm).symm (algebraMap F F' f) = 1 ⊗ₜ[E] f := by
  simpa using constantExtensionTowerTensorEquiv_symm_mul H h hE' hcomm 1 f

end CompositumTower

section FractionField

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

variable {k F F' : Type*} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

/-- Transport a {lean}`C`-basis of an algebraic extension $`F/C` to a $`(C \cdot K)`-basis of any
specified fraction field {lean}`F'` of $`F \otimes_{k} K`. -/
noncomputable def _root_.IntermediateField.fractionFieldParameterBasis (C : IntermediateField k F)
    (K : Type*) [Field K] [Algebra k K] [Algebra K F'] [IsScalarTower k K F']
    [Algebra (F ⊗[k] K) F'] [IsScalarTower F (F ⊗[k] K) F']
    [IsScalarTower K (F ⊗[k] K) F'] [IsFractionRing (F ⊗[k] K) F']
    [Algebra.IsAlgebraic C F] {ι : Type*} (b : Module.Basis ι C F) :
    Module.Basis ι (constantCompositum C K F') F' :=
  constantExtensionParameterBasis (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K)) C b

/-- {name}`IntermediateField.fractionFieldParameterBasis` sends {lean}`i` to
{lean}`algebraMap F F' (b i)`. -/
@[simp]
theorem _root_.IntermediateField.fractionFieldParameterBasis_apply (C : IntermediateField k F)
    (K : Type*) [Field K] [Algebra k K] [Algebra K F'] [IsScalarTower k K F']
    [Algebra (F ⊗[k] K) F'] [IsScalarTower F (F ⊗[k] K) F']
    [IsScalarTower K (F ⊗[k] K) F'] [IsFractionRing (F ⊗[k] K) F']
    [Algebra.IsAlgebraic C F] {ι : Type*} (b : Module.Basis ι C F) (i : ι) :
    C.fractionFieldParameterBasis K b i = algebraMap F F' (b i) :=
  constantExtensionParameterBasis_apply _ _ C b i

variable {K : Type*} [Field K] [Algebra k K] [Algebra K F'] [IsScalarTower k K F']
  [Algebra (F ⊗[k] K) F'] [IsScalarTower F (F ⊗[k] K) F']
  [IsScalarTower K (F ⊗[k] K) F'] [IsFractionRing (F ⊗[k] K) F']

/-- *A tensor presentation of the fraction field after extension of constants.* For any specified
fraction field {lean}`F'` of the domain $`F \otimes_{k} K`, and any intermediate field {lean}`C`
with $`F/C` algebraic, multiplication identifies $`(C \cdot K) \otimes_{C} F` with {lean}`F'`. For a
transcendental parameter $`t` of a function field, take $`C = k(t)`; the coefficient field is
$`K(t)` by {name}`constantCompositum_adjoin_simple_toSubfield`. No algebraicity or separability of
$`K/k` is required. -/
noncomputable def _root_.IntermediateField.fractionFieldParameterEquiv (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] :
    (constantCompositum C K F') ⊗[C] F ≃ₐ[constantCompositum C K F'] F' :=
  constantExtensionTensorEquiv (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K)) C

/-- The fraction-field presentation respects the specified maps of the two factors. -/
@[simp]
theorem _root_.IntermediateField.fractionFieldParameterEquiv_tmul (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (a : constantCompositum C K F') (f : F) :
    C.fractionFieldParameterEquiv (K := K) (F' := F') (a ⊗ₜ[C] f) =
      (a : F') * algebraMap F F' f := by
  simp only [IntermediateField.fractionFieldParameterEquiv, constantExtensionTensorEquiv_tmul]

/-- The inverse fraction-field presentation recovers pure tensors from products. -/
@[simp]
theorem _root_.IntermediateField.fractionFieldParameterEquiv_symm_mul (C : IntermediateField k F)
    [Algebra.IsAlgebraic C F] (a : constantCompositum C K F') (f : F) :
    (C.fractionFieldParameterEquiv (K := K) (F' := F')).symm ((a : F') * algebraMap F F' f) =
      a ⊗ₜ[C] f := by
  apply (C.fractionFieldParameterEquiv (K := K) (F' := F')).injective
  simp

end FractionField

section FractionFieldTower

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

section Single

variable {k K E F Q₁ Q₂ : Type*} [Field k] [Field K] [Field E] [Field F] [Field Q₁] [Field Q₂]
  [Algebra k K] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
  [Algebra (E ⊗[k] K) Q₁] [Algebra E Q₁] [Algebra K Q₁]
  [IsScalarTower E (E ⊗[k] K) Q₁] [IsScalarTower K (E ⊗[k] K) Q₁] [IsFractionRing (E ⊗[k] K) Q₁]
  [Algebra (F ⊗[k] K) Q₂] [Algebra k Q₂] [Algebra F Q₂] [Algebra K Q₂]
  [IsScalarTower F (F ⊗[k] K) Q₂] [IsScalarTower K (F ⊗[k] K) Q₂]
  [IsScalarTower k F Q₂] [IsScalarTower k K Q₂] [IsFractionRing (F ⊗[k] K) Q₂]
  [Algebra Q₁ Q₂] [IsScalarTower K Q₁ Q₂]

include k K in
/-- Transport an {lean}`E`-basis of an algebraic extension $`F/E` to a {lean}`Q₁`-basis of
{lean}`Q₂`, for specified fraction fields {lean}`Q₁` of $`E \otimes_{k} K` and {lean}`Q₂` of
$`F \otimes_{k} K`. -/
noncomputable def fractionFieldTowerBasis [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    {ι : Type*} (b : Module.Basis ι E F) : Module.Basis ι Q₁ Q₂ :=
  constantExtensionTowerBasis (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K)) hcomm b

/-- {name}`TauCeti.fractionFieldTowerBasis` sends {lean}`i` to {lean}`algebraMap F Q₂ (b i)`. -/
@[simp]
theorem fractionFieldTowerBasis_apply [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    {ι : Type*} (b : Module.Basis ι E F) (i : ι) :
    (fractionFieldTowerBasis (k := k) (K := K) hcomm b) i = algebraMap F Q₂ (b i) :=
  constantExtensionTowerBasis_apply _ _ _ hcomm b i

include k K in
/-- Extending constants via fraction fields of tensor products preserves $`[F : E]` for any
algebraic extension $`F/E`. -/
theorem finrank_fractionRing_tensorProduct_eq [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e)) :
    Module.finrank Q₁ Q₂ = Module.finrank E F :=
  finrank_eq_of_linearDisjoint_tower (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K)) hcomm

include k K in
/-- *Tensor presentation of a fraction field over a base fraction field.* For an algebraic extension
$`F/E` over {lean}`k` and specified fraction fields {lean}`Q₁` of $`E \otimes_{k} K` and {lean}`Q₂`
of $`F \otimes_{k} K` mapping compatibly on {lean}`E` and {lean}`K`, multiplication gives
{lean}`Q₁ ⊗[E] F ≃ₐ[Q₁] Q₂` (and hence {lean}`Q₁ ⊗[E] F ≃ₐ[K] Q₂` via
{name}`AlgEquiv.restrictScalars` {lean}`K`).
-/
noncomputable def fractionFieldTowerTensorEquiv [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e)) :
    Q₁ ⊗[E] F ≃ₐ[Q₁] Q₂ :=
  constantExtensionTowerTensorEquiv (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K)) hcomm

/-- On pure tensors {name}`fractionFieldTowerTensorEquiv` multiplies the two images in {lean}`Q₂`.
-/
@[simp]
theorem fractionFieldTowerTensorEquiv_tmul [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    (q : Q₁) (f : F) :
    (fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm) (q ⊗ₜ[E] f) =
      algebraMap Q₁ Q₂ q * algebraMap F Q₂ f :=
  constantExtensionTowerTensorEquiv_tmul _ _ _ hcomm q f

/-- The inverse of {name}`fractionFieldTowerTensorEquiv` sends a product of images to a pure tensor.
-/
@[simp]
theorem fractionFieldTowerTensorEquiv_symm_mul [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    (q : Q₁) (f : F) :
    ((fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm).symm)
        (algebraMap Q₁ Q₂ q * algebraMap F Q₂ f) = q ⊗ₜ[E] f :=
  constantExtensionTowerTensorEquiv_symm_mul _ _ _ hcomm q f

/-- On {lean}`Q₁`, {lean}`(fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm).symm` sends
{lean}`algebraMap Q₁ Q₂ q` to $`q \otimes 1`. -/
theorem fractionFieldTowerTensorEquiv_symm_algebraMap_left [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    (q : Q₁) :
    ((fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm).symm) (algebraMap Q₁ Q₂ q) =
      q ⊗ₜ[E] 1 :=
  constantExtensionTowerTensorEquiv_symm_algebraMap_left _ _ _ hcomm q

/-- On {lean}`F`, {lean}`(fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm).symm` sends
{lean}`algebraMap F Q₂ f` to $`1 \otimes f`. -/
@[simp]
theorem fractionFieldTowerTensorEquiv_symm_algebraMap_right [Algebra.IsAlgebraic E F]
    (hcomm : ∀ e : E, algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F Q₂ (algebraMap E F e))
    (f : F) :
    ((fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm).symm) (algebraMap F Q₂ f) =
      1 ⊗ₜ[E] f :=
  constantExtensionTowerTensorEquiv_symm_algebraMap_right _ _ _ hcomm f

end Single

section FieldCriterion

variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (F Q₁ : Type*) [Field F] [Field Q₁] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
  [IsDomain (F ⊗[k] K)]
  [Algebra (E ⊗[k] K) Q₁] [Algebra E Q₁] [Algebra K Q₁]
  [IsScalarTower E (E ⊗[k] K) Q₁] [IsScalarTower K (E ⊗[k] K) Q₁] [IsFractionRing (E ⊗[k] K) Q₁]

omit [Algebra E Q₁] [IsScalarTower E (E ⊗[k] K) Q₁] in
/-- Canonical {lean}`Q₁`-algebra structure on {lean}`FractionRing (F ⊗[k] K)` induced by $`E \to F`.
-/
@[instance_reducible]
private noncomputable def towerFractionRingAlgebra : Algebra Q₁ (FractionRing (F ⊗[k] K)) :=
  ((IsScalarTower.toAlgHom k E F).fractionRingTensorMap (algebraMap E F).injective
    K Q₁ (FractionRing (F ⊗[k] K))).toRingHom.toAlgebra

omit [Algebra E Q₁] [IsScalarTower E (E ⊗[k] K) Q₁] in
/-- Scalar tower {lean}`K → Q₁ → FractionRing (F ⊗[k] K)` for {name}`towerFractionRingAlgebra`. -/
private theorem isScalarTower_towerFractionRingAlgebra :
    letI := towerFractionRingAlgebra (k := k) (K := K) (E := E) F Q₁
    IsScalarTower K Q₁ (FractionRing (F ⊗[k] K)) := by
  let _ := towerFractionRingAlgebra (k := k) (K := K) (E := E) F Q₁
  exact .of_algebraMap_eq fun c ↦
    (((IsScalarTower.toAlgHom k E F).fractionRingTensorMap (algebraMap E F).injective
      K Q₁ (FractionRing (F ⊗[k] K))).commutes c).symm

/-- Compatibility of {name}`towerFractionRingAlgebra` with {lean}`E → F → FractionRing (F ⊗[k] K)`.
-/
private theorem algebraMap_towerFractionRingAlgebra_comm (e : E) :
    letI := towerFractionRingAlgebra (k := k) (K := K) (E := E) F Q₁
    algebraMap Q₁ (FractionRing (F ⊗[k] K)) (algebraMap E Q₁ e) =
      algebraMap F (FractionRing (F ⊗[k] K)) (algebraMap E F e) :=
  (IsScalarTower.toAlgHom k E F).fractionRingTensorMap_algebraMap_left
    (algebraMap E F).injective K Q₁ (FractionRing (F ⊗[k] K)) e

include k K in
/-- *If $`F \otimes_{k} K` is a domain and $`F/E` is algebraic, $`Q_1 \otimes_{E} F` is a field*,
for any specified fraction field {lean}`Q₁` of $`E \otimes_{k} K`: it is isomorphic as a
{lean}`Q₁`-algebra to {lean}`FractionRing (F ⊗[k] K)`. -/
theorem isField_tensorProduct_of_isFractionRing_tensorProduct [Algebra.IsAlgebraic E F] :
    IsField (Q₁ ⊗[E] F) := by
  let _ := towerFractionRingAlgebra (k := k) (K := K) (E := E) F Q₁
  have := isScalarTower_towerFractionRingAlgebra (k := k) (K := K) (E := E) F Q₁
  exact (fractionFieldTowerTensorEquiv (k := k) (K := K)
    (algebraMap_towerFractionRingAlgebra_comm F Q₁)).toMulEquiv.isField
      (Field.toIsField (FractionRing (F ⊗[k] K)))

end FieldCriterion

section Morphism

variable {k K E F₁ F₂ Q₁ Q₂ Q₂' : Type*}
  [Field k] [Field K] [Field E] [Field F₁] [Field F₂] [Field Q₁] [Field Q₂] [Field Q₂']
  [Algebra k K] [Algebra k E] [Algebra k F₁] [Algebra k F₂]
  [Algebra E F₁] [Algebra E F₂] [IsScalarTower k E F₁] [IsScalarTower k E F₂]
  [Algebra (E ⊗[k] K) Q₁] [Algebra E Q₁] [Algebra K Q₁]
  [IsScalarTower E (E ⊗[k] K) Q₁] [IsScalarTower K (E ⊗[k] K) Q₁] [IsFractionRing (E ⊗[k] K) Q₁]
  [Algebra (F₁ ⊗[k] K) Q₂] [Algebra F₁ Q₂] [Algebra K Q₂]
  [IsScalarTower F₁ (F₁ ⊗[k] K) Q₂] [IsScalarTower K (F₁ ⊗[k] K) Q₂]
  [IsFractionRing (F₁ ⊗[k] K) Q₂]
  [Algebra (F₂ ⊗[k] K) Q₂'] [Algebra F₂ Q₂'] [Algebra K Q₂']
  [IsScalarTower F₂ (F₂ ⊗[k] K) Q₂'] [IsScalarTower K (F₂ ⊗[k] K) Q₂']
  [IsFractionRing (F₂ ⊗[k] K) Q₂']
  [Algebra Q₁ Q₂] [Algebra Q₁ Q₂'] [IsScalarTower K Q₁ Q₂] [IsScalarTower K Q₁ Q₂']

/-- For any {lean}`E`-algebra map {lean}`g : F₁ →ₐ[E] F₂`, the induced {lean}`K`-algebra map
{lean}`Q₂ →ₐ[K] Q₂'` on specified fraction fields automatically fixes the base fraction field
{lean}`Q₁`. -/
theorem fractionRingTensorMap_algebraMap_tower
    (hcomm₁ : ∀ e : E,
      algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F₁ Q₂ (algebraMap E F₁ e))
    (hcomm₂ : ∀ e : E,
      algebraMap Q₁ Q₂' (algebraMap E Q₁ e) = algebraMap F₂ Q₂' (algebraMap E F₂ e))
    (g : F₁ →ₐ[E] F₂) (q : Q₁) :
    (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₂ Q₂'
        (algebraMap Q₁ Q₂ q) =
      algebraMap Q₁ Q₂' q := by
  have hG :
      ((g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₂ Q₂').comp
        (IsScalarTower.toAlgHom K Q₁ Q₂) = IsScalarTower.toAlgHom K Q₁ Q₂' := by
    refine algHom_ext_of_isFractionRing_tensorProduct (k := k) (A := E) (K := K) (Q := Q₁)
      fun e ↦ ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hcomm₁ e, hcomm₂ e]
    rw [AlgHom.fractionRingTensorMap_algebraMap_left, AlgHom.restrictScalars_apply, g.commutes]
  exact congr($hG q)

include k K in
/-- An {lean}`E`-algebra map {lean}`g : F₁ →ₐ[E] F₂` induces a canonical {lean}`Q₁`-algebra map
{lean}`Q₂ →ₐ[Q₁] Q₂'` between specified fraction fields of $`F_1 \otimes_{k} K` and
$`F_2 \otimes_{k} K`, extending {lean}`g` on {lean}`F₁`. -/
noncomputable def fractionRingTowerAlgHom
    (hcomm₁ : ∀ e : E,
      algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F₁ Q₂ (algebraMap E F₁ e))
    (hcomm₂ : ∀ e : E,
      algebraMap Q₁ Q₂' (algebraMap E Q₁ e) = algebraMap F₂ Q₂' (algebraMap E F₂ e))
    (g : F₁ →ₐ[E] F₂) : Q₂ →ₐ[Q₁] Q₂' :=
  { ((g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₂
      Q₂').toRingHom with
    commutes' := fractionRingTensorMap_algebraMap_tower hcomm₁ hcomm₂ g }

/-- Underlying function of {name}`TauCeti.fractionRingTowerAlgHom`. -/
theorem coe_fractionRingTowerAlgHom
    (hcomm₁ : ∀ e : E,
      algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F₁ Q₂ (algebraMap E F₁ e))
    (hcomm₂ : ∀ e : E,
      algebraMap Q₁ Q₂' (algebraMap E Q₁ e) = algebraMap F₂ Q₂' (algebraMap E F₂ e))
    (g : F₁ →ₐ[E] F₂) :
    ⇑(fractionRingTowerAlgHom (k := k) (K := K) hcomm₁ hcomm₂ g) =
      (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₂ Q₂' := by
  ext
  rfl

/-- On {lean}`F₁`, {name}`TauCeti.fractionRingTowerAlgHom` agrees with {lean}`g`. -/
@[simp]
theorem fractionRingTowerAlgHom_algebraMap_left
    (hcomm₁ : ∀ e : E,
      algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F₁ Q₂ (algebraMap E F₁ e))
    (hcomm₂ : ∀ e : E,
      algebraMap Q₁ Q₂' (algebraMap E Q₁ e) = algebraMap F₂ Q₂' (algebraMap E F₂ e))
    (g : F₁ →ₐ[E] F₂) (f : F₁) :
    (fractionRingTowerAlgHom (k := k) (K := K) hcomm₁ hcomm₂ g) (algebraMap F₁ Q₂ f) =
      algebraMap F₂ Q₂' (g f) :=
  (g.restrictScalars k).fractionRingTensorMap_algebraMap_left
    (g.restrictScalars k).injective K Q₂ Q₂' f

/-- *Naturality of {name}`fractionFieldTowerTensorEquiv`.* Under the tensor presentations
{lean}`Q₁ ⊗[E] F₁ ≃ₐ[Q₁] Q₂` and {lean}`Q₁ ⊗[E] F₂ ≃ₐ[Q₁] Q₂'`, the map induced on fraction fields
by an {lean}`E`-algebra homomorphism {lean}`g : F₁ →ₐ[E] F₂` is $`id \otimes g`. -/
theorem fractionRingTensorMap_fractionFieldTowerTensorEquiv
    [Algebra k Q₂] [IsScalarTower k F₁ Q₂]
    [IsScalarTower k K Q₂] [Algebra k Q₂']
    [IsScalarTower k F₂ Q₂'] [IsScalarTower k K Q₂']
    [Algebra.IsAlgebraic E F₁] [Algebra.IsAlgebraic E F₂]
    (hcomm₁ : ∀ e : E,
      algebraMap Q₁ Q₂ (algebraMap E Q₁ e) = algebraMap F₁ Q₂ (algebraMap E F₁ e))
    (hcomm₂ : ∀ e : E,
      algebraMap Q₁ Q₂' (algebraMap E Q₁ e) = algebraMap F₂ Q₂' (algebraMap E F₂ e))
    (g : F₁ →ₐ[E] F₂) (x : Q₁ ⊗[E] F₁) :
    (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₂ Q₂'
        ((fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm₁) x) =
      (fractionFieldTowerTensorEquiv (k := k) (K := K) hcomm₂)
        (Algebra.TensorProduct.map (AlgHom.id Q₁ Q₁) g x) := by
  induction x with
  | tmul q f =>
    rw [fractionFieldTowerTensorEquiv_tmul, map_mul,
      fractionRingTensorMap_algebraMap_tower hcomm₁ hcomm₂ g q,
      (g.restrictScalars k).fractionRingTensorMap_algebraMap_left
        (g.restrictScalars k).injective K Q₂ Q₂' f]
    simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

end Morphism

end FractionFieldTower

section RatFunc

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

section Compositum

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F']
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F']
  [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]

/-- *The tensor presentation over the extended rational function field.* If $`F' = F \cdot K`
linearly disjointly over {lean}`k`, $`F / \operatorname{RatFunc}(k)` is algebraic, and the rational
variable $`X` maps compatibly along {lean}`RatFunc k → RatFunc K` and $`F \to F'`, multiplication
gives an algebra isomorphism {lean}`RatFunc K ⊗[RatFunc k] F ≃ₐ[RatFunc K] F'`. The constant
extension $`K/k` may be transcendental, and $`F / \operatorname{RatFunc}(k)` need not be separable
or finite. This is {name}`TauCeti.constantExtensionTowerTensorEquiv` for
$`E = \operatorname{RatFunc}(k)` and $`E' = \operatorname{RatFunc}(K)`. -/
noncomputable def constantExtensionRatFuncTensorEquiv
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X)
    [Algebra.IsAlgebraic (RatFunc k) F] :
    RatFunc K ⊗[RatFunc k] F ≃ₐ[RatFunc K] F' :=
  constantExtensionTowerTensorEquiv H h (constantCompositum_ratFunc_eq_top hX)
    (algebraMap_ratFunc_apply_eq hX hXF)

/-- On pure tensors, {name}`constantExtensionRatFuncTensorEquiv` multiplies the {lean}`RatFunc K`
scalar and the image of {lean}`F` in {lean}`F'`. -/
@[simp]
theorem constantExtensionRatFuncTensorEquiv_tmul
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X)
    [Algebra.IsAlgebraic (RatFunc k) F] (r : RatFunc K) (f : F) :
    constantExtensionRatFuncTensorEquiv H h hX hXF (r ⊗ₜ[RatFunc k] f) =
      algebraMap (RatFunc K) F' r * algebraMap F F' f :=
  constantExtensionTowerTensorEquiv_tmul _ _ _ _ r f

/-- The inverse of {name}`constantExtensionRatFuncTensorEquiv` sends a product of the two images to
a pure tensor. -/
@[simp]
theorem constantExtensionRatFuncTensorEquiv_symm_mul
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X)
    [Algebra.IsAlgebraic (RatFunc k) F] (r : RatFunc K) (f : F) :
    (constantExtensionRatFuncTensorEquiv H h hX hXF).symm
        (algebraMap (RatFunc K) F' r * algebraMap F F' f) =
      r ⊗ₜ[RatFunc k] f :=
  constantExtensionTowerTensorEquiv_symm_mul _ _ _ _ r f

/-- The inverse of {name}`constantExtensionRatFuncTensorEquiv` embeds {lean}`K` into the left
factor. -/
@[simp]
theorem constantExtensionRatFuncTensorEquiv_symm_algebraMap_left
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X)
    [Algebra.IsAlgebraic (RatFunc k) F] (c : K) :
    (constantExtensionRatFuncTensorEquiv H h hX hXF).symm (algebraMap K F' c) =
      algebraMap K (RatFunc K) c ⊗ₜ[RatFunc k] 1 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) F']
  exact constantExtensionTowerTensorEquiv_symm_algebraMap_left _ _ _ _ _

/-- The inverse of {name}`constantExtensionRatFuncTensorEquiv` embeds {lean}`F` into the right
factor. -/
@[simp]
theorem constantExtensionRatFuncTensorEquiv_symm_algebraMap_right
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F K F' = ⊤)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X)
    [Algebra.IsAlgebraic (RatFunc k) F] (f : F) :
    (constantExtensionRatFuncTensorEquiv H h hX hXF).symm (algebraMap F F' f) =
      1 ⊗ₜ[RatFunc k] f :=
  constantExtensionTowerTensorEquiv_symm_algebraMap_right _ _ _ _ f

/-- In any linearly disjoint ambient extension {lean}`F'` where {name}`RatFunc.X` maps compatibly,
the parameter tensor product {lean}`RatFunc K ⊗[RatFunc k] F` embeds into {lean}`F'` and is
therefore a domain. No algebraicity of $`F / \operatorname{RatFunc}(k)` is needed. -/
theorem isDomain_ratFunc_tensorProduct_of_linearDisjoint
    (H : (IsScalarTower.toAlgHom k K F').fieldRange.LinearDisjoint F)
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hXF : algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) F' RatFunc.X) :
    IsDomain (RatFunc K ⊗[RatFunc k] F) := by
  let _ : Algebra (RatFunc k) F' :=
    ((algebraMap (RatFunc K) F').comp (algebraMap (RatFunc k) (RatFunc K))).toAlgebra
  have _ : IsScalarTower (RatFunc k) (RatFunc K) F' := IsScalarTower.of_algebraMap_eq' rfl
  let φ : F →ₐ[RatFunc k] F' :=
    { toRingHom := algebraMap F F'
      commutes' := fun r ↦ (algebraMap_ratFunc_apply_eq hX hXF r).symm }
  let b := Module.Basis.ofVectorSpace (RatFunc k) F
  have hli := H.linearIndependent_ratFunc_algebraMap_comp hXF b.linearIndependent
  have hlin : (AlgHom.liftEquiv (RatFunc k) (RatFunc K) F F' φ).toLinearMap =
      φ.toLinearMap.liftBaseChange (RatFunc K) := by
    ext f
    simp [AlgHom.liftEquiv_tmul]
  have hinj : Function.Injective (AlgHom.liftEquiv (RatFunc k) (RatFunc K) F F' φ) := by
    rw [← AlgHom.coe_toLinearMap, hlin, LinearMap.liftBaseChange_injective_iff _ b]
    simpa [φ] using hli
  exact hinj.isDomain (AlgHom.liftEquiv (RatFunc k) (RatFunc K) F F' φ)

end Compositum

section Presentation

variable {k K F Q : Type*} [Field k] [Field K] [Field F] [Field Q]
  [Algebra k K] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra.IsAlgebraic (RatFunc k) F]
  [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]
  [Algebra (F ⊗[k] K) Q] [Algebra k Q] [Algebra F Q] [Algebra K Q]
  [IsScalarTower F (F ⊗[k] K) Q] [IsScalarTower K (F ⊗[k] K) Q]
  [IsScalarTower k F Q] [IsScalarTower k K Q] [IsFractionRing (F ⊗[k] K) Q]
  [Algebra (RatFunc K) Q] [IsScalarTower K (RatFunc K) Q]

/-- Transport a {lean}`RatFunc k`-basis of an algebraic extension $`F / \operatorname{RatFunc}(k)`
to a {lean}`RatFunc K`-basis of any specified fraction field {lean}`Q` of $`F \otimes_{k} K`. -/
noncomputable def ratFuncFractionFieldBasis
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    {ι : Type*} (b : Module.Basis ι (RatFunc k) F) : Module.Basis ι (RatFunc K) Q :=
  constantExtensionTowerBasis (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K))
    (constantCompositum_ratFunc_eq_top hX)
    (algebraMap_ratFunc_apply_eq hX hX') b

/-- {name}`TauCeti.ratFuncFractionFieldBasis` sends {lean}`i` to {lean}`algebraMap F Q (b i)`. -/
@[simp]
theorem ratFuncFractionFieldBasis_apply
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    {ι : Type*} (b : Module.Basis ι (RatFunc k) F) (i : ι) :
    ratFuncFractionFieldBasis hX hX' b i = algebraMap F Q (b i) :=
  constantExtensionTowerBasis_apply _ _ _ _ b i

/-- *Tensor presentation of a fraction field over {lean}`RatFunc K`.* If {lean}`F` is algebraic over
{lean}`RatFunc k` and {lean}`Q` is a specified fraction field of $`F \otimes_{k} K` on which the
variables of {lean}`RatFunc k` and {lean}`RatFunc K` act compatibly, multiplication gives an
isomorphism {lean}`RatFunc K ⊗[RatFunc k] F ≃ₐ[RatFunc K] Q` (and hence
{lean}`RatFunc K ⊗[RatFunc k] F ≃ₐ[K] Q` via {name}`AlgEquiv.restrictScalars` {lean}`K`). -/
noncomputable def ratFuncFractionFieldTensorEquiv
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X) :
    RatFunc K ⊗[RatFunc k] F ≃ₐ[RatFunc K] Q :=
  constantExtensionTowerTensorEquiv (linearDisjoint_of_isFractionRing_tensorProduct (k := k))
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k) (K := K))
    (constantCompositum_ratFunc_eq_top hX)
    (algebraMap_ratFunc_apply_eq hX hX')

/-- On pure tensors {name}`ratFuncFractionFieldTensorEquiv` multiplies the two images in {lean}`Q`.
-/
@[simp]
theorem ratFuncFractionFieldTensorEquiv_tmul
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    (a : RatFunc K) (f : F) :
    ratFuncFractionFieldTensorEquiv hX hX' (a ⊗ₜ[RatFunc k] f) =
      algebraMap (RatFunc K) Q a * algebraMap F Q f :=
  constantExtensionTowerTensorEquiv_tmul _ _ _ _ a f

/-- The inverse of {name}`ratFuncFractionFieldTensorEquiv` sends a product of images to a pure
tensor. -/
@[simp]
theorem ratFuncFractionFieldTensorEquiv_symm_mul
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    (a : RatFunc K) (f : F) :
    (ratFuncFractionFieldTensorEquiv hX hX').symm (algebraMap (RatFunc K) Q a * algebraMap F Q f) =
      a ⊗ₜ[RatFunc k] f :=
  constantExtensionTowerTensorEquiv_symm_mul _ _ _ _ a f

/-- On {lean}`RatFunc K`, {lean}`(ratFuncFractionFieldTensorEquiv hX hX').symm` sends {lean}`a` to
$`a \otimes 1`. -/
theorem ratFuncFractionFieldTensorEquiv_symm_algebraMap_left
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    (a : RatFunc K) :
    (ratFuncFractionFieldTensorEquiv hX hX').symm (algebraMap (RatFunc K) Q a) =
      a ⊗ₜ[RatFunc k] 1 :=
  constantExtensionTowerTensorEquiv_symm_algebraMap_left _ _ _ _ a

/-- On {lean}`F`, {lean}`(ratFuncFractionFieldTensorEquiv hX hX').symm` sends {lean}`f` to
$`1 \otimes f`.
-/
@[simp]
theorem ratFuncFractionFieldTensorEquiv_symm_algebraMap_right
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    (f : F) :
    (ratFuncFractionFieldTensorEquiv hX hX').symm (algebraMap F Q f) = 1 ⊗ₜ[RatFunc k] f :=
  constantExtensionTowerTensorEquiv_symm_algebraMap_right _ _ _ _ f

/-- The inverse of {name}`ratFuncFractionFieldTensorEquiv` carries the image in {lean}`Q` of a pure
tensor {lean}`f ⊗ₜ[k] c` of $`F \otimes_{k} K` to $`c \otimes f` in
{lean}`RatFunc K ⊗[RatFunc k] F`. -/
@[simp]
theorem ratFuncFractionFieldTensorEquiv_symm_algebraMap_tensorProduct_tmul
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX' : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X)
    (f : F) (c : K) :
    (ratFuncFractionFieldTensorEquiv hX hX').symm (algebraMap (F ⊗[k] K) Q (f ⊗ₜ[k] c)) =
      algebraMap K (RatFunc K) c ⊗ₜ[RatFunc k] f := by
  apply (ratFuncFractionFieldTensorEquiv hX hX').injective
  have hfc : (f ⊗ₜ[k] c : F ⊗[k] K) =
      algebraMap K (F ⊗[k] K) c * algebraMap F (F ⊗[k] K) f := by
    simp [Algebra.TensorProduct.right_algebraMap_apply]
  rw [AlgEquiv.apply_symm_apply, ratFuncFractionFieldTensorEquiv_tmul,
    ← IsScalarTower.algebraMap_apply K (RatFunc K) Q, hfc, map_mul,
    ← IsScalarTower.algebraMap_apply K (F ⊗[k] K) Q,
    ← IsScalarTower.algebraMap_apply F (F ⊗[k] K) Q]

end Presentation

section FieldCriterion

-- Low priority, so that the general multiplication structure is only used where no canonical
-- algebra structure exists (here `RatFunc K` over `RatFunc k ⊗[k] K`), not on `FractionRing`.
attribute [local instance low] compositumTensorProductAlgebra
  isScalarTower_left_compositumTensorProductAlgebra
  isScalarTower_right_compositumTensorProductAlgebra

variable {k K F : Type*} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra.IsAlgebraic (RatFunc k) F]
  [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]

/-- *If $`F \otimes_{k} K` is a domain and {lean}`F` is algebraic over {lean}`RatFunc k`, then
{lean}`RatFunc K ⊗[RatFunc k] F` is a field*, even when $`K/k` is transcendental. -/
theorem isField_ratFunc_tensorProduct [IsDomain (F ⊗[k] K)]
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X) :
    IsField (RatFunc K ⊗[RatFunc k] F) := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  exact isField_tensorProduct_of_isFractionRing_tensorProduct (k := k) (K := K) F (RatFunc K)

/-- *{lean}`RatFunc K ⊗[RatFunc k] F` is itself a fraction ring of $`F \otimes_{k} K`* along any
compatible $`F \otimes_{k} K`-algebra map sending $`f \otimes c` to
$`\operatorname{algebraMap}_{K, \operatorname{RatFunc}(K)}(c) \otimes f`. -/
theorem isFractionRing_ratFunc_tensorProduct_tensorProduct [IsDomain (F ⊗[k] K)]
    [Algebra (F ⊗[k] K) (RatFunc K ⊗[RatFunc k] F)]
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hmap : ∀ (f : F) (c : K),
      algebraMap (F ⊗[k] K) (RatFunc K ⊗[RatFunc k] F) (f ⊗ₜ[k] c) =
        algebraMap K (RatFunc K) c ⊗ₜ[RatFunc k] f) :
    IsFractionRing (F ⊗[k] K) (RatFunc K ⊗[RatFunc k] F) := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  let _ := towerFractionRingAlgebra (k := k) (K := K) (E := RatFunc k) F (RatFunc K)
  have := isScalarTower_towerFractionRingAlgebra (k := k) (K := K) (E := RatFunc k) F (RatFunc K)
  exact _root_.IsFractionRing.of_algEquiv <|
    AlgEquiv.ofCommutes
      (e := (fractionFieldTowerTensorEquiv (k := k) (K := K) (Q₂ := FractionRing (F ⊗[k] K))
        (algebraMap_towerFractionRingAlgebra_comm
          (k := k) (K := K) (E := RatFunc k) F (RatFunc K))).symm.toRingEquiv) fun x ↦ by
        rw [AlgEquiv.coe_toRingEquiv]
        induction x with
        | tmul f c =>
          simp [hmap, algebraMap_tensorProduct_tmul,
            IsScalarTower.algebraMap_apply K (RatFunc K) (FractionRing (F ⊗[k] K))]
        | add x y hx hy =>
          rw [map_add, map_add, map_add, hx, hy]

end FieldCriterion

section IsDomain

variable {k K F : Type*} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]

/-- *The parameter tensor product {lean}`RatFunc K ⊗[RatFunc k] F` is an integral domain* whenever
$`F \otimes_{k} K` is an integral domain and {name}`RatFunc.X` maps to {name}`RatFunc.X`, with no
algebraicity hypothesis on $`F / \operatorname{RatFunc}(k)` (compare
{name}`TauCeti.isField_ratFunc_tensorProduct`).
-/
theorem isDomain_ratFunc_tensorProduct_of_isDomain_tensorProduct [IsDomain (F ⊗[k] K)]
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X) :
    IsDomain (RatFunc K ⊗[RatFunc k] F) := by
  let Q := FractionRing (F ⊗[k] K)
  have hx : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  have hxQ : Transcendental K (algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X)) :=
    transcendental_algebraMap_of_isFractionRing_tensorProduct hx
  let _ : Algebra (RatFunc K) Q := ratFuncAlgebraOfTranscendental hxQ
  have _ : IsScalarTower K (RatFunc K) Q := isScalarTower_ratFuncAlgebraOfTranscendental hxQ
  have hXF : algebraMap F Q (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap (RatFunc K) Q RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hxQ).symm
  exact isDomain_ratFunc_tensorProduct_of_linearDisjoint (F' := Q)
    (linearDisjoint_of_isFractionRing_tensorProduct (k := k)) hX hXF

end IsDomain

section Morphism

-- Low priority, so that the general multiplication structure is only used where no canonical
-- algebra structure exists (here `RatFunc K` over `RatFunc k ⊗[k] K`), not on `FractionRing`.
attribute [local instance low] compositumTensorProductAlgebra
  isScalarTower_left_compositumTensorProductAlgebra
  isScalarTower_right_compositumTensorProductAlgebra

variable {k K F₁ F₂ Q₁ Q₂ : Type*}
  [Field k] [Field K] [Field F₁] [Field F₂] [Field Q₁] [Field Q₂]
  [Algebra k K] [Algebra k F₁] [Algebra k F₂]
  [Algebra (RatFunc k) F₁] [Algebra (RatFunc k) F₂]
  [IsScalarTower k (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₂]
  [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]
  [Algebra (F₁ ⊗[k] K) Q₁] [Algebra k Q₁] [Algebra F₁ Q₁] [Algebra K Q₁]
  [IsScalarTower F₁ (F₁ ⊗[k] K) Q₁]
  [IsScalarTower K (F₁ ⊗[k] K) Q₁] [IsScalarTower k F₁ Q₁] [IsScalarTower k K Q₁]
  [IsFractionRing (F₁ ⊗[k] K) Q₁]
  [Algebra (F₂ ⊗[k] K) Q₂] [Algebra k Q₂] [Algebra F₂ Q₂] [Algebra K Q₂]
  [IsScalarTower F₂ (F₂ ⊗[k] K) Q₂]
  [IsScalarTower K (F₂ ⊗[k] K) Q₂] [IsScalarTower k F₂ Q₂] [IsScalarTower k K Q₂]
  [IsFractionRing (F₂ ⊗[k] K) Q₂]
  [Algebra (RatFunc K) Q₁] [Algebra (RatFunc K) Q₂]
  [IsScalarTower K (RatFunc K) Q₁] [IsScalarTower K (RatFunc K) Q₂]

/-- For a {lean}`RatFunc k`-algebra map {lean}`g : F₁ →ₐ[RatFunc k] F₂`, the induced
{lean}`K`-algebra map {lean}`Q₁ →ₐ[K] Q₂` on specified fraction fields automatically fixes
{lean}`RatFunc K`. -/
theorem fractionRingTensorMap_algebraMap_ratFunc
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX₁ : algebraMap F₁ Q₁ (algebraMap (RatFunc k) F₁ RatFunc.X) =
      algebraMap (RatFunc K) Q₁ RatFunc.X)
    (hX₂ : algebraMap F₂ Q₂ (algebraMap (RatFunc k) F₂ RatFunc.X) =
      algebraMap (RatFunc K) Q₂ RatFunc.X)
    (g : F₁ →ₐ[RatFunc k] F₂) (a : RatFunc K) :
    (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₁ Q₂
        (algebraMap (RatFunc K) Q₁ a) =
      algebraMap (RatFunc K) Q₂ a := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  exact fractionRingTensorMap_algebraMap_tower
    (algebraMap_ratFunc_apply_eq hX hX₁) (algebraMap_ratFunc_apply_eq hX hX₂) g a

/-- Canonical {lean}`RatFunc K`-algebra map {lean}`Q₁ →ₐ[RatFunc K] Q₂` induced on specified
fraction fields by a {lean}`RatFunc k`-algebra homomorphism {lean}`g : F₁ →ₐ[RatFunc k] F₂`. -/
noncomputable def ratFuncFractionRingAlgHom
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX₁ : algebraMap F₁ Q₁ (algebraMap (RatFunc k) F₁ RatFunc.X) =
      algebraMap (RatFunc K) Q₁ RatFunc.X)
    (hX₂ : algebraMap F₂ Q₂ (algebraMap (RatFunc k) F₂ RatFunc.X) =
      algebraMap (RatFunc K) Q₂ RatFunc.X)
    (g : F₁ →ₐ[RatFunc k] F₂) : Q₁ →ₐ[RatFunc K] Q₂ :=
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  fractionRingTowerAlgHom (k := k) (K := K)
    (algebraMap_ratFunc_apply_eq hX hX₁) (algebraMap_ratFunc_apply_eq hX hX₂) g

/-- Underlying function of {name}`TauCeti.ratFuncFractionRingAlgHom`. -/
theorem coe_ratFuncFractionRingAlgHom
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX₁ : algebraMap F₁ Q₁ (algebraMap (RatFunc k) F₁ RatFunc.X) =
      algebraMap (RatFunc K) Q₁ RatFunc.X)
    (hX₂ : algebraMap F₂ Q₂ (algebraMap (RatFunc k) F₂ RatFunc.X) =
      algebraMap (RatFunc K) Q₂ RatFunc.X)
    (g : F₁ →ₐ[RatFunc k] F₂) :
    ⇑(ratFuncFractionRingAlgHom hX hX₁ hX₂ g) =
      (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₁ Q₂ := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  exact coe_fractionRingTowerAlgHom (k := k) (K := K)
    (algebraMap_ratFunc_apply_eq hX hX₁) (algebraMap_ratFunc_apply_eq hX hX₂) g

/-- On {lean}`F₁`, {name}`TauCeti.ratFuncFractionRingAlgHom` agrees with {lean}`g`. -/
@[simp]
theorem ratFuncFractionRingAlgHom_algebraMap_left
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX₁ : algebraMap F₁ Q₁ (algebraMap (RatFunc k) F₁ RatFunc.X) =
      algebraMap (RatFunc K) Q₁ RatFunc.X)
    (hX₂ : algebraMap F₂ Q₂ (algebraMap (RatFunc k) F₂ RatFunc.X) =
      algebraMap (RatFunc K) Q₂ RatFunc.X)
    (g : F₁ →ₐ[RatFunc k] F₂) (f : F₁) :
    ratFuncFractionRingAlgHom hX hX₁ hX₂ g (algebraMap F₁ Q₁ f) = algebraMap F₂ Q₂ (g f) := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  exact fractionRingTowerAlgHom_algebraMap_left (k := k) (K := K)
    (algebraMap_ratFunc_apply_eq hX hX₁) (algebraMap_ratFunc_apply_eq hX hX₂) g f

/-- *Naturality of {name}`ratFuncFractionFieldTensorEquiv`.* Under the tensor presentations
{lean}`RatFunc K ⊗[RatFunc k] F₁ ≃ₐ[RatFunc K] Q₁` and
{lean}`RatFunc K ⊗[RatFunc k] F₂ ≃ₐ[RatFunc K] Q₂`, the map induced on fraction fields by
{lean}`g : F₁ →ₐ[RatFunc k] F₂` is $`id \otimes g`. -/
theorem fractionRingTensorMap_ratFuncFractionFieldTensorEquiv
    [Algebra.IsAlgebraic (RatFunc k) F₁] [Algebra.IsAlgebraic (RatFunc k) F₂]
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hX₁ : algebraMap F₁ Q₁ (algebraMap (RatFunc k) F₁ RatFunc.X) =
      algebraMap (RatFunc K) Q₁ RatFunc.X)
    (hX₂ : algebraMap F₂ Q₂ (algebraMap (RatFunc k) F₂ RatFunc.X) =
      algebraMap (RatFunc K) Q₂ RatFunc.X)
    (g : F₁ →ₐ[RatFunc k] F₂) (x : RatFunc K ⊗[RatFunc k] F₁) :
    (g.restrictScalars k).fractionRingTensorMap (g.restrictScalars k).injective K Q₁ Q₂
        (ratFuncFractionFieldTensorEquiv hX hX₁ x) =
      ratFuncFractionFieldTensorEquiv hX hX₂
        (Algebra.TensorProduct.map (AlgHom.id (RatFunc K) (RatFunc K)) g x) := by
  have := isFractionRing_ratFunc_compositumTensorProductAlgebra hX
  -- Both `ratFuncFractionFieldTensorEquiv` and `fractionFieldTowerTensorEquiv` unfold to
  -- `constantExtensionTowerTensorEquiv`, which is proof-irrelevant in the `Prop` argument `hE'`.
  exact fractionRingTensorMap_fractionFieldTowerTensorEquiv
    (algebraMap_ratFunc_apply_eq hX hX₁) (algebraMap_ratFunc_apply_eq hX hX₂) g x

end Morphism

end RatFunc

end TauCeti
