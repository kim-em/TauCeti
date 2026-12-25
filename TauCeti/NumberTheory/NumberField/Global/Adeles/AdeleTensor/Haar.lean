/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar

import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.NumberField.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# The self-dual measure on an adelic vector space

Let $`K` be a number field with adele ring $`\mathbb{A}` and let $`V` be a finite-dimensional
$`K`-vector space, with $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` carrying its module topology
over $`\mathbb{A}`. A basis $`b` of $`V` identifies $`V_{\mathbb{A}}` with $`\mathbb{A}^{\iota}`
coordinatewise ({name}`TauCeti.ModuleTopology.equivFunHomeomorph` applied to the base change
{name}`Module.Basis.baseChange` of $`b` to 𝔸), and so transports the product of the self-dual
measures $`\operatorname{adeleSelfDualHaar}(K)` of the coordinates to a Haar measure on
$`V_{\mathbb{A}}`. This file shows that the result does not depend on $`b`, and calls it the
*self-dual measure*
{forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleTensorSelfDualHaar K V` of
$`V_{\mathbb{A}}`: the same coordinates identify the transform for
$`\psi (B_{\mathbb{A}} (\cdot, \cdot))` with the self-dual transform of $`\mathbb{A}` in each
coordinate, for every nondegenerate bilinear form $`B` on $`V`
({module -checked}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.Basic`). The
measure is defined without reference to $`B`, and Fourier inversion holds for it, for every
nondegenerate $`B`, on the Schwartz–Bruhat space
({module -checked}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat`).

The independence of $`b` comes from the covolume. For a basis $`b`, the set
{forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleTensorFundamentalDomain b` of
$`x \in V_{\mathbb{A}}` whose coordinates lie in the fundamental domain {forward_lean}`F × Ô`
of $`K` in $`\mathbb{A}`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleFundamentalDomain`) is a fundamental domain
of $`V`, embedded as $`v \mapsto 1 \otimes v`, in $`V_{\mathbb{A}}`. Its mass for the measure
transported by $`b` is $`1^{\dim V} = 1`, by
{name (full := TauCeti.GlobalNumberFields.adeleSelfDualHaar_adeleFundamentalDomain)}`adeleSelfDualHaar_adeleFundamentalDomain`.
All measurable fundamental domains of $`V` have the same mass for an additive Haar measure, and two
additive Haar measures agreeing on one of them are equal, so the measures transported by all bases
coincide. Equivalently, the change of basis matrix $`P \in \operatorname{GL}_n(K)` preserves the
product measure on $`\mathbb{A}^n` because $`|\det P|_{\mathbb{A}} = 1` by the product formula; the
covolume argument avoids computing the determinant.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adeleTensorPrincipalSubgroup`: $`V` as the subgroup
  $`1 \otimes V` of $`V_{\mathbb{A}}`.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorFundamentalDomain`: the fundamental domain
  $`(F \times \hat{O})^{\iota}` of $`V` in $`V_{\mathbb{A}}` in the coordinates of a basis.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorSelfDualHaar`: the self-dual measure on
  $`V_{\mathbb{A}}`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.isAddFundamentalDomain_adeleTensorFundamentalDomain`: it is a
  fundamental domain, for every measure.
* {forward}`TauCeti.GlobalNumberFields.adeleTensorSelfDualHaar_adeleTensorFundamentalDomain`,
  {forward}`MeasureTheory.IsAddFundamentalDomain.adeleTensorSelfDualHaar_eq_one`:
  *$`V_{\mathbb{A}} / V` has volume one* for the self-dual measure.
* {forward}`TauCeti.GlobalNumberFields.eq_adeleTensorSelfDualHaar_iff`: the self-dual measure is the
  only additive Haar measure on $`V_{\mathbb{A}}` for which $`V_{\mathbb{A}} / V` has volume one.
* {forward}`TauCeti.GlobalNumberFields.map_equivFun_symm_pi_adeleSelfDualHaar`: for every basis of
  $`V`, the self-dual measure is the product of the coordinate measures
  $`\operatorname{adeleSelfDualHaar}(K)`
  ({forward}`TauCeti.GlobalNumberFields.measurePreserving_equivFunHomeomorph_baseChange`).
* {forward}`TauCeti.GlobalNumberFields.map_baseChange_adeleTensorSelfDualHaar`: a $`K`-linear
  isomorphism $`V \simeq W` carries the self-dual measure of $`V_{\mathbb{A}}` to that of
  $`W_{\mathbb{A}}`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1, Theorem 4.1.4 and its Corollary.
* A. Weil, _Basic Number Theory_, Chapter VII, §2, Proposition 7.
-/

public section

noncomputable section

open Function Module NumberField MeasureTheory Measure
open scoped NumberField.AdeleRing TensorProduct ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (V : Type*) [AddCommGroup V] [Module K V]

/-- {lean}`V`, embedded in $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` as $`v \mapsto 1 \otimes v`,
as an additive subgroup. For $`V = K` this is the analogue of {name}`AdeleRing.principalSubgroup`.
-/
def adeleTensorPrincipalSubgroup : AddSubgroup (𝔸[K] ⊗[K] V) :=
  (TensorProduct.mk K 𝔸[K] V 1).toAddMonoidHom.range

variable {K V} in
@[simp]
theorem mem_adeleTensorPrincipalSubgroup {x : 𝔸[K] ⊗[K] V} :
    x ∈ adeleTensorPrincipalSubgroup K V ↔ ∃ w : V, (1 : 𝔸[K]) ⊗ₜ[K] w = x :=
  Iff.rfl

instance countable_adeleTensorPrincipalSubgroup [FiniteDimensional K V] :
    Countable (adeleTensorPrincipalSubgroup K V) :=
  have : Countable V := Countable.of_moduleFinite (R := K)
  (Set.countable_range _).to_subtype

variable {K V}

/-- *A fundamental domain of {lean}`V` in $`V_{\mathbb{A}}`*: the adelic vectors whose coordinates
in the basis {lean}`b.baseChange 𝔸[K]` (with vectors $`1 \otimes b i`) all lie in the fundamental
domain {forward_lean}`F × Ô` of {lean}`K` in $`\mathbb{A}` ({name}`adeleFundamentalDomain`). -/
def adeleTensorFundamentalDomain {ι : Type*} [Finite ι] (b : Basis ι K V) : Set (𝔸[K] ⊗[K] V) :=
  (b.baseChange 𝔸[K]).equivFun ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain K

/-- Membership in {lean}`adeleTensorFundamentalDomain b`: every coordinate in
{lean}`b.baseChange 𝔸[K]` lies in {lean}`adeleFundamentalDomain K`. -/
@[simp]
theorem mem_adeleTensorFundamentalDomain {ι : Type*} [Finite ι] {b : Basis ι K V}
    {x : 𝔸[K] ⊗[K] V} :
    x ∈ adeleTensorFundamentalDomain b ↔
      ∀ i, (b.baseChange 𝔸[K]).equivFun x i ∈ adeleFundamentalDomain K := by
  simp [adeleTensorFundamentalDomain]

/-- Every adelic vector has exactly one translate by an element of {lean}`V` in
{lean}`adeleTensorFundamentalDomain b`. -/
theorem existsUnique_sub_one_tmul_mem_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) (x : 𝔸[K] ⊗[K] V) :
    ∃! w : V, x - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ adeleTensorFundamentalDomain b := by
  have key (w : V) : x - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ adeleTensorFundamentalDomain b ↔
      (fun i ↦ (b.baseChange 𝔸[K]).equivFun x i - algebraMap K 𝔸[K] (b.equivFun w i)) ∈
        Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
    simp only [mem_adeleTensorFundamentalDomain, Set.mem_pi, Set.mem_univ, true_implies, map_sub,
      Pi.sub_apply, Basis.baseChange_equivFun_one_tmul]
  obtain ⟨c, hc, hcu⟩ :=
    existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain K ((b.baseChange 𝔸[K]).equivFun x)
  refine ⟨b.equivFun.symm c, (key _).2 (by simpa only [LinearEquiv.apply_symm_apply] using hc),
    fun w hw ↦ ?_⟩
  rw [← hcu _ ((key w).1 hw), LinearEquiv.symm_apply_apply]

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- {lean}`adeleTensorFundamentalDomain b` is measurable. -/
theorem measurableSet_adeleTensorFundamentalDomain {ι : Type*} [Finite ι] (b : Basis ι K V) :
    MeasurableSet (adeleTensorFundamentalDomain b) :=
  (TauCeti.ModuleTopology.continuous_equivFun _).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain K)

variable (V) in
/-- *$`(F \times \hat{O})^{\iota}` is a fundamental domain of {lean}`V` in $`V_{\mathbb{A}}`*, in
the coordinates of any basis of {lean}`V` and for every measure on $`V_{\mathbb{A}}`. -/
theorem isAddFundamentalDomain_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) (μ : Measure (𝔸[K] ⊗[K] V)) :
    IsAddFundamentalDomain (adeleTensorPrincipalSubgroup K V) (adeleTensorFundamentalDomain b)
      μ :=
  .of_existsUnique_sub (TensorProduct.mk K 𝔸[K] V 1) (fun _ ↦ Iff.rfl)
    (measurableSet_adeleTensorFundamentalDomain b).nullMeasurableSet
    (existsUnique_sub_one_tmul_mem_adeleTensorFundamentalDomain b)

/-- The product of the self-dual measures of the coordinates, transported to $`V_{\mathbb{A}}` by a
basis. -/
private def basisHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) : Measure (𝔸[K] ⊗[K] V) :=
  (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).map (b.baseChange 𝔸[K]).equivFun.symm

private instance isAddHaarMeasure_basisHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    (basisHaar b).IsAddHaarMeasure :=
  AddEquiv.isAddHaarMeasure_map _ (b.baseChange 𝔸[K]).equivFun.symm.toAddEquiv
    (TauCeti.ModuleTopology.continuous_equivFun_symm (b.baseChange 𝔸[K]))
    (TauCeti.ModuleTopology.continuous_equivFun (b.baseChange 𝔸[K]))

private theorem basisHaar_adeleTensorFundamentalDomain {ι : Type*} [Fintype ι]
    (b : Basis ι K V) : basisHaar b (adeleTensorFundamentalDomain b) = 1 := by
  have h : (b.baseChange 𝔸[K]).equivFun.symm ⁻¹' adeleTensorFundamentalDomain b =
      Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
    ext; simp [Set.mem_pi]
  rw [basisHaar, map_apply (TauCeti.ModuleTopology.continuous_equivFun_symm _).measurable
    (measurableSet_adeleTensorFundamentalDomain b), h, Measure.pi_pi]
  simp

variable [FiniteDimensional K V]

variable (K V) in
/-- *The self-dual measure on $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`*: the product of the
self-dual measures {lean}`adeleSelfDualHaar K` in the coordinates of a basis of {lean}`V`. It does
not depend on the basis ({forward}`map_equivFun_symm_pi_adeleSelfDualHaar`) and is the additive Haar
measure for which $`V_{\mathbb{A}} / V` has volume one ({forward}`eq_adeleTensorSelfDualHaar_iff`).
-/
def adeleTensorSelfDualHaar : Measure (𝔸[K] ⊗[K] V) :=
  basisHaar (Module.finBasis K V)

instance isAddHaarMeasure_adeleTensorSelfDualHaar :
    (adeleTensorSelfDualHaar K V).IsAddHaarMeasure :=
  isAddHaarMeasure_basisHaar _

/-- *$`V_{\mathbb{A}} / V` has volume one for the self-dual measure*: every null-measurable
fundamental domain of {lean}`V` acting on $`V_{\mathbb{A}}` by translation has self-dual measure
one. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleTensorSelfDualHaar_eq_one
    {s : Set (𝔸[K] ⊗[K] V)}
    (hs : IsAddFundamentalDomain (adeleTensorPrincipalSubgroup K V) s
      (adeleTensorSelfDualHaar K V)) :
    adeleTensorSelfDualHaar K V s = 1 :=
  (hs.measure_eq (isAddFundamentalDomain_adeleTensorFundamentalDomain V _ _)).trans
    (basisHaar_adeleTensorFundamentalDomain _)

/-- $`V_{\mathbb{A}} / V` has volume one for the self-dual measure, in the coordinates of any basis.
-/
@[simp]
theorem adeleTensorSelfDualHaar_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) : adeleTensorSelfDualHaar K V (adeleTensorFundamentalDomain b) = 1 :=
  (isAddFundamentalDomain_adeleTensorFundamentalDomain V b _).adeleTensorSelfDualHaar_eq_one

/-- *The self-dual measure is characterized by covolume one*: an additive Haar measure {lean}`μ` on
$`V_{\mathbb{A}}` is the self-dual measure exactly when the fundamental domain
$`(F \times \hat{O})^{\iota}` of {lean}`V` in the coordinates of a basis {lean}`b` has {lean}`μ`
mass one. -/
theorem eq_adeleTensorSelfDualHaar_iff {ι : Type*} [Finite ι] (b : Basis ι K V)
    (μ : Measure (𝔸[K] ⊗[K] V)) [μ.IsAddHaarMeasure] :
    μ = adeleTensorSelfDualHaar K V ↔ μ (adeleTensorFundamentalDomain b) = 1 := by
  have h1 := adeleTensorSelfDualHaar_adeleTensorFundamentalDomain b
  refine ⟨fun h ↦ h ▸ h1, fun h ↦ ?_⟩
  exact isAddLeftInvariant_eq_of_apply_eq μ _ (h1 ▸ one_ne_zero) (h1 ▸ ENNReal.one_ne_top)
    (h.trans h1.symm)

/-- *The self-dual measure in coordinates*: for every basis {lean}`b` of {lean}`V`, the self-dual
measure on $`V_{\mathbb{A}}` is the product of the self-dual measures {lean}`adeleSelfDualHaar K` in
the coordinates of {lean}`b`. -/
theorem map_equivFun_symm_pi_adeleSelfDualHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).map (b.baseChange 𝔸[K]).equivFun.symm =
      adeleTensorSelfDualHaar K V :=
  (eq_adeleTensorSelfDualHaar_iff b (basisHaar b)).2 (basisHaar_adeleTensorFundamentalDomain b)

/-- The coordinate map of the base change of a basis {lean}`b` of {lean}`V`, as a measurable
equivalence from $`V_{\mathbb{A}}` to $`\mathbb{A}^{\iota}`, carries the self-dual measure of
$`V_{\mathbb{A}}` to the product of the self-dual measures of $`\mathbb{A}`. -/
theorem measurePreserving_equivFunHomeomorph_baseChange {ι : Type*} [Fintype ι]
    (b : Basis ι K V) :
    MeasurePreserving
      (TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])).toMeasurableEquiv
      (adeleTensorSelfDualHaar K V) (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K) := by
  set e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ⟨e.toMeasurableEquiv.measurable, ?_⟩
  rw [← map_equivFun_symm_pi_adeleSelfDualHaar b,
    ← funext (TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply _),
    Homeomorph.toMeasurableEquiv_coe,
    map_map e.continuous.measurable e.symm.continuous.measurable, e.self_comp_symm, map_id]

/-- *Invariance of the self-dual measure*: a {lean}`K`-linear isomorphism $`f : V \simeq W` carries
the self-dual measure of $`V_{\mathbb{A}}` to that of $`W_{\mathbb{A}}`. -/
theorem map_baseChange_adeleTensorSelfDualHaar {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [TopologicalSpace (𝔸[K] ⊗[K] W)]
    [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W)] [MeasurableSpace (𝔸[K] ⊗[K] W)]
    [BorelSpace (𝔸[K] ⊗[K] W)] (f : V ≃ₗ[K] W) :
    (adeleTensorSelfDualHaar K V).map (f.baseChange K 𝔸[K] V W) =
      adeleTensorSelfDualHaar K W := by
  let b := Module.finBasis K V
  have hf : (f.baseChange K 𝔸[K] V W) ∘ (b.baseChange 𝔸[K]).equivFun.symm =
      ((b.map f).baseChange 𝔸[K]).equivFun.symm := by
    ext c
    rw [Function.comp_apply, LinearEquiv.eq_symm_apply, Basis.baseChange_map_equivFun_baseChange,
      LinearEquiv.apply_symm_apply]
  have hcont : Continuous (f.baseChange K 𝔸[K] V W) :=
    IsModuleTopology.continuous_of_linearMap (f.baseChange K 𝔸[K] V W).toLinearMap
  rw [← map_equivFun_symm_pi_adeleSelfDualHaar b,
    map_map hcont.measurable (TauCeti.ModuleTopology.continuous_equivFun_symm _).measurable, hf,
    map_equivFun_symm_pi_adeleSelfDualHaar]

end TauCeti.GlobalNumberFields
