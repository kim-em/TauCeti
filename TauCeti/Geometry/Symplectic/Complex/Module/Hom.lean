/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Transport
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex-linear maps and transported complex structures

{name}`TauCeti.AlmostComplexStructure.complexModule` turns an almost complex structure $`J` on a
real module $`V` (a real-linear $`J` with $`J \circ J = -1`) into a genuine complex vector space
structure, with multiplication by $`i` acting as $`J`. That is the _object_-level half of the
classical dictionary (McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_, Section 2.1).
This file supplies the _morphism_-level half: a real-linear map $`F \colon V \to W` intertwines two
almost complex structures, $`F \circ J = J' \circ F` ({name}`TauCeti.IsComplexLinearMap`), exactly
when it is $`\mathbb{C}`-linear for the induced complex module structures
{name (scope := "TauCeti.Geometry.Symplectic.Complex.Module.Basic")}`TauCeti.AlmostComplexStructure.complexModule`
of $`J` and
{name (scope := "TauCeti.Geometry.Symplectic.Complex.Module.Basic")}`TauCeti.AlmostComplexStructure.complexModule`
of $`J'`.

This is the linear-algebra core of the statement that a smooth map between almost complex manifolds
is $`J`-holomorphic precisely when its differential is $`\mathbb{C}`-linear: the pointwise
differential is a real-linear map, and $`J`-holomorphicity is exactly $`\mathbb{C}`-linearity of
that differential for the fiberwise complex structures.

A commuting square with a $`\mathbb{C}`-linear map intertwines the canonical structures transported
along real-linear equivalences from scalar-restricted complex modules.

## Main declarations

* {forward}`LinearMap.isComplexLinearMap_iff_apply_I_eq_toLinearMap_apply_one`: a real-linear map
  out of $`\mathbb{C}` intertwines the structures exactly when its value at {name}`Complex.I` is the
  target structure applied to its value at $`1`. For $`J = \operatorname{ofComplexModule}(E)` (see
  {name}`TauCeti.AlmostComplexStructure.ofComplexModule`), the criterion becomes
  $`L(i) = i \cdot L(1)`.

* {forward}`TauCeti.AlmostComplexStructure.ofRestrictScalars_transport_naturality`: transport
  naturality through a commuting square of arbitrary modules.

* {forward}`TauCeti.IsComplexLinearMap.map_complexModule_smul`: a complex-linear real map respects
  the induced complex scalar action, $`F (z \cdot v) = z \cdot F v`.
* {forward}`TauCeti.isComplexLinearMap_iff_complexModule_map_smul`: $`F` intertwines $`J` and $`J'`
  iff it is $`\mathbb{C}`-linear for the induced complex structures.
* {forward}`TauCeti.IsComplexLinearMap.toComplexLinearMap`: a complex-linear real map packaged as a
  genuine $`\mathbb{C}`-linear map $`V \to W`.
* {forward}`TauCeti.IsComplexLinearMap.even_finrank_quotient_range`: the cokernel of a
  complex-linear real map has even real dimension.
* {forward}`TauCeti.IsComplexLinearMap.even_index`: a complex-linear real map has even index, twice
  the index of its $`\mathbb{C}`-linear packaging.
* {forward}`TauCeti.IsComplexLinearMap.toComplexContinuousLinearMap`: a continuous complex-linear
  real map packaged as a continuous $`\mathbb{C}`-linear map $`V \to W`.
* {forward}`TauCeti.AlmostComplexStructure.aeval_apply_comm`: polynomials in a continuous
  endomorphism commuting with $`J` commute with $`J`.
* {forward}`TauCeti.isComplexLinearMap_restrictScalars`: restricting a $`\mathbb{C}`-linear map to
  the real scalars gives a complex-linear real map.
* {forward}`TauCeti.complexLinearMapEquiv`: the bijection between complex-linear real maps and
  $`\mathbb{C}`-linear maps, the morphism-level statement of the
  $`J \leftrightarrow \operatorname{Module}\ \mathbb{C}` dictionary.

The $`\mathbb{C}`-module instances on $`V` and $`W` are the non-canonical
{name (full := TauCeti.AlmostComplexStructure.complexModule)}`complexModule` structures, so they are
introduced with {tactic}`letI` exactly as in the complex module file,
{module -checked}`TauCeti.Geometry.Symplectic.Finrank`, and
{module -checked}`TauCeti.Geometry.Symplectic.Complex.Module.Hermitian`.
-/

public section

open TauCeti in
/-- A real-linear map {lean}`L` out of $`\mathbb{C}` intertwines multiplication by {name}`Complex.I`
with {lean}`J` exactly when {lean}`L Complex.I = J.toLinearMap (L 1)`. -/
@[simp]
theorem LinearMap.isComplexLinearMap_iff_apply_I_eq_toLinearMap_apply_one
    {E : Type*} [AddCommGroup E] [Module ℝ E] (L : ℂ →ₗ[ℝ] E)
    (J : AlmostComplexStructure E) :
    IsComplexLinearMap (AlmostComplexStructure.ofComplexModule ℂ) J L ↔
      L Complex.I = J.toLinearMap (L 1) := by
  rw [isComplexLinearMap_iff_apply]
  simp only [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul]
  exact L.forall_apply_I_mul_eq_iff_apply_I_eq J.apply_apply

namespace TauCeti

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A complex-linear real map respects the induced complex scalar action: under the complex module
structures {lean}`J.complexModule` and {lean}`J'.complexModule`, $`F (z \cdot v) = z \cdot F v`. -/
theorem IsComplexLinearMap.map_complexModule_smul {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F)
    (z : ℂ) (v : V) :
    letI := J.complexModule
    letI := J'.complexModule
    F (z • v) = z • F v := by
  let := J.complexModule
  let := J'.complexModule
  rw [J.complexModule_smul_def z v, J'.complexModule_smul_def z (F v), map_add, map_smul,
    map_smul, (isComplexLinearMap_iff_apply J J' F).mp hF v]

/-- A real-linear map intertwines {lean}`J` and {lean}`J'` exactly when it is $`\mathbb{C}`-linear
for the induced complex module structures: $`F (z \cdot v) = z \cdot F v` for all complex scalars
$`z`. -/
theorem isComplexLinearMap_iff_complexModule_map_smul (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) (F : V →ₗ[ℝ] W) :
    IsComplexLinearMap J J' F ↔
      letI := J.complexModule
      letI := J'.complexModule
      ∀ (z : ℂ) (v : V), F (z • v) = z • F v := by
  let := J.complexModule
  let := J'.complexModule
  refine ⟨fun hF z v => hF.map_complexModule_smul z v, fun h => ?_⟩
  refine (isComplexLinearMap_iff_apply J J' F).mpr fun v => ?_
  have hv := h Complex.I v
  rwa [J.complexModule_I_smul, J'.complexModule_I_smul] at hv

/-- A complex-linear real map packaged as a genuine $`\mathbb{C}`-linear map
{lean}`letI := J.complexModule; letI := J'.complexModule; V →ₗ[ℂ] W`, for the
complex module structures {lean}`J.complexModule` and {lean}`J'.complexModule` induced by the almost
complex structures. Its underlying function is the original map
({forward (full := TauCeti.IsComplexLinearMap.toComplexLinearMap_apply)}`toComplexLinearMap_apply`).
-/
@[expose] noncomputable def IsComplexLinearMap.toComplexLinearMap {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    letI := J.complexModule
    letI := J'.complexModule
    V →ₗ[ℂ] W :=
  letI := J.complexModule
  letI := J'.complexModule
  { toFun := F
    map_add' := F.map_add
    map_smul' := fun z v => hF.map_complexModule_smul z v }

@[simp]
theorem IsComplexLinearMap.toComplexLinearMap_apply {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) (v : V) :
    letI := J.complexModule
    letI := J'.complexModule
    hF.toComplexLinearMap v = F v :=
  rfl

/-- Restricting a $`\mathbb{C}`-linear map (for the induced complex module structures) to the real
scalars gives a real-linear map that intertwines {lean}`J` and {lean}`J'`. -/
theorem isComplexLinearMap_restrictScalars (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W)
    (G : letI := J.complexModule; letI := J'.complexModule; V →ₗ[ℂ] W) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    IsComplexLinearMap J J' (G.restrictScalars ℝ) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  refine (isComplexLinearMap_iff_apply J J' _).mpr fun v => ?_
  simp only [LinearMap.restrictScalars_apply]
  rw [← J.complexModule_I_smul v, ← J'.complexModule_I_smul (G v), map_smul]

/-- Packaging a complex-linear real map as a $`\mathbb{C}`-linear map and then forgetting back down
to the real scalars recovers the original map. -/
@[simp]
theorem IsComplexLinearMap.restrictScalars_toComplexLinearMap {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    hF.toComplexLinearMap.restrictScalars ℝ = F := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  exact LinearMap.ext fun _ => rfl

/-- The cokernel of a real map intertwining almost complex structures has even real dimension:
it is a complex vector space for the structure induced by {lean}`J'`. -/
theorem IsComplexLinearMap.even_finrank_quotient_range {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    Even (Module.finrank ℝ (W ⧸ LinearMap.range F)) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  -- This closes the goal by definitional unfolding: `hF.toComplexLinearMap.restrictScalars ℝ` is
  -- `F` by definition (`restrictScalars_toComplexLinearMap` is proved pointwise by `rfl`), and the
  -- real module structure on `W` restricted from `J'.complexModule` is by definition the original
  -- one. Rewriting with `restrictScalars_toComplexLinearMap` instead fails, because its statement
  -- carries the restricted `Module ℝ W` instance.
  exact hF.toComplexLinearMap.even_finrank_quotient_range_restrictScalars

/-- The index $`\dim \ker - \dim \operatorname{coker}` of a real map intertwining almost complex
structures is even: it is twice the index of the map as a $`\mathbb{C}`-linear map for the
structures induced by {lean}`J` and {lean}`J'`. No finiteness is assumed, since an
infinite-dimensional kernel or cokernel has {name}`Module.finrank` zero. -/
theorem IsComplexLinearMap.even_index {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    Even F.index := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have h := hF.toComplexLinearMap.index_restrictScalars ℝ
  rw [Complex.finrank_real_complex, Nat.cast_ofNat, two_mul] at h
  -- As in `even_finrank_quotient_range`, `hF.toComplexLinearMap.restrictScalars ℝ` is `F` by
  -- definition, with the real module structures restricted from `J.complexModule` and
  -- `J'.complexModule` equal by definition to the original ones.
  exact ⟨_, h⟩

/-- Forgetting a $`\mathbb{C}`-linear map down to the real scalars and repackaging recovers the
original $`\mathbb{C}`-linear map. -/
@[simp]
theorem toComplexLinearMap_isComplexLinearMap_restrictScalars (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W)
    (G : letI := J.complexModule; letI := J'.complexModule; V →ₗ[ℂ] W) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    (isComplexLinearMap_restrictScalars J J' G).toComplexLinearMap = G := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  exact LinearMap.ext fun _ => rfl

/-- A continuous real-linear map intertwining {lean}`J` and {lean}`J'`, packaged as a continuous
$`\mathbb{C}`-linear map for the complex module structures {lean}`J.complexModule` and
{lean}`J'.complexModule`. Its underlying real map is the original map
({forward (full := TauCeti.IsComplexLinearMap.restrictScalars_toComplexContinuousLinearMap)}`restrictScalars_toComplexContinuousLinearMap`).
-/
noncomputable def IsComplexLinearMap.toComplexContinuousLinearMap [TopologicalSpace V]
    [TopologicalSpace W] {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →L[ℝ] W} (hF : IsComplexLinearMap J J' (F : V →ₗ[ℝ] W)) :
    letI := J.complexModule
    letI := J'.complexModule
    V →L[ℂ] W :=
  letI := J.complexModule
  letI := J'.complexModule
  { hF.toComplexLinearMap with cont := F.continuous }

@[simp]
theorem IsComplexLinearMap.toComplexContinuousLinearMap_apply [TopologicalSpace V]
    [TopologicalSpace W] {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →L[ℝ] W} (hF : IsComplexLinearMap J J' (F : V →ₗ[ℝ] W)) (v : V) :
    letI := J.complexModule
    letI := J'.complexModule
    hF.toComplexContinuousLinearMap v = F v :=
  (rfl)

/-- The underlying $`\mathbb{C}`-linear map of
{name}`IsComplexLinearMap.toComplexContinuousLinearMap` is
{name}`IsComplexLinearMap.toComplexLinearMap`. -/
@[simp]
theorem IsComplexLinearMap.coe_toComplexContinuousLinearMap [TopologicalSpace V]
    [TopologicalSpace W] {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →L[ℝ] W} (hF : IsComplexLinearMap J J' (F : V →ₗ[ℝ] W)) :
    letI := J.complexModule
    letI := J'.complexModule
    (hF.toComplexContinuousLinearMap : V →ₗ[ℂ] W) = hF.toComplexLinearMap :=
  (rfl)

/-- Packaging a continuous complex-linear real map as a continuous $`\mathbb{C}`-linear map and then
forgetting back down to the real scalars recovers the original map. -/
@[simp]
theorem IsComplexLinearMap.restrictScalars_toComplexContinuousLinearMap [TopologicalSpace V]
    [TopologicalSpace W] {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →L[ℝ] W} (hF : IsComplexLinearMap J J' (F : V →ₗ[ℝ] W)) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    hF.toComplexContinuousLinearMap.restrictScalars ℝ = F := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  ext
  rfl

/-- Forgetting a continuous $`\mathbb{C}`-linear map down to the real scalars and repackaging
recovers the original continuous $`\mathbb{C}`-linear map. -/
@[simp]
theorem toComplexContinuousLinearMap_isComplexLinearMap_restrictScalars [TopologicalSpace V]
    [TopologicalSpace W] (J : AlmostComplexStructure V) (J' : AlmostComplexStructure W)
    (G : letI := J.complexModule; letI := J'.complexModule; V →L[ℂ] W) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    IsComplexLinearMap.toComplexContinuousLinearMap (F := G.restrictScalars ℝ)
      (isComplexLinearMap_restrictScalars J J' (G : V →ₗ[ℂ] W)) = G := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  ext
  rfl

/-- *Polynomials in an endomorphism commuting with an almost complex structure* commute with it: if
{lean}`σ (J x) = J (σ x)` for all {lean}`x`, then $`P(\sigma) (J x) = J (P(\sigma) x)` for every
real polynomial {lean}`P` ({name}`Function.Semiconj.aeval`). -/
theorem AlmostComplexStructure.aeval_apply_comm [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul ℝ V] (J : AlmostComplexStructure V) {σ : V →L[ℝ] V}
    (hJ : ∀ x, σ (J x) = J (σ x)) (P : Polynomial ℝ) (x : V) :
    Polynomial.aeval σ P (J x) = J (Polynomial.aeval σ P x) :=
  (Function.Semiconj.aeval (f := J.toLinearMap) (fun y ↦ (hJ y).symm) P x).symm

/-- The morphism-level form of the dictionary between almost complex structures and complex module
structures: real-linear maps intertwining {lean}`J` and {lean}`J'` are in bijection with
$`\mathbb{C}`-linear maps for the induced complex module structures {lean}`J.complexModule` and
{lean}`J'.complexModule`. -/
@[expose] noncomputable def complexLinearMapEquiv (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) :
    letI := J.complexModule
    letI := J'.complexModule
    {F : V →ₗ[ℝ] W // IsComplexLinearMap J J' F} ≃ (V →ₗ[ℂ] W) :=
  letI := J.complexModule
  letI := J'.complexModule
  letI := J.complexModule_isScalarTower
  letI := J'.complexModule_isScalarTower
  { toFun := fun F => F.property.toComplexLinearMap
    invFun := fun G => ⟨G.restrictScalars ℝ, isComplexLinearMap_restrictScalars J J' G⟩
    left_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)
    right_inv := fun _ => LinearMap.ext fun _ => rfl }

@[simp]
theorem complexLinearMapEquiv_apply_apply (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W)
    (Fc : letI := J.complexModule; letI := J'.complexModule;
      {F : V →ₗ[ℝ] W // IsComplexLinearMap J J' F}) (v : V) :
    letI := J.complexModule
    letI := J'.complexModule
    complexLinearMapEquiv J J' Fc v = (Fc : V →ₗ[ℝ] W) v :=
  rfl

@[simp]
theorem complexLinearMapEquiv_symm_apply (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W)
    (G : letI := J.complexModule; letI := J'.complexModule; V →ₗ[ℂ] W) (v : V) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    ((complexLinearMapEquiv J J').symm G : V →ₗ[ℝ] W) v = G v :=
  rfl

end TauCeti

namespace TauCeti.AlmostComplexStructure

/-- A commuting square with a complex-linear map intertwines transported complex structures. The
explicit instances select the inherited additive-group parent of scalar restriction, matching
{name}`RestrictScalars.realModule` rather than the separate direct additive-monoid instance. -/
theorem ofRestrictScalars_transport_naturality
    {M M' N N' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℝ M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℝ N'] :
    letI : AddCommMonoid (RestrictScalars ℝ ℂ M) :=
      (instAddCommGroupRestrictScalars ℝ ℂ M).toAddCommMonoid
    letI := RestrictScalars.realModule M
    letI : AddCommMonoid (RestrictScalars ℝ ℂ N) :=
      (instAddCommGroupRestrictScalars ℝ ℂ N).toAddCommMonoid
    letI := RestrictScalars.realModule N
    ∀ (e : RestrictScalars ℝ ℂ M ≃ₗ[ℝ] M') (e' : RestrictScalars ℝ ℂ N ≃ₗ[ℝ] N')
      (f : M →ₗ[ℂ] N) (g : M' →ₗ[ℝ] N'),
      (∀ x, g (e ((RestrictScalars.addEquiv ℝ ℂ M).symm x)) =
        e' ((RestrictScalars.addEquiv ℝ ℂ N).symm (f x))) → ∀ X,
      g ((ofRestrictScalars M).transport e X) = (ofRestrictScalars N).transport e' (g X) := by
  let : AddCommMonoid (RestrictScalars ℝ ℂ M) :=
    (instAddCommGroupRestrictScalars ℝ ℂ M).toAddCommMonoid
  let := RestrictScalars.realModule M
  let : AddCommMonoid (RestrictScalars ℝ ℂ N) :=
    (instAddCommGroupRestrictScalars ℝ ℂ N).toAddCommMonoid
  let := RestrictScalars.realModule N
  intro e e' f g h X
  let F := e'.symm.toLinearMap ∘ₗ g ∘ₗ e.toLinearMap
  have hF_apply (x : RestrictScalars ℝ ℂ M) :
      F x = (RestrictScalars.addEquiv ℝ ℂ N).symm
        (f (RestrictScalars.addEquiv ℝ ℂ M x)) := by
    have h' := h (RestrictScalars.addEquiv ℝ ℂ M x)
    simp only [AddEquiv.symm_apply_apply] at h'
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [h', e'.symm_apply_apply]
  have hF : IsComplexLinearMap (ofRestrictScalars M) (ofRestrictScalars N) F := by
    rw [isComplexLinearMap_iff_apply]
    intro x
    simp only [hF_apply, ofRestrictScalars_apply, AddEquiv.apply_symm_apply, f.map_smul]
  have hconj : e.arrowCongr e' F = g := by
    ext x
    simp only [LinearEquiv.arrowCongr_apply, F, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have htransport := hF.arrowCongr e e'
  rw [hconj, isComplexLinearMap_iff_apply] at htransport
  exact htransport X

end TauCeti.AlmostComplexStructure
