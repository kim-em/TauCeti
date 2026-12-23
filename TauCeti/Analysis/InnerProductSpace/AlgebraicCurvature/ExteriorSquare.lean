/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Dimension
public import TauCeti.Analysis.InnerProductSpace.BilinearForm.End
public import TauCeti.LinearAlgebra.ExteriorPower.SymmetricProduct.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.SymmetricProduct
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.LinearAlgebra.ExteriorPower.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic curvature tensors as operators on bivectors

On a finite-dimensional real inner product space $`V`, every $`r : \operatorname{FourTensor}(V)`
induces a bivector operator
$`\operatorname{curvatureEndomorphism}(r) : \operatorname{End}_{\mathbb{R}}(\textstyle\bigwedge^2_{\mathbb{R}} V)`
via {name}`TauCeti.bilinFormToEnd`. For any pair-antisymmetric $`r`,
$`\langle \operatorname{curvatureEndomorphism}(r)(u \wedge v), z \wedge w \rangle = r(u, v, z, w)`.
Restricting to $`\operatorname{algebraicCurvatureSubmodule}(V)` gives a linear equivalence
{forward (full := TauCeti.FourTensor.curvatureEndomorphismEquiv)}`curvatureEndomorphismEquiv` onto
{forward}`TauCeti.FourTensor.algebraicCurvatureEndomorphismSubmodule` of $`V`
($`\operatorname{Sym}^2_B(\textstyle\bigwedge^2 V)`), with
$`\operatorname{finrank} = n^2(n^2 - 1) / 12`.

Under this dictionary,
$`\operatorname{curvatureEndomorphism}(\operatorname{kulkarniNomizu}(h, k)) = 2 \cdot \operatorname{symmMap}_2(\operatorname{bilinFormToEnd}(h), \operatorname{bilinFormToEnd}(k))`,
and for any pair-antisymmetric $`r`,
$`2 \operatorname{tr}(\operatorname{curvatureEndomorphism}(r) \circ \operatorname{symmMap}_2(A, \operatorname{id})) = \operatorname{metricTrace}(\operatorname{compLeft}(\operatorname{ricci}(r), A))`.

## Main definitions

* {forward}`TauCeti.FourTensor.curvatureEndomorphism`, {forward}`TauCeti.FourTensor.ofBivectorEnd`,
  {forward}`TauCeti.FourTensor.bivectorSymmetricEquivSelfAdjoint`,
  {forward}`TauCeti.FourTensor.bianchiEndAlternatingMap`,
  {forward}`TauCeti.FourTensor.IsAlgebraicCurvatureEndomorphism`,
  {forward}`TauCeti.FourTensor.algebraicCurvatureEndomorphismSubmodule`, and
  {forward}`TauCeti.FourTensor.curvatureEndomorphismEquiv`.

## Main results

* {forward}`TauCeti.FourTensor.inner_curvatureEndomorphism_ιMulti_of_antisymm`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_eq_iff_inner_ιMulti_two_of_antisymm`,
  {forward}`TauCeti.FourTensor.ofBivectorEnd_antisymm_first`,
  {forward}`TauCeti.FourTensor.ofBivectorEnd_antisymm_last`,
  {forward}`TauCeti.FourTensor.isBivectorSymmetric_ofBivectorEnd_iff`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_ofBivectorEnd`,
  {forward}`TauCeti.FourTensor.coe_bivectorSymmetricEquivSelfAdjoint`,
  {forward}`TauCeti.FourTensor.coe_bivectorSymmetricEquivSelfAdjoint_symm`,
  {forward}`TauCeti.FourTensor.bianchiEndAlternatingMap_apply`,
  {forward}`TauCeti.FourTensor.bianchiEndAlternatingMap_surjective`,
  {forward}`TauCeti.FourTensor.ker_bianchiEndAlternatingMap`,
  {forward}`TauCeti.FourTensor.coe_curvatureEndomorphismEquiv`,
  {forward}`TauCeti.FourTensor.coe_curvatureEndomorphismEquiv_symm`,
  {forward}`TauCeti.FourTensor.isSymmetric_curvatureEndomorphism_of_swap_pairs`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_kulkarniNomizu`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_kulkarniNomizu_innerₗ_comp`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_constantCurvature`,
  {forward}`TauCeti.FourTensor.curvatureEndomorphism_planeCurvature`,
  {forward}`TauCeti.FourTensor.inner_curvatureEndomorphism_planeCurvature`,
  {forward}`TauCeti.FourTensor.ricci_eq_sum_inner_curvatureEndomorphism_of_antisymm`,
  {forward}`TauCeti.FourTensor.ricci_ofBivectorEnd`,
  {forward}`TauCeti.FourTensor.two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id_of_antisymm`,
  {forward}`TauCeti.FourTensor.scalar_eq_two_mul_trace_curvatureEndomorphism_of_antisymm`,
  {forward}`TauCeti.FourTensor.scalar_ofBivectorEnd`,
  {forward}`ContinuousLinearMap.curvatureEndomorphism_compContinuousLinearMap`,
  {forward}`ContinuousLinearMap.inner_curvatureEndomorphism_compContinuousLinearMap`,
  {forward}`ContinuousLinearMap.ofBivectorEnd_compContinuousLinearMap`, and
  {forward}`LinearIsometryEquiv.map_comp_curvatureEndomorphism_compContinuousLinearMap`.

## References

* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.G.
* C. Böhm and B. Wilking, _Manifolds with positive curvature operators are space forms_,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

open LinearMap (BilinForm)
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def pairAltLinearMap₄ (r : FourTensor V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let T : V →ₗ[ℝ] V →ₗ[ℝ] BilinForm ℝ V := toLinearMap₄ r
  let S := T + (-1 : ℝ) • T.compr₂ LinearMap.BilinForm.flipHom.toLinearMap
  (1 / 4 : ℝ) • (S + (-1 : ℝ) • S.flip)

private theorem pairAltLinearMap₄_apply (r : FourTensor V) (u v z w : V) :
    pairAltLinearMap₄ r u v z w =
      (1 / 4 : ℝ) * (r ![u, v, z, w] - r ![u, v, w, z] - r ![v, u, z, w] + r ![v, u, w, z]) := by
  simp [pairAltLinearMap₄]; ring

private theorem pairAltLinearMap₄_isAlt (r : FourTensor V) (u v : V) :
    (pairAltLinearMap₄ r u v).IsAlt := fun _ ↦ by rw [pairAltLinearMap₄_apply]; ring

private def exteriorCurvatureForm (r : FourTensor V) : BilinForm ℝ (⋀[ℝ]^2 V) :=
  (pairAltLinearMap₄ r).exteriorSquareBilinear
    (fun _ _ _ ↦ by rw [pairAltLinearMap₄_apply]; ring) (pairAltLinearMap₄_isAlt r)

variable [FiniteDimensional ℝ V]

/-- The bivector endomorphism of $`r : \operatorname{FourTensor}(V)`, pairing as the
pair-antisymmetrization of $`r` on pure wedges (agreeing with $`r(u, v, z, w)` when $`r` is
pair-antisymmetric). -/
def curvatureEndomorphism : FourTensor V →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) where
  toFun r := bilinFormToEnd (exteriorCurvatureForm r)
  map_add' _ _ := exteriorPower.linearMap_ext_inner_ιMulti_two fun _ _ _ _ ↦ by
    simp [inner_add_left, exteriorCurvatureForm, pairAltLinearMap₄_apply]; ring
  map_smul' _ _ := exteriorPower.linearMap_ext_inner_ιMulti_two fun _ _ _ _ ↦ by
    simp [real_inner_smul_left, exteriorCurvatureForm, pairAltLinearMap₄_apply]; ring

private theorem curvatureEndomorphism_apply (r : FourTensor V) :
    curvatureEndomorphism r = bilinFormToEnd (exteriorCurvatureForm r) := rfl

/-- Pure-wedge pairing of {lean}`curvatureEndomorphism r` for an arbitrary four-tensor {lean}`r`. -/
theorem inner_curvatureEndomorphism_ιMulti (r : FourTensor V) (u v z w : V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![u, v]),
      exteriorPower.ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 4 : ℝ) * (r ![u, v, z, w] - r ![u, v, w, z] - r ![v, u, z, w] + r ![v, u, w, z]) := by
  simp [curvatureEndomorphism_apply, exteriorCurvatureForm, pairAltLinearMap₄_apply]

/-- Pure-wedge pairing of {lean}`curvatureEndomorphism r` for pair-antisymmetric {lean}`r`. -/
theorem inner_curvatureEndomorphism_ιMulti_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) (u v z w : V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![u, v]),
      exteriorPower.ιMulti ℝ 2 ![z, w]⟫ = r ![u, v, z, w] := by
  rw [inner_curvatureEndomorphism_ιMulti, h₂ u v w z, h₁ v u z w, h₁ v u w z, h₂ u v w z]; ring

/-- Pure-wedge pairing of {lean}`curvatureEndomorphism r` for bivector-symmetric {lean}`r`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_ιMulti {r : FourTensor V}
    (hr : IsBivectorSymmetric r) (u v z w : V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![u, v]),
      exteriorPower.ιMulti ℝ 2 ![z, w]⟫ = r ![u, v, z, w] :=
  inner_curvatureEndomorphism_ιMulti_of_antisymm hr.antisymm_first hr.antisymm_last u v z w

/-- Pure-wedge pairing of {lean}`curvatureEndomorphism r` for an algebraic curvature tensor
{lean}`r`. -/
theorem IsAlgebraicCurvature.inner_curvatureEndomorphism_ιMulti {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (u v z w : V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![u, v]),
      exteriorPower.ιMulti ℝ 2 ![z, w]⟫ = r ![u, v, z, w] :=
  hr.isBivectorSymmetric.inner_curvatureEndomorphism_ιMulti u v z w

/-- For a pair-antisymmetric four-tensor {lean}`r`, {lean}`curvatureEndomorphism r` is uniquely
determined by its inner products on pure wedges. -/
theorem curvatureEndomorphism_eq_iff_inner_ιMulti_two_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z])
    (T : Module.End ℝ (⋀[ℝ]^2 V)) :
    curvatureEndomorphism r = T ↔
      ∀ u v z w : V, ⟪T (exteriorPower.ιMulti ℝ 2 ![u, v]),
        exteriorPower.ιMulti ℝ 2 ![z, w]⟫ = r ![u, v, z, w] := by
  refine ⟨fun h u v z w ↦ h ▸ inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂ u v z w,
    fun h ↦ exteriorPower.linearMap_ext_inner_ιMulti_two fun u v z w ↦ ?_⟩
  rw [inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂, h]

/-- The pair-antisymmetric four-tensor associated to any endomorphism $`T` of {lean}`⋀[ℝ]^2 V`,
defined by
$`\operatorname{ofBivectorEnd}(T)(u, v, z, w) = \langle T(u \wedge v), z \wedge w \rangle`. -/
def ofBivectorEnd : Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] FourTensor V :=
  ofExteriorSquareBilin.comp bilinFormToEnd.symm.toLinearMap

/-- Evaluation of {lean}`ofBivectorEnd T` on $`(u, v, z, w)`. -/
@[simp]
theorem ofBivectorEnd_apply (T : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ofBivectorEnd T ![u, v, z, w] =
      ⟪T (exteriorPower.ιMulti ℝ 2 ![u, v]), exteriorPower.ιMulti ℝ 2 ![z, w]⟫ := by
  simp [ofBivectorEnd]

/-- Every four-tensor pulled back from an endomorphism of {lean}`⋀[ℝ]^2 V` is antisymmetric in its
first pair. -/
theorem ofBivectorEnd_antisymm_first (T : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ofBivectorEnd T ![u, v, z, w] = -ofBivectorEnd T ![v, u, z, w] := by
  rw [ofBivectorEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact ofExteriorSquareBilin_antisymm_first (bilinFormToEnd.symm T) u v z w

/-- Every four-tensor pulled back from an endomorphism of {lean}`⋀[ℝ]^2 V` is antisymmetric in its
last pair. -/
theorem ofBivectorEnd_antisymm_last (T : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ofBivectorEnd T ![u, v, z, w] = -ofBivectorEnd T ![u, v, w, z] := by
  rw [ofBivectorEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact ofExteriorSquareBilin_antisymm_last (bilinFormToEnd.symm T) u v z w

/-- {lean}`ofBivectorEnd T` is bivector-symmetric if and only if {lean}`T` is symmetric. -/
@[simp]
theorem isBivectorSymmetric_ofBivectorEnd_iff {T : Module.End ℝ (⋀[ℝ]^2 V)} :
    IsBivectorSymmetric (ofBivectorEnd T) ↔ T.IsSymmetric := by
  rw [ofBivectorEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    isBivectorSymmetric_ofExteriorSquareBilin_iff, ← isSymmetric_bilinFormToEnd_iff,
    LinearEquiv.apply_symm_apply]

/-- {name}`curvatureEndomorphism` is a left inverse to {name}`ofBivectorEnd`. -/
@[simp]
theorem curvatureEndomorphism_ofBivectorEnd (T : Module.End ℝ (⋀[ℝ]^2 V)) :
    curvatureEndomorphism (ofBivectorEnd T) = T :=
  (curvatureEndomorphism_eq_iff_inner_ιMulti_two_of_antisymm
    (ofBivectorEnd_antisymm_first T) (ofBivectorEnd_antisymm_last T) T).2 fun u v z w ↦
      (ofBivectorEnd_apply T u v z w).symm

/-- On pair-antisymmetric four-tensors, {name}`ofBivectorEnd` composed with
{name}`curvatureEndomorphism` is the identity. -/
theorem ofBivectorEnd_curvatureEndomorphism_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) :
    ofBivectorEnd (curvatureEndomorphism r) = r := by
  refine ext_vec fun u v z w ↦ ?_
  rw [ofBivectorEnd_apply, inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂]

/-- If a four-tensor is symmetric under pair interchange, its bivector operator is symmetric. -/
theorem isSymmetric_curvatureEndomorphism_of_swap_pairs {r : FourTensor V}
    (hswap : ∀ u v z w, r ![u, v, z, w] = r ![z, w, u, v]) :
    (curvatureEndomorphism r).IsSymmetric := by
  rw [curvatureEndomorphism_apply, isSymmetric_bilinFormToEnd_iff]
  exact ⟨fun a b ↦ (LinearMap.congr_fun₂ (LinearMap.flip_exteriorSquareBilinear
    (pairAltLinearMap₄ r) _ _ fun u v z w ↦ by
      simp only [pairAltLinearMap₄_apply, hswap u v z w, hswap u v w z, hswap v u z w,
        hswap v u w z]; ring) a b).symm⟩

/-- The bivector endomorphism of a bivector-symmetric four-tensor is symmetric. -/
theorem IsBivectorSymmetric.isSymmetric_curvatureEndomorphism {r : FourTensor V}
    (hr : IsBivectorSymmetric r) : (curvatureEndomorphism r).IsSymmetric :=
  isSymmetric_curvatureEndomorphism_of_swap_pairs hr.swap_pairs

/-- The bivector endomorphism of an algebraic curvature tensor is symmetric. -/
theorem IsAlgebraicCurvature.isSymmetric_curvatureEndomorphism {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) : (curvatureEndomorphism r).IsSymmetric :=
  hr.isBivectorSymmetric.isSymmetric_curvatureEndomorphism

/-- The bivector endomorphism of an algebraic curvature tensor satisfies the first Bianchi law. -/
theorem IsAlgebraicCurvature.curvatureEndomorphism_cyclic_eq_zero {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (u v z w : V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![u, v]), exteriorPower.ιMulti ℝ 2 ![z, w]⟫ +
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![v, z]), exteriorPower.ιMulti ℝ 2 ![u, w]⟫ +
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![z, u]), exteriorPower.ιMulti ℝ 2 ![v, w]⟫ =
      0 := by
  simp only [hr.inner_curvatureEndomorphism_ιMulti]; exact hr.cyclic_eq_zero u v z w

/-- Linear equivalence between {lean}`bivectorSymmetricSubmodule V` and the submodule of
self-adjoint endomorphisms of {lean}`⋀[ℝ]^2 V`. -/
def bivectorSymmetricEquivSelfAdjoint :
    bivectorSymmetricSubmodule V ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V)) :=
  bivectorSymmetricEquivSymmBilin.trans symmBilinEquivSelfAdjoint

/-- Evaluation of {name}`bivectorSymmetricEquivSelfAdjoint` is {name}`curvatureEndomorphism`. -/
@[simp] theorem coe_bivectorSymmetricEquivSelfAdjoint (r : bivectorSymmetricSubmodule V) :
    (bivectorSymmetricEquivSelfAdjoint r : Module.End ℝ (⋀[ℝ]^2 V)) =
      curvatureEndomorphism r.val :=
  exteriorPower.linearMap_ext_inner_ιMulti_two fun u v z w ↦ by
    simp only [bivectorSymmetricEquivSelfAdjoint, LinearEquiv.trans_apply,
      coe_symmBilinEquivSelfAdjoint, LinearMap.BilinForm.inner_bilinFormToEnd_left,
      bivectorSymmetricEquivSymmBilin_apply_ιMulti,
      (mem_bivectorSymmetricSubmodule.mp r.property).inner_curvatureEndomorphism_ιMulti]

/-- Evaluation of {lean}`(bivectorSymmetricEquivSelfAdjoint (V := V)).symm` is
{name}`ofBivectorEnd`. -/
@[simp] theorem coe_bivectorSymmetricEquivSelfAdjoint_symm
    (L : selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V))) :
    (bivectorSymmetricEquivSelfAdjoint.symm L : FourTensor V) = ofBivectorEnd L.val := by
  have h : curvatureEndomorphism (bivectorSymmetricEquivSelfAdjoint.symm L : FourTensor V) =
      L.val := by
    rw [← coe_bivectorSymmetricEquivSelfAdjoint, LinearEquiv.apply_symm_apply]
  have hr := mem_bivectorSymmetricSubmodule.mp (bivectorSymmetricEquivSelfAdjoint.symm L).property
  rw [← ofBivectorEnd_curvatureEndomorphism_of_antisymm hr.antisymm_first hr.antisymm_last, h]

/-- Predicate characterizing bivector operators
$`L \in \operatorname{Sym}^2_B(\textstyle\bigwedge^2 V)`: symmetric and Bianchi. -/
structure IsAlgebraicCurvatureEndomorphism (L : Module.End ℝ (⋀[ℝ]^2 V)) : Prop where
  /-- Self-adjointness with respect to the Gram inner product on {lean}`⋀[ℝ]^2 V`. -/
  isSymmetric : L.IsSymmetric
  /-- The first Bianchi identity on pure wedges. -/
  cyclic_eq_zero : ∀ u v z w,
    ⟪L (exteriorPower.ιMulti ℝ 2 ![u, v]), exteriorPower.ιMulti ℝ 2 ![z, w]⟫ +
    ⟪L (exteriorPower.ιMulti ℝ 2 ![v, z]), exteriorPower.ιMulti ℝ 2 ![u, w]⟫ +
    ⟪L (exteriorPower.ιMulti ℝ 2 ![z, u]), exteriorPower.ιMulti ℝ 2 ![v, w]⟫ = 0

variable (V) in
/-- The submodule $`\operatorname{Sym}^2_B(\textstyle\bigwedge^2 V)` of self-adjoint Bianchi
endomorphisms of {lean}`⋀[ℝ]^2 V`. -/
def algebraicCurvatureEndomorphismSubmodule : Submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V)) where
  carrier := {L | IsAlgebraicCurvatureEndomorphism L}
  zero_mem' := ⟨LinearMap.IsSymmetric.zero, fun _ _ _ _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨h₁.isSymmetric.add h₂.isSymmetric, fun u v z w ↦ by
    simp only [LinearMap.add_apply, inner_add_left]
    linear_combination h₁.cyclic_eq_zero u v z w + h₂.cyclic_eq_zero u v z w⟩
  smul_mem' c _ h := ⟨LinearMap.IsSymmetric.smul (star_trivial c) h.isSymmetric, fun u v z w ↦ by
    simp only [LinearMap.smul_apply, real_inner_smul_left]
    linear_combination c * h.cyclic_eq_zero u v z w⟩

/-- Membership in {lean}`algebraicCurvatureEndomorphismSubmodule V`. -/
@[simp] theorem mem_algebraicCurvatureEndomorphismSubmodule {L : Module.End ℝ (⋀[ℝ]^2 V)} :
    L ∈ algebraicCurvatureEndomorphismSubmodule V ↔ IsAlgebraicCurvatureEndomorphism L := (Iff.rfl)

/-- {lean}`ofBivectorEnd T` is an algebraic curvature tensor if and only if {lean}`T` is a symmetric
Bianchi endomorphism of {lean}`⋀[ℝ]^2 V`. -/
@[simp]
theorem isAlgebraicCurvature_ofBivectorEnd_iff {T : Module.End ℝ (⋀[ℝ]^2 V)} :
    IsAlgebraicCurvature (ofBivectorEnd T) ↔ IsAlgebraicCurvatureEndomorphism T := by
  refine ⟨fun h ↦ ⟨isBivectorSymmetric_ofBivectorEnd_iff.mp h.isBivectorSymmetric,
      fun u v z w ↦ by simpa only [ofBivectorEnd_apply] using h.cyclic_eq_zero u v z w⟩,
    fun h ↦ ?_⟩
  have hsym := isBivectorSymmetric_ofBivectorEnd_iff.mpr h.isSymmetric
  exact ⟨hsym.antisymm_first, hsym.antisymm_last, hsym.swap_pairs, fun u v z w ↦ by
    simpa only [ofBivectorEnd_apply] using h.cyclic_eq_zero u v z w⟩

/-- The Bianchi cyclic sum as a linear map from self-adjoint bivector endomorphisms to
four-forms. -/
def bianchiEndAlternatingMap :
    selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V)) →ₗ[ℝ] V [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  bianchiAlternatingMap.comp bivectorSymmetricEquivSelfAdjoint.symm.toLinearMap

/-- Evaluation of {name}`bianchiEndAlternatingMap`. -/
@[simp] theorem bianchiEndAlternatingMap_apply
    (L : selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V))) (m : Fin 4 → V) :
    bianchiEndAlternatingMap L m =
      ⟪L.val (exteriorPower.ιMulti ℝ 2 ![m 0, m 1]), exteriorPower.ιMulti ℝ 2 ![m 2, m 3]⟫ +
      ⟪L.val (exteriorPower.ιMulti ℝ 2 ![m 1, m 2]), exteriorPower.ιMulti ℝ 2 ![m 0, m 3]⟫ +
      ⟪L.val (exteriorPower.ιMulti ℝ 2 ![m 2, m 0]), exteriorPower.ιMulti ℝ 2 ![m 1, m 3]⟫ := by
  simp [bianchiEndAlternatingMap]

/-- {name}`bianchiEndAlternatingMap` is surjective onto alternating four-forms. -/
theorem bianchiEndAlternatingMap_surjective :
    Function.Surjective (bianchiEndAlternatingMap (V := V)) :=
  bianchiAlternatingMap_surjective.comp bivectorSymmetricEquivSelfAdjoint.symm.surjective

/-- The kernel of {name}`bianchiEndAlternatingMap` is the comap of
{lean}`algebraicCurvatureEndomorphismSubmodule V` along the inclusion of
{lean}`selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V))`. -/
theorem ker_bianchiEndAlternatingMap :
    LinearMap.ker (bianchiEndAlternatingMap (V := V)) =
      (algebraicCurvatureEndomorphismSubmodule V).comap
        (selfAdjoint.submodule ℝ (Module.End ℝ (⋀[ℝ]^2 V))).subtype := by
  rw [bianchiEndAlternatingMap, LinearMap.ker_comp, ker_bianchiAlternatingMap]
  ext L
  simp [coe_bivectorSymmetricEquivSelfAdjoint_symm]

/-- Linear equivalence
$`\operatorname{algebraicCurvatureSubmodule}(V) \simeq_{\mathbb{R}} \operatorname{Sym}^2_B(\textstyle\bigwedge^2 V)`.
-/
def curvatureEndomorphismEquiv :
    algebraicCurvatureSubmodule V ≃ₗ[ℝ] algebraicCurvatureEndomorphismSubmodule V where
  toFun r := ⟨curvatureEndomorphism r.val, mem_algebraicCurvatureEndomorphismSubmodule.mpr
    ⟨(mem_algebraicCurvatureSubmodule.mp r.property).isSymmetric_curvatureEndomorphism,
      (mem_algebraicCurvatureSubmodule.mp r.property).curvatureEndomorphism_cyclic_eq_zero⟩⟩
  invFun L := ⟨ofBivectorEnd L.val, mem_algebraicCurvatureSubmodule.mpr
    (isAlgebraicCurvature_ofBivectorEnd_iff.mpr
      (mem_algebraicCurvatureEndomorphismSubmodule.mp L.property))⟩
  map_add' r q := Subtype.ext (map_add curvatureEndomorphism r.val q.val)
  map_smul' c r := Subtype.ext (map_smul curvatureEndomorphism c r.val)
  left_inv r := Subtype.ext <|
    have hr := mem_algebraicCurvatureSubmodule.mp r.property
    ofBivectorEnd_curvatureEndomorphism_of_antisymm hr.antisymm_first hr.antisymm_last
  right_inv L := Subtype.ext (curvatureEndomorphism_ofBivectorEnd L.val)

/-- Evaluation of {name}`curvatureEndomorphismEquiv` is {name}`curvatureEndomorphism`. -/
@[simp] theorem coe_curvatureEndomorphismEquiv (r : algebraicCurvatureSubmodule V) :
    (curvatureEndomorphismEquiv r : Module.End ℝ (⋀[ℝ]^2 V)) = curvatureEndomorphism r.val := (rfl)

/-- Evaluation of {lean}`(curvatureEndomorphismEquiv (V := V)).symm` is {name}`ofBivectorEnd`. -/
@[simp] theorem coe_curvatureEndomorphismEquiv_symm
    (L : algebraicCurvatureEndomorphismSubmodule V) :
    (curvatureEndomorphismEquiv.symm L : FourTensor V) = ofBivectorEnd L.val := (rfl)

/-- $`\operatorname{Sym}^2_B(\textstyle\bigwedge^2 V)` has dimension $`n^2 \cdot (n^2 - 1) / 12`. -/
theorem finrank_algebraicCurvatureEndomorphismSubmodule :
    Module.finrank ℝ (algebraicCurvatureEndomorphismSubmodule V) =
      Module.finrank ℝ V ^ 2 * (Module.finrank ℝ V ^ 2 - 1) / 12 :=
  curvatureEndomorphismEquiv.finrank_eq.symm.trans finrank_algebraicCurvatureSubmodule

/-- *Dictionary*:
$`\operatorname{curvatureEndomorphism}(\operatorname{kulkarniNomizu}(h, k)) = 2 \cdot \operatorname{symmMap}_2(h^\sharp, k^\sharp)`.
-/
theorem curvatureEndomorphism_kulkarniNomizu (h k : BilinForm ℝ V) :
    curvatureEndomorphism (kulkarniNomizu h k) =
      (2 : ℝ) • exteriorPower.symmMap₂ (bilinFormToEnd h) (bilinFormToEnd k) :=
  exteriorPower.linearMap_ext_inner_ιMulti_two fun u v z w ↦ by
    rw [inner_curvatureEndomorphism_ιMulti_of_antisymm (kulkarniNomizu_antisymm_first h k)
        (kulkarniNomizu_antisymm_last h k),
      kulkarniNomizu_apply, LinearMap.smul_apply, real_inner_smul_left,
      exteriorPower.inner_symmMap₂_ιMulti_two]
    simp only [LinearMap.BilinForm.inner_bilinFormToEnd_left]
    ring

/-- Lowering endomorphisms $`A, B` and taking {name}`kulkarniNomizu` gives
{lean}`(2 : ℝ) • exteriorPower.symmMap₂ A B`. -/
theorem curvatureEndomorphism_kulkarniNomizu_innerₗ_comp (A B : Module.End ℝ V) :
    curvatureEndomorphism (kulkarniNomizu ((innerₗ V).comp A) ((innerₗ V).comp B)) =
      (2 : ℝ) • exteriorPower.symmMap₂ A B := by
  rw [curvatureEndomorphism_kulkarniNomizu, A.bilinFormToEnd_innerₗ_comp,
    B.bilinFormToEnd_innerₗ_comp]

/-- The constant-curvature four-tensor acts on {lean}`⋀[ℝ]^2 V` as the identity endomorphism. -/
@[simp] theorem curvatureEndomorphism_constantCurvature :
    curvatureEndomorphism (constantCurvature V) = LinearMap.id :=
  exteriorPower.linearMap_ext_inner_ιMulti_two fun _ _ _ _ ↦ by
    rw [isAlgebraicCurvature_constantCurvature.inner_curvatureEndomorphism_ιMulti,
      LinearMap.id_apply, constantCurvature_apply, exteriorPower.inner_ιMulti_two]

/-- The bivector operator of the plane curvature tensor {lean}`planeCurvature u v` is the rank-one
operator $`\omega \mapsto \langle u \wedge v, \omega \rangle \cdot (u \wedge v)`. -/
@[simp]
theorem curvatureEndomorphism_planeCurvature (u v : V) :
    curvatureEndomorphism (planeCurvature u v) =
      (innerₗ (⋀[ℝ]^2 V) (exteriorPower.ιMulti ℝ 2 ![u, v])).smulRight
        (exteriorPower.ιMulti ℝ 2 ![u, v]) :=
  exteriorPower.linearMap_ext_inner_ιMulti_two fun a b c d ↦ by
    rw [(isAlgebraicCurvature_planeCurvature u v).inner_curvatureEndomorphism_ιMulti,
      LinearMap.smulRight_apply, innerₗ_apply_apply, real_inner_smul_left,
      exteriorPower.inner_ιMulti_two, exteriorPower.inner_ιMulti_two, planeCurvature_apply]

/-- The quadratic form of the bivector operator of {lean}`planeCurvature u v` is the square of the
pairing with $`u \land v`. -/
theorem inner_curvatureEndomorphism_planeCurvature (u v : V) (ω : ⋀[ℝ]^2 V) :
    ⟪curvatureEndomorphism (planeCurvature u v) ω, ω⟫ =
      ⟪exteriorPower.ιMulti ℝ 2 ![u, v], ω⟫ ^ 2 := by
  rw [curvatureEndomorphism_planeCurvature, LinearMap.smulRight_apply, innerₗ_apply_apply,
    real_inner_smul_left, sq]

/-- In an orthonormal basis, the Ricci contraction of a pair-antisymmetric four-tensor is the
sum of {lean}`curvatureEndomorphism r` pairings over $`b i \land u` and $`b i \land v`. -/
theorem ricci_eq_sum_inner_curvatureEndomorphism_of_antisymm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) (u v : V) :
    ricci r u v = ∑ i, ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![b i, u]),
      exteriorPower.ιMulti ℝ 2 ![b i, v]⟫ := by
  rw [ricci_apply_orthonormalBasis b]
  exact Finset.sum_congr rfl fun i _ ↦
    (inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂ (b i) u (b i) v).symm

/-- In an orthonormal basis, the Ricci contraction of {lean}`ofBivectorEnd T` is the sum of
$`\langle T(b(i) \wedge u), b(i) \wedge v \rangle`. -/
theorem ricci_ofBivectorEnd {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (T : Module.End ℝ (⋀[ℝ]^2 V)) (u v : V) :
    ricci (ofBivectorEnd T) u v =
      ∑ i, ⟪T (exteriorPower.ιMulti ℝ 2 ![b i, u]), exteriorPower.ιMulti ℝ 2 ![b i, v]⟫ := by
  rw [ricci_apply_orthonormalBasis b]
  simp only [ofBivectorEnd_apply]

/-- For pair-antisymmetric {lean}`r`,
$`2 \operatorname{tr}(R \circ \operatorname{symmMap}_2(A, \operatorname{id})) = \operatorname{tr}(\operatorname{compLeft}(\operatorname{ricci}(r), A))`.
-/
theorem two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) (A : Module.End ℝ V) :
    2 * LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism r ∘ₗ exteriorPower.symmMap₂ A LinearMap.id) =
      LinearMap.BilinMap.metricTrace ((ricci r).compLeft A) := by
  let b := stdOrthonormalBasis ℝ V
  rw [← b.sum_inner_ιMulti_two_eq_two_mul_trace, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  have hterm (i j : Fin (Module.finrank ℝ V)) :
      ⟪(curvatureEndomorphism r ∘ₗ exteriorPower.symmMap₂ A LinearMap.id)
          (exteriorPower.ιMulti ℝ 2 ![b i, b j]), exteriorPower.ιMulti ℝ 2 ![b i, b j]⟫ =
        (1 / 2 : ℝ) * (r ![b j, A (b i), b j, b i] + r ![b i, A (b j), b i, b j]) := by
    simp only [LinearMap.comp_apply, exteriorPower.symmMap₂_apply_ιMulti, LinearMap.id_apply,
      map_smul, map_add, real_inner_smul_left, inner_add_left,
      inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂, invOf_eq_inv]
    rw [h₁ (A (b i)) (b j), h₂ (b j) (A (b i))]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ r ![b i, A (b j), b i, b j])]
  simp_rw [LinearMap.BilinForm.compLeft_apply, ← ricci_apply_orthonormalBasis b]; ring

/-- Bivector-symmetric specialization of the {lean}`exteriorPower.symmMap₂ A LinearMap.id` trace
identity. -/
theorem IsBivectorSymmetric.two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (A : Module.End ℝ V) :
    2 * LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism r ∘ₗ exteriorPower.symmMap₂ A LinearMap.id) =
      LinearMap.BilinMap.metricTrace ((ricci r).compLeft A) :=
  two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id_of_antisymm hr.antisymm_first
      hr.antisymm_last A

/-- Algebraic-curvature specialization of the {lean}`exteriorPower.symmMap₂ A LinearMap.id` trace
identity. -/
theorem IsAlgebraicCurvature.two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (A : Module.End ℝ V) :
    2 * LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism r ∘ₗ exteriorPower.symmMap₂ A LinearMap.id) =
      LinearMap.BilinMap.metricTrace ((ricci r).compLeft A) :=
  hr.isBivectorSymmetric.two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id A

/-- For pair-antisymmetric {lean}`r`,
$`\operatorname{scalar}(r) = 2 \cdot \operatorname{tr}(\operatorname{curvatureEndomorphism}(r))`. -/
theorem scalar_eq_two_mul_trace_curvatureEndomorphism_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) :
    scalar r = 2 * LinearMap.trace ℝ (⋀[ℝ]^2 V) (curvatureEndomorphism r) := by
  simpa [scalar_apply] using
    (two_mul_trace_curvatureEndomorphism_comp_symmMap₂_id_of_antisymm h₁ h₂ LinearMap.id).symm

/-- For bivector-symmetric {lean}`r`,
$`\operatorname{scalar}(r) = 2 \cdot \operatorname{tr}(\operatorname{curvatureEndomorphism}(r))`. -/
theorem IsBivectorSymmetric.scalar_eq_two_mul_trace_curvatureEndomorphism {r : FourTensor V}
    (hr : IsBivectorSymmetric r) :
    scalar r = 2 * LinearMap.trace ℝ (⋀[ℝ]^2 V) (curvatureEndomorphism r) :=
  scalar_eq_two_mul_trace_curvatureEndomorphism_of_antisymm hr.antisymm_first hr.antisymm_last

/-- For an algebraic curvature tensor {lean}`r`,
$`\operatorname{scalar}(r) = 2 \cdot \operatorname{tr}(\operatorname{curvatureEndomorphism}(r))`. -/
theorem IsAlgebraicCurvature.scalar_eq_two_mul_trace_curvatureEndomorphism {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) :
    scalar r = 2 * LinearMap.trace ℝ (⋀[ℝ]^2 V) (curvatureEndomorphism r) :=
  hr.isBivectorSymmetric.scalar_eq_two_mul_trace_curvatureEndomorphism

/-- The scalar contraction of {lean}`ofBivectorEnd T` is $`2 \cdot \operatorname{tr} T`. -/
@[simp] theorem scalar_ofBivectorEnd (T : Module.End ℝ (⋀[ℝ]^2 V)) :
    scalar (ofBivectorEnd T) = 2 * LinearMap.trace ℝ (⋀[ℝ]^2 V) T :=
  (scalar_eq_two_mul_trace_curvatureEndomorphism_of_antisymm
    (ofBivectorEnd_antisymm_first T) (ofBivectorEnd_antisymm_last T)).trans <| by
      rw [curvatureEndomorphism_ofBivectorEnd]

end TauCeti.FourTensor

namespace ContinuousLinearMap

open TauCeti TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Pulling back a four-tensor along a continuous linear map {lean}`f : W →L[ℝ] V` pulls back
{name}`curvatureEndomorphism` via {lean}`LinearMap.adjoint (exteriorPower.map 2 f.toLinearMap)`. -/
theorem curvatureEndomorphism_compContinuousLinearMap (f : W →L[ℝ] V) (r : FourTensor V) :
    curvatureEndomorphism (r.compContinuousLinearMap fun _ ↦ f) =
      LinearMap.adjoint (exteriorPower.map 2 f.toLinearMap) ∘ₗ curvatureEndomorphism r ∘ₗ
        exteriorPower.map 2 f.toLinearMap :=
  exteriorPower.linearMap_ext_inner_ιMulti_two fun _ _ _ _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      exteriorPower.map_apply_ιMulti_two, inner_curvatureEndomorphism_ιMulti,
      compContinuousLinearMap_apply_vec, ContinuousLinearMap.coe_coe]

/-- The bivector form of the pullback of a four-tensor along {lean}`f : W →L[ℝ] V` evaluates the
bivector form of {lean}`r` on the images under {lean}`exteriorPower.map 2 f.toLinearMap`. -/
theorem inner_curvatureEndomorphism_compContinuousLinearMap (f : W →L[ℝ] V) (r : FourTensor V)
    (ω ω' : ⋀[ℝ]^2 W) :
    ⟪curvatureEndomorphism (r.compContinuousLinearMap fun _ ↦ f) ω, ω'⟫ =
      ⟪curvatureEndomorphism r (exteriorPower.map 2 f.toLinearMap ω),
        exteriorPower.map 2 f.toLinearMap ω'⟫ := by
  rw [f.curvatureEndomorphism_compContinuousLinearMap, LinearMap.comp_apply,
    LinearMap.adjoint_inner_left, LinearMap.comp_apply]

/-- Pulling back {lean}`ofBivectorEnd T` along a continuous linear map {lean}`f : W →L[ℝ] V` sends
{lean}`T` to $`\operatorname{adjoint}(M) \circ T \circ M`, where $`M` =
{lean}`exteriorPower.map 2 f.toLinearMap`. -/
theorem ofBivectorEnd_compContinuousLinearMap (f : W →L[ℝ] V)
    (T : Module.End ℝ (⋀[ℝ]^2 V)) :
    (ofBivectorEnd T).compContinuousLinearMap (fun _ ↦ f) =
      ofBivectorEnd (LinearMap.adjoint (exteriorPower.map 2 f.toLinearMap) ∘ₗ T ∘ₗ
        exteriorPower.map 2 f.toLinearMap) := by
  simp only [ofBivectorEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [f.ofExteriorSquareBilin_compContinuousLinearMap]
  congr 1
  apply bilinFormToEnd.injective
  rw [LinearEquiv.apply_symm_apply, LinearMap.BilinForm.comp,
    LinearMap.BilinForm.bilinFormToEnd_compl₁₂, LinearEquiv.apply_symm_apply]

end ContinuousLinearMap

namespace LinearIsometryEquiv

open TauCeti TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- {name}`curvatureEndomorphism` is equivariant under linear isometric equivalences. -/
theorem map_comp_curvatureEndomorphism_compContinuousLinearMap
    (e : W ≃ₗᵢ[ℝ] V) (r : FourTensor V) :
    exteriorPower.map 2 e.toLinearIsometry.toLinearMap ∘ₗ
        curvatureEndomorphism
          (r.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) =
      curvatureEndomorphism r ∘ₗ exteriorPower.map 2 e.toLinearIsometry.toLinearMap := by
  have hadj : exteriorPower.map 2 e.toLinearIsometry.toLinearMap ∘ₗ
      LinearMap.adjoint (exteriorPower.map 2 e.toLinearIsometry.toLinearMap) = LinearMap.id :=
    exteriorPower.linearMap_ext_inner_ιMulti_two fun _ _ z w ↦ by
      have hzw : exteriorPower.ιMulti ℝ 2 ![z, w] =
          exteriorPower.map 2 e.toLinearIsometry.toLinearMap
            (exteriorPower.ιMulti ℝ 2 ![e.symm z, e.symm w]) := by
        rw [exteriorPower.map_apply_ιMulti_two]; simp
      rw [LinearMap.comp_apply, hzw, exteriorPower.inner_map_map e.toLinearIsometry,
        LinearMap.adjoint_inner_left, ← hzw, LinearMap.id_apply]
  rw [e.toLinearIsometry.toContinuousLinearMap.curvatureEndomorphism_compContinuousLinearMap,
    LinearIsometry.toLinearMap_toContinuousLinearMap, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, hadj, LinearMap.id_comp]

end LinearIsometryEquiv
