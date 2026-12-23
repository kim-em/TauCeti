/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation kernels in $`C(X, A)` and $`C_0(Y, A)` as closed ideals

For a non-unital complex C⋆-algebra $`A`, the kernel $`\ker \varphi` of a $`\star`-homomorphism
$`\varphi` is a closed two-sided ideal, hence itself a $`\star`-algebra
({name}`TwoSidedIdeal.instStar`). This file identifies the kernels of point evaluations with the
evaluation-kernel subalgebras of {module}`TauCeti.Topology.ContinuousMap.Ideals` and with $`C_0` of
an open subspace omitting one point.

## Main declarations

* {forward}`ContinuousMap.evalKerSubalgebraEquivKerEval`: for compact $`X` and $`x : X`,
  $`\operatorname{evalKerSubalgebra}(\mathbb{C}, A, x) \simeq_{\star\mathrm{a}[\mathbb{C}]} \ker(\operatorname{evalNonUnitalStarAlgHom}(\mathbb{C}, A, x))`.
* {forward}`ZeroAtInftyContinuousMap.equivKerEvalOfRangeComplSingleton`: for an open embedding
  $`e : X \to Y` into an $`R_1` space whose range omits only $`y_0`, extension by zero gives
  $`C_0(X, A) \simeq_{\star\mathrm{a}[\mathbb{C}]} \ker(\operatorname{evalNonUnitalStarAlgHom}(\mathbb{C}, A, y_0))`.
-/

public section

open Set Topology
open scoped ZeroAtInfty

namespace ContinuousMap

/-- For a compact space {lean}`X` and $`x : X`, {lean}`ContinuousMap.evalKerSubalgebra ℂ A x` is
$`\star`-isomorphic to the closed two-sided kernel ideal
{lean}`TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)`. -/
def evalKerSubalgebraEquivKerEval (X A : Type*) [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] (x : X) :
    evalKerSubalgebra ℂ A x ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) where
  toFun F := ⟨F.val, (TwoSidedIdeal.mem_ker _).mpr <| by
    simpa using mem_evalKerSubalgebra.mp F.property⟩
  invFun F := ⟨F.val, mem_evalKerSubalgebra.mpr <| by
    simpa using (TwoSidedIdeal.mem_ker _).mp F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X) (F : evalKerSubalgebra ℂ A x) :
    ((evalKerSubalgebraEquivKerEval X A x F :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) : C(X, A)) = F.val := (rfl)

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_symm_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X)
    (F : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) :
    (((evalKerSubalgebraEquivKerEval X A x).symm F : evalKerSubalgebra ℂ A x) : C(X, A)) =
      F.val := (rfl)

end ContinuousMap

namespace ZeroAtInftyContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y]
  {e : X → Y} {y₀ : Y}

/-- When an open embedding $`e : X \to Y` into an $`R_1` space misses only the point {lean}`y₀`,
extension by zero identifies $`C_0(X, A)` with
{lean}`TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)`. -/
noncomputable def equivKerEvalOfRangeComplSingleton (A : Type*) [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) :
    C₀(X, A) ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀) :=
  (extendZeroStarAlgEquiv ℂ A he).trans
    { toFun g := ⟨g.val, (TwoSidedIdeal.mem_ker _).mpr <| by
        simpa using mem_zeroOnComplRangeSubalgebra.mp g.property y₀ ((hcompl y₀).mpr rfl)⟩
      invFun g := ⟨g.val, mem_zeroOnComplRangeSubalgebra.mpr fun y hy => by
        simpa [(hcompl y).mp hy] using
          (TwoSidedIdeal.mem_ker (evalNonUnitalStarAlgHom ℂ A y₀)).mp g.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }

@[simp] theorem coe_equivKerEvalOfRangeComplSingleton_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) (f : C₀(X, A)) :
    ((equivKerEvalOfRangeComplSingleton A he hcompl f :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) : C₀(Y, A)) = extendZero he f := by
  simp [equivKerEvalOfRangeComplSingleton]

@[simp] theorem equivKerEvalOfRangeComplSingleton_symm_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀)
    (g : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) (x : X) :
    (equivKerEvalOfRangeComplSingleton A he hcompl).symm g x = (g : C₀(Y, A)) (e x) :=
  extendZeroStarAlgEquiv_symm_apply he _ x

end ZeroAtInftyContinuousMap
