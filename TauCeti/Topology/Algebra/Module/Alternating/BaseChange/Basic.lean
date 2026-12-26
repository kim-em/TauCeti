/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars for alternating one- and two-forms

Let $`E` and $`F` be topological modules over a commutative ring $`\mathbb{k}`, where $`F` is also a
module over a commutative $`\mathbb{k}`-algebra $`A`. A continuous alternating one-form $`\alpha`
from $`E` to $`F` has an $`A`-linear extension from $`A \otimes_{\mathbb{k}} E` to $`F`, and a
continuous alternating two-form $`\omega` from $`E` to $`F` in two variables has an $`A`-bilinear
extension to $`A \otimes_{\mathbb{k}} E`, which is again alternating. For $`\mathbb{k} = \mathbb{R}`
and $`A = \mathbb{C}` these are the complex-multilinear extensions of complex-valued real forms to
the complexification of $`E`. They evaluate complex-valued differential forms on complexified
tangent vectors, such as those of type $`(1,0)` and $`(0,1)`.

## Main declarations

* {forward}`ContinuousAlternatingMap.liftBaseChangeFinOne`: the $`A`-linear extension of a one-form.
* {forward}`ContinuousAlternatingMap.liftBaseChangeFinTwo`: the $`A`-bilinear extension of a
  two-form, through {name}`LinearMap.BilinMap.liftBaseChange`.
* {forward}`ContinuousAlternatingMap.liftBaseChangeFinTwo_apply_of_eq_smul`: a relation
  $`\omega(v, w) = c \cdot \alpha(N(v, w))` between a two-form and a one-form persists to their
  extensions.
* {forward}`ContinuousAlternatingMap.liftBaseChangeFinTwo_swap`,
  {forward}`ContinuousAlternatingMap.liftBaseChangeFinTwo_self`: the extension of a two-form is
  antisymmetric and alternating.
-/

public section

open TensorProduct
open LinearMap (BilinMap)

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  (A : Type*) [CommSemiring A] [Algebra 𝕜 A] [Module A F] [IsScalarTower 𝕜 A F]

/-- The {lean}`A`-linear extension {lean}`A ⊗[𝕜] E →ₗ[A] F` of a one-form
{lean}`α : E [⋀^Fin 1]→L[𝕜] F` with values in an {lean}`A`-module. -/
noncomputable def liftBaseChangeFinOne (α : E [⋀^Fin 1]→L[𝕜] F) : A ⊗[𝕜] E →ₗ[A] F :=
  ((ofSubsingleton 𝕜 E F (0 : Fin 1)).symm α).toLinearMap.liftBaseChange A

/-- The extension of a one-form is {name}`LinearMap.liftBaseChange` of the underlying linear map. -/
theorem liftBaseChangeFinOne_def (α : E [⋀^Fin 1]→L[𝕜] F) :
    α.liftBaseChangeFinOne A =
      ((ofSubsingleton 𝕜 E F (0 : Fin 1)).symm α).toLinearMap.liftBaseChange A :=
  (rfl)

@[simp]
theorem liftBaseChangeFinOne_tmul (α : E [⋀^Fin 1]→L[𝕜] F) (a : A) (v : E) :
    α.liftBaseChangeFinOne A (a ⊗ₜ v) = a • α ![v] := by
  simp [liftBaseChangeFinOne, Matrix.vec_single_eq_const]

/-- The {lean}`A`-bilinear extension of a two-form {lean}`ω : E [⋀^Fin 2]→L[𝕜] F` with values in an
{lean}`A`-module: the extension {name}`LinearMap.BilinMap.liftBaseChange` of
{lean}`fun ((v, w) : E × E) ↦ ω ![v, w]`.
-/
noncomputable def liftBaseChangeFinTwo (ω : E [⋀^Fin 2]→L[𝕜] F) : BilinMap A (A ⊗[𝕜] E) F :=
  BilinMap.liftBaseChange A <| LinearMap.mk₂ 𝕜 (fun v w ↦ ω ![v, w])
    (fun v₁ v₂ w ↦ ω.toAlternatingMap.map_vecCons_add ![w] v₁ v₂)
    (fun c v w ↦ ω.toAlternatingMap.map_vecCons_smul ![w] c v)
    (fun v w₁ w₂ ↦ (ω.toAlternatingMap.curryLeft v).map_vecCons_add ![] w₁ w₂)
    (fun c v w ↦ (ω.toAlternatingMap.curryLeft v).map_vecCons_smul ![] c w)

@[simp]
theorem liftBaseChangeFinTwo_tmul (ω : E [⋀^Fin 2]→L[𝕜] F) (a b : A) (v w : E) :
    ω.liftBaseChangeFinTwo A (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) • ω ![v, w] := by
  simp only [liftBaseChangeFinTwo, BilinMap.liftBaseChange_tmul]
  -- `LinearMap.mk₂_apply` does not fire here; the bilinear map evaluates by definition.
  rfl

/-- An {lean}`A`-bilinear map on $`A \otimes_{\mathbb{k}} E` is the extension of a two-form
{lean}`ω` exactly when it agrees with {lean}`ω` on the vectors $`1 \otimes v`. -/
theorem eq_liftBaseChangeFinTwo_iff {B : BilinMap A (A ⊗[𝕜] E) F} {ω : E [⋀^Fin 2]→L[𝕜] F} :
    B = ω.liftBaseChangeFinTwo A ↔ ∀ v w, B (1 ⊗ₜ v) (1 ⊗ₜ w) = ω ![v, w] :=
  BilinMap.eq_liftBaseChange_iff

variable {E' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] in
/-- If a two-form {lean}`ω` and a one-form {lean}`α` satisfy
$`\omega(v, w) = c \cdot \alpha(N(v, w))` for an {lean}`𝕜`-bilinear map {lean}`N` and a scalar
$`c : A`, then so do their {lean}`A`-linear extensions, with {lean}`N` extended {lean}`A`-bilinearly
by {name}`LinearMap.BilinMap.baseChange`. -/
theorem liftBaseChangeFinTwo_apply_of_eq_smul {ω : E [⋀^Fin 2]→L[𝕜] F}
    {α : E' [⋀^Fin 1]→L[𝕜] F} {N : BilinMap 𝕜 E E'} {c : A}
    (h : ∀ v w, ω ![v, w] = c • α ![N v w]) (X Y : A ⊗[𝕜] E) :
    ω.liftBaseChangeFinTwo A X Y =
      c • α.liftBaseChangeFinOne A (BilinMap.baseChange A N X Y) := by
  have h' : ω.liftBaseChangeFinTwo A =
      (BilinMap.baseChange A N).compr₂ (c • α.liftBaseChangeFinOne A) :=
    ((eq_liftBaseChangeFinTwo_iff A).2 fun v w ↦ by simp [h]).symm
  simpa using LinearMap.congr_fun₂ h' X Y

/-- The {lean}`A`-bilinear extension of a two-form is antisymmetric. -/
theorem liftBaseChangeFinTwo_swap (ω : E [⋀^Fin 2]→L[𝕜] F) (X Y : A ⊗[𝕜] E) :
    ω.liftBaseChangeFinTwo A Y X = -ω.liftBaseChangeFinTwo A X Y := by
  have h : (ω.liftBaseChangeFinTwo A).flip = -ω.liftBaseChangeFinTwo A := by
    ext v w
    simpa using ω.apply_vecCons_swap v w
  simpa using LinearMap.congr_fun₂ h X Y

/-- The {lean}`A`-bilinear extension of a two-form is alternating: it vanishes on equal arguments.
-/
@[simp]
theorem liftBaseChangeFinTwo_self (ω : E [⋀^Fin 2]→L[𝕜] F) (X : A ⊗[𝕜] E) :
    ω.liftBaseChangeFinTwo A X X = 0 := by
  induction X using TensorProduct.inductionOn with
  | tmul a v => simp [ω.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)]
  | add X Y hX hY => simp [hX, hY, liftBaseChangeFinTwo_swap A ω X Y]

end ContinuousAlternatingMap
