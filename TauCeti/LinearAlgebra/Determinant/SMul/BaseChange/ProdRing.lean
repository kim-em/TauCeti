/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.LinearAlgebra.Determinant.SMul.ProdRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a scalar action after base change, over a product of rings

Let $`V_1` be an $`E_1`-module and $`V_2` an $`E_2`-module, both free of the same finite rank and
with a commuting action of a commutative $`F`-algebra $`k`, so that $`E_1 \times E_2` acts on
$`V_1 \times V_2` componentwise ({name}`TauCeti.prodModule`) and $`V_1 \times V_2` is free over it.
After base change to a commutative $`F`-algebra $`R`, the determinant of the scalar action is
computed componentwise: for $`a \in k \otimes_F R`, under
$`(E_1 \times E_2) \otimes_F R \simeq (E_1 \otimes_F R) \times (E_2 \otimes_F R)` (Mathlib's
{name}`TensorProduct.prodLeft`),

$`\det_{(E_1 \times E_2) \otimes R}(a | V_1 \times V_2) = (\det_{E_1 \otimes R}(a | V_1), \det_{E_2 \otimes R}(a | V_2))`

({forward}`TauCeti.prodLeft_smulDetBaseChange_prodModule`). On $`R = F` and $`a \otimes 1` this is
{name}`TauCeti.smulDet_prodModule`. The projection {name}`AlgHom.fst` sends the matrix of $`a \in k`
in the basis $`(b_1 i, b_2 i)` to its matrix on $`V_1` in the basis $`b_1`, so
$`\operatorname{fst} \otimes \operatorname{id}` sends the determinant on $`V_1 \times V_2` to that
on $`V_1` ({name}`TauCeti.map_smulDetBaseChange_of_map_smulMatrixEntry`), and likewise for
{name}`AlgHom.snd`.

## Main results

* {forward}`TauCeti.map_fst_smulDetBaseChange_prodModule`,
  {forward}`TauCeti.map_snd_smulDetBaseChange_prodModule`: the components of the determinant after
  base change on $`V_1 \times V_2`.
* {forward}`TauCeti.prodLeft_smulDetBaseChange_prodModule`: the determinant after base change is
  computed componentwise.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule
  TauCeti.isScalarTower_prodModule

namespace TauCeti

variable {F E₁ E₂ V₁ V₂ : Type*} [CommRing F] [CommRing E₁] [CommRing E₂] [Algebra F E₁]
  [Algebra F E₂] [AddCommGroup V₁] [AddCommGroup V₂] [Module E₁ V₁] [Module E₂ V₂] [Module F V₁]
  [Module F V₂] [IsScalarTower F E₁ V₁] [IsScalarTower F E₂ V₂]

variable {k R : Type*} [CommRing k] [Algebra F k] [Module k V₁] [Module k V₂]
  [SMulCommClass E₁ k V₁] [SMulCommClass E₂ k V₂] [IsScalarTower F k V₁] [IsScalarTower F k V₂]
  [CommRing R] [Algebra F R]

variable [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
  [Module.Free E₂ V₂] [Module.Finite E₂ V₂]

/-- *The first component of the determinant after base change over a product of rings.* If
{lean}`V₁` and {lean}`V₂` are free of the same finite rank, then for $`a \in k \otimes_F R`,
$`\operatorname{fst} \otimes \operatorname{id}` sends
$`\det_{(E_1 \times E_2) \otimes R}(a | V_1 \times V_2)` to $`\det_{E_1 \otimes R}(a | V_1)`. -/
theorem map_fst_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.fst F E₁ E₂) (AlgHom.id F R)
        (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      smulDetBaseChange F E₁ k V₁ R a := by
  classical
  -- The entries of the matrix of `x` in the basis `(b₁ i, b₂ i)` have first components the
  -- entries of its matrix in `b₁`.
  let b₁ := Module.finBasisOfFinrankEq E₁ V₁ rfl
  refine map_smulDetBaseChange_of_map_smulMatrixEntry _
    (b₁.prodModule (Module.finBasisOfFinrankEq E₂ V₂ h.symm)) b₁ (fun x i j ↦ ?_) a
  simp [LinearMap.toMatrix_apply]

/-- *The second component of the determinant after base change over a product of rings.* If
{lean}`V₁` and {lean}`V₂` are free of the same finite rank, then for $`a \in k \otimes_F R`,
$`\operatorname{snd} \otimes \operatorname{id}` sends
$`\det_{(E_1 \times E_2) \otimes R}(a | V_1 \times V_2)` to $`\det_{E_2 \otimes R}(a | V_2)`. -/
theorem map_snd_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.snd F E₁ E₂) (AlgHom.id F R)
        (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      smulDetBaseChange F E₂ k V₂ R a := by
  classical
  -- The entries of the matrix of `x` in the basis `(b₁ i, b₂ i)` have second components the
  -- entries of its matrix in `b₂`.
  let b₂ := Module.finBasisOfFinrankEq E₂ V₂ h.symm
  refine map_smulDetBaseChange_of_map_smulMatrixEntry _
    ((Module.finBasisOfFinrankEq E₁ V₁ rfl).prodModule b₂) b₂ (fun x i j ↦ ?_) a
  simp [LinearMap.toMatrix_apply]

/-- *The determinant after base change over a product of rings.* If {lean}`V₁` and {lean}`V₂` are
free of the same finite rank, then for $`a \in k \otimes_F R`, under
$`(E_1 \times E_2) \otimes R \simeq (E_1 \otimes R) \times (E_2 \otimes R)`,
$`\det_{(E_1 \times E_2) \otimes R}(a | V_1 \times V_2) = (\det_{E_1 \otimes R}(a | V_1), \det_{E_2 \otimes R}(a | V_2))`.
-/
theorem prodLeft_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    TensorProduct.prodLeft F F E₁ E₂ R (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      (smulDetBaseChange F E₁ k V₁ R a, smulDetBaseChange F E₂ k V₂ R a) := by
  rw [← map_fst_smulDetBaseChange_prodModule h, ← map_snd_smulDetBaseChange_prodModule h]
  -- `prodLeft` is `(fst ⊗ id, snd ⊗ id)`.
  induction smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a with
  | tmul c r =>
    obtain ⟨c₁, c₂⟩ := c
    simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]

end TauCeti
