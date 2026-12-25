/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Prod.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit laws of the graded tensor product of Clifford modules

A zero space is a unit for the graded tensor product {name}`AlgHom.cliffordProdTensor`, provided the
first factor carries the trivial grading.

* *Left unit.* If $`M_1` is the zero space, its vectors act by zero, so with the grading
  $`\gamma = 1` of $`E` a vector $`(0, w)` acts on $`E \otimes F` by $`1 \otimes c_2(w)`. The whole
  action is then $`1 \otimes \rho_2`, after deleting the zero summand with
  {name}`QuadraticMap.IsometryEquiv.uniqueProd`. For $`E = R` the left unitor
  $`R \otimes F \simeq F` intertwines the two actions.
* *Right unit.* If $`M_2` is the zero space, a vector $`(v, 0)` acts by $`c_1(v) \otimes 1`,
  whatever the grading $`\gamma` of $`E`, and the whole action is $`\rho_1 \otimes 1` after deleting
  the zero summand with {name}`QuadraticMap.IsometryEquiv.prodUnique`. For $`F = R` the right unitor
  $`E \otimes R \simeq E` intertwines the two actions.

For the chirality grading of a spinor module, the zero space with its positive orientation has
$`\Gamma = 1`
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Complex")}`CliffordAlgebra.complexVolume_positiveOrientation`),
so it is a two-sided unit. With the negative orientation, $`\Gamma = -1` and
$`c(0, w) = -1 \otimes c_2(w)`, which the left unitor carries to $`-c_2(w)` rather than $`c_2(w)`:
the unit is the positively oriented point. No finiteness or invertibility of two is needed.

## Main results

* {forward}`AlgHom.cliffordProdTensor_eq_lTensor`: for $`M_1 = 0` and $`\gamma = 1`, the action is
  $`1 \otimes \rho_2`.
* {forward}`AlgHom.lid_cliffordProdTensor`: for $`M_1 = 0`, $`E = R` and $`\gamma = 1`, the left
  unitor intertwines the actions.
* {forward}`AlgHom.cliffordProdTensor_eq_rTensor`: for $`M_2 = 0`, the action is
  $`\rho_1 \otimes 1`.
* {forward}`AlgHom.rid_cliffordProdTensor`: for $`M_2 = 0` and $`F = R`, the right unitor
  intertwines the actions.

## References

* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 2nd ed. (2007), Definition 2.2.42.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1 and §5.
-/

public section

open TensorProduct CliffordAlgebra

namespace AlgHom

variable {R M₁ M₂ E F : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

section Left

variable [Unique M₁] (ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End R E)
  (ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End R F)

/-- *Left unit law of the graded tensor product.* If {lean}`M₁` is the zero space and {lean}`E`
carries the trivial grading $`\gamma = 1`, then {lean}`CliffordAlgebra (Q₁.prod Q₂)` acts on
$`E \otimes F` by $`1 \otimes \rho_2`, after deleting the zero summand with
{name}`QuadraticMap.IsometryEquiv.uniqueProd`. -/
theorem cliffordProdTensor_eq_lTensor (a : CliffordAlgebra (Q₁.prod Q₂)) :
    cliffordProdTensor ρ₁ 1 (one_mul 1)
        (fun v ↦ by simp [Subsingleton.elim v 0]) ρ₂ a =
      (ρ₂ (map (QuadraticMap.IsometryEquiv.uniqueProd Q₁ Q₂).toIsometry a)).lTensor E := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
  | ι x =>
    simp [cliffordProdTensor_ι, Subsingleton.elim x.1 0, LinearMap.lTensor_def,
      Module.End.one_eq_id]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, LinearMap.lTensor_add]
  | mul a b ha hb => rw [map_mul, ha, hb, map_mul, map_mul, LinearMap.lTensor_mul]

/-- *The left unitor intertwines the graded tensor product with the second factor.* If {lean}`M₁` is
the zero space acting on $`E = R` with the trivial grading, then $`R \otimes F \simeq F`,
$`r \otimes f \mapsto r \cdot f`, carries the action of {lean}`a` to that of its image in
{lean}`CliffordAlgebra Q₂` under {name}`QuadraticMap.IsometryEquiv.uniqueProd`. -/
theorem lid_cliffordProdTensor (ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End R R)
    (a : CliffordAlgebra (Q₁.prod Q₂)) (z : R ⊗[R] F) :
    TensorProduct.lid R F
        (cliffordProdTensor ρ₁ 1 (one_mul 1)
          (fun v ↦ by simp [Subsingleton.elim v 0]) ρ₂ a z) =
      ρ₂ (map (QuadraticMap.IsometryEquiv.uniqueProd Q₁ Q₂).toIsometry a)
        (TensorProduct.lid R F z) := by
  rw [cliffordProdTensor_eq_lTensor]
  induction z using TensorProduct.inductionOn with
  | tmul r f => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Left

section Right

variable [Unique M₂] (ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End R E) (γ : Module.End R E)
  (hγ : γ * γ = 1) (hγρ : ∀ v, γ * ρ₁ (ι Q₁ v) = -(ρ₁ (ι Q₁ v) * γ))
  (ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End R F)

/-- *Right unit law of the graded tensor product.* If {lean}`M₂` is the zero space, then
{lean}`CliffordAlgebra (Q₁.prod Q₂)` acts on $`E \otimes F` by $`\rho_1 \otimes 1`, after deleting
the zero summand with {name}`QuadraticMap.IsometryEquiv.prodUnique`, whatever the grading of
{lean}`E`. -/
theorem cliffordProdTensor_eq_rTensor (a : CliffordAlgebra (Q₁.prod Q₂)) :
    cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ a =
      (ρ₁ (map (QuadraticMap.IsometryEquiv.prodUnique Q₁ Q₂).toIsometry a)).rTensor F := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
  | ι x =>
    simp [cliffordProdTensor_ι, Subsingleton.elim x.2 0]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, LinearMap.rTensor_add]
  | mul a b ha hb => rw [map_mul, ha, hb, map_mul, map_mul, LinearMap.rTensor_mul]

/-- *The right unitor intertwines the graded tensor product with the first factor.* If {lean}`M₂` is
the zero space acting on $`F = R`, then $`E \otimes R \simeq E`, $`e \otimes r \mapsto r \cdot e`,
carries the action of {lean}`a` to that of its image in {lean}`CliffordAlgebra Q₁` under
{name}`QuadraticMap.IsometryEquiv.prodUnique`. -/
theorem rid_cliffordProdTensor (ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End R R)
    (a : CliffordAlgebra (Q₁.prod Q₂)) (z : E ⊗[R] R) :
    TensorProduct.rid R E (cliffordProdTensor ρ₁ γ hγ hγρ ρ₂ a z) =
      ρ₁ (map (QuadraticMap.IsometryEquiv.prodUnique Q₁ Q₂).toIsometry a)
        (TensorProduct.rid R E z) := by
  rw [cliffordProdTensor_eq_rTensor]
  induction z using TensorProduct.inductionOn with
  | tmul e r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Right

end AlgHom
