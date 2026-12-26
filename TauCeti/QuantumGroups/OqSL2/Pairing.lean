/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Star
public import TauCeti.QuantumGroups.UqSl2.FundamentalRep
public import TauCeti.QuantumGroups.UqSl2.Hopf
import TauCeti.QuantumGroups.UqSl2.Channel.Native
import TauCeti.Algebra.Coalgebra.Convolution.Scalar
import TauCeti.Algebra.HopfAlgebra.Antipode
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf pairing of $`U_q(sl_2)` and $`O_q(\operatorname{SL}_2)`

For $`q - q^{-1} \ne 0` and a unit $`\beta`, this file constructs the bilinear form
{forward}`TauCeti.UqSl2.hopfPairing` at hq and $`\beta`, a $`\mathbb{C}`-linear map
$`U_q(sl_2) \to_{\mathbb{C}} O_q(\operatorname{SL}_2) \to_{\mathbb{C}} \mathbb{C}`,
determined by the matrix coefficients of the fundamental representation $`\rho`, given by
{name}`TauCeti.UqSl2.fundamentalRep` at q, hq and $`\beta`,

$`\langle x, u_{ij}\rangle = \rho(x)_{ij}`,

where $`u = [[a, b], [c, d]]` is the fundamental matrix of $`O_q(\operatorname{SL}_2)`. On the
generators, $`\langle K, u\rangle = \operatorname{diag}(q, q^{-1})`,
$`\langle E, u\rangle = [[0, \beta], [0, 0]]` and
$`\langle F, u\rangle = [[0, 0], [\beta^{-1}, 0]]`; for real $`q > 0` and $`\beta = q^{-1/2}` these
are the matrix coefficients of the positive ladder module $`L_1^+` in the orthonormal basis of its
invariant inner product ({name}`TauCeti.UqSl2.fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis`).

It is a Hopf pairing:

* $`\langle x, f g\rangle = \sum \langle x_{(1)}, f\rangle \langle x_{(2)}, g\rangle` and
  $`\langle x, 1\rangle = \varepsilon(x)`;
* $`\langle x y, f\rangle = \sum \langle x, f_{(1)}\rangle \langle y, f_{(2)}\rangle` and
  $`\langle1, f\rangle = \varepsilon(f)`;
* $`\langle S x, f\rangle = \langle x, S f\rangle`.

For a real parameter and a unitary basis normalization, it also respects the compact star
structures: $`\langle x^*, f\rangle = \overline{\langle x, S(f)^*\rangle}`, or equivalently
$`\langle x, f^*\rangle = \overline{\langle S(x)^*, f\rangle}`.

It is the only bilinear form satisfying the first pair of equations with these values on the
fundamental matrix ({forward}`TauCeti.UqSl2.eq_hopfPairing`).

## Main definitions

* {forward}`TauCeti.UqSl2.hopfPairing`: the pairing, as a bilinear map.

## Main results

* {forward}`TauCeti.UqSl2.hopfPairing_fundamentalMatrix`:
  $`\langle x, u_{ij}\rangle = \rho(x)_{ij}`, with the {attr}`@[simp]` forms
  {forward (full := TauCeti.UqSl2.hopfPairing_a)}`hopfPairing_a`,
  {forward (full := TauCeti.UqSl2.hopfPairing_b)}`hopfPairing_b`,
  {forward (full := TauCeti.UqSl2.hopfPairing_c)}`hopfPairing_c`,
  {forward (full := TauCeti.UqSl2.hopfPairing_d)}`hopfPairing_d`.
* {forward}`TauCeti.UqSl2.hopfPairing_mul_right`, {forward}`TauCeti.UqSl2.hopfPairing_one_right`,
  {forward}`TauCeti.UqSl2.hopfPairing_mul_left`, {forward}`TauCeti.UqSl2.hopfPairing_one_left`: the
  four Hopf pairing equations.
* {forward}`TauCeti.UqSl2.hopfPairing_antipode`: compatibility with the antipodes.
* {forward}`TauCeti.UqSl2.hopfPairing_star_left`, {forward}`TauCeti.UqSl2.hopfPairing_star_right`:
  compatibility with the compact involutions, including the orthonormal normalization for positive
  real $`q` in {forward}`TauCeti.UqSl2.hopfPairing_star_left_normalized` and
  {forward}`TauCeti.UqSl2.hopfPairing_star_right_normalized`.
* {forward}`TauCeti.UqSl2.eq_hopfPairing`: uniqueness of the pairing.

## Implementation notes

The pairing is built as an algebra map from $`O_q(\operatorname{SL}_2)` into the convolution algebra
of linear functionals on $`U_q(sl_2)`, sending $`u_{ij}` to the coefficient functional
$`x \mapsto \rho(x)_{ij}`. The defining relations of $`O_q(\operatorname{SL}_2)` hold for these
functionals because the vector $`v_0 \otimes v_1 - q\, v_1 \otimes v_0` of
$`\mathbb{C}^2 \otimes \mathbb{C}^2` and the functional with the same coordinates are invariant
under $`(\rho \otimes \rho) \circ \Delta`. The vector's coordinates are taken from
{forward_lean (ns := TauCeti.UqSl2)}`ladderTensorSquareCup` via
{name (full := TauCeti.UqSl2.ladderTensorSquareBasis_repr_ladderTensorSquareCup)}`ladderTensorSquareBasis_repr_ladderTensorSquareCup`.
The products of two coefficient functionals are the entries of $`(\rho \otimes \rho)(\Delta x)`, and
the two invariance statements, read entry by entry, are four relations each, which together give the
seven relations of $`O_q(\operatorname{SL}_2)`. The equations on the $`U_q(sl_2)` side then hold on
the generators of $`O_q(\operatorname{SL}_2)` by multiplicativity of $`\rho` and its antipode
formula, and extend because both sides are algebra maps (respectively anti-multiplicative) in $`f`.

## References

* A. Klimyk and K. Schmüdgen, _Quantum Groups and Their Representations_, Springer, 1997,
  Chapter 4, for the dual pairing of $`U_q(sl_2)` and $`O(\operatorname{SL}_q(2))`.
* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Section VII.4, for the duality
  between $`U_q(sl_2)` and $`\operatorname{SL}_q(2)`.
-/

public section

open scoped TensorProduct
open Matrix WithConv

namespace TauCeti.UqSl2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)

/-- The matrix coefficient $`x \mapsto \rho(x)_{ij}` of the fundamental representation. -/
private noncomputable def coeff (i j : Fin 2) : WithConv (UqSl2 q →ₗ[ℂ] ℂ) :=
  toConv (Matrix.entryLinearMap ℂ ℂ i j ∘ₗ (fundamentalRep q hq β).toLinearMap)

private theorem coeff_apply (i j : Fin 2) (x : UqSl2 q) :
    coeff hq β i j x = fundamentalRep q hq β x i j := (rfl)

variable [Fact (q ≠ 0)]

/-- The tensor square $`x \mapsto (\rho \otimes \rho)(\Delta x)` of the fundamental representation,
as $`4 \times 4` matrices indexed by {lean}`Fin 2 × Fin 2`. -/
private noncomputable def tensorRep : UqSl2 q →ₐ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Algebra.TensorProduct.lmul' ℂ (S := ℂ)).mapMatrix.comp <|
    (Matrix.kroneckerTMulAlgEquiv (Fin 2) (Fin 2) ℂ ℂ ℂ ℂ).toAlgHom.comp <|
      (Algebra.TensorProduct.map (fundamentalRep q hq β) (fundamentalRep q hq β)).comp
        (Bialgebra.comulAlgHom ℂ (UqSl2 q))

private theorem tensorRep_apply (x : UqSl2 q) (i k j l : Fin 2) :
    tensorRep hq β x (i, k) (j, l) = (coeff hq β i j * coeff hq β k l) x := by
  rw [LinearMap.convMul_apply]
  simp only [tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.inductionOn with
  | tmul y z => simp [coeff_apply]
  | add s t hs ht => simp_all

/-- $`v_0 \otimes v_1 - q v_1 \otimes v_0` is an invariant vector of the tensor square. -/
private theorem tensorRep_mulVec_cup (x : UqSl2 q) :
    tensorRep hq β x *ᵥ (⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) =
      Coalgebra.counit (R := ℂ) x •
        (⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) := by
  induction x using UqSl2.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | generator g =>
    have hq0 : q ≠ 0 := Fact.out
    cases g <;> ext ⟨i, k⟩ <;> fin_cases i <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorRep_apply, coeff_apply,
        ladderTensorSquareBasis_repr_ladderTensorSquareCup, hq0, mul_comm]
  | mul x y hx hy =>
    rw [map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hx, smul_smul,
      Bialgebra.counit_mul,
      mul_comm]
  | add x y hx hy => rw [map_add, Matrix.add_mulVec, hx, hy, map_add, add_smul]

/-- The functional with the coordinates of $`v_0 \otimes v_1 - q v_1 \otimes v_0` is invariant for
the tensor square. -/
private theorem cup_vecMul_tensorRep (x : UqSl2 q) :
    (⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) ᵥ* tensorRep hq β x =
      Coalgebra.counit (R := ℂ) x •
        (⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) := by
  induction x using UqSl2.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul]
  | generator g =>
    have hq0 : q ≠ 0 := Fact.out
    cases g <;> ext ⟨i, k⟩ <;> fin_cases i <;> fin_cases k <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, tensorRep_apply, coeff_apply,
        ladderTensorSquareBasis_repr_ladderTensorSquareCup, hq0, mul_comm]
  | mul x y hx hy =>
    rw [map_mul, ← Matrix.vecMul_vecMul, hx, Matrix.smul_vecMul, hy, smul_smul,
      Bialgebra.counit_mul]
  | add x y hx hy => rw [map_add, Matrix.vecMul_add, hx, hy, map_add, add_smul]

/-- Invariance of the vector, as relations among coefficient functionals. -/
private theorem coeff_relation_of_cup (i k : Fin 2) :
    coeff hq β i 0 * coeff hq β k 1 - q • (coeff hq β i 1 * coeff hq β k 0) =
      algebraMap ℂ _ ((⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) (i, k)) := by
  ext x
  have h := congrFun (tensorRep_mulVec_cup hq β x) (i, k)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    ladderTensorSquareBasis_repr_ladderTensorSquareCup,
    tensorRep_apply] at h
  simp only [WithConv.ofConv_sub, WithConv.ofConv_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.convAlgebraMap_apply, ladderTensorSquareBasis_repr_ladderTensorSquareCup]
  fin_cases i <;> fin_cases k <;> simp at h ⊢ <;> linear_combination h

/-- Invariance of the functional, as relations among coefficient functionals. -/
private theorem coeff_relation_of_cap (j l : Fin 2) :
    coeff hq β 0 j * coeff hq β 1 l - q • (coeff hq β 1 j * coeff hq β 0 l) =
      algebraMap ℂ _ ((⇑((ladderTensorSquareBasis q).repr (ladderTensorSquareCup q))) (j, l)) := by
  ext x
  have h := congrFun (cup_vecMul_tensorRep hq β x) (j, l)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    ladderTensorSquareBasis_repr_ladderTensorSquareCup,
    tensorRep_apply] at h
  simp only [WithConv.ofConv_sub, WithConv.ofConv_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.convAlgebraMap_apply, ladderTensorSquareBasis_repr_ladderTensorSquareCup]
  fin_cases j <;> fin_cases l <;> simp at h ⊢ <;> linear_combination h

/-- The coefficient functionals of $`b` and $`c` commute. -/
private theorem coeff_b_mul_coeff_c :
    coeff hq β 0 1 * coeff hq β 1 0 = coeff hq β 1 0 * coeff hq β 0 1 := by
  have h := (coeff_relation_of_cup hq β 0 1).trans (coeff_relation_of_cap hq β 0 1).symm
  have hq0 : q ≠ 0 := Fact.out
  simpa [smul_smul, hq0] using congrArg (q⁻¹ • ·) (sub_right_injective h)

/-- The coefficient functionals satisfy the defining relations of $`O_q(\operatorname{SL}_2)`. -/
private noncomputable def pairingTuple : OqSL2.GeneratorTuple q (WithConv (UqSl2 q →ₗ[ℂ] ℂ)) where
  a := coeff hq β 0 0
  b := coeff hq β 0 1
  c := coeff hq β 1 0
  d := coeff hq β 1 1
  a_mul_b := sub_eq_zero.mp (by
    simpa [ladderTensorSquareBasis_repr_ladderTensorSquareCup] using
      coeff_relation_of_cup hq β 0 0)
  a_mul_c := sub_eq_zero.mp (by
    simpa [ladderTensorSquareBasis_repr_ladderTensorSquareCup] using
      coeff_relation_of_cap hq β 0 0)
  b_mul_d := sub_eq_zero.mp (by
    simpa [ladderTensorSquareBasis_repr_ladderTensorSquareCup] using
      coeff_relation_of_cap hq β 1 1)
  c_mul_d := sub_eq_zero.mp (by
    simpa [ladderTensorSquareBasis_repr_ladderTensorSquareCup] using
      coeff_relation_of_cup hq β 1 1)
  b_mul_c := coeff_b_mul_coeff_c hq β
  a_mul_d_sub_d_mul_a := by
    have hq0 : q ≠ 0 := Fact.out
    have h₁ := coeff_relation_of_cup hq β 0 1
    have h₂ := coeff_relation_of_cup hq β 1 0
    rw [← coeff_b_mul_coeff_c] at h₂
    simp [ladderTensorSquareBasis_repr_ladderTensorSquareCup,
      Algebra.algebraMap_eq_smul_one] at h₁ h₂
    linear_combination (norm := skip) h₁ + q⁻¹ • h₂
    match_scalars <;> field_simp <;> ring
  a_mul_d_sub_b_mul_c := by
    simpa [ladderTensorSquareBasis_repr_ladderTensorSquareCup] using
      coeff_relation_of_cup hq β 0 1

/-- The algebra map $`f \mapsto \langle\cdot, f\rangle` from $`O_q(\operatorname{SL}_2)` to the
convolution algebra of functionals on $`U_q(sl_2)`. -/
private noncomputable def pairingAlgHom : OqSL2 q →ₐ[ℂ] WithConv (UqSl2 q →ₗ[ℂ] ℂ) :=
  OqSL2.lift (pairingTuple hq β)

private theorem pairingAlgHom_fundamentalMatrix (i j : Fin 2) :
    pairingAlgHom hq β (OqSL2.fundamentalMatrix q i j) = coeff hq β i j := by
  fin_cases i <;> fin_cases j <;> simp [pairingAlgHom, pairingTuple]

/-- *The Hopf pairing of $`U_q(sl_2)` and $`O_q(\operatorname{SL}_2)`* for $`q - q^{-1} \ne 0` and a
unit {lean}`β`: the bilinear form with $`\langle x, u_{ij}\rangle = \rho(x)_{ij}` on the fundamental
matrix $`u` of $`O_q(\operatorname{SL}_2)`, where
$`\rho = \operatorname{fundamentalRep}(q, hq, \beta)`, which satisfies the Hopf pairing equations.
-/
noncomputable def hopfPairing : UqSl2 q →ₗ[ℂ] OqSL2 q →ₗ[ℂ] ℂ :=
  ((WithConv.linearEquiv ℂ (UqSl2 q →ₗ[ℂ] ℂ)).toLinearMap ∘ₗ
    (pairingAlgHom hq β).toLinearMap).flip

private theorem flip_hopfPairing (f : OqSL2 q) :
    (hopfPairing hq β).flip f = (pairingAlgHom hq β f).ofConv := (rfl)

private theorem hopfPairing_apply (x : UqSl2 q) (f : OqSL2 q) :
    hopfPairing hq β x f = pairingAlgHom hq β f x := (rfl)

/-- The pairing with the fundamental matrix of $`O_q(\operatorname{SL}_2)` is the fundamental
representation: $`\langle x, u_{ij}\rangle = \rho(x)_{ij}`. -/
theorem hopfPairing_fundamentalMatrix (x : UqSl2 q) (i j : Fin 2) :
    hopfPairing hq β x (OqSL2.fundamentalMatrix q i j) = fundamentalRep q hq β x i j := by
  rw [hopfPairing_apply, pairingAlgHom_fundamentalMatrix, coeff_apply]

/-- $`\langle x, a\rangle = \rho(x)_{00}`. -/
@[simp]
theorem hopfPairing_a (x : UqSl2 q) :
    hopfPairing hq β x (OqSL2.a q) = fundamentalRep q hq β x 0 0 := by
  simpa using hopfPairing_fundamentalMatrix hq β x 0 0

/-- $`\langle x, b\rangle = \rho(x)_{01}`. -/
@[simp]
theorem hopfPairing_b (x : UqSl2 q) :
    hopfPairing hq β x (OqSL2.b q) = fundamentalRep q hq β x 0 1 := by
  simpa using hopfPairing_fundamentalMatrix hq β x 0 1

/-- $`\langle x, c\rangle = \rho(x)_{10}`. -/
@[simp]
theorem hopfPairing_c (x : UqSl2 q) :
    hopfPairing hq β x (OqSL2.c q) = fundamentalRep q hq β x 1 0 := by
  simpa using hopfPairing_fundamentalMatrix hq β x 1 0

/-- $`\langle x, d\rangle = \rho(x)_{11}`. -/
@[simp]
theorem hopfPairing_d (x : UqSl2 q) :
    hopfPairing hq β x (OqSL2.d q) = fundamentalRep q hq β x 1 1 := by
  simpa using hopfPairing_fundamentalMatrix hq β x 1 1

/-- $`\langle x, 1\rangle = \varepsilon(x)`. -/
@[simp]
theorem hopfPairing_one_right (x : UqSl2 q) :
    hopfPairing hq β x 1 = Coalgebra.counit (R := ℂ) x := by
  rw [hopfPairing_apply, map_one, LinearMap.convOne_apply, Algebra.algebraMap_self_apply]

/-- *The right pairing equation*
$`\langle x, f g\rangle = \sum \langle x_{(1)}, f\rangle \langle x_{(2)}, g\rangle`: the pairing
turns the multiplication of $`O_q(\operatorname{SL}_2)` into the coproduct of $`U_q(sl_2)`. -/
theorem hopfPairing_mul_right (x : UqSl2 q) (f g : OqSL2 q) :
    hopfPairing hq β x (f * g) = LinearMap.mul' ℂ ℂ (TensorProduct.map
      ((hopfPairing hq β).flip f) ((hopfPairing hq β).flip g) (Coalgebra.comul x)) := by
  rw [hopfPairing_apply, map_mul, LinearMap.convMul_apply, flip_hopfPairing, flip_hopfPairing]

/-- $`\langle1, f\rangle = \varepsilon(f)`. -/
@[simp]
theorem hopfPairing_one_left (f : OqSL2 q) :
    hopfPairing hq β 1 f = Coalgebra.counit (R := ℂ) f := by
  induction f using OqSL2.induction with
  | algebraMap r =>
    rw [hopfPairing_apply, AlgHom.commutes, LinearMap.convAlgebraMap_apply]
    simp
  | generator g => cases g <;> simp
  | mul f g hf hg =>
    simp [hopfPairing_mul_right, Algebra.TensorProduct.one_def, hf, hg]
  | add f g hf hg => rw [map_add, hf, hg, map_add]

/-! ### The left pairing equation -/

/-- Transposed multiplication $`\varphi \mapsto (x \otimes y \mapsto \varphi(x y))` after the
pairing algebra map is the exterior product of the pairing on the two tensor legs of the coproduct.
Both sides are algebra maps out of $`O_q(\operatorname{SL}_2)`, so it suffices to compare them on
the fundamental matrix, where the identity is multiplicativity of the fundamental representation. -/
private theorem convolutionDelta_pairingAlgHom (f : OqSL2 q) :
    TauCeti.Bialgebra.convolutionDelta ℂ ℂ (UqSl2 q) (pairingAlgHom hq β f) =
      mulTensorAlgHom
        (Algebra.TensorProduct.map (pairingAlgHom hq β) (pairingAlgHom hq β)
          (Coalgebra.comul f)) := by
  have key (i j : Fin 2) :
      TauCeti.Bialgebra.convolutionDelta ℂ ℂ (UqSl2 q)
          (pairingAlgHom hq β (OqSL2.fundamentalMatrix q i j)) =
        mulTensorAlgHom (Algebra.TensorProduct.map (pairingAlgHom hq β) (pairingAlgHom hq β)
          (Coalgebra.comul (OqSL2.fundamentalMatrix q i j))) := by
    refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
    simp [OqSL2.comul_fundamentalMatrix, pairingAlgHom_fundamentalMatrix, coeff_apply,
      Matrix.mul_apply]
  have hT : ((TauCeti.Bialgebra.convolutionDelta ℂ ℂ (UqSl2 q)).restrictScalars ℂ).comp
      (pairingAlgHom hq β) = mulTensorAlgHom.comp ((Algebra.TensorProduct.map (pairingAlgHom hq β)
        (pairingAlgHom hq β)).comp (Bialgebra.comulAlgHom ℂ (OqSL2 q))) := by
    exact OqSL2.hom_ext_fundamentalMatrix key
  exact congrArg (· f) hT

/-- *The left pairing equation*
$`\langle x y, f\rangle = \sum \langle x, f_{(1)}\rangle \langle y, f_{(2)}\rangle`: the pairing
turns the multiplication of $`U_q(sl_2)` into the coproduct of $`O_q(\operatorname{SL}_2)`. -/
theorem hopfPairing_mul_left (x y : UqSl2 q) (f : OqSL2 q) :
    hopfPairing hq β (x * y) f = LinearMap.mul' ℂ ℂ (TensorProduct.map
      (hopfPairing hq β x) (hopfPairing hq β y) (Coalgebra.comul f)) := by
  have h := congrArg (fun φ => φ.ofConv (x ⊗ₜ y)) (convolutionDelta_pairingAlgHom hq β f)
  simp only [TauCeti.Bialgebra.convolutionDelta_apply_tmul] at h
  rw [hopfPairing_apply, h]
  induction (Coalgebra.comul (R := ℂ) f : OqSL2 q ⊗[ℂ] OqSL2 q) using
    TensorProduct.inductionOn with
  | tmul g g' => simp [hopfPairing_apply]
  | add s t hs ht => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hs, ht]

/-! ### The antipode -/

/-- The pairing intertwines the antipodes: $`\langle S x, f\rangle = \langle x, S f\rangle`. -/
theorem hopfPairing_antipode (x : UqSl2 q) (f : OqSL2 q) :
    hopfPairing hq β (HopfAlgebra.antipode ℂ x) f =
      hopfPairing hq β x (HopfAlgebra.antipode ℂ f) := by
  induction f using OqSL2.induction generalizing x with
  | algebraMap r =>
    simp [hopfPairing_apply, HopfAlgebra.counit_antipode]
  | generator g => cases g <;> simp [fundamentalRep_antipode]
  | mul f g hf hg =>
    rw [hopfPairing_mul_right, _root_.HopfAlgebra.antipode_mul_antidistrib, hopfPairing_mul_right,
      TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    generalize Coalgebra.comul (R := ℂ) x = t
    induction t using TensorProduct.inductionOn with
    | tmul y z => simp [hf, hg, mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  | add f g hf hg => simp only [map_add, hf, hg]

/-! ### Compatibility with the compact star structures -/

/-- For a unitary normalization of the fundamental representation, the Hopf pairing intertwines the
compact involutions by $`\langle x^*, f\rangle = \overline{\langle x, S(f)^*\rangle}`. -/
theorem hopfPairing_star_left [Fact (IsSelfAdjoint q)]
    (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹) (x : UqSl2 q) (f : OqSL2 q) :
    hopfPairing hq β (star x) f =
      star (hopfPairing hq β x (star (HopfAlgebra.antipode ℂ f))) := by
  induction f using OqSL2.induction generalizing x with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, StarCoalgebra.counit_star]
  | generator g =>
    have hρ := fundamentalRep_star hq β hβ x
    cases g <;>
      simpa [OqSL2.antipode_a, OqSL2.antipode_b, OqSL2.antipode_c, OqSL2.antipode_d,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        (Fact.out : IsSelfAdjoint q).star_eq, smul_smul, Fact.out (p := q ≠ 0)] using
        congrFun (congrFun hρ _) _
  | mul f g hf hg =>
    rw [_root_.HopfAlgebra.antipode_mul_antidistrib, star_mul,
      hopfPairing_mul_right, hopfPairing_mul_right, StarCoalgebra.comul_star]
    generalize Coalgebra.comul (R := ℂ) x = t
    induction t using TensorProduct.inductionOn with
    | tmul y z => simp [hf, hg]
    | add s t hs ht => simp only [star_add, map_add, hs, ht]
  | add f g hf hg => simp only [map_add, star_add, hf, hg]

/-- The star identity with the involution on the coordinate algebra:
$`\langle x, f^*\rangle = \overline{\langle S(x)^*, f\rangle}`. -/
theorem hopfPairing_star_right [Fact (IsSelfAdjoint q)]
    (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹) (x : UqSl2 q) (f : OqSL2 q) :
    hopfPairing hq β x (star f) =
      star (hopfPairing hq β (star (HopfAlgebra.antipode ℂ x)) f) := by
  rw [hopfPairing_star_left hq β hβ, star_star, hopfPairing_antipode,
    ← HopfAlgebra.antipode_star_antipode_star (R := ℂ) (star f), star_star]

/-- For positive real {lean}`q` and the orthonormal normalization $`\beta = q^{-1/2}`,
the Hopf pairing respects the compact involutions. -/
theorem hopfPairing_star_left_normalized {q : ℝ} (hq : 0 < q) (hd : q - q⁻¹ ≠ 0)
    (x : UqSl2 (q : ℂ)) (f : OqSL2 (q : ℂ)) :
    letI : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
    hopfPairing (q := (q : ℂ)) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) (star x) f =
      star (hopfPairing (q := (q : ℂ)) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) x
        (star (HopfAlgebra.antipode ℂ f))) := by
  let : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
  exact hopfPairing_star_left _ _ (Complex.star_mk0_inv_sqrt hq) x f

/-- For positive real {lean}`q` and the orthonormal normalization $`\beta = q^{-1/2}`,
the star identity with the involution on the coordinate algebra. -/
theorem hopfPairing_star_right_normalized {q : ℝ} (hq : 0 < q) (hd : q - q⁻¹ ≠ 0)
    (x : UqSl2 (q : ℂ)) (f : OqSL2 (q : ℂ)) :
    letI : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
    hopfPairing (q := (q : ℂ)) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) x (star f) =
      star (hopfPairing (q := (q : ℂ)) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')))
        (star (HopfAlgebra.antipode ℂ x)) f) := by
  let : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
  exact hopfPairing_star_right _ _ (Complex.star_mk0_inv_sqrt hq) x f

/-! ### Uniqueness -/

/-- *Uniqueness of the pairing*: a bilinear form satisfying the right pairing equations
$`\langle x, 1\rangle = \varepsilon(x)` and
$`\langle x, f g\rangle = \sum \langle x_{(1)}, f\rangle \langle x_{(2)}, g\rangle`, with
$`\langle x, u_{ij}\rangle = \rho(x)_{ij}` on the fundamental matrix, is {lean}`hopfPairing hq β`.
-/
theorem eq_hopfPairing {P : UqSl2 q →ₗ[ℂ] OqSL2 q →ₗ[ℂ] ℂ}
    (hone : ∀ x, P x 1 = Coalgebra.counit (R := ℂ) x)
    (hmul : ∀ x f g, P x (f * g) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (P.flip f) (P.flip g) (Coalgebra.comul x)))
    (hu : ∀ x i j, P x (OqSL2.fundamentalMatrix q i j) = fundamentalRep q hq β x i j) :
    P = hopfPairing hq β := by
  let Q : OqSL2 q →ₐ[ℂ] WithConv (UqSl2 q →ₗ[ℂ] ℂ) :=
    AlgHom.ofLinearMap ((WithConv.linearEquiv ℂ _).symm.toLinearMap ∘ₗ P.flip)
      (WithConv.ext (LinearMap.ext fun x => by simp [hone]))
      (fun f g => WithConv.ext (LinearMap.ext fun x => by simp [hmul]))
  have key (i j : Fin 2) : Q (OqSL2.fundamentalMatrix q i j) =
      pairingAlgHom hq β (OqSL2.fundamentalMatrix q i j) :=
    WithConv.ext (LinearMap.ext fun x => by
      simp [Q, hu, pairingAlgHom_fundamentalMatrix, coeff_apply])
  have hQ : Q = pairingAlgHom hq β := by
    exact OqSL2.hom_ext_fundamentalMatrix key
  ext x f
  rw [hopfPairing_apply]
  simpa [Q] using congrArg (fun F => (F f).ofConv x) hQ

end TauCeti.UqSl2
