/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne
public import TauCeti.LinearAlgebra.Matrix.Pauli
import scripts.DocRoles

set_option doc.verso true

/-!
# Lorentz covariance of the Dirac matrices and changes of spinor frame

This file continues the Weyl model of the Dirac representation of $`\operatorname{Cl}(3,1)` on
$`\mathbb{C}^4 = \mathbb{C}^2 \oplus \mathbb{C}^2` from
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne`.

A Spin element $`s \mapsto A \in \operatorname{SL}_2(\mathbb{C})` acts on time-first physical
coordinates by the Lorentz transformation $`\Lambda = P^{-1} \circ (s \cdot \cdot) \circ P`, which
preserves the Minkowski form $`g`. Its inverse has matrix $`\eta \Lambda^T \eta` for
$`\eta = \operatorname{diag}(1, -1, -1, -1)`. The dual-frame Dirac matrices are covariant:

$`\sum_{\mu} (\Lambda^{-1})^{\nu}_{\mu} \Gamma^{\mu} \rho_W(A) = \rho_W(A) \Gamma^{\nu}`,

which is the identity making $`\psi'(x) = \rho_W(A) \psi(\Lambda^{-1} x)` a symmetry of the Dirac
operator $`i \Gamma^\mu \partial_\mu`.

The Weyl action $`\rho_W(A) = \operatorname{diag}(A, (A^{\mathsf{H}})^{-1})` is the conjugate Weyl
action $`\rho_{\mathrm{conj}}(A) = \operatorname{diag}(A, \operatorname{conj}(A))` written in the
spinor frame $`T = \operatorname{diag}(1, \varepsilon)` with {forward_lean}`ε = !![0, 1; -1, 0]`,
because $`\varepsilon \operatorname{conj}(A) \varepsilon^{-1} = (A^{\mathsf{H}})^{-1}` on
$`\operatorname{SL}_2(\mathbb{C})`. In the original frame the invariant Hermitian pairing
$`H_0 = [[0, 1], [1, 0]]` becomes $`T^{\mathsf{H}} H_0 T = [[0, \varepsilon], [-\varepsilon, 0]]`.

Exchanging the two Weyl summands by $`U = H_0` and relabelling the spatial coordinates as
$`y = (x_2, x_3, x_1)` puts the Dirac matrices in the textbook form $`\gamma^0 = [[0, 1], [1, 0]]`,
$`\gamma^i = [[0, \sigma_i], [-\sigma_i, 0]]` with the Pauli matrices in the order
$`(\sigma_1, \sigma_2, \sigma_3)`; under the same swap the chirality matrix becomes
$`\operatorname{diag}(-1, 1)` and the Weyl action becomes
$`\operatorname{diag}((A^{\mathsf{H}})^{-1}, A)`.

## Main definitions and results

* {forward}`TauCeti.diracLorentz`: the Lorentz transformation of time-first coordinates induced by
  Spin, with {forward}`TauCeti.realCliffordForm_one_three_diracLorentz` and
  {forward}`TauCeti.diracLorentz_symm_apply_single`.
* {forward}`TauCeti.sum_smul_diracGamma_mul_diracWeyl`: Lorentz covariance of the Dirac matrices.
* {forward}`TauCeti.diracConjWeyl`: the conjugate Weyl action, with
  {forward}`TauCeti.diracEpsilon_mul_map_conj_mul_inv` and
  {forward}`TauCeti.diracWeyl_eq_mul_diracConjWeyl_mul`.
* {forward}`TauCeti.conjTranspose_diracConjWeyl_mul_mul`: invariance of the pairing
  $`[[0, \varepsilon], [-\varepsilon, 0]]`.
* {forward}`TauCeti.fromBlocks_mul_diracGamma_mul`: the Dirac matrices after the Weyl swap.

## References

* M. E. Peskin and D. V. Schroeder, _An Introduction to Quantum Field Theory_ (1995), §§3.2–3.4,
  for the covariance law of the Dirac matrices and the Weyl representation.
-/

public section

open Matrix
open scoped Matrix ComplexConjugate

namespace TauCeti

/-! ## The Lorentz transformation of a Spin element -/

/-- The Lorentz transformation $`\Lambda = P^{-1} \circ (s \cdot \cdot) \circ P` of time-first
physical coordinates induced by a Spin element $`s`. -/
noncomputable def diracLorentz :
    spinGroup (realCliffordForm 3 1) →* ((Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) where
  toFun s := timeFirstToNative ≪≫ₗ CliffordAlgebra.spinVectorAction _ s ≪≫ₗ
    timeFirstToNative.symm
  map_one' := by
    ext x : 1
    simp
  map_mul' s t := by
    ext x : 1
    simp only [LinearEquiv.trans_apply, CliffordAlgebra.spinVectorAction_mul, mul_apply_eq_comp,
      LinearEquiv.apply_symm_apply]

/-- The defining formula $`\Lambda(x) = P^{-1}(s \cdot P(x))`. -/
theorem diracLorentz_apply (s : spinGroup (realCliffordForm 3 1)) (x : Fin 4 → ℝ) :
    diracLorentz s x = timeFirstToNative.symm (s • timeFirstToNative x) := by
  simp [diracLorentz]

/-- The coordinate change intertwines the Lorentz transformation with the native Spin action:
$`P(\Lambda(x)) = s \cdot P(x)`. -/
theorem timeFirstToNative_diracLorentz (s : spinGroup (realCliffordForm 3 1))
    (x : Fin 4 → ℝ) : timeFirstToNative (diracLorentz s x) = s • timeFirstToNative x := by
  rw [diracLorentz_apply, LinearEquiv.apply_symm_apply]

/-- The Lorentz transformation of a Spin element preserves the Minkowski form $`g`. -/
theorem realCliffordForm_one_three_diracLorentz (s : spinGroup (realCliffordForm 3 1))
    (x : Fin 4 → ℝ) : realCliffordForm 1 3 (diracLorentz s x) = realCliffordForm 1 3 x := by
  have h := realCliffordForm_three_one_timeFirstToNative (diracLorentz s x)
  rw [timeFirstToNative_diracLorentz, CliffordAlgebra.spinGroup_smul_apply,
    CliffordAlgebra.spinVectorAction_map_app, realCliffordForm_three_one_timeFirstToNative] at h
  exact neg_injective h.symm

/-- The Lorentz transformation of a Spin element preserves the polar Minkowski form. -/
@[simp]
theorem polar_realCliffordForm_one_three_diracLorentz (s : spinGroup (realCliffordForm 3 1))
    (x y : Fin 4 → ℝ) :
    QuadraticMap.polar (realCliffordForm 1 3) (diracLorentz s x) (diracLorentz s y) =
      QuadraticMap.polar (realCliffordForm 1 3) x y := by
  simp only [QuadraticMap.polar, ← map_add, realCliffordForm_one_three_diracLorentz]

/-- The inverse Lorentz transformation has matrix $`\eta \Lambda^T \eta`:
$`(\Lambda^{-1})^\nu{}_\mu = \eta^{\mu\mu} \eta^{\nu\nu} \Lambda^\mu{}_\nu`. -/
theorem diracLorentz_symm_apply_single (s : spinGroup (realCliffordForm 3 1)) (μ ν : Fin 4) :
    (diracLorentz s).symm (Pi.single μ 1) ν =
      realCliffordWeight 1 3 μ * realCliffordWeight 1 3 ν * diracLorentz s (Pi.single ν 1) μ := by
  have h := polar_realCliffordForm_one_three_diracLorentz s ((diracLorentz s).symm (Pi.single μ 1))
    (Pi.single ν 1)
  rw [LinearEquiv.apply_symm_apply, QuadraticMap.polar_comm, polar_realCliffordForm_single,
    polar_realCliffordForm_single] at h
  have hν := realCliffordWeight_mul_self 1 3 ν
  linear_combination (-realCliffordWeight 1 3 ν / 2) * h -
    ((diracLorentz s).symm (Pi.single μ 1) ν) * hν

/-! ## Covariance of the Dirac matrices -/

/-- Expansion of the vector Clifford map in the dual-frame Dirac matrices:
$`C(P(x)) = \sum_\mu \eta^{\mu\mu} x_\mu \Gamma^\mu`. -/
theorem diracVector_timeFirstToNative_eq_sum (x : Fin 4 → ℝ) :
    diracVector (timeFirstToNative x) =
      ∑ μ, ((realCliffordWeight 1 3 μ * x μ : ℝ) : ℂ) • diracGamma μ := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, diracGamma_def, smul_smul, Complex.coe_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_comm, ← mul_assoc, realCliffordWeight_mul_self, one_mul]
  simp [Pi.single_apply, eq_comm]

/-- *Lorentz covariance of the Dirac matrices*:
$`\sum_{\mu} (\Lambda^{-1})^{\nu}_{\mu} \Gamma^{\mu} \rho_W(s) = \rho_W(s) \Gamma^{\nu}`, for the
Lorentz transformation $`\Lambda` of {lean}`s`. -/
theorem sum_smul_diracGamma_mul_diracWeyl (s : spinGroup (realCliffordForm 3 1)) (ν : Fin 4) :
    ∑ μ, (((diracLorentz s).symm (Pi.single μ 1) ν : ℝ) : ℂ) • (diracGamma μ * diracWeyl s) =
      diracWeyl s * diracGamma ν := by
  rw [diracGamma_def, mul_smul_comm, ← diracVector_smul_mul_diracWeyl, ←
    timeFirstToNative_diracLorentz, diracVector_timeFirstToNative_eq_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [diracLorentz_symm_apply_single, smul_mul_assoc,
    ← Complex.coe_smul (realCliffordWeight 1 3 ν), smul_smul, ← Complex.ofReal_mul]
  congr 2
  ring

/-! ## The conjugate Weyl carrier -/

/-- The matrix {forward_lean}`ε = !![0, 1; -1, 0]` of the standard symplectic form on a Weyl summand
$`\mathbb{C}^2`. -/
def diracEpsilon : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The entries of $`\varepsilon`. -/
theorem diracEpsilon_def : diracEpsilon = !![0, 1; -1, 0] := (rfl)

/-- $`\varepsilon^2 = -1`. -/
@[simp]
theorem diracEpsilon_mul_self : diracEpsilon * diracEpsilon = -1 := by
  rw [diracEpsilon_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- $`\varepsilon^{-1} = -\varepsilon`. -/
@[simp]
theorem inv_diracEpsilon : diracEpsilon⁻¹ = -diracEpsilon :=
  inv_eq_left_inv (by rw [neg_mul, diracEpsilon_mul_self, neg_neg])

/-- $`\varepsilon^{\mathsf{H}} = -\varepsilon`. -/
@[simp]
theorem conjTranspose_diracEpsilon : diracEpsilonᴴ = -diracEpsilon := by
  rw [diracEpsilon_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugation by $`\varepsilon` turns the complex conjugate of a two-by-two matrix into the
conjugate transpose of its adjugate:
$`\varepsilon \operatorname{conj}(A) \varepsilon^{-1} = (\operatorname{adj}(A))^{\mathsf{H}}`. -/
theorem diracEpsilon_mul_map_conj_mul_inv (A : Matrix (Fin 2) (Fin 2) ℂ) :
    diracEpsilon * A.map conj * diracEpsilon⁻¹ = (adjugate A)ᴴ := by
  rw [inv_diracEpsilon, diracEpsilon_def, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- On $`\operatorname{SL}_2(\mathbb{C})`, conjugation by $`\varepsilon` turns the complex conjugate
into the inverse conjugate transpose:
$`\varepsilon \operatorname{conj}(A) \varepsilon^{-1} = (A^{\mathsf{H}})^{-1}`. -/
theorem diracEpsilon_mul_map_conj_mul_inv_eq_inv_conjTranspose
    (A : SpecialLinearGroup (Fin 2) ℂ) :
    diracEpsilon * (A : Matrix (Fin 2) (Fin 2) ℂ).map conj * diracEpsilon⁻¹ =
      ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)⁻¹ := by
  rw [diracEpsilon_mul_map_conj_mul_inv, adjugate_conjTranspose, inv_def, det_conjTranspose,
    SpecialLinearGroup.det_coe, star_one, Ring.inverse_one, one_smul]

/-- The conjugate Weyl action of $`\operatorname{Spin}(3,1)` on $`\mathbb{C}^4`: the element
corresponding to $`A \in \operatorname{SL}_2(\mathbb{C})` acts by
$`\operatorname{diag}(A, \operatorname{conj}(A))`.
-/
noncomputable def diracConjWeyl :
    spinGroup (realCliffordForm 3 1) →* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun s := fromBlocks (realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    ((realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ).map conj)
  map_one' := by simp
  map_mul' s t := by simp [fromBlocks_multiply, Matrix.map_mul]

/-- The defining block formula of the conjugate Weyl action. -/
theorem diracConjWeyl_apply (s : spinGroup (realCliffordForm 3 1)) :
    diracConjWeyl s =
      fromBlocks (realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        ((realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ).map conj) :=
  (rfl)

/-- The Weyl action is the conjugate Weyl action in the spinor frame
$`T = \operatorname{diag}(1, \varepsilon)`: $`\rho_W(s) = T \rho_{\mathrm{conj}}(s) T^{-1}`. -/
theorem diracWeyl_eq_mul_diracConjWeyl_mul (s : spinGroup (realCliffordForm 3 1)) :
    diracWeyl s =
      fromBlocks 1 0 0 diracEpsilon * diracConjWeyl s * fromBlocks 1 0 0 diracEpsilon⁻¹ := by
  rw [diracWeyl_apply, diracConjWeyl_apply, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
    diracEpsilon_mul_map_conj_mul_inv]

/-- In the original frame of the conjugate Weyl carrier, the Hermitian pairing $`H_0` is
$`T^{\mathsf{H}} H_0 T = [[0, \varepsilon], [-\varepsilon, 0]]`. -/
theorem conjTranspose_fromBlocks_diracEpsilon_mul_mul :
    (fromBlocks 1 0 0 diracEpsilon)ᴴ * fromBlocks 0 1 1 0 * fromBlocks 1 0 0 diracEpsilon =
      fromBlocks 0 diracEpsilon (-diracEpsilon) 0 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- The conjugate Weyl action preserves the pairing $`[[0, \varepsilon], [-\varepsilon, 0]]`. -/
theorem conjTranspose_diracConjWeyl_mul_mul (s : spinGroup (realCliffordForm 3 1)) :
    (diracConjWeyl s)ᴴ * fromBlocks 0 diracEpsilon (-diracEpsilon) 0 * diracConjWeyl s =
      fromBlocks 0 diracEpsilon (-diracEpsilon) 0 := by
  set T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 1 0 0 diracEpsilon
  have hT : fromBlocks 1 0 0 diracEpsilon⁻¹ * T = 1 := by
    simp [T, fromBlocks_multiply, inv_diracEpsilon]
  -- Transport the invariance of `H₀` under the Weyl action through `ρ_W = T ρ_conj T⁻¹`.
  have hconj : T * diracConjWeyl s = diracWeyl s * T := by
    rw [diracWeyl_eq_mul_diracConjWeyl_mul, Matrix.mul_assoc _ _ T, hT, Matrix.mul_one]
  rw [← conjTranspose_fromBlocks_diracEpsilon_mul_mul]
  calc (diracConjWeyl s)ᴴ * (Tᴴ * fromBlocks 0 1 1 0 * T) * diracConjWeyl s
      = (T * diracConjWeyl s)ᴴ * fromBlocks 0 1 1 0 * (T * diracConjWeyl s) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Tᴴ * ((diracWeyl s)ᴴ * fromBlocks 0 1 1 0 * diracWeyl s) * T := by
        rw [hconj]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Tᴴ * fromBlocks 0 1 1 0 * T := by rw [conjTranspose_diracWeyl_mul_mul]

/-! ## The Weyl swap and the textbook Dirac matrices -/

/-- The native Hermitian matrix of $`P(x)` is $`x_0 + y \cdot \sigma` for the spatial coordinates
$`y = (x_2, x_3, x_1)` in the Pauli order $`(\sigma_1, \sigma_2, \sigma_3)`. -/
theorem realCliffordThreeOneVectorEquivHermitian_timeFirstToNative (x : Fin 4 → ℝ) :
    (realCliffordThreeOneVectorEquivHermitian (timeFirstToNative x) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      (x 0 : ℂ) • 1 + pauli ![x 2, x 3, x 1] := by
  rw [coe_realCliffordThreeOneVectorEquivHermitian_apply, pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- After the Weyl swap $`U = H_0`, the vector Clifford map is
$`U C(P x) U^{-1} = [[0, x_0 - y \cdot \sigma], [x_0 + y \cdot \sigma, 0]]` for
$`y = (x_2, x_3, x_1)`. -/
theorem fromBlocks_mul_diracVector_timeFirstToNative_mul (x : Fin 4 → ℝ) :
    fromBlocks 0 1 1 0 * diracVector (timeFirstToNative x) * fromBlocks 0 1 1 0 =
      fromBlocks 0 ((x 0 : ℂ) • 1 - pauli ![x 2, x 3, x 1])
        ((x 0 : ℂ) • 1 + pauli ![x 2, x 3, x 1]) 0 := by
  rw [diracVector_apply, realCliffordThreeOneVectorEquivHermitian_timeFirstToNative,
    adjugate_fin_two_eq_trace_smul_one_sub, fromBlocks_multiply, fromBlocks_multiply]
  simp only [trace_add, trace_smul, trace_one, trace_pauli, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  congr 1
  module

/-- After the Weyl swap $`U = H_0`, the Dirac matrices take the textbook form:
$`U \Gamma^0 U^{-1} = [[0, 1], [1, 0]]` and
$`U \Gamma^{c(i)} U^{-1} = [[0, \sigma_i], [-\sigma_i, 0]]`, where the spatial coordinate cycle
$`c = (2, 3, 1)` lists the physical index carrying the Pauli matrix $`\sigma_i`. -/
theorem fromBlocks_mul_diracGamma_mul (i : Fin 3) :
    fromBlocks 0 1 1 0 * diracGamma (![2, 3, 1] i) * fromBlocks 0 1 1 0 =
      fromBlocks 0 (pauli (Pi.single i 1)) (-pauli (Pi.single i 1)) 0 := by
  rw [diracGamma_def, mul_smul_comm, smul_mul_assoc,
    fromBlocks_mul_diracVector_timeFirstToNative_mul, realCliffordWeight_of_le (by fin_cases i <;>
      decide)]
  fin_cases i <;> simp [fromBlocks_neg, pauli_apply]

/-- The Weyl swap fixes $`\Gamma^0 = H_0`: $`U \Gamma^0 U^{-1} = [[0, 1], [1, 0]]`. -/
theorem fromBlocks_mul_diracGamma_zero_mul :
    fromBlocks 0 1 1 0 * diracGamma 0 * fromBlocks 0 1 1 0 = fromBlocks 0 1 1 0 := by
  rw [diracGamma_zero, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- After the Weyl swap the chirality matrix is $`U(\Gamma^5, U^{-1}) = \operatorname{diag}(-1, 1)`.
-/
theorem fromBlocks_mul_diracChirality_mul :
    fromBlocks 0 1 1 0 * diracChirality * fromBlocks 0 1 1 0 = fromBlocks (-1) 0 0 1 := by
  rw [diracChirality_eq, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- After the Weyl swap the Weyl action is
$`U \rho_W(s) U^{-1} = \operatorname{diag}((\operatorname{adj}(A))^{\mathsf{H}}, A)`, that is,
$`\operatorname{diag}((A^{\mathsf{H}})^{-1}, A)` for $`A \in \operatorname{SL}_2(\mathbb{C})`
corresponding to {lean}`s`. -/
theorem fromBlocks_mul_diracWeyl_mul (s : spinGroup (realCliffordForm 3 1)) :
    fromBlocks 0 1 1 0 * diracWeyl s * fromBlocks 0 1 1 0 =
      fromBlocks (adjugate (realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ))ᴴ 0
        0 (realSpinThreeOneEquivSpecialLinear s : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [diracWeyl_apply, fromBlocks_multiply, fromBlocks_multiply]
  simp

end TauCeti
