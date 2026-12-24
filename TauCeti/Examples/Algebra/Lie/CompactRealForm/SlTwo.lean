/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CompactRealForm.CartanInvolution
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.SpecialLinear.ConjTranspose
public import TauCeti.Examples.Algebra.Lie.CartanInvolution.Complex
import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

set_option doc.verso true

/-!
# The compact real form of $`\mathfrak{sl}_2(\mathbb{C})` and the Cartan involution of
$`\mathfrak{sl}_2(\mathbb{R})`

Worked examples for compact conjugations ({name}`TauCeti.IsCompactConjugation`) and the Cartan
involution of a real form built from a commuting compact conjugation
({name}`TauCeti.IsCompactConjugation.isCartanInvolution_restrictRealForm`).

* The conjugation $`\tau X = -X^*` of $`\mathfrak{sl}_2(\mathbb{C})` is compact: with $`e`, $`f`,
  $`h` the standard basis, $`\tau h = -h`, $`\tau e = -f`, $`\tau f = -e`, and
  $`H_{\tau}(X, X) = -B(X, \tau X) = 4 tr(X X^*) > 0` for $`X \ne 0`; in particular
  $`H_{\tau}(e, e) = B(e, f) = 4` and $`H_{\tau}(h, h) = B(h, h) = 8`. Its real form is
  $`\mathfrak{su}(2)`, the skew-Hermitian trace-zero matrices, containing $`i h`, $`e - f` and
  $`i(e + f)`.
* The entrywise conjugation $`\sigma` of $`\mathfrak{sl}_2(\mathbb{C})` is a conjugation commuting
  with $`\tau`, with real form the real trace-zero matrices, identified with
  $`\mathfrak{sl}_2(\mathbb{R})`. The Cartan involution $`\theta = \sigma\tau` on
  $`\operatorname{Fix} \sigma` is $`X \mapsto -X^T`, matching $`X \mapsto -X^T` on
  $`\mathfrak{sl}_2(\mathbb{R})` under this identification, so $`\mathfrak{k} = \mathfrak{so}(2)`
  and $`\mathfrak{p}` is the symmetric trace-zero matrices.
* Non-example: the complex-linear Chevalley involution $`\omega X = -X^T` ($`h \mapsto -h`,
  $`e \mapsto -f`, $`f \mapsto -e`) is a Lie automorphism, but its fixed set is a complex
  subalgebra, containing $`e - f` and $`i(e - f)`, and $`-B(x, \omega x)` takes the values $`8` at
  $`h` and $`-8` at $`i h`.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix Complex
open scoped ComplexOrder

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact conjugation $`X \mapsto -X^*` of $`\mathfrak{sl}_2(\mathbb{C})`:
{name}`slFinTwoNegConjTranspose` as a conjugate-linear map. -/
noncomputable def slFinTwoCompactConj : sl (Fin 2) ℂ →ₛₗ[starRingEnd ℂ] sl (Fin 2) ℂ where
  toFun := slFinTwoNegConjTranspose
  map_add' := map_add _
  map_smul' := slFinTwoNegConjTranspose_smul

/-- {name}`slFinTwoCompactConj` sends {lean}`X` to $`-X^*`. -/
@[simp]
theorem coe_slFinTwoCompactConj_apply (X : sl (Fin 2) ℂ) :
    (slFinTwoCompactConj X : Matrix (Fin 2) (Fin 2) ℂ) = -(X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  coe_slFinTwoNegConjTranspose_apply X

/-- The entrywise conjugation of $`\mathfrak{sl}_2(\mathbb{C})`, $`X \mapsto X^{*T}`, a
conjugate-linear map. -/
noncomputable def slFinTwoEntrywiseConj : sl (Fin 2) ℂ →ₛₗ[starRingEnd ℂ] sl (Fin 2) ℂ where
  toFun X := ⟨(X : Matrix (Fin 2) (Fin 2) ℂ)ᴴᵀ, transpose_mem_sl (conjTranspose_mem_sl X.property)⟩
  map_add' X Y := Subtype.ext (by simp)
  map_smul' c X := Subtype.ext (by simp [conjTranspose_smul])

/-- {name}`slFinTwoEntrywiseConj` sends {lean}`X` to $`X^{*T}`, the entrywise conjugate. -/
@[simp]
theorem coe_slFinTwoEntrywiseConj_apply (X : sl (Fin 2) ℂ) :
    (slFinTwoEntrywiseConj X : Matrix (Fin 2) (Fin 2) ℂ) = (X : Matrix (Fin 2) (Fin 2) ℂ)ᴴᵀ :=
  (rfl)

/-- The entries of {lean}`slFinTwoEntrywiseConj X` are the conjugates of the entries of {lean}`X`.
-/
theorem slFinTwoEntrywiseConj_apply_apply (X : sl (Fin 2) ℂ) (i j : Fin 2) :
    (slFinTwoEntrywiseConj X : Matrix (Fin 2) (Fin 2) ℂ) i j =
      starRingEnd ℂ ((X : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
  (rfl)

/-- $`X \mapsto -X^*` is a conjugation of $`\mathfrak{sl}_2(\mathbb{C})`. -/
theorem isLieConjugation_slFinTwoCompactConj : IsLieConjugation slFinTwoCompactConj where
  map_lie := slFinTwoNegConjTranspose.map_lie
  involutive X := Subtype.ext (by simp)

/-- The entrywise conjugation is a conjugation of $`\mathfrak{sl}_2(\mathbb{C})`. -/
theorem isLieConjugation_slFinTwoEntrywiseConj : IsLieConjugation slFinTwoEntrywiseConj where
  map_lie X Y := Subtype.ext (by simp [Ring.lie_def, conjTranspose_mul, transpose_mul])
  involutive X := Subtype.ext (by ext i j; simp)

/-- The Hermitian Killing form of $`X \mapsto -X^*` is $`H_{\tau}(X, X) = 4 tr(X X^*)`. -/
theorem killingHermitianForm_slFinTwoCompactConj_apply_self (X : sl (Fin 2) ℂ) :
    slFinTwoCompactConj.killingHermitianForm X X =
      4 * ((X : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace := by
  rw [LinearMap.killingHermitianForm_def, killingForm_slFinTwo_apply,
    coe_slFinTwoCompactConj_apply]
  simp

/-- *$`X \mapsto -X^*` is a compact conjugation of $`\mathfrak{sl}_2(\mathbb{C})`*:
$`H_{\tau}(X, X) = -B(X, -X^*) = 4 tr(X X^*) > 0` for $`X \ne 0`. -/
theorem isCompactConjugation_slFinTwoCompactConj : IsCompactConjugation slFinTwoCompactConj where
  toIsLieConjugation := isLieConjugation_slFinTwoCompactConj
  pos X hX := by
    rw [killingHermitianForm_slFinTwoCompactConj_apply_self]
    exact mul_pos (by norm_num) (trace_mul_conjTranspose_self_pos fun h ↦ hX (Subtype.ext h))

/-- $`\tau h = -h`. -/
theorem slFinTwoCompactConj_slFinTwoBasis_two :
    slFinTwoCompactConj (slFinTwoBasis ℂ 2) = -slFinTwoBasis ℂ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_two]

/-- $`\tau e = -f`. -/
theorem slFinTwoCompactConj_slFinTwoBasis_zero :
    slFinTwoCompactConj (slFinTwoBasis ℂ 0) = -slFinTwoBasis ℂ 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_zero, slFinTwoBasis_one]

/-- $`\tau f = -e`. -/
theorem slFinTwoCompactConj_slFinTwoBasis_one :
    slFinTwoCompactConj (slFinTwoBasis ℂ 1) = -slFinTwoBasis ℂ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_zero, slFinTwoBasis_one]

/-- `H_τ(e, e) = -B(e, τ e) = B(e, f) = 4`. -/
example : slFinTwoCompactConj.killingHermitianForm (slFinTwoBasis ℂ 0) (slFinTwoBasis ℂ 0) = 4 := by
  rw [LinearMap.killingHermitianForm_def, slFinTwoCompactConj_slFinTwoBasis_zero, map_neg, neg_neg,
    killingForm_slFinTwoBasis]
  simp

/-- `H_τ(h, h) = -B(h, τ h) = B(h, h) = 8`. -/
example : slFinTwoCompactConj.killingHermitianForm (slFinTwoBasis ℂ 2) (slFinTwoBasis ℂ 2) = 8 := by
  rw [LinearMap.killingHermitianForm_def, slFinTwoCompactConj_slFinTwoBasis_two, map_neg, neg_neg,
    killingForm_slFinTwoBasis]
  simp

/-- *The compact real form is $`\mathfrak{su}(2)`*: the skew-Hermitian trace-zero matrices. -/
theorem mem_realForm_slFinTwoCompactConj_iff {X : sl (Fin 2) ℂ} :
    X ∈ isLieConjugation_slFinTwoCompactConj.realForm ↔
      (X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -(X : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [IsLieConjugation.mem_realForm, ← mem_fixedSubalgebra_slFinTwoNegConjTranspose_iff,
    LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
  -- `τ` is `slFinTwoNegConjTranspose` as a conjugate-linear map, so the two sides agree.
  exact Iff.rfl

/-- `i h`, `e - f` and `i (e + f)` lie in the compact real form `𝔰𝔲(2)`. -/
example :
    I • slFinTwoBasis ℂ 2 ∈ isLieConjugation_slFinTwoCompactConj.realForm ∧
      slFinTwoBasis ℂ 0 - slFinTwoBasis ℂ 1 ∈ isLieConjugation_slFinTwoCompactConj.realForm ∧
      I • (slFinTwoBasis ℂ 0 + slFinTwoBasis ℂ 1) ∈
        isLieConjugation_slFinTwoCompactConj.realForm := by
  simp only [IsLieConjugation.mem_realForm, map_smulₛₗ, map_sub, map_add,
    slFinTwoCompactConj_slFinTwoBasis_two, slFinTwoCompactConj_slFinTwoBasis_zero,
    slFinTwoCompactConj_slFinTwoBasis_one, conj_I]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- The entrywise conjugation commutes with $`X \mapsto -X^*`. -/
theorem slFinTwoEntrywiseConj_slFinTwoCompactConj_comm (X : sl (Fin 2) ℂ) :
    slFinTwoEntrywiseConj (slFinTwoCompactConj X) =
      slFinTwoCompactConj (slFinTwoEntrywiseConj X) :=
  Subtype.ext (by ext i j; simp)

/-- *The real form of the entrywise conjugation* is the real trace-zero matrices. -/
theorem mem_realForm_slFinTwoEntrywiseConj_iff {X : sl (Fin 2) ℂ} :
    X ∈ isLieConjugation_slFinTwoEntrywiseConj.realForm ↔
      ∀ i j, starRingEnd ℂ ((X : Matrix (Fin 2) (Fin 2) ℂ) i j) =
        (X : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [IsLieConjugation.mem_realForm, ← Subtype.coe_inj]
  exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ funext₂ h⟩

/-- The Cartan involution `θ = στ` of the real form `Fix σ` of `𝔰𝔩₂(ℂ)`. -/
local notation "θ" =>
  isLieConjugation_slFinTwoEntrywiseConj.restrictRealForm isLieConjugation_slFinTwoCompactConj
    slFinTwoEntrywiseConj_slFinTwoCompactConj_comm

/-- *`θ = στ` is a Cartan involution of `Fix σ`.* -/
example : (θ).IsCartanInvolution :=
  isCompactConjugation_slFinTwoCompactConj.isCartanInvolution_restrictRealForm
    isLieConjugation_slFinTwoEntrywiseConj slFinTwoEntrywiseConj_slFinTwoCompactConj_comm

/-- *On $`\operatorname{Fix} \sigma` the Cartan involution $`\theta = \sigma\tau` is
$`X \mapsto -X^T`.* -/
theorem coe_restrictRealForm_slFinTwo_apply
    (X : isLieConjugation_slFinTwoEntrywiseConj.realForm) :
    ((θ X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by
  rw [IsLieConjugation.coe_restrictRealForm_apply_eq_apply_apply]
  simp

/-- *$`\mathfrak{k} = \mathfrak{so}(2)`*: the fixed subalgebra of $`\theta` on
$`\operatorname{Fix} \sigma` is the skew-symmetric matrices. -/
theorem mem_fixedSubalgebra_restrictRealForm_slFinTwo_iff
    {X : isLieConjugation_slFinTwoEntrywiseConj.realForm} :
    X ∈ (θ).toLieHom.fixedSubalgebra ↔
      ((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
        -((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, ← Subtype.coe_inj, ← Subtype.coe_inj,
    coe_restrictRealForm_slFinTwo_apply, neg_eq_iff_eq_neg]

/-- *$`\mathfrak{p}` is the symmetric trace-zero matrices*: the $`-1`-eigenspace of $`\theta` on
$`\operatorname{Fix} \sigma`. -/
theorem mem_cartanP_restrictRealForm_slFinTwo_iff
    {X : isLieConjugation_slFinTwoEntrywiseConj.realForm} :
    X ∈ (θ).cartanP ↔
      ((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
        ((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [LieEquiv.mem_cartanP, ← Subtype.coe_inj, ← Subtype.coe_inj,
    coe_restrictRealForm_slFinTwo_apply, NegMemClass.coe_neg, NegMemClass.coe_neg, neg_inj]

/-- *$`B_{\theta}(X, X) = -B(X, \theta X) = 4 tr(X X^T)`* for the twisted Killing form of $`\theta`
on $`\operatorname{Fix} \sigma`, whose Killing form is the restriction of the Killing form of
$`\mathfrak{sl}_2(\mathbb{C})`. -/
theorem twistedKillingForm_restrictRealForm_slFinTwo_apply_self
    (X : isLieConjugation_slFinTwoEntrywiseConj.realForm) :
    ((θ).twistedKillingForm X X : ℂ) =
      4 * (((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ).trace := by
  rw [LieEquiv.twistedKillingForm_apply, ofReal_neg, IsLieConjugation.killingForm_realForm,
    killingForm_slFinTwo_apply, coe_restrictRealForm_slFinTwo_apply]
  simp

/-- *$`\operatorname{Fix} \sigma` is $`\mathfrak{sl}_2(\mathbb{R})`*: the real form of the entrywise
conjugation of $`\mathfrak{sl}_2(\mathbb{C})` is isomorphic to $`\mathfrak{sl}_2(\mathbb{R})`, by
viewing real matrices as complex, with inverse taking real parts of entries. -/
noncomputable def slFinTwoRealFormEquiv :
    sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ isLieConjugation_slFinTwoEntrywiseConj.realForm where
  toFun Y := ⟨⟨Complex.ofRealHom.mapMatrix (Y : Matrix (Fin 2) (Fin 2) ℝ), by
    simp [mem_sl_iff, ← AddMonoidHom.map_trace, mem_sl_iff.mp Y.property]⟩,
    by
      rw [IsLieConjugation.mem_realForm, ← Subtype.coe_inj]
      ext i j
      simp⟩
  map_add' X Y := by ext i j; simp
  map_smul' r X := by ext i j; simp
  map_lie' {X Y} := by ext i j; simp [Ring.lie_def, Matrix.mul_apply]
  invFun X := ⟨((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re, by
    have h := congrArg Complex.re (mem_sl_iff.mp (X : sl (Fin 2) ℂ).property)
    rw [trace_fin_two, add_re, zero_re] at h
    rwa [mem_sl_iff, trace_fin_two, map_apply, map_apply]⟩
  left_inv Y := by ext i j; simp
  right_inv X := by
    ext i j
    simpa [eq_comm] using
      Complex.conj_eq_iff_re.mp (mem_realForm_slFinTwoEntrywiseConj_iff.mp X.property i j)

/-- {name}`slFinTwoRealFormEquiv` views a real matrix as a complex matrix. -/
@[simp]
theorem coe_slFinTwoRealFormEquiv_apply (Y : sl (Fin 2) ℝ) :
    ((slFinTwoRealFormEquiv Y : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Y : Matrix (Fin 2) (Fin 2) ℝ).map (↑) :=
  (rfl)

/-- {lean}`slFinTwoRealFormEquiv.symm` takes the real parts of the entries. -/
@[simp]
theorem coe_slFinTwoRealFormEquiv_symm_apply (X : isLieConjugation_slFinTwoEntrywiseConj.realForm) :
    ((slFinTwoRealFormEquiv.symm X : sl (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((X : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re :=
  (rfl)

/-- *Under $`\operatorname{Fix} \sigma \simeq \mathfrak{sl}_2(\mathbb{R})`, $`\theta = \sigma\tau`
is the Cartan involution $`X \mapsto -X^T` of $`\mathfrak{sl}_2(\mathbb{R})`.* -/
theorem restrictRealForm_slFinTwoRealFormEquiv (Y : sl (Fin 2) ℝ) :
    θ (slFinTwoRealFormEquiv Y) =
      slFinTwoRealFormEquiv
        (LieSubalgebra.restrictNegConjTranspose (sl (Fin 2) ℝ)
          (fun _ ↦ conjTranspose_mem_sl) Y) := by
  ext i j
  simp [conjTranspose_eq_transpose_of_trivial]

/-! ## The complex-linear Chevalley involution -/

/-- The complex-linear Chevalley involution `X ↦ -Xᵀ` of `𝔰𝔩₂(ℂ)`: `h ↦ -h`, `e ↦ -f`, `f ↦ -e`,
with no conjugation of scalars. -/
local notation "ω" => SpecialLinear.cartanInvolution (Fin 2) ℂ

/-- The Chevalley involution sends $`h \mapsto -h`. -/
private theorem cartanInvolution_slFinTwoBasis_two :
    ω (slFinTwoBasis ℂ 2) = -slFinTwoBasis ℂ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_two]

/-- The Chevalley involution sends $`e \mapsto -f`. -/
private theorem cartanInvolution_slFinTwoBasis_zero :
    ω (slFinTwoBasis ℂ 0) = -slFinTwoBasis ℂ 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_zero, slFinTwoBasis_one]

/-- The Chevalley involution sends $`f \mapsto -e`. -/
private theorem cartanInvolution_slFinTwoBasis_one :
    ω (slFinTwoBasis ℂ 1) = -slFinTwoBasis ℂ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFinTwoBasis_zero, slFinTwoBasis_one]

/-- *The fixed set of the complex-linear Chevalley involution is not a real form*: it contains
both `e - f` and `i (e - f)`, so it meets its image under multiplication by `i`. -/
example :
    slFinTwoBasis ℂ 0 - slFinTwoBasis ℂ 1 ∈ (ω).toLieHom.fixedSubalgebra ∧
      I • (slFinTwoBasis ℂ 0 - slFinTwoBasis ℂ 1) ∈ (ω).toLieHom.fixedSubalgebra ∧
      slFinTwoBasis ℂ 0 - slFinTwoBasis ℂ 1 ≠ 0 := by
  have hfix : slFinTwoBasis ℂ 0 - slFinTwoBasis ℂ 1 ∈ (ω).toLieHom.fixedSubalgebra := by
    rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, map_sub,
      cartanInvolution_slFinTwoBasis_zero, cartanInvolution_slFinTwoBasis_one]
    abel
  refine ⟨hfix, LieSubalgebra.smul_mem _ I hfix, sub_ne_zero.mpr ?_⟩
  exact (slFinTwoBasis ℂ).injective.ne (by decide)

/-- *`-B(x, ω x)` is not positive for the complex-linear Chevalley involution `ω`*: it is `8` at
`h` but `-8` at `i h`, since `x ↦ -B(x, ω x)` is quadratic rather than Hermitian. -/
example :
    -killingForm ℂ (sl (Fin 2) ℂ) (slFinTwoBasis ℂ 2) (ω (slFinTwoBasis ℂ 2)) = 8 ∧
      -killingForm ℂ (sl (Fin 2) ℂ) (I • slFinTwoBasis ℂ 2) (ω (I • slFinTwoBasis ℂ 2)) = -8 := by
  have h8 : killingForm ℂ (sl (Fin 2) ℂ) (slFinTwoBasis ℂ 2) (slFinTwoBasis ℂ 2) = 8 := by
    rw [killingForm_slFinTwoBasis]
    simp
  constructor
  · rw [cartanInvolution_slFinTwoBasis_two, map_neg, neg_neg, h8]
  · simp only [map_smul, cartanInvolution_slFinTwoBasis_two, map_neg,
      LinearMap.smul_apply, smul_neg, neg_neg, h8, smul_eq_mul]
    rw [← mul_assoc, I_mul_I]
    ring

end TauCeti
