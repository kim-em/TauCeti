/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur multipliers on Hilbert–Schmidt operators

Let $`\mu` and $`\nu` be σ-finite measures on $`\alpha` and $`\beta`, with scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. Every Hilbert–Schmidt operator
$`A \in S_2(L^2(\nu), L^2(\mu))` is the integral operator of a unique kernel
$`k_A \in L^2(\mu \otimes \nu)` ({name}`TauCeti.kernelUnitary`). The *Schur multiplier* with an
essentially bounded symbol $`M \in L^{\infty}(\mu \otimes \nu)` is the operator $`S_M` on
$`S_2(L^2(\nu), L^2(\mu))` that multiplies kernels by $`M`:

$`S_M(A) = T_{M \cdot k_A}`.

Through the kernel unitary it is the multiplication operator by $`M` on $`L^2(\mu \otimes \nu)`, so
the properties of multiplication operators transfer.

* $`S_M` is a bounded linear operator on $`S_2` with operator norm the essential supremum
  $`\|M\|_{\infty}`.
* $`M \mapsto S_M` is a unital algebra homomorphism from $`L^{\infty}(\mu \otimes \nu)`, injective
  (indeed isometric): $`S_{MN} = S_M S_N`, $`S_{M + N} = S_M + S_N`, $`S_{cM} = c S_M`, $`S_1 = id`
  and $`S_0 = 0`. In particular Schur multipliers commute: $`S_M S_N = S_N S_M`. Since the symbol is
  a class in $`L^{\infty}`, $`S_M` depends only on the almost-everywhere class of $`M`.
* For the Hilbert–Schmidt pairing $`\langle A, B\rangle = \operatorname{Tr}(A^\dagger B)`, the
  adjoint of $`S_M` is $`S_{\operatorname{star}(M)}`:
  $`\operatorname{Tr}((S_M A)^\dagger B) = \operatorname{Tr}(A^\dagger S_{\operatorname{star}(M)} B)`.
* For counting measures $`S_M` acts entrywise on matrices:
  $`\langle \delta_i, S_M(A) \delta_j\rangle = M(i, j) \langle \delta_i, A \delta_j\rangle`.

## Main declarations

* {forward}`TauCeti.schurMultiplierOperator` $`M`: the Schur multiplier $`S_M`, a continuous linear
  operator on $`S_2(L^2(\nu), L^2(\mu))`.
* {forward}`TauCeti.SchattenClass.kernel_schurMultiplierOperator`,
  {forward}`TauCeti.SchattenClass.kernel_schurMultiplierOperator_ae`: $`k_{S_M A} = M \cdot k_A`.
* {forward}`TauCeti.norm_schurMultiplierOperator`: $`\|S_M\| = \|M\|_{\infty}`.
* {forward}`TauCeti.schurMultiplierAlgHom`: $`M \mapsto S_M` as a unital algebra homomorphism, with
  {forward}`TauCeti.schurMultiplierOperator_mul`, {forward}`TauCeti.schurMultiplierOperator_one` and
  {forward}`TauCeti.schurMultiplierOperator_injective`.
* {forward}`TauCeti.commute_schurMultiplierOperator`: Schur multipliers commute,
  $`S_M S_N = S_N S_M`.
* {forward}`TauCeti.trace_adjoint_schurMultiplierOperator_comp`: the adjoint of $`S_M` for the
  Hilbert–Schmidt pairing is $`S_{\operatorname{star}(M)}`.
* {forward}`TauCeti.SchattenClass.inner_countHilbertBasis_schurMultiplierOperator`: $`S_M` acts
  entrywise on matrices for counting measures.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. *160* (2011), 71–116, for Schur multipliers on $`S_2`
  defined through kernels and $`\|S_M\| = \|M\|_{\infty}`.
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) *198* (2023), 1229–1260, for Schur
  multipliers on $`S_2` and their algebra.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

variable (μ ν) in
/-- *Schur multipliers as an algebra homomorphism.* The symbol $`M \in L^{\infty}(\mu \otimes \nu)`
acts on $`S_2(L^2(\nu), L^2(\mu))` by $`S_M(A) = T_{M \cdot k_A}`: the multiplication operator by
$`M` on $`L^2(\mu \otimes \nu)`, transported along the kernel unitary. -/
def schurMultiplierAlgHom :
    Lp 𝕜 ∞ (μ.prod ν) →ₐ[𝕜]
      (SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :=
  (kernelUnitary 𝕜 μ ν).toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgHom.comp
    (multiplicationStarAlgHom (μ.prod ν) 𝕜).toAlgHom

/-- The *Schur multiplier* $`S_M` with symbol $`M \in L^{\infty}(\mu \otimes \nu)`: the bounded
operator on $`S_2(L^2(\nu), L^2(\mu))` with $`S_M(A) = T_{M \cdot k_A}`. -/
def schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν)) :
    SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  schurMultiplierAlgHom μ ν M

@[simp]
theorem schurMultiplierAlgHom_apply (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierAlgHom μ ν M = schurMultiplierOperator M :=
  (rfl)

/-- $`S_M(A) = T_{M \cdot k_A}`. -/
theorem schurMultiplierOperator_apply (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    schurMultiplierOperator M A =
      kernelUnitary 𝕜 μ ν (multiplicationOperator M (SchattenClass.kernel A)) := by
  simp [← schurMultiplierAlgHom_apply, schurMultiplierAlgHom]

/-- $`S_M` is the multiplication operator by {lean}`M` on $`L^2(\mu \otimes \nu)`, conjugated by the
kernel unitary. -/
theorem schurMultiplierOperator_eq_comp (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator M =
      ((kernelUnitary 𝕜 μ ν : Lp 𝕜 2 (μ.prod ν) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) ∘L
        multiplicationOperator M) ∘L
        ((kernelUnitary 𝕜 μ ν).symm :
          SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] Lp 𝕜 2 (μ.prod ν)) := by
  ext1 A
  simp [schurMultiplierOperator_apply]

namespace SchattenClass

/-- *The kernel of $`S_M A` is $`M \cdot k_A`*, as classes in $`L^2(\mu \otimes \nu)`. -/
@[simp]
theorem kernel_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (schurMultiplierOperator M A) = multiplicationOperator M (kernel A) := by
  rw [schurMultiplierOperator_apply, ← kernelUnitary_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- *The kernel of $`S_M A` is $`M \cdot k_A`* almost everywhere:
$`k_{S_M A} (x, y) = M (x, y) k_A (x, y)` for $`\mu \otimes \nu`-almost every $`(x, y)`. -/
theorem kernel_schurMultiplierOperator_ae (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (schurMultiplierOperator M A) =ᵐ[μ.prod ν] fun z ↦ M z * kernel A z := by
  rw [kernel_schurMultiplierOperator]
  exact multiplicationOperator_ae M (kernel A)

/-- $`S_M A` is the integral operator of $`M \cdot k_A`. -/
theorem toContinuousLinearMap_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (schurMultiplierOperator M A).toContinuousLinearMap =
      integralOperatorL2 μ ν (multiplicationOperator M (kernel A)) := by
  rw [← kernel_schurMultiplierOperator, integralOperatorL2_kernel]

end SchattenClass

/-- *The operator norm of a Schur multiplier on $`S_2` is the essential supremum of its symbol*:
$`\|S_M\| = \|M\|_{\infty}`. -/
@[simp]
theorem norm_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖schurMultiplierOperator M‖ = ‖M‖ := by
  rw [schurMultiplierOperator_eq_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp, norm_multiplicationOperator]

/-- $`M \mapsto S_M` is an isometry from $`L^{\infty}(\mu \otimes \nu)` into the bounded operators
on $`S_2`. -/
theorem isometry_schurMultiplierOperator :
    Isometry (schurMultiplierOperator : Lp 𝕜 ∞ (μ.prod ν) → _) :=
  AddMonoidHomClass.isometry_of_norm (schurMultiplierAlgHom μ ν) norm_schurMultiplierOperator

/-- $`M \mapsto S_M` is injective on classes in $`L^{\infty}(\mu \otimes \nu)`. -/
theorem schurMultiplierOperator_injective :
    Function.Injective (schurMultiplierOperator : Lp 𝕜 ∞ (μ.prod ν) → _) :=
  isometry_schurMultiplierOperator.injective

@[simp]
theorem schurMultiplierOperator_inj {M N : Lp 𝕜 ∞ (μ.prod ν)} :
    schurMultiplierOperator M = schurMultiplierOperator N ↔ M = N :=
  schurMultiplierOperator_injective.eq_iff

/-- The constant symbol $`1` gives the identity: $`S_1 = id`. -/
@[simp]
theorem schurMultiplierOperator_one :
    schurMultiplierOperator (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 :=
  map_one (schurMultiplierAlgHom μ ν)

/-- The zero symbol gives $`0`. -/
@[simp]
theorem schurMultiplierOperator_zero :
    schurMultiplierOperator (0 : Lp 𝕜 ∞ (μ.prod ν)) = 0 :=
  map_zero (schurMultiplierAlgHom μ ν)

/-- $`S_{M + N} = S_M + S_N`. -/
@[simp]
theorem schurMultiplierOperator_add (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M + N) = schurMultiplierOperator M + schurMultiplierOperator N :=
  map_add (schurMultiplierAlgHom μ ν) M N

/-- $`S_{-M} = -S_M`. -/
@[simp]
theorem schurMultiplierOperator_neg (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (-M) = -schurMultiplierOperator M :=
  map_neg (schurMultiplierAlgHom μ ν) M

/-- $`S_{M - N} = S_M - S_N`. -/
@[simp]
theorem schurMultiplierOperator_sub (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M - N) = schurMultiplierOperator M - schurMultiplierOperator N :=
  map_sub (schurMultiplierAlgHom μ ν) M N

/-- $`S_{cM} = c S_M`. -/
@[simp]
theorem schurMultiplierOperator_smul (c : 𝕜) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (c • M) = c • schurMultiplierOperator M :=
  map_smul (schurMultiplierAlgHom μ ν) c M

/-- $`S_{MN} = S_M S_N`. -/
@[simp]
theorem schurMultiplierOperator_mul (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M * N) = schurMultiplierOperator M ∘L schurMultiplierOperator N :=
  map_mul (schurMultiplierAlgHom μ ν) M N

/-- *Schur multipliers commute*: $`S_M S_N = S_N S_M`, since symbols multiply pointwise. -/
theorem commute_schurMultiplierOperator (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    Commute (schurMultiplierOperator M) (schurMultiplierOperator N) := by
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← schurMultiplierOperator_mul, ← schurMultiplierOperator_mul, mul_comm]

/-- *The adjoint of $`S_M` is $`S_{\operatorname{star}(M)}`* for the Hilbert–Schmidt pairing, in
kernel form:
$`\langle k_{S_M A}, k_B\rangle = \langle k_A, k_{S_{\operatorname{star}(M)} B}\rangle`. -/
theorem inner_kernel_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ⟪SchattenClass.kernel (schurMultiplierOperator M A), SchattenClass.kernel B⟫_𝕜 =
      ⟪SchattenClass.kernel A, SchattenClass.kernel (schurMultiplierOperator (star M) B)⟫_𝕜 := by
  rw [SchattenClass.kernel_schurMultiplierOperator, SchattenClass.kernel_schurMultiplierOperator,
    inner_multiplicationOperator_left]

/-- *The adjoint of $`S_M` is $`S_{\operatorname{star}(M)}`* for the Hilbert–Schmidt pairing
$`\langle A, B\rangle = \operatorname{Tr}(A^\dagger B)`:
$`\operatorname{Tr}((S_M A)^\dagger B) = \operatorname{Tr}(A^\dagger S_{\operatorname{star}(M)} B)`.
-/
theorem trace_adjoint_schurMultiplierOperator_comp (M : Lp 𝕜 ∞ (μ.prod ν))
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
        (schurMultiplierOperator (star M) B).toContinuousLinearMap).trace := by
  rw [← SchattenClass.inner_kernel, ← SchattenClass.inner_kernel,
    inner_kernel_schurMultiplierOperator]

/-- *Schur multipliers act entrywise on matrices.* For counting measures,
$`\langle \delta_i, S_M(A) \delta_j\rangle = M(i, j) \langle \delta_i, A \delta_j\rangle`. -/
theorem SchattenClass.inner_countHilbertBasis_schurMultiplierOperator {ι κ : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ]
    (M : Lp 𝕜 ∞ ((Measure.count : Measure ι).prod (Measure.count : Measure κ)))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    ⟪L2.countHilbertBasis 𝕜 ι i,
        (schurMultiplierOperator M A).toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 =
      M (i, j) * ⟪L2.countHilbertBasis 𝕜 ι i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 := by
  rw [← kernel_apply_eq_inner, ← kernel_apply_eq_inner]
  exact ae_iff_of_countable.1 (kernel_schurMultiplierOperator_ae M A) (i, j) (by simp)

end TauCeti
