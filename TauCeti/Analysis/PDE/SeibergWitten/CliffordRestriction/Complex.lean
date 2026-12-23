/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.Complex.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex-linear Clifford map on complexified self-dual forms

Let $`V` be an oriented Euclidean four-space and $`W` a Hermitian Clifford module over it whose
positive half $`W^+` has complex dimension two, as in
{module}`TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction`. The Clifford map
$`C(i\alpha) = i\, c_2(\alpha)|_{W^+}` ({name}`TauCeti.SeibergWitten.cliffordRestriction`) is real
linear on the self-dual forms $`\Lambda^+`. Its *complex-linear extension*
$`C_{\mathbb{C}} : \mathbb{C} \otimes_{\mathbb{R}} \Lambda^+ \to \operatorname{End}_{\mathbb{C}} W^+`,
$`C_{\mathbb{C}}(z \otimes \alpha) = z\, C(i\alpha)`
({forward}`TauCeti.SeibergWitten.cliffordRestrictionComplex`), is the Clifford action of
complex-valued self-dual forms on $`W^+`.

On $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+` we use the Hermitian form $`h` induced by the
metric, conjugate-linear in the first slot ({name}`LinearMap.BilinForm.sesqComplexification` of
{name}`innerₗ`), and on $`\operatorname{End}_{\mathbb{C}} W^+` the complex Hilbert–Schmidt product
$`\operatorname{tr}(T^*(U))`. The adjoint of $`C_{\mathbb{C}}` for these two products is
$`\tau_{\mathbb{C}} T = 1 \otimes \tau(T) - i \otimes \tau(i T)`
({forward}`TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint`), built from the adjoint $`\tau`
of the real Clifford map for the real pairing $`\operatorname{Re} \operatorname{tr}(T^* U)`
({name}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint`):
$`\operatorname{tr}(T^* C_{\mathbb{C}}(x)) = h(\tau_{\mathbb{C}}(T), x)`.

The two composites are the complex counterparts of {forward_lean}`C* C = 4` and of $`C C^* = 4`
times the projection onto the trace-free self-adjoint endomorphisms:
$`C_{\mathbb{C}}^* C_{\mathbb{C}} = 4` and
$`C_{\mathbb{C}} C_{\mathbb{C}}^* = 4 \operatorname{traceFreePart}`, four times the projection
$`T \mapsto T - (\operatorname{tr}(T) / 2) \operatorname{Id}` onto the trace-free endomorphisms
({name}`TauCeti.traceFreePart`), which is orthogonal for the Hilbert–Schmidt product
({name}`TauCeti.trace_adjoint_traceFreePart_mul`). In particular $`C_{\mathbb{C}}` is, up to the
factor $`2`, an isometry for the Hermitian and Hilbert–Schmidt products,
$`tr (C_{\mathbb{C}}(x)^* C_{\mathbb{C}}(y)) = 4 h (x, y)`.

## Main definitions

* {forward}`TauCeti.SeibergWitten.cliffordRestrictionComplex` applied to o, ρ and hkl: the
  complex-linear Clifford map
  $`C_{\mathbb{C}} : \mathbb{C} \otimes_{\mathbb{R}} \Lambda^+ \to_{\mathbb{C}} \operatorname{End}_{\mathbb{C}} W^+`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint` applied to o, ρ and hkl: its
  adjoint $`\tau_{\mathbb{C}}`, a complex-linear map from $`\operatorname{End}_{\mathbb{C}} W^+` to
  $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+`.

## Main results

* {forward}`TauCeti.SeibergWitten.trace_cliffordRestrictionComplex`: every $`C_{\mathbb{C}} x` is
  trace free.
* {forward}`TauCeti.SeibergWitten.adjoint_cliffordRestrictionComplex`:
  $`C_{\mathbb{C}}(\operatorname{conj}(x)) = C_{\mathbb{C}}(x)^*`, so $`C_{\mathbb{C}}` maps real
  forms to self-adjoint endomorphisms.
* {forward}`TauCeti.SeibergWitten.trace_adjoint_mul_cliffordRestrictionComplex`: the adjunction
  $`\operatorname{tr}(T^* C_{\mathbb{C}}(x)) = h(\tau_{\mathbb{C}}(T), x)`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex`:
  $`C_{\mathbb{C}}^* C_{\mathbb{C}} = 4`.
* {forward (full := TauCeti.SeibergWitten.cliffordRestrictionComplex_cliffordRestrictionComplexAdjoint_eq_traceFreePart)}`SeibergWitten.cliffordRestrictionComplex_cliffordRestrictionComplexAdjoint_eq_traceFreePart`:
  $`C_{\mathbb{C}} C_{\mathbb{C}}^* = 4 \operatorname{traceFreePart}`.
* {forward}`TauCeti.SeibergWitten.trace_adjoint_cliffordRestrictionComplex_mul`: the Hilbert–Schmidt
  normalization $`tr (C_{\mathbb{C}}(x)^* C_{\mathbb{C}}(y)) = 4 h (x, y)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module TensorProduct
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hkl : 2 + 2 = finrank ℝ V)

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCliffordRestrictionComplex : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The complex-linear Clifford map -/

/-- *The complex-linear Clifford map*
$`C_{\mathbb{C}} : \mathbb{C} \otimes_{\mathbb{R}} \Lambda^+ \to \operatorname{End}_{\mathbb{C}} W^+`:
the complex-linear extension $`C_{\mathbb{C}}(z \otimes \alpha) = z\, C(i\alpha)` of the Clifford
map on the self-dual two-forms.
-/
def cliffordRestrictionComplex :
    ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 →ₗ[ℂ]
      (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :=
  ((cliffordRestriction o ρ).domRestrict _).liftBaseChange ℂ

/-- $`C_{\mathbb{C}}(z \otimes \alpha) = z\, C(i\alpha)`. -/
@[simp]
theorem cliffordRestrictionComplex_tmul (z : ℂ)
    (α : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionComplex o ρ hkl (z ⊗ₜ α) = z • cliffordRestriction o ρ α :=
  (rfl)

section Trace

include hQ

/-- $`C_{\mathbb{C}} x` is trace free. -/
@[simp]
theorem trace_cliffordRestrictionComplex
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ) (cliffordRestrictionComplex o ρ hkl x) = 0 := by
  induction x with
  | tmul z α => simp [trace_cliffordRestriction o ρ hQ]
  | add x y hx hy => simp [hx, hy]

end Trace

section Conj

variable {ρ}
include hρ

/-- $`C_{\mathbb{C}}` intertwines the conjugation of $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+`
with the adjoint: $`C_{\mathbb{C}}(\operatorname{conj}(x)) = C_{\mathbb{C}}(x)^*`. In particular
$`C_{\mathbb{C}}` sends the real forms $`1 \otimes \alpha` to self-adjoint endomorphisms. -/
theorem adjoint_cliffordRestrictionComplex
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ContinuousLinearMap.adjoint (cliffordRestrictionComplex o ρ hkl x) =
      cliffordRestrictionComplex o ρ hkl (tmulConj _ x) := by
  induction x with
  | tmul z α =>
    rw [cliffordRestrictionComplex_tmul, tmulConj_tmul, cliffordRestrictionComplex_tmul,
      map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_cliffordRestriction o hρ α).star_eq]
  | add x y hx hy => simp only [map_add, hx, hy]

end Conj

/-! ### The adjoint of the complex-linear Clifford map -/

/-- $`\tau_{\mathbb{C}}` as a real-linear map: $`T \mapsto 1 \otimes \tau(T) - i \otimes \tau(i T)`.
-/
private def cliffordRestrictionComplexAdjointReal :
    (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℝ]
      ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  TensorProduct.mk ℝ ℂ _ 1 ∘ₗ (cliffordRestrictionAdjoint o ρ hkl).toLinearMap -
    TensorProduct.mk ℝ ℂ _ Complex.I ∘ₗ (cliffordRestrictionAdjoint o ρ hkl).toLinearMap ∘ₗ
      (Complex.I • LinearMap.id :
        (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℂ] _).restrictScalars ℝ

private theorem cliffordRestrictionComplexAdjointReal_apply
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjointReal o ρ hkl T =
      1 ⊗ₜ cliffordRestrictionAdjoint o ρ hkl T -
        Complex.I ⊗ₜ cliffordRestrictionAdjoint o ρ hkl (Complex.I • T) :=
  rfl

private theorem cliffordRestrictionComplexAdjointReal_I_smul
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjointReal o ρ hkl (Complex.I • T) =
      Complex.I • cliffordRestrictionComplexAdjointReal o ρ hkl T := by
  -- `τ_ℂ (i T) = 1 ⊗ τ(i T) + i ⊗ τ(T) = i τ_ℂ T`, as `i (i T) = -T`.
  have hII : Complex.I • Complex.I • T = -T := by
    rw [smul_smul, Complex.I_mul_I]
    exact neg_one_smul ℂ T
  simp only [cliffordRestrictionComplexAdjointReal_apply, hII, map_neg, tmul_neg, smul_sub,
    smul_tmul', smul_eq_mul, mul_one, Complex.I_mul_I, neg_tmul]
  abel

/-- *The adjoint $`\tau_{\mathbb{C}}` of the complex-linear Clifford map* for the Hermitian form of
$`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+` and the complex Hilbert–Schmidt product
$`\operatorname{tr}(T^*(U))` on $`\operatorname{End}_{\mathbb{C}} W^+`:
$`\tau_{\mathbb{C}} T = 1 \otimes \tau(T) - i \otimes \tau(i T)`, where $`\tau` is the adjoint of
the real Clifford map ({forward}`trace_adjoint_mul_cliffordRestrictionComplex`). -/
def cliffordRestrictionComplexAdjoint :
    (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℂ]
      ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  (cliffordRestrictionComplexAdjointReal o ρ hkl).complexOfMapISmul
    (cliffordRestrictionComplexAdjointReal_I_smul o ρ hkl)

/-- $`\tau_{\mathbb{C}} T = 1 \otimes \tau(T) - i \otimes \tau(i T)`. -/
theorem cliffordRestrictionComplexAdjoint_apply
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjoint o ρ hkl T =
      1 ⊗ₜ cliffordRestrictionAdjoint o ρ hkl T -
        Complex.I ⊗ₜ cliffordRestrictionAdjoint o ρ hkl (Complex.I • T) := by
  simp [cliffordRestrictionComplexAdjoint, cliffordRestrictionComplexAdjointReal_apply]

section Adjunction

variable {ρ}
include hρ

/-- The imaginary part of the Hilbert–Schmidt pairing with $`C(i\beta)`:
$`\langle \tau(i T), \beta \rangle = \operatorname{Im} \operatorname{tr}(T^* C(i\beta))`. -/
private theorem inner_cliffordRestrictionAdjoint_I_smul
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (β : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ⟪cliffordRestrictionAdjoint o ρ hkl (Complex.I • T), β⟫ =
      (LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint T * cliffordRestriction o ρ β)).im := by
  rw [← re_trace_adjoint_mul_cliffordRestriction o hρ hkl, map_smulₛₗ,
    ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc, map_smul]
  simp

/-- *$`\tau_{\mathbb{C}}` is the adjoint of $`C_{\mathbb{C}}`*:
$`\operatorname{tr}(T^* C_{\mathbb{C}}(x)) = h(\tau_{\mathbb{C}}(T), x)`, where $`h` is the
Hermitian form of $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+`, conjugate-linear in the first slot.
-/
theorem trace_adjoint_mul_cliffordRestrictionComplex
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint T * cliffordRestrictionComplex o ρ hkl x) =
      LinearMap.BilinForm.sesqComplexification (innerₗ _)
        (cliffordRestrictionComplexAdjoint o ρ hkl T) x := by
  induction x with
  | tmul z β =>
    -- Both sides are `z (Re w + i Im w)` for `w = tr (T* C(iβ))`.
    simp only [cliffordRestrictionComplex_tmul, cliffordRestrictionComplexAdjoint_apply,
      ContinuousLinearMap.toLinearMap_smul, mul_smul_comm, map_smul, map_sub, LinearMap.sub_apply,
      LinearMap.BilinForm.sesqComplexification_tmul_tmul, innerₗ_apply_apply,
      inner_cliffordRestrictionAdjoint_I_smul o hρ hkl,
      ← re_trace_adjoint_mul_cliffordRestriction o hρ hkl]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  | add x y hx hy => simp only [map_add, ContinuousLinearMap.toLinearMap_add, mul_add, hx, hy]

end Adjunction

section Composites

include hQ

/-- $`\tau` kills $`i\, C(i\alpha)`: the endomorphism $`i\, C(i\alpha)` is skew-adjoint, so it is
orthogonal to every $`C(i\beta)` for the real pairing. -/
private theorem cliffordRestrictionAdjoint_I_smul_cliffordRestriction
    (α : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionAdjoint o ρ hkl (Complex.I • cliffordRestriction o ρ α) = 0 :=
  ext_inner_right ℝ fun β ↦ by
    rw [inner_cliffordRestrictionAdjoint_left, ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc,
      map_smul, trace_cliffordRestriction_mul o ρ hQ hkl]
    simp

/-- *$`C_{\mathbb{C}}^* C_{\mathbb{C}} = 4`*: on a positive half-spinor space of complex dimension
two, $`\tau_{\mathbb{C}}(C_{\mathbb{C}}(x)) = 4 x`. -/
theorem cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionComplexAdjoint o ρ hkl (cliffordRestrictionComplex o ρ hkl x) =
      (4 : ℂ) • x := by
  induction x with
  | tmul z α =>
    simp [cliffordRestrictionComplexAdjoint_apply,
      cliffordRestrictionAdjoint_cliffordRestriction o ρ hQ hkl h₂,
      cliffordRestrictionAdjoint_I_smul_cliffordRestriction o ρ hQ hkl, smul_tmul', mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

variable {ρ}
include hρ

/-- *$`C_{\mathbb{C}} C_{\mathbb{C}}^* = 4 \operatorname{traceFreePart}`*: on a positive half-spinor
space of complex dimension two,
$`C_{\mathbb{C}}(\tau_{\mathbb{C}}(T)) = 4 (T - (\operatorname{tr}(T) / 2) \operatorname{Id})`, four
times the orthogonal projection onto the trace-free endomorphisms for the Hilbert–Schmidt product.
-/
theorem cliffordRestrictionComplex_cliffordRestrictionComplexAdjoint_eq_traceFreePart
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplex o ρ hkl (cliffordRestrictionComplexAdjoint o ρ hkl T) =
      (4 : ℂ) • traceFreePart ℂ (positiveHalfSpinors o ρ) T := by
  -- `C(τ T) = 2 (T + T*)₀` and `C(τ (i T)) = 2 i (T - T*)₀`.
  simp only [cliffordRestrictionComplexAdjoint_apply, map_sub, cliffordRestrictionComplex_tmul,
    cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart o hQ hρ hkl h₂, map_smulₛₗ,
    map_add, Complex.conj_I, ← Complex.coe_smul, smul_smul]
  match_scalars <;> simp
  · linear_combination (-2 : ℂ) * Complex.I_mul_I
  · linear_combination (2 : ℂ) * Complex.I_mul_I

/-- *The Hilbert–Schmidt normalization of $`C_{\mathbb{C}}`*: on a positive half-spinor space of
complex dimension two, $`tr (C_{\mathbb{C}}(x)^* C_{\mathbb{C}}(y)) = 4 h (x, y)`, where $`h` is the
Hermitian form of $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^+`. -/
theorem trace_adjoint_cliffordRestrictionComplex_mul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (x y : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint (cliffordRestrictionComplex o ρ hkl x) *
          cliffordRestrictionComplex o ρ hkl y) =
      4 * LinearMap.BilinForm.sesqComplexification (innerₗ _) x y := by
  rw [trace_adjoint_mul_cliffordRestrictionComplex o hρ hkl,
    cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex o ρ hQ hkl h₂, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, map_ofNat]

end Composites

end TauCeti.SeibergWitten
