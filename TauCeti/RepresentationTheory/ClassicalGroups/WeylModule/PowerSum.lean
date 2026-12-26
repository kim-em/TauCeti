/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.TensorPower
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Idempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of a Weyl module as a sum of power sums

The Weyl module $`\mathbb{S}_t(k^n) = c_t \cdot (k^n)^{\otimes d}` of a $`\mu`-tableau $`t` is the
image of the Young symmetrizer $`c_t` acting on the tensor power by permuting tensor factors. This
file computes its character on the diagonal torus of $`\operatorname{GL}(n, k)` in terms of the
coefficients of $`c_t` and the power sums $`p_k = \sum_i x_i^k`:

$`\operatorname{char} \mathbb{S}_t(k^n)(\operatorname{diag}(x)) = (f^{\mu} / d!) \cdot \sum_{\sigma \in S_d} c_t(\sigma) \cdot p_{\rho(\sigma)}(x)`,

where $`\rho(\sigma)` is the cycle type of $`\sigma`, $`p_{\rho} = \prod_i p_{\rho_i}`, and
$`f^{\mu}` is the dimension of the Specht module $`\mathbb{Q}[S_d] c_t`.

Two facts combine. First, a permutation $`\sigma` composed with a diagonal matrix
$`\operatorname{diag}(x)` acting on $`(k^n)^{\otimes d}` has trace $`p_{\rho(\sigma)}(x)`: in the
monomial basis $`e_f = e_{f 1} \otimes \cdots \otimes e_{f d}` the diagonal entry at $`e_f` is
$`\prod_j x_{f j}` when $`f` is constant on the cycles of $`\sigma` and zero otherwise, and summing
over such $`f` expands the product of power sums ({name}`TauCeti.psumPart_partition_eq_sum_prod_X`).
Second, $`c_t` is essentially idempotent, $`c_t^2 = (d! / f^{\mu}) c_t`
({name}`TauCeti.YoungTableau.youngSymmetrizerOver_sq`), and it commutes with the action of
$`\operatorname{GL}(n, k)`, so the trace of $`g` on the image of $`c_t` is $`f^{\mu} / d!` times the
trace of $`c_t g` on the whole tensor power
({name}`TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`).

Every ingredient of the right-hand side lives in the symmetric group: the coefficients of $`c_t`,
the dimension $`f^{\mu}`, and the cycle types. So the classical statement that this character is the
Schur polynomial $`s_{\mu}` becomes an identity about the symmetric group alone, between the Young
symmetrizer and the power-sum expansion of $`s_{\mu}`. That identity is Frobenius's, and the
conclusion is drawn in
{module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character`
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character")}`TauCeti.char_weylRepOfShape_ofPartition_diagonal`).

## Main results

* {forward}`TauCeti.trace_permTensorAction_mul_tensorPowerRep_diagGL`: *the trace of a permutation
  of the tensor factors composed with a diagonal matrix is the power-sum product over the cycle type
  of the permutation.*
* {forward}`TauCeti.YoungTableau.char_weylRep_eq_sum`: the character of a Weyl module at any element
  of $`\operatorname{GL}(n, k)`, as a combination of traces on the tensor power weighted by the
  coefficients of the Young symmetrizer.
* {forward}`TauCeti.YoungTableau.char_weylRep_diagonal`: *the character of a Weyl module on the
  diagonal torus is the power-sum expansion displayed above.*
* {forward}`TauCeti.char_weylRepOfShape_diagonal`: the same for the Weyl module of a shape, with the
  Young symmetrizer of any tableau of that shape.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, §6.1.
* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7.
-/

public section

open Module MvPolynomial
open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Permutations composed with diagonal matrices on the tensor power -/

section Trace

variable {k : Type u} [CommRing k] {n d : ℕ}

/-- *The trace of a permutation of the tensor factors composed with a diagonal matrix* is the
product of power sums over the cycle type of the permutation, evaluated at the diagonal entries:
$`\operatorname{tr}(\sigma \circ (\operatorname{diag}(x))^{\otimes d}) = p_{\rho(\sigma)}(x)`. At
$`\sigma = 1` this is the character of the tensor power on the torus, $`(x_1 + \cdots + x_n)^d`. -/
theorem trace_permTensorAction_mul_tensorPowerRep_diagGL (σ : Equiv.Perm (Fin d))
    (x : Fin n → kˣ) :
    LinearMap.trace k _ (permTensorAction k n d σ * tensorPowerRep k n d
        (Matrix.GeneralLinearGroup.diagonal x)) =
      eval (fun i => (x i : k)) (psumPart (Fin n) k σ.partition) := by
  classical
  -- the diagonal entry of `σ ∘ diag x` at `e_f` is `∏ⱼ x_{f j}` exactly when `f ∘ σ⁻¹ = f`
  have hdiag : ∀ f : Fin d → Fin n,
      (tensorPowerBasis k n d).repr
          ((permTensorAction k n d σ * tensorPowerRep k n d (Matrix.GeneralLinearGroup.diagonal x))
            (tensorPowerBasis k n d f)) f =
        if f ∘ σ = f then ∏ j, (x (f j) : k) else 0 := fun f => by
    have hσ : (fun j => f (σ.symm j)) = f ↔ f ∘ σ = f := by
      rw [funext_iff, funext_iff, ← σ.forall_congr_right]
      simp [eq_comm]
    rw [mul_apply_eq_comp, tensorPowerRep_diagGL_apply_basis, map_smul,
      permTensorAction_tensorPowerBasis]
    simp [-tensorPowerBasis_apply, Finsupp.single_apply, ← hσ]
    simp only [@eq_comm _ f]
  rw [LinearMap.trace_eq_matrix_trace k (tensorPowerBasis k n d), Matrix.trace,
    psumPart_partition_eq_sum_prod_X, map_sum, Finset.sum_filter]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hdiag, eval_prod, eval_X]

end Trace

/-! ### The character of a Weyl module -/

namespace YoungTableau

variable {k : Type u} [Field k] [Algebra ℚ k] {n : ℕ} {μ : YoungDiagram}

/-- *The character of a Weyl module* at {lean}`g` is $`f^{\mu} / d!` times the sum, over the
permutations $`\sigma` of the tensor factors, of the coefficient of $`\sigma` in the Young
symmetrizer $`c_t` times the trace of $`\sigma \circ g^{\otimes d}` on the tensor power. Here
$`f^{\mu}` is the dimension of the Specht module $`\mathbb{Q}[S_d] c_t`. -/
theorem char_weylRep_eq_sum (t : YoungTableau μ) (g : GL (Fin n) k) :
    Representation.character (V := (weylModule k n t).toSubmodule) (weylRep k n t) g =
      ((finrank ℚ (spechtIdeal t) : k) / μ.card.factorial) *
        ∑ σ, (youngSymmetrizerOver k t).coeff σ *
          LinearMap.trace k _ (permTensorAction k n μ.card σ * tensorPowerRep k n μ.card g) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  -- `c_t` squares to `(d! / f^μ) • c_t` and commutes with `g^{⊗d}`, so the trace of `c_t g^{⊗d}`
  -- is `d! / f^μ` times the trace of `g` on the range of `c_t`, which is the Weyl module
  have hc : permTensorActionAlgHom k n μ.card (youngSymmetrizerOver k t) *
      permTensorActionAlgHom k n μ.card (youngSymmetrizerOver k t) =
        ((μ.card.factorial : k) / finrank ℚ (spechtIdeal t)) •
          permTensorActionAlgHom k n μ.card (youngSymmetrizerOver k t) := by
    rw [← map_mul, youngSymmetrizerOver_sq, map_smul, map_div₀, map_natCast, map_natCast]
  have hg : ∀ x ∈ LinearMap.range (permTensorActionAlgHom k n μ.card (youngSymmetrizerOver k t)),
      tensorPowerRep k n μ.card g x ∈
        LinearMap.range (permTensorActionAlgHom k n μ.card (youngSymmetrizerOver k t)) :=
    Function.Semiconj.mapsTo_range <| LinearMap.congr_fun
      (commute_permTensorActionAlgHom_tensorPowerRep k n μ.card _ g).eq
  have htrace := LinearMap.trace_mul_eq_mul_trace_restrict_range hc hg
  rw [LinearMap.trace_restrict_congr (weylModule_toSubmodule k n t).symm _ _
    ((weylModule k n t).apply_mem_toSubmodule g)] at htrace
  -- the trace of `c_t g^{⊗d}` is linear in `c_t`
  rw [permTensorActionAlgHom_eq_sum, Finset.sum_mul, map_sum] at htrace
  simp only [smul_mul_assoc, map_smul, smul_eq_mul] at htrace
  have hfact : (μ.card.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr μ.card.factorial_ne_zero
  have hdim : (finrank ℚ (spechtIdeal t) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtIdeal_pos t).ne'
  have hrep : weylRep k n t g = (tensorPowerRep k n μ.card g).restrict
      ((weylModule k n t).apply_mem_toSubmodule g) :=
    LinearMap.ext fun v => Subtype.ext <| by rw [weylRep_apply_coe, LinearMap.coe_restrict_apply]
  rw [Representation.character, hrep, htrace, ← mul_assoc, div_mul_div_cancel₀ hfact,
    div_self hdim, one_mul]

/-- *The character of a Weyl module on the diagonal torus is a sum of power-sum products*:

$`\operatorname{char} \mathbb{S}_t(k^n)(\operatorname{diag}(x)) = (f^{\mu} / d!) \cdot \sum_{\sigma} c_t(\sigma) \cdot p_{\rho(\sigma)}(x)`,

where $`c_t(\sigma)` is the coefficient of $`\sigma` in the Young symmetrizer, $`\rho(\sigma)` is
the cycle type of $`\sigma`, and $`f^{\mu}` is the dimension of the Specht module
$`\mathbb{Q}[S_d] c_t`. -/
theorem char_weylRep_diagonal (t : YoungTableau μ) (x : Fin n → kˣ) :
    Representation.character (V := (weylModule k n t).toSubmodule) (weylRep k n t)
        (Matrix.GeneralLinearGroup.diagonal x) =
      ((finrank ℚ (spechtIdeal t) : k) / μ.card.factorial) *
        eval (fun i => (x i : k))
          (∑ σ, (youngSymmetrizerOver k t).coeff σ • psumPart (Fin n) k σ.partition) := by
  simp only [char_weylRep_eq_sum, trace_permTensorAction_mul_tensorPowerRep_diagGL, map_sum,
    smul_eval]

end YoungTableau

variable {k : Type u} [Field k] [Algebra ℚ k] {n : ℕ} {μ : YoungDiagram}

/-- *The character of the Weyl module of a shape on the diagonal torus* is the power-sum expansion
of {name}`TauCeti.YoungTableau.char_weylRep_diagonal`, computed with the Young symmetrizer of any
tableau {lean}`t` of that shape. -/
theorem char_weylRepOfShape_diagonal (t : YoungTableau μ) (x : Fin n → kˣ) :
    Representation.character (V := (weylModuleOfShape k n μ).toSubmodule)
        (weylRepOfShape k n μ) (Matrix.GeneralLinearGroup.diagonal x) =
      ((finrank ℚ (YoungTableau.spechtIdeal t) : k) / μ.card.factorial) *
        eval (fun i => (x i : k)) (∑ σ, (YoungTableau.youngSymmetrizerOver k t).coeff σ •
          psumPart (Fin n) k σ.partition) := by
  rw [← Representation.char_iso (V := (YoungTableau.weylModule k n t).toSubmodule)
    (W := (weylModuleOfShape k n μ).toSubmodule) (YoungTableau.weylRepEquivOfShape k n t),
    YoungTableau.char_weylRep_diagonal]

end TauCeti
