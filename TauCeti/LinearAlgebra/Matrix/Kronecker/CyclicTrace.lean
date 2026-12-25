/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Trace.CycleContraction
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutation intertwiners and cyclic traces of Kronecker products

For a permutation {forward_lean}`(σ : Equiv.Perm ι)` of a finite index set $`\iota` and a family of
square matrices $`A : \iota \to \operatorname{Matrix}(\kappa, \kappa, R)` over a commutative
semiring $`R`, the permutation matrix
$`\operatorname{permMatrixHom}(\operatorname{piCongrLeft'}(\kappa, \sigma^{-1}))` acts on the
Kronecker product $`\operatorname{kroneckerPi}(A)` by permuting its tensor factors:

$`P(\sigma) \cdot \operatorname{kroneckerPi}(A) = \operatorname{kroneckerPi}(A \circ \sigma) \cdot P(\sigma)`.

Taking the trace of $`P(\sigma) \cdot \operatorname{kroneckerPi}(A)` expands as
$`\sum_{p : \iota \to \kappa} \prod_i A_i(p(i), p(\sigma(i)))`, which splits as the product, over
the orbits of $`\sigma`, of the traces of the ordered matrix products along each orbit. When
$`\sigma = \operatorname{finRotate}(k)` ($`k \ne 0`) is the cyclic shift on {forward_lean}`Fin k`,
this yields the cyclic-shift Kronecker trace identity

$`\operatorname{tr}(P(\operatorname{finRotate}(k)) \cdot \operatorname{kroneckerPi}(A)) = \operatorname{tr}(\operatorname{prod}(\operatorname{ofFn}(A)))`.

Applying this to the iterates $`t \mapsto G (\omega^t \delta)` of a monoid endomorphism $`\omega` of
$`H` under a matrix representation $`G`, a monoid homomorphism from $`H` to
$`\operatorname{Matrix}(\kappa, \kappa, R)`, gives both the cyclic intertwining relation (when
$`\omega^k \delta = \delta`) and the twisted-norm trace identity

$`\operatorname{tr}(P(\operatorname{finRotate}(k)) \cdot \operatorname{kroneckerPi}((t : \operatorname{Fin}(k)) \mapsto G(\omega^t \delta))) =`
$`\operatorname{tr}(G(\operatorname{twistedNorm}(\omega, k, \delta)))`.

## Main results

* {forward}`Matrix.permMatrixHom_piCongrLeft'_mul_kroneckerPi`: the factor-permutation matrix
  intertwines $`\operatorname{kroneckerPi}(A)` with $`\operatorname{kroneckerPi}(A \circ \sigma)`.
* {forward}`Matrix.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum`: the trace of the
  factor-permutation matrix times $`\operatorname{kroneckerPi}(A)` equals
  $`\sum_{p : \iota \to \kappa} \prod_i A_i(p(i), p(\sigma(i)))`.
* {forward}`Matrix.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi`: the trace of the
  factor-permutation matrix times $`\operatorname{kroneckerPi}(A)` splits as the product over orbits
  of $`\sigma` of the traces of the ordered products along each orbit.
* {forward}`Matrix.trace_permMatrixHom_finRotate_mul_kroneckerPi`: the trace of the cyclic-shift
  matrix times $`\operatorname{kroneckerPi}(A)` equals
  $`\operatorname{tr}(\operatorname{prod}(\operatorname{ofFn}(A)))`.
* {forward}`Matrix.permMatrixHom_finRotate_mul_kroneckerPi_iterate`: for a map $`\omega : H \to H`
  with $`\omega^k \delta = \delta`, the cyclic-shift matrix intertwines
  $`\operatorname{kroneckerPi}(t \mapsto G(\omega^t \delta))` with
  $`\operatorname{kroneckerPi}(t \mapsto G(\omega^t (\omega \delta)))`.
* {forward}`Matrix.trace_permMatrixHom_finRotate_mul_kroneckerPi_iterate`: for a monoid endomorphism
  $`\omega` of $`H` and a matrix homomorphism $`G`, the trace of the cyclic-shift matrix times
  $`\operatorname{kroneckerPi}(t \mapsto G(\omega^t \delta))` equals
  $`\operatorname{tr}(G(\operatorname{twistedNorm}(\omega, k, \delta)))`.
* {forward}`TauCeti.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem`: a subalgebra of functions
  that contains the traces of a multiplicative matrix family contains these cyclic traces of the
  family.

## Provenance

Adapted and generalized from the source's twisted-norm trace-sum lemma and the source's twisted-norm
weight-representation trace lemma in
[src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean)
of the grh-lean project (https://github.com/lsernau/grh-lean, commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from complex weight representations of
unitary groups to arbitrary commutative semirings, general factor permutations, and arbitrary monoid
homomorphisms into matrices via {name}`Matrix.kroneckerPi`, {name}`Matrix.permMatrixHom`, and
{name}`MonoidHom.twistedNorm`.
-/

public section

namespace Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The permutation matrix on $`\iota \to \kappa` induced by {lean}`σ : Equiv.Perm ι` intertwines
{lean}`kroneckerPi A` with {lean}`kroneckerPi (A ∘ σ)`. -/
theorem permMatrixHom_piCongrLeft'_mul_kroneckerPi (σ : Equiv.Perm ι) (A : ι → Matrix κ κ R) :
    permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A =
      kroneckerPi (A ∘ σ) *
        permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) := by
  ext p q
  rw [permMatrixHom_mul_apply, mul_permMatrixHom_apply, kroneckerPi_apply, kroneckerPi_apply]
  refine (Equiv.prod_comp σ _).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Equiv.piCongrLeft'_apply]

/-- The trace of the factor-permutation matrix for {lean}`σ : Equiv.Perm ι` times
{lean}`kroneckerPi A` expands as the sum over all $`p : \iota \to \kappa` of
$`\prod_i A_i(p(i), p(\sigma(i)))`. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum (σ : Equiv.Perm ι)
    (A : ι → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A).trace =
      ∑ p : ι → κ, ∏ i, A i (p i) (p (σ i)) := by
  rw [trace_mul_comm, trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [diag_apply, mul_permMatrixHom_apply, kroneckerPi_apply]
  simp [Equiv.piCongrLeft'_apply]

open scoped Classical in
/-- The trace of the factor-permutation matrix for {lean}`σ : Equiv.Perm ι` times
{lean}`kroneckerPi A` is the product, over the orbits of {lean}`σ`, of the traces of the ordered
matrix products along each orbit. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi (σ : Equiv.Perm ι)
    (A : ι → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) * kroneckerPi A).trace =
      ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι,
        (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) ↦
          A ((σ ^ (t : ℕ)) ω.out)).prod.trace := by
  rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum]
  convert sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit σ A

/-- *Cyclic-shift Kronecker trace identity.* For $`k \ne 0` and {lean}`A : Fin k → Matrix κ κ R`,
the trace of the cyclic-shift permutation matrix times {lean}`kroneckerPi A` equals the trace of the
ordered product {lean}`(List.ofFn A).prod`. -/
theorem trace_permMatrixHom_finRotate_mul_kroneckerPi {k : ℕ} [NeZero k]
    (A : Fin k → Matrix κ κ R) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi A).trace =
      (List.ofFn A).prod.trace := by
  rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum, trace_list_ofFn_prod]

/-- If $`\omega : H \to H` satisfies $`\omega^k \delta = \delta`, then for any matrix-valued
function {lean}`G : H → Matrix κ κ R`, the cyclic-shift permutation matrix intertwines
{lean}`kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` with
{lean}`kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ)))`. -/
theorem permMatrixHom_finRotate_mul_kroneckerPi_iterate {H : Type*} {k : ℕ}
    (ω : H → H) (G : H → Matrix κ κ R) {δ : H} (hω : ω^[k] δ = δ) :
    permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ)) =
      kroneckerPi (fun t : Fin k ↦ G (ω^[t] (ω δ))) *
        permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) := by
  rw [permMatrixHom_piCongrLeft'_mul_kroneckerPi]
  congr 2
  funext t
  cases k with
  | zero => exact t.elim0
  | succ m =>
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [finRotate_last, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last,
        ← Function.iterate_succ_apply, hω]
    · simp [Function.iterate_succ_apply]

/-- *Twisted-norm Kronecker trace identity.* For $`k \ne 0`, a monoid endomorphism
{lean}`ω : H →* H`, and a monoid homomorphism {lean}`G` into {lean}`Matrix κ κ R`, the trace of the
cyclic-shift permutation matrix times {lean}`kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))` equals the
trace of {lean}`G (ω.twistedNorm k δ)`. -/
theorem trace_permMatrixHom_finRotate_mul_kroneckerPi_iterate {H F : Type*} [Monoid H]
    [FunLike F H (Matrix κ κ R)] [MonoidHomClass F H (Matrix κ κ R)] {k : ℕ} [NeZero k]
    (ω : H →* H) (G : F) (δ : H) :
    (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) (finRotate k).symm) *
        kroneckerPi (fun t : Fin k ↦ G (ω^[t] δ))).trace =
      (G (ω.twistedNorm k δ)).trace := by
  rw [trace_permMatrixHom_finRotate_mul_kroneckerPi, ω.twistedNorm_eq_list_prod_iterate,
    map_list_prod]
  congr 2
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

end Matrix

namespace TauCeti

open Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- *Traces of words give the cyclic traces.* Let {lean}`Y` be a multiplicative family of
matrix-valued functions on {lean}`X`, and let {lean}`S` be a subalgebra of $`X \to R` that contains
the trace of each member of {lean}`Y`. Then {lean}`S` contains the trace of the factor-permutation
matrix of {lean}`σ` times the Kronecker product of the members $`Y(w(i))`. -/
theorem trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem {H X : Type*} [Mul H]
    (Y : H → X → Matrix κ κ R) (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x)
    (S : Subalgebra R (X → R)) (ht : ∀ a, (fun x ↦ (Y a x).trace) ∈ S)
    (σ : Equiv.Perm ι) (w : ι → H) :
    (fun x ↦ (permMatrixHom (R := R) (Equiv.piCongrLeft' (fun _ ↦ κ) σ.symm) *
      kroneckerPi fun i ↦ Y (w i) x).trace) ∈ S := by
  -- Contract the entries in the semiring `X → R`, along `σ⁻¹`.
  have htr (a : H) : (of fun i j x ↦ Y a x i j).trace = fun x ↦ (Y a x).trace :=
    funext fun x ↦ by simp [Matrix.trace]
  have h := sum_prod_apply_perm_mem (fun a ↦ of fun i j x ↦ Y a x i j)
    (fun a b ↦ by ext i j x; simp [hm, Matrix.mul_apply]) S.toSubsemiring
    (fun a ↦ by rw [Subalgebra.mem_toSubsemiring, htr]; exact ht a) (fun i ↦ w (σ⁻¹ i)) σ⁻¹
  rw [Subalgebra.mem_toSubsemiring] at h
  refine (congrArg (· ∈ S) (funext fun x ↦ ?_)).mpr h
  rw [trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.prod_apply]
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp

end TauCeti
