/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import TauCeti.RingTheory.Kaehler.Trace.Basic
import TauCeti.RingTheory.Derivation.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of differentials for an extended derivation and formally étale base change

Let $`k \to R \to B` be commutative rings with $`B` finite free over $`R`.

First, let $`D : R \to R` be a $`k`-derivation extending to a derivation $`D' : B \to B`. In any
$`R`-basis of $`B`, applying $`D` entrywise to the multiplication matrix of $`a \in B` produces the
multiplication matrix of $`D'(a)` plus a commutator with the connection matrix of $`D'`
({name}`Derivation.map_leftMulMatrix`). Because left multiplication matrices commute, multiplying by
the matrix of $`c \in B` and taking the matrix trace kills the commutator term. Hence the
differential trace pairing {name}`Derivation.traceDeriv` applied to $`D`, $`a`, $`c` equals the
algebraic trace $`\operatorname{Tr}_{B/R}(c \cdot D'(a))`, and when $`D'` is a $`k`-derivation,
{name}`Derivation.traceLin` of $`D` factors through the $`B`-linear map $`\Omega[B/k] \to B`
classifying $`D'`.

Second, when $`B` is formally étale over $`R`, the canonical isomorphism
$`B \otimes_R \Omega[R/k] \simeq \Omega[B/k]` of $`B`-modules identifies {name}`Derivation.traceLin`
of $`D` with $`\operatorname{Tr}_{B/R}` on the first tensor factor and
{name}`Derivation.liftKaehlerDifferential` of $`D` on the second; in particular, the Kunz-Lipman
differential trace {name}`Derivation.traceLin` of {name}`KaehlerDifferential.D` for $`k` and $`R`
acts as {name}`Algebra.trace` of $`B` over $`R` (with arguments $`R`, $`B`) on the first tensor
factor.

## Main results

* {forward}`Derivation.traceDeriv_eq_trace_mul`:
  $`\operatorname{traceDeriv}(D, a, c) = \operatorname{Tr}_{B/R}(c \cdot D'(a))`.
* {forward}`Derivation.liftKaehlerDifferential_traceDerivation_eq_trace_mul`: the lifted trace
  pairing sends $`(\omega, c)` to
  $`\operatorname{Tr}_{B/R}(c \cdot \operatorname{liftKaehlerDifferential}(D')(\omega))`.
* {forward}`Derivation.traceLin_eq_trace_liftKaehlerDifferential`: $`\operatorname{traceLin}(D)` is
  {name}`Algebra.trace` of $`B` over $`R` (with arguments $`R`, $`B`) composed with
  {name}`Derivation.liftKaehlerDifferential` of $`D'`.
* {forward}`Derivation.traceLin_tensorKaehlerEquivOfFormallyEtale_tmul`: for $`B/R` formally étale,
  $`\operatorname{traceLin}(D)` sends $`b \otimes \eta` to
  $`\operatorname{Tr}_{B/R}(b) \cdot \operatorname{liftKaehlerDifferential}(D)(\eta)`.
* {forward}`Derivation.traceLin_D_tensorKaehlerEquivOfFormallyEtale_tmul`: for $`B/R` formally
  étale, the Kunz-Lipman differential trace sends $`b \otimes \eta` to
  $`\operatorname{Tr}_{B/R}(b) \cdot \eta`.

## References

* E. Kunz, _Kähler Differentials_, Vieweg, 1986, §16 (trace maps for differentials on finite
  projective and étale extensions).
* J. Lipman, _Dualizing sheaves, differentials and residues on algebraic varieties_, Astérisque 117
  (1984), §I.4 (canonical trace of Kähler differentials).
-/

public section

open Algebra Matrix TensorProduct TauCeti.Algebra

namespace Derivation

section Extension

/-- *The trace derivation for an extended derivation.* If {lean}`D'` is a derivation of a finite
free {lean}`R`-algebra {lean}`B` extending $`D : R \to R`, then
$`\operatorname{traceDeriv}(D, a, c) = \operatorname{Tr}_{B/R}(c \cdot D'(a))`. -/
theorem traceDeriv_eq_trace_mul {k k' R B : Type*} [CommRing k] [CommSemiring k'] [CommRing R]
    [CommRing B] [Algebra k R] [Algebra R B] [Algebra k' B]
    [Module.Free R B] [Module.Finite R B] (D : Derivation k R R) (D' : Derivation k' B B)
    (hD : ∀ r, D' (algebraMap R B r) = algebraMap R B (D r)) (a c : B) :
    traceDeriv D a c = Algebra.trace R B (c * D' a) := by
  classical
  let b := Module.Free.chooseBasis R B
  set L := Algebra.leftMulMatrix b
  set Γ : Matrix _ _ R := Matrix.of fun p q ↦ b.repr (D' (b q)) p
  have hLA : L c * L a = L a * L c := by rw [← map_mul, ← map_mul, mul_comm]
  have hcomm : (L c * (L a * Γ - Γ * L a)).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLA,
      Matrix.trace_mul_cycle (L c) Γ (L a), sub_self]
  rw [traceDeriv_def, traceDerivOfBasis_def, traceDerivForm_eq_trace_mul,
    map_leftMulMatrix D D' hD b a, mul_add, Matrix.trace_add, hcomm, add_zero, ← map_mul,
    Algebra.trace_eq_matrix_trace b]

variable {k R B : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k R]
  [Algebra R B] [Algebra k B] [IsScalarTower k R B] [Module.Free R B] [Module.Finite R B]
  (D : Derivation k R R) (D' : Derivation k B B)
  (hD : ∀ r, D' (algebraMap R B r) = algebraMap R B (D r))

include hD in
/-- For an extended derivation {lean}`D'`, the Kähler lift of $`\operatorname{traceDerivation}(D)`
pairs $`(\omega, c)` to
$`\operatorname{Tr}_{B/R}(c \cdot \operatorname{liftKaehlerDifferential}(D')(\omega))`. -/
theorem liftKaehlerDifferential_traceDerivation_eq_trace_mul (ω : Ω[B⁄k]) (c : B) :
    (traceDerivation (B := B) D).liftKaehlerDifferential ω c =
      Algebra.trace R B (c * D'.liftKaehlerDifferential ω) := by
  have h : (traceDerivation (B := B) D).liftKaehlerDifferential =
      LinearMap.toSpanSingleton B _ (PrecompLinearMap.ofLinearMap (Algebra.trace R B)) ∘ₗ
        D'.liftKaehlerDifferential :=
    Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun a ↦
      PrecompLinearMap.ext fun b ↦ by
        simp [traceDeriv_eq_trace_mul D D' hD, PrecompLinearMap.ofLinearMap_apply, mul_comm]
  simpa [PrecompLinearMap.ofLinearMap_apply, mul_comm] using congr($h ω c)

include hD in
/-- *Factorization of the trace of differentials.* If {lean}`D'` extends $`D : R \to R` along a
finite free extension $`B/R`, then $`\operatorname{traceLin}(D)` is {lean}`Algebra.trace R B`
composed with the {lean}`B`-linear map {lean}`Ω[B⁄k] → B` induced by {lean}`D'`. -/
theorem traceLin_eq_trace_liftKaehlerDifferential :
    traceLin (B := B) D =
      Algebra.trace R B ∘ₗ D'.liftKaehlerDifferential.restrictScalars R :=
  LinearMap.ext fun ω ↦ by
    simpa [traceLin_apply] using liftKaehlerDifferential_traceDerivation_eq_trace_mul D D' hD ω 1

include hD in
/-- Pointwise form of {name}`Derivation.traceLin_eq_trace_liftKaehlerDifferential`. -/
theorem traceLin_apply_eq_trace_liftKaehlerDifferential (ω : Ω[B⁄k]) :
    traceLin (B := B) D ω = Algebra.trace R B (D'.liftKaehlerDifferential ω) :=
  congr($(traceLin_eq_trace_liftKaehlerDifferential D D' hD) ω)

end Extension

section BaseChange

variable {k R B M : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k R] [Algebra R B]
  [Algebra k B] [IsScalarTower k R B] [AddCommGroup M] [Module R M] [Module k M]
  [IsScalarTower k R M] [Module.Free R B] [Module.Finite R B] (D : Derivation k R M)
  [Algebra.FormallyEtale R B]

/-- For a finite free formally étale {lean}`R`-algebra {lean}`B`, $`\operatorname{traceLin}(D)`
sends $`b \otimes \eta` under {lean}`B ⊗[R] Ω[R⁄k] ≃ Ω[B⁄k]` to $`\operatorname{Tr}_{B/R}(b)` times
{lean}`D.liftKaehlerDifferential η`. -/
theorem traceLin_tensorKaehlerEquivOfFormallyEtale_tmul (b : B) (η : Ω[R⁄k]) :
    traceLin (B := B) D (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R B (b ⊗ₜ η)) =
      Algebra.trace R B b • D.liftKaehlerDifferential η := by
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, traceLin_mapBaseChange_tmul]

/-- *Kunz-Lipman differential trace for a finite free formally étale extension.* Under
{lean}`B ⊗[R] Ω[R⁄k] ≃ Ω[B⁄k]`, the algebraic Kähler differential trace
{lean}`traceLin (KaehlerDifferential.D k R) : Ω[B⁄k] →ₗ[R] Ω[R⁄k]` acts as {lean}`Algebra.trace R B`
on the first tensor factor. -/
theorem traceLin_D_tensorKaehlerEquivOfFormallyEtale_tmul (b : B) (η : Ω[R⁄k]) :
    traceLin (B := B) (KaehlerDifferential.D k R)
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R B (b ⊗ₜ η)) =
      Algebra.trace R B b • η := by
  rw [traceLin_tensorKaehlerEquivOfFormallyEtale_tmul, Derivation.liftKaehlerDifferential_D,
    LinearMap.id_apply]

end BaseChange

end Derivation
