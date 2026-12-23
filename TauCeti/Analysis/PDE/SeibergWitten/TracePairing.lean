/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Free
public import TauCeti.Analysis.PDE.SeibergWitten.QuadraticEnd
import scripts.DocRoles

set_option doc.verso true

/-!
# The Seiberg–Witten quadratic map in the trace-free self-adjoint endomorphisms

On a complex inner product space $`E` of dimension two (a fibre of the positive half-spinor bundle),
the quadratic endomorphism $`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}` and its
polarization
$`B(\psi, \varphi) = \varphi\psi^* + \psi\varphi^* - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{Id}`
take values in the three-dimensional real space {name}`TauCeti.traceFreeSelfAdjoint` of trace-free
self-adjoint endomorphisms of $`E`; $`Q_0(\psi)` is the trace-free part of $`\psi\psi^*`. Clifford
multiplication identifies this space with the imaginary self-dual two-forms, so these are the values
of the quadratic term of the curvature equation $`F_A^+ = q(\psi) + \eta` and of its derivative.

On that space the Hilbert–Schmidt pairing is $`\operatorname{tr}(T^*(U)) = \operatorname{tr}(T(U))`.
This file computes the pairings of $`Q_0(\psi)` and $`B(\psi, \varphi)` with a trace-free
endomorphism $`T`: $`\operatorname{tr}(Q_0(\psi) T) = \langle \psi, T \psi \rangle` and, for
self-adjoint $`T`,
$`\operatorname{tr}(B(\psi, \varphi) T) = 2 \operatorname{Re}\langle T \psi, \varphi \rangle`. The
first turns the curvature term $`\langle C(F_A^+) \psi, \psi \rangle` of the Weitzenböck formula
into a Hilbert–Schmidt pairing with $`Q_0(\psi)`; the second says that the formal adjoint of the
derivative $`B(\psi, \cdot)` of $`Q_0` is $`T \mapsto 2 T \psi`. In particular
$`\operatorname{tr}(Q_0(\psi)^2) = \|\psi\|^4 / 2`.

## Main results

* {forward (full := TauCeti.SeibergWitten.quadraticEnd_eq_traceFreePart)}`quadraticEnd_eq_traceFreePart`:
  $`Q_0(\psi)` is the trace-free part of $`\psi\psi^*` in dimension two.
* {forward (full := TauCeti.SeibergWitten.quadraticEnd_mem_traceFreeSelfAdjoint)}`quadraticEnd_mem_traceFreeSelfAdjoint`,
  {forward (full := TauCeti.SeibergWitten.quadraticEndPolar_mem_traceFreeSelfAdjoint)}`quadraticEndPolar_mem_traceFreeSelfAdjoint`:
  $`Q_0(\psi)` and $`B(\psi, \varphi)` are trace-free self-adjoint in dimension two.
* {forward (full := TauCeti.SeibergWitten.trace_quadraticEnd_mul)}`trace_quadraticEnd_mul`:
  $`\operatorname{tr}(Q_0(\psi) T) = \langle \psi, T \psi \rangle - (\|\psi\|^2 / 2) \operatorname{tr} T`;
  for trace-free $`T` this is
  {forward (full := TauCeti.SeibergWitten.trace_quadraticEnd_mul_of_trace_eq_zero)}`trace_quadraticEnd_mul_of_trace_eq_zero`,
  $`\operatorname{tr}(Q_0(\psi) T) = \langle \psi, T \psi \rangle`.
* {forward (full := TauCeti.SeibergWitten.trace_quadraticEnd_mul_self)}`trace_quadraticEnd_mul_self`:
  $`\operatorname{tr}(Q_0(\psi)^2) = \|\psi\|^4 / 2` in dimension two.
* {forward (full := TauCeti.SeibergWitten.trace_quadraticEndPolar_mul)}`trace_quadraticEndPolar_mul`:
  $`\operatorname{tr}(B(\psi, \varphi) T) = \langle \psi, T \varphi \rangle + \langle \varphi, T \psi \rangle - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{tr} T`.
* {forward (full := TauCeti.SeibergWitten.trace_quadraticEndPolar_mul_of_mem_traceFreeSelfAdjoint)}`trace_quadraticEndPolar_mul_of_mem_traceFreeSelfAdjoint`:
  $`\operatorname{tr}(B(\psi, \varphi) T) = 2 \operatorname{Re}\langle T \psi, \varphi \rangle` for
  trace-free self-adjoint $`T`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- In complex dimension two, $`Q_0(\psi)` is the trace-free part of $`\psi\psi^*`. -/
theorem quadraticEnd_eq_traceFreePart (h₂ : Module.finrank ℂ E = 2) (ψ : E) :
    quadraticEnd ψ = traceFreePart ℂ E (rankOne ℂ ψ ψ) := by
  simp [quadraticEnd_def, traceFreePart_apply, trace_rankOne, h₂, inner_self_eq_norm_sq_to_K]

/-- The trace pairing of $`Q_0(\psi)` with an endomorphism {lean}`T`:
$`\operatorname{tr}(Q_0(\psi) T) = \langle \psi, T \psi \rangle - (\|\psi\|^2 / 2) \operatorname{tr} T`.
-/
theorem trace_quadraticEnd_mul (ψ : E) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E (quadraticEnd ψ * T) =
      ⟪ψ, T ψ⟫_ℂ - (‖ψ‖ : ℂ) ^ 2 / 2 * LinearMap.trace ℂ E T := by
  rw [← trace_rankOne_mul]
  simp [quadraticEnd_def, sub_mul, Module.End.mul_eq_comp]

/-- Against a trace-free endomorphism {lean}`T`, $`Q_0(\psi)` pairs as
$`\operatorname{tr}(Q_0(\psi) T) = \langle \psi, T \psi \rangle`. -/
theorem trace_quadraticEnd_mul_of_trace_eq_zero {T : E →L[ℂ] E}
    (hT : LinearMap.trace ℂ E T = 0) (ψ : E) :
    LinearMap.trace ℂ E (quadraticEnd ψ * T) = ⟪ψ, T ψ⟫_ℂ := by
  rw [trace_quadraticEnd_mul, hT, mul_zero, sub_zero]

/-- In complex dimension two, the Hilbert–Schmidt square of $`Q_0(\psi)` is
$`\operatorname{tr}(Q_0(\psi)^2) = \|\psi\|^4 / 2`. -/
theorem trace_quadraticEnd_mul_self (h₂ : Module.finrank ℂ E = 2) (ψ : E) :
    LinearMap.trace ℂ E (quadraticEnd ψ * quadraticEnd ψ) = (‖ψ‖ : ℂ) ^ 4 / 2 := by
  rw [trace_quadraticEnd_mul_of_trace_eq_zero (trace_quadraticEnd h₂ ψ), quadraticEnd_apply_self,
    inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  ring

/-- The trace pairing of the polarization $`B(\psi, \varphi)` with an endomorphism {lean}`T`:
$`\operatorname{tr}(B(\psi, \varphi) T) = \langle \psi, T \varphi \rangle + \langle \varphi, T \psi \rangle - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{tr} T`.
-/
theorem trace_quadraticEndPolar_mul (ψ φ : E) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E (quadraticEndPolar ψ φ * T) =
      ⟪ψ, T φ⟫_ℂ + ⟪φ, T ψ⟫_ℂ - (Complex.re ⟪ψ, φ⟫_ℂ : ℂ) * LinearMap.trace ℂ E T := by
  rw [← trace_rankOne_mul, ← trace_rankOne_mul]
  simp [quadraticEndPolar_apply, sub_mul, add_mul, Module.End.mul_eq_comp]

variable [CompleteSpace E]

/-- In complex dimension two, $`Q_0(\psi)` is a trace-free self-adjoint endomorphism. -/
theorem quadraticEnd_mem_traceFreeSelfAdjoint (h₂ : Module.finrank ℂ E = 2) (ψ : E) :
    quadraticEnd ψ ∈ traceFreeSelfAdjoint E :=
  mem_traceFreeSelfAdjoint.2 ⟨isSelfAdjoint_quadraticEnd ψ, trace_quadraticEnd h₂ ψ⟩

/-- In complex dimension two, the polarization $`B(\psi, \varphi)` of $`Q_0` is a trace-free
self-adjoint endomorphism. -/
theorem quadraticEndPolar_mem_traceFreeSelfAdjoint (h₂ : Module.finrank ℂ E = 2) (ψ φ : E) :
    quadraticEndPolar ψ φ ∈ traceFreeSelfAdjoint E :=
  mem_traceFreeSelfAdjoint.2
    ⟨isSelfAdjoint_quadraticEndPolar ψ φ, trace_quadraticEndPolar h₂ ψ φ⟩

/-- Against a trace-free self-adjoint {lean}`T`, the polarization of $`Q_0` pairs as
$`\operatorname{tr}(B(\psi, \varphi) T) = 2 \operatorname{Re}\langle T \psi, \varphi \rangle`: the
formal adjoint of the derivative $`B(\psi, \cdot)` of $`Q_0` is $`T \mapsto 2 T \psi`. -/
theorem trace_quadraticEndPolar_mul_of_mem_traceFreeSelfAdjoint {T : E →L[ℂ] E}
    (hT : T ∈ traceFreeSelfAdjoint E) (ψ φ : E) :
    LinearMap.trace ℂ E (quadraticEndPolar ψ φ * T) = 2 * Complex.re ⟪T ψ, φ⟫_ℂ := by
  obtain ⟨hsa, htr⟩ := mem_traceFreeSelfAdjoint.1 hT
  have h : ⟪ψ, T φ⟫_ℂ = ⟪T ψ, φ⟫_ℂ := (hsa.isSymmetric ψ φ).symm
  rw [trace_quadraticEndPolar_mul, htr, h, ← inner_conj_symm φ (T ψ), Complex.add_conj]
  simp

end TauCeti.SeibergWitten
