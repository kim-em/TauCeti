/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Resolvents of a partial linear map conjugated by a continuous linear equivalence

For a continuous linear equivalence $`e` from $`E` to $`F` over $`R`, conjugation
$`A \mapsto e A e^{-1}` (see {module}`TauCeti.Topology.Algebra.Module.LinearPMap.Conj`) transports
continuous inverses of the shifts $`z \cdot I - A`, so $`e A e^{-1}` and $`A` have the same
resolvent set and spectrum, with resolvents $`e R(z, A) e^{-1}`.

## Main results

* {forward}`LinearPMap.IsResolventAt.conj`: $`e T e^{-1}` inverts $`z \cdot I - e A e^{-1}` when
  $`T` inverts $`z \cdot I - A`.
* {forward}`LinearPMap.continuousResolventSet_conj` and {forward}`LinearPMap.spectrum_conj`:
  resolvent sets and spectra.
* {forward}`LinearPMap.resolvent_conj`: $`R(z, e A e^{-1}) = e R(z, A) e^{-1}`.

## References

K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Section 2.2.
-/

public section

namespace LinearPMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

variable {A : E →ₗ.[R] E} (e : E ≃L[R] F)

/-- If {lean}`T` inverts $`z \cdot I - A`, then $`e T e^{-1}` inverts $`z \cdot I - e A e^{-1}`. -/
theorem IsResolventAt.conj {z : R} {T : E →L[R] E} (h : A.IsResolventAt z T) :
    (A.conj (e : E ≃ₗ[R] F)).IsResolventAt z
      ((e : E →L[R] F) ∘L T ∘L (e.symm : F →L[R] E)) := by
  rw [isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩
  · rw [mem_graph_conj_iff]
    simpa using h.1 (e.symm y)
  · have := h.2 _ (mem_graph_conj_iff.1 hp)
    simpa using congrArg e this

/-- Conjugation by a continuous linear equivalence preserves the resolvent set. -/
@[simp]
theorem continuousResolventSet_conj (A : E →ₗ.[R] E) :
    (A.conj (e : E ≃ₗ[R] F)).continuousResolventSet = A.continuousResolventSet := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨T, hT⟩ := mem_continuousResolventSet_iff.1 hz
    have := hT.conj e.symm
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, conj_conj_symm] at this
    exact this.mem_continuousResolventSet
  · obtain ⟨T, hT⟩ := mem_continuousResolventSet_iff.1 hz
    exact (hT.conj e).mem_continuousResolventSet

/-- Conjugation by a continuous linear equivalence preserves the spectrum. -/
@[simp]
theorem spectrum_conj (A : E →ₗ.[R] E) : (A.conj (e : E ≃ₗ[R] F)).spectrum = A.spectrum := by
  ext z
  rw [mem_spectrum_iff, mem_spectrum_iff, continuousResolventSet_conj]

/-- The resolvent of $`e A e^{-1}` is $`e R(z, A) e^{-1}`. -/
theorem resolvent_conj {z : R} (hz : z ∈ A.continuousResolventSet) :
    (A.conj (e : E ≃ₗ[R] F)).resolvent z =
      (e : E →L[R] F) ∘L A.resolvent z ∘L (e.symm : F →L[R] E) :=
  resolvent_eq_of_isResolventAt ((isResolventAt_resolvent hz).conj e)

end LinearPMap
