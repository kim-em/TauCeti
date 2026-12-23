/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Parts
import scripts.DocRoles

set_option doc.verso true

/-!
# Residual spectrum and the adjoint

For a densely defined partial linear map $`A` on a Hilbert space, $`\operatorname{conj}(z)` is an
eigenvalue of the adjoint $`A^\dagger` exactly when the shift $`z \cdot I - A` does not have dense
range ({forward}`LinearPMap.conj_mem_pointSpectrum_adjoint_iff_not_denseRange`): the eigenvectors of
$`A^\dagger` for $`\operatorname{conj}(z)` are the vectors orthogonal to the range of the shift
({name}`LinearPMap.denseRange_smul_sub_iff`). In particular a point $`z` of the residual spectrum
gives an eigenvalue $`\operatorname{conj}(z)` of $`A^\dagger`
({forward}`LinearPMap.conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum`).

For a self-adjoint $`A` the spectrum is real ({name}`IsSelfAdjoint.spectrum_subset_im_eq_zero`), so
a point of the residual spectrum would be an eigenvalue of $`A` itself. Hence the residual spectrum
of a self-adjoint operator is empty ({forward}`IsSelfAdjoint.residualSpectrum_eq_empty`) and its
spectrum is the union of its point and continuous spectra
({forward}`IsSelfAdjoint.spectrum_eq_union`).

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2009, Chapter 2.
* T. Kato, _Perturbation Theory for Linear Operators_, Section III.6.
-/

public section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E} {z : 𝕜}

/-- *Eigenvalues of the adjoint and dense range.* If {lean}`A` is densely defined, then
{lean}`conj z` is an eigenvalue of the adjoint {lean}`A†` exactly when the shift $`z \cdot I - A`
does not have dense range. -/
theorem conj_mem_pointSpectrum_adjoint_iff_not_denseRange (hdense : Dense (A.domain : Set E)) :
    conj z ∈ A†.pointSpectrum ↔ ¬DenseRange fun x : A.domain ↦ z • (x : E) - A x := by
  rw [denseRange_smul_sub_iff hdense, mem_pointSpectrum_iff_exists]
  simp only [not_forall, exists_prop]
  exact exists_congr fun _ ↦ and_comm

/-- *Residual spectrum and the adjoint.* If {lean}`A` is densely defined and {lean}`z` is in its
residual spectrum, then {lean}`conj z` is an eigenvalue of the adjoint {lean}`A†`. -/
theorem conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum
    (hdense : Dense (A.domain : Set E)) (hz : z ∈ A.residualSpectrum) :
    conj z ∈ A†.pointSpectrum :=
  (conj_mem_pointSpectrum_adjoint_iff_not_denseRange hdense).2 (mem_residualSpectrum_iff.1 hz).2

end LinearPMap

namespace IsSelfAdjoint

open LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E}

/-- *A self-adjoint operator has empty residual spectrum.* -/
theorem residualSpectrum_eq_empty (hA : IsSelfAdjoint A) : A.residualSpectrum = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have him : RCLike.im z = 0 := hA.spectrum_subset_im_eq_zero (residualSpectrum_subset_spectrum hz)
  have hp := conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum hA.dense_domain hz
  rw [isSelfAdjoint_def.1 hA, RCLike.conj_eq_iff_im.2 him] at hp
  exact mem_pointSpectrum_iff.1 hp (mem_residualSpectrum_iff.1 hz).1

/-- *The spectrum of a self-adjoint operator* on a Hilbert space is the union of its point and
continuous spectra. -/
theorem spectrum_eq_union (hA : IsSelfAdjoint A) :
    A.spectrum = A.pointSpectrum ∪ A.continuousSpectrum := by
  rw [hA.isClosed.spectrum_eq_union, hA.residualSpectrum_eq_empty, union_empty]

end IsSelfAdjoint
