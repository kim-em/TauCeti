/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.VectorSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian flows of a symplectic vector space in $`\operatorname{Ham}_c`

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and $`H : V \to \mathbb{R}` a
Hamiltonian whose vector field $`X_H`, $`\omega(X_H, \cdot) = dH`
({name}`TauCeti.SymplecticForm.hamiltonianVectorField`), is globally Lipschitz, with flow
$`\varphi_t` ({name}`TauCeti.SymplecticForm.hamiltonianFlow`). The same data read on $`V` as a
manifold modelled on itself, with the constant symplectic form
{name (full := TauCeti.SymplecticForm.constSmooth)}`constSmooth` of $`\omega`, have the Hamiltonian
vector field of the manifold theory
({name}`TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth`), whose flow is $`\varphi_t`
({name}`TauCeti.SymplecticForm.flowOf_hamiltonianVectorField_constSmooth`). This file places the
time-$`a` maps of smooth compactly supported Hamiltonians in the compactly supported Hamiltonian
group $`\operatorname{Ham}_c(V, \omega)` ({name}`TauCeti.SmoothForm.compactHamiltonianGroup`):
$`\varphi_a` is the final diffeomorphism of a compactly supported Hamiltonian diffeotopy
({forward}`TauCeti.SymplecticForm.exists_mem_compactHamiltonianGroup_coe_eq_hamiltonianFlow`).

Local perturbations of area-preserving maps of the plane, such as those making periodic points
nondegenerate, are built as composites of such flows. So they are realized by compactly supported
Hamiltonian isotopies, as the comparison of mapping tori and of orbit zeta functions of isotopic
perturbations requires.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, §3.1 (Hamiltonian flows) and §10.2 (the group of compactly supported
  Hamiltonian symplectomorphisms).
-/

public section

noncomputable section

open Set
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : V → ℝ} {L : ℝ≥0}

/-- *Compactly supported Hamiltonian flows of a symplectic vector space are in
$`\operatorname{Ham}_c`.* For a smooth compactly supported Hamiltonian {lean}`H` on $`(V, \omega)`
and every duration {lean}`a`, the time-{lean}`a` map of the Hamiltonian flow of {lean}`H` is an
element of the compactly supported Hamiltonian group of the constant symplectic form
{lean}`ω.constSmooth`. -/
theorem exists_mem_compactHamiltonianGroup_coe_eq_hamiltonianFlow (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hHc : HasCompactSupport H) (hX : LipschitzWith L (ω.hamiltonianVectorField H)) (a : ℝ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup (ω.constSmooth : SmoothForm 𝓘(ℝ, V) V ℝ 2),
      ⇑Φ = ω.hamiltonianFlow H hX a := by
  have hnd := isNondegenerate_constSmooth ω
  have hHs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) (⊤ : ℕ∞) H := hH.contMDiff
  let X : ContMDiffSection 𝓘(ℝ, V) V ((⊤ : ℕ∞) : WithTop ℕ∞) (TangentSpace 𝓘(ℝ, V) (M := V)) :=
    ⟨ω.constSmooth.hamiltonianVectorField H,
      hnd.contMDiff_hamiltonianVectorField le_rfl (by simpa using hHs)⟩
  have hXH : ω.constSmooth.IsHamiltonianVectorField H X :=
    SmoothTwoForm.isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible
      hnd.isInvertible_flat H
  have hc : IsCompleteVectorField X :=
    ω.isCompleteVectorField_hamiltonianVectorField_constSmooth hX
  refine ⟨_, SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup
    (isClosed_constSmooth ω) hnd hHs hHc hXH hc a, ?_⟩
  funext x
  have h := congrFun (ω.flowOf_hamiltonianVectorField_constSmooth (hH.of_le (by simp)) hX a) x
  rw [flowOf_apply] at h
  simpa [Diffeotopy.final_apply, X] using h

end TauCeti.SymplecticForm
