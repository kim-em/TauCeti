/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.Geometry.Symplectic.Darboux.Basis

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Simultaneous hyperbolic normal form in $`sp(V, \omega)`

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space. This file proves that a
pairwise commuting family $`f` of semisimple elements of the symplectic Lie algebra $`sp(V, \omega)`
with real spectra is diagonal in a Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)`, with opposite
eigenvalues on each pair:

$`f i q_k = c i k \cdot q_k`,  $`f i p_k = -c i k \cdot p_k`

({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_smul_of_skewAdjoint`).

Indeed the joint eigenspaces of the family span $`V`. Since
$`\omega(f_i(u), v) = -\omega(u, f_i(v))`, the form $`\omega` pairs the joint eigenspaces for
$`\chi` and $`\psi` trivially unless $`\psi = -\chi`, so the graded symplectic-basis theorem
{name}`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top`, for the involution
$`\chi \mapsto -\chi`, gives a Darboux basis of joint eigenvectors; the pairing
$`\omega(q_k, p_k) = 1` then forces the eigenvalues of $`p_k` to be opposite to those of $`q_k`. No
hypothesis on the eigenvalues is needed: the zero eigenvalue is allowed, and then $`f_i` vanishes on
the corresponding pair.

This is the linear algebra behind Williamson's classification of split Cartan subalgebras of
$`sp(V, \omega)`. Its analogue for commuting complex-linear elements of $`sp(V, \omega)`, which act
on complex lines instead, is
{name (scope := "TauCeti.Geometry.Symplectic.WeightDecomposition")}`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint`.

## Main results

* {forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_smul_of_skewAdjoint`:
  commuting semisimple elements of $`sp(V, \omega)` with real spectra are simultaneously diagonal in
  a Darboux basis, with opposite eigenvalues on $`q_k` and $`p_k`.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
-/

public section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}

/-- *Simultaneous hyperbolic normal form.* A pairwise commuting family {lean}`f` of semisimple
elements of $`sp(V, \omega)` whose spectra are real (their generalized eigenspaces span {lean}`V`)
is simultaneously diagonal in a Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)`, with opposite
eigenvalues on each pair: $`f i q_k = c i k \cdot q_k` and $`f i p_k = -c i k \cdot p_k`. -/
theorem exists_isDarbouxBasis_forall_apply_eq_smul_of_skewAdjoint [FiniteDimensional ℝ V]
    {ι : Type*} (f : ι → Module.End ℝ V) (hf : ∀ i, f i ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (hss : ∀ i, (f i).IsSemisimple)
    (hsplit : ∀ i, ⨆ μ, (f i).maxGenEigenspace μ = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (c : ι → Fin n → ℝ), ω.IsDarbouxBasis b ∧
      ∀ i k, f i (b (k, 0)) = c i k • b (k, 0) ∧ f i (b (k, 1)) = -c i k • b (k, 1) := by
  have hmem {χ : ι → ℝ} {v : V} (hv : v ∈ ⨅ i, (f i).eigenspace (χ i)) (i : ι) :
      f i v = χ i • v :=
    Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv i)
  -- The family is simultaneously diagonalizable: its joint eigenspaces span `V`.
  have hspan := iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top f hcomm fun i ↦
    (hss i).iSup_maxGenEigenspace_eq_top_iff.1 (hsplit i)
  -- `ω` pairs the joint eigenspaces for `χ` and `ψ` trivially unless `ψ = -χ`.
  have horth {χ ψ : ι → ℝ} {v w : V} (hv : v ∈ ⨅ i, (f i).eigenspace (χ i))
      (hw : w ∈ ⨅ i, (f i).eigenspace (ψ i)) (hvw : ω v w ≠ 0) : ψ = -χ :=
    funext fun i ↦ eq_neg_of_add_eq_zero_right <| by_contra fun h ↦ hvw <|
      ((LinearMap.mem_skewAdjointSubmodule _).1 (hf i)).apply_eq_zero_of_mem_genEigenspace
        (isUnit_iff_ne_zero.2 h) ((Submodule.mem_iInf _).1 hv i) ((Submodule.mem_iInf _).1 hw i)
  -- A Darboux basis of joint eigenvectors, with opposite eigenvalues on each pair.
  obtain ⟨m, d, hd, hdW⟩ := ω.isAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top ω.nondegenerate
    (σ := Neg.neg) neg_involutive hspan
    fun χ ψ hψ v hv w hw ↦ by_contra fun h ↦ hψ (horth hv hw h)
  choose χ hχ using hdW
  have hb : ω.IsDarbouxBasis (d.reindex (darbouxIndexEquiv (Fin m)).symm) :=
    isDarbouxBasis_reindex_symm_iff.2 hd
  refine ⟨m, d.reindex (darbouxIndexEquiv (Fin m)).symm, fun i k ↦ χ (.inr k) i, hb, fun i k ↦ ?_⟩
  have hneg : χ (.inl k) = -χ (.inr k) := horth (hχ (.inr k)) (hχ (.inl k)) <| by
    simpa [Basis.reindex_apply] using (hb.apply_fst_snd k k).trans_ne (by simp)
  simp only [Basis.reindex_apply, Equiv.symm_symm, darbouxIndexEquiv_apply_zero,
    darbouxIndexEquiv_apply_one]
  exact ⟨hmem (hχ (.inr k)) i, by rw [hmem (hχ (.inl k)) i, hneg, Pi.neg_apply]⟩

end TauCeti.SymplecticForm
