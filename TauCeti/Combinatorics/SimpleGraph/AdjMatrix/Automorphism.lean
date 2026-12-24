/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
import TauCeti.Algebra.Order.Group.End
import TauCeti.Analysis.Matrix.Eigenvalues.SimpleSpectrum
import TauCeti.Combinatorics.SimpleGraph.Covering
import TauCeti.LinearAlgebra.Matrix.Permutation
import scripts.DocRoles

set_option doc.verso true

/-!
# Graph automorphisms and adjacency matrices

Using Mathlib's {name}`SimpleGraph.adjMatrix` and {name}`Equiv.Perm.permMatrix`,
{forward}`SimpleGraph.permMatrix_mul_adjMatrix_comm_iff` characterizes automorphisms of a finite
simple graph as the vertex permutations whose matrices commute with its adjacency matrix.

An isomorphism is a covering ({name}`SimpleGraph.Iso.isCovering_toHom`), so eigenvectors pull back
along it. In particular every automorphism $`\varphi` maps each eigenspace of the adjacency matrix
to itself by $`f \mapsto f \circ \varphi^{-1}` ({forward}`SimpleGraph.adjMatrix_mulVec_comp_symm`),
so the automorphism group acts linearly on each eigenspace:
{forward}`SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace as a subrepresentation of
the representation of $`G \simeq g G` on functions on the vertices, built with
{name}`Representation.genEigenspaceSubrepresentation` since the adjacency matrix commutes with that
action.

If every real adjacency eigenvalue is simple, the permutation matrices of the automorphisms lie in
the commutant of the adjacency matrix, which is then commutative and consists of symmetric matrices.
Hence every automorphism is an involution or the identity
({forward}`SimpleGraph.mul_self_eq_one_of_injective_adjEigenvalues`) and any two automorphisms
commute ({forward}`SimpleGraph.commute_of_injective_adjEigenvalues`): the automorphism group is an
elementary abelian $`2`-group.

## References

* N. Biggs, _Algebraic Graph Theory_, 2nd ed., Cambridge University Press (1993),
  Proposition 15.2 and Theorem 15.4.
* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Springer Universitext (2012), §1.6 and
  Corollary 1.6.1.
-/

public section

namespace SimpleGraph

/-- If a vertex permutation {lean}`σ` preserves adjacency, its permutation matrix commutes with the
adjacency matrix of {lean}`G`, over any (not necessarily associative) semiring. -/
theorem commute_adjMatrix_permMatrix_of_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R]
    {σ : Equiv.Perm V} (h : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) :
    Commute (G.adjMatrix R) (σ.permMatrix R) := by
  rw [commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  have hxy : G.Adj (σ x) y ↔ G.Adj x (σ.symm y) := by
    simpa only [Equiv.apply_symm_apply] using h x (σ.symm y)
  simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, hxy]

/-- Over a nontrivial coefficient semiring (not necessarily associative), the permutation matrix of
{lean}`σ` commutes with the adjacency matrix of {lean}`G` exactly when {lean}`σ` preserves
adjacency. See Biggs, _Algebraic Graph Theory_, Proposition 15.2, and Brouwer–Haemers, _Spectra of
Graphs_, §1.6. -/
theorem permMatrix_mul_adjMatrix_comm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [NonAssocSemiring R] [Nontrivial R]
    (σ : Equiv.Perm V) :
    σ.permMatrix R * G.adjMatrix R = G.adjMatrix R * σ.permMatrix R ↔
      ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ (commute_adjMatrix_permMatrix_of_adj_iff R h).eq.symm⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h
  have hxy : G.adjMatrix R (σ x) (σ y) = G.adjMatrix R x y := by
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using
      congrArg (fun M : Matrix V V R => M x (σ y)) h
  have hOne : (G.adjMatrix R (σ x) (σ y) = 1) = (G.adjMatrix R x y = 1) :=
    congrArg (fun a : R => a = 1) hxy
  simpa only [adjMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, eq_iff_iff]
    using hOne

/-- The permutation matrix of an automorphism of {lean}`G` commutes with the adjacency matrix of
{lean}`G`, over any (not necessarily associative) semiring. -/
theorem Iso.commute_adjMatrix_permMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R] (φ : G ≃g G) :
    Commute (G.adjMatrix R) (Equiv.Perm.permMatrix R φ.toEquiv) :=
  commute_adjMatrix_permMatrix_of_adj_iff R fun _ _ ↦ φ.map_adj_iff

open Matrix

section Eigenspace

variable {V R : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G)

/-- An automorphism maps each eigenspace of the adjacency matrix to itself: if {lean}`f` is an
eigenvector for {lean}`θ`, then so is $`f \circ \varphi^{-1}`. -/
theorem adjMatrix_mulVec_comp_symm [NonAssocSemiring R] (φ : G ≃g G) {θ : R} {f : V → R}
    (hf : G.adjMatrix R *ᵥ f = θ • f) :
    G.adjMatrix R *ᵥ (f ∘ φ.symm) = θ • (f ∘ φ.symm) :=
  φ.symm.isCovering_toHom.adjMatrix_mulVec_comp hf

omit [Fintype V] [DecidableRel G.Adj] in
/-- In the representation of $`G \simeq g G` on functions on the vertices, the automorphism
{lean}`φ` acts by $`f \mapsto f \circ \varphi^{-1}`. -/
private theorem funLeft_trivial_apply_eq_comp_symm [Semiring R] (φ : G ≃g G) (f : V → R) :
    (Representation.trivial R (G ≃g G) R).funLeft V φ f = f ∘ φ.symm := by
  rw [Representation.funLeft_trivial_apply]
  ext x
  rw [RelIso.smul_def, Function.comp_apply, φ.symm_apply_eq.mpr (φ.apply_inv_self x).symm]

variable (R) [CommRing R]

/-- The automorphism group of {lean}`G` acts linearly on each eigenspace of the adjacency matrix of
{lean}`G`: the eigenspace of {lean}`θ` is a subrepresentation of the representation of
$`G \simeq g G` on functions $`f : V \to R` in which $`\varphi` acts by
$`f \mapsto f \circ \varphi^{-1}`. -/
def adjEigenspaceSubrepresentation (θ : R) :
    Subrepresentation ((Representation.trivial R (G ≃g G) R).funLeft V) :=
  ((Representation.trivial R (G ≃g G) R).funLeft V).genEigenspaceSubrepresentation
    (S := (G.adjMatrix R).mulVecLin) (fun φ ↦ LinearMap.ext fun f ↦ by
      simp only [mul_apply_eq_comp, mulVecLin_apply, funLeft_trivial_apply_eq_comp_symm]
      exact φ.symm.isCovering_toHom.adjMatrix_mulVec_comp_eq f) θ 1

variable {G R}

/-- The underlying submodule of {name}`SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace
of the adjacency matrix. -/
@[simp]
theorem adjEigenspaceSubrepresentation_toSubmodule (θ : R) :
    (G.adjEigenspaceSubrepresentation R θ).toSubmodule =
      Module.End.eigenspace (G.adjMatrix R).mulVecLin θ :=
  Representation.toSubmodule_genEigenspaceSubrepresentation _ _ θ 1

/-- A function lies in {name}`SimpleGraph.adjEigenspaceSubrepresentation` exactly when it is an
eigenvector of the adjacency matrix for {lean}`θ`, or zero. -/
@[simp]
theorem mem_adjEigenspaceSubrepresentation {θ : R} {f : V → R} :
    f ∈ G.adjEigenspaceSubrepresentation R θ ↔ G.adjMatrix R *ᵥ f = θ • f :=
  Representation.mem_genEigenspaceSubrepresentation.trans Module.End.mem_eigenspace_iff

/-- An automorphism {lean}`φ` acts on the eigenspace by $`f \mapsto f \circ \varphi^{-1}`. Not
{attr}`@[simp]`: {name}`Subrepresentation.coe_toRepresentation_apply` already rewrites the left-hand
side to the action on all functions. -/
theorem coe_adjEigenspaceSubrepresentation_toRepresentation_apply {θ : R} (φ : G ≃g G)
    (f : (G.adjEigenspaceSubrepresentation R θ).toSubmodule) :
    ((G.adjEigenspaceSubrepresentation R θ).toRepresentation φ f : V → R) = f ∘ φ.symm :=
  (Subrepresentation.toRepresentation_apply_coe.mp rfl).symm.trans
    (funLeft_trivial_apply_eq_comp_symm G φ (f : V → R))

end Eigenspace

section SimpleSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Simplicity of the sorted adjacency eigenvalues is simplicity of the eigenvalues of the real
adjacency matrix indexed by the vertices. -/
private theorem injective_eigenvalues_of_injective_adjEigenvalues
    (h : Function.Injective G.adjEigenvalues) :
    Function.Injective (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  rwa [(G.isHermitian_adjMatrix ℝ).injective_eigenvalues_iff, ← adjEigenvalues_def]

/-- *Simple spectrum.* If every adjacency eigenvalue of {lean}`G` is simple, every automorphism of
{lean}`G` is an involution or the identity. -/
theorem mul_self_eq_one_of_injective_adjEigenvalues (h : Function.Injective G.adjEigenvalues)
    (φ : G ≃g G) : φ * φ = 1 := by
  have hP := ((G.isHermitian_adjMatrix ℝ).isHermitian_of_commute_of_injective_eigenvalues
    (injective_eigenvalues_of_injective_adjEigenvalues h)
    (φ.commute_adjMatrix_permMatrix ℝ)).eq
  rw [conjTranspose_permMatrix, Equiv.Perm.permMatrix_inj] at hP
  -- `hP : φ⁻¹ = φ` as permutations, so `φ * φ = 1`.
  refine RelIso.toEquiv_injective ?_
  rw [RelIso.toEquiv_mul, RelIso.toEquiv_one, mul_eq_one_iff_eq_inv.mpr hP.symm]

/-- *Simple spectrum.* If every adjacency eigenvalue of {lean}`G` is simple, any two automorphisms
of {lean}`G` commute: with {name}`SimpleGraph.mul_self_eq_one_of_injective_adjEigenvalues`, the
automorphism group is an elementary abelian $`2`-group. -/
theorem commute_of_injective_adjEigenvalues (h : Function.Injective G.adjEigenvalues)
    (φ ψ : G ≃g G) : φ * ψ = ψ * φ := by
  have hPQ := ((G.isHermitian_adjMatrix ℝ).commute_of_injective_eigenvalues
    (injective_eigenvalues_of_injective_adjEigenvalues h) (φ.commute_adjMatrix_permMatrix ℝ)
    (ψ.commute_adjMatrix_permMatrix ℝ)).eq
  rw [← permMatrix_mul, ← permMatrix_mul, Equiv.Perm.permMatrix_inj] at hPQ
  -- `hPQ : ψ * φ = φ * ψ` as permutations.
  refine RelIso.toEquiv_injective ?_
  rw [RelIso.toEquiv_mul, RelIso.toEquiv_mul, hPQ]

end SimpleSpectrum

end SimpleGraph
