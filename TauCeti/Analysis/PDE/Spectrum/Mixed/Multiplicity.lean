/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicities of the mixed eigenvalues

Let $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` have a symmetric energy form
$`a(u, v)` that is coercive on $`H^1_{\Gamma}(\Omega)` after the shift by $`\omega`, on a nonempty
domain $`\Omega` with the Rellich property, for $`\Gamma` missing $`\Omega`. The min–max values
$`\lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots` ({name}`TauCeti.PDE.mixedEigenvalue`) are the
mixed eigenvalues *counted with multiplicity*: the multiplicity of a mixed eigenvalue $`\kappa`, the
dimension of the eigenspace of the solution operator $`S = (A + \omega)^{-1}` of the shifted problem
for its eigenvalue $`(\kappa + \omega)^{-1}`, is the number of indices $`k` with
$`\lambda_k(\Gamma) = \kappa` ({forward}`TauCeti.PDE.finrank_eigenspace_mixedSolutionOperator`). It
is finite: only finitely many $`\lambda_k(\Gamma)` equal $`\kappa`, since
$`\lambda_k(\Gamma) \to \infty` ({forward}`TauCeti.PDE.finite_setOf_mixedEigenvalue_eq`), and the
eigenspace is finite-dimensional because $`S` is compact
({name}`TauCeti.PDE.isCompactOperator_mixedSolutionOperator` and
{name}`IsCompactOperator.finiteDimensional_eigenspace`). A real $`\kappa` that is not a mixed
eigenvalue has multiplicity $`0` and occurs in no $`\lambda_k(\Gamma)`.

The eigenvalues of $`S` are the $`(\kappa + \omega)^{-1}`, so this counts every eigenvalue of $`S`.
For $`-\Delta` on a nonempty bounded Lipschitz domain, where the Rellich property holds, the
solution operator is $`(-\Delta_{\Gamma} + 1)^{-1}`
({forward}`TauCeti.PDE.finrank_eigenspace_mixedSolutionOperator_laplacian_of_isLipschitzDomain`).
For $`\kappa = 0` and $`\Gamma = \emptyset` its eigenspace for $`1` is the kernel of the Neumann
Laplacian ({name}`TauCeti.PDE.eigenspace_mixedSolutionOperator_laplacian_one`), whose dimension is
the number of components of $`\Omega`, matching the count of the zero Neumann eigenvalues of
{name (scope := "TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy")}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`.

## The argument

In the eigenbasis $`(e_k)` of {name}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue`, $`S` is
diagonal, $`S e_k = (\lambda_k(\Gamma) + \omega)^{-1} e_k`. The eigenspace of an operator diagonal
in a Hilbert basis is spanned by the basis vectors of that eigenvalue, and its dimension is their
number ({name}`HilbertBasis.finrank_eigenspace_eq_ncard`), and
$`(\lambda_k(\Gamma) + \omega)^{-1} = (\kappa + \omega)^{-1}` exactly when
$`\lambda_k(\Gamma) = \kappa`.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 9.31 and its proof (the Dirichlet eigenvalues counted with multiplicity, each of finite
  multiplicity; the proof carries over to $`H^1_{\Gamma}(\Omega)`).
-/

public section

namespace TauCeti

namespace PDE

open Filter MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

section Rellich

variable [Nonempty ι] {omega : ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hB : IsCoercive (mixedForm hcoeff Γ omega)) (hΓ : Disjoint Γ Omega)
  (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
  (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
  (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
include hB hΓ hsymm hK hOmega

/-- *Each value occurs finitely often among the mixed eigenvalues*: under the Rellich property, for
a symmetric energy form coercive on $`H^1_{\Gamma}(\Omega)` after a shift and {lean}`Γ` missing
$`\Omega`, only finitely many $`\lambda_k(\Gamma)` equal a given $`\kappa`, since
$`\lambda_k(\Gamma) \to \infty`. -/
theorem finite_setOf_mixedEigenvalue_eq (kappa : ℝ) :
    {k | mixedEigenvalue mu Omega Γ a b c k = kappa}.Finite := by
  have h := (tendsto_mixedEigenvalue_atTop hcoeff hB hΓ hsymm hK hOmega).eventually_ne_atTop kappa
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  simpa only [not_not] using h

/-- *The multiplicity of a mixed eigenvalue is the number of times it occurs in the min–max
sequence.* Under the Rellich property, for a symmetric energy form coercive on
$`H^1_{\Gamma}(\Omega)` after the shift by $`\omega` and {lean}`Γ` missing $`\Omega`, the eigenspace
of the mixed solution operator $`(A + \omega)^{-1}` for the eigenvalue $`(\kappa + \omega)^{-1}` has
dimension the number of $`k` with $`\lambda_k(\Gamma) = \kappa`. So
$`\lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots` lists every mixed eigenvalue exactly as often
as its multiplicity. -/
theorem finrank_eigenspace_mixedSolutionOperator (kappa : ℝ) :
    finrank ℝ (End.eigenspace (mixedSolutionOperator hcoeff Γ hB :
        Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) (kappa + omega)⁻¹) =
      {k | mixedEigenvalue mu Omega Γ a b c k = kappa}.ncard := by
  obtain ⟨basis, -, -, -, hS, -⟩ :=
    exists_hilbertBasis_mixedEigenvalue hcoeff hB hΓ hsymm hK hOmega
  simp only [basis.finrank_eigenspace_eq_ncard hS, inv_inj, add_left_inj]

end Rellich

/-! ### The mixed Laplacian on a bounded Lipschitz domain -/

variable [DecidableEq ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *The multiplicities of the mixed eigenvalues of $`-\Delta` on a bounded Lipschitz domain.* On a
nonempty bounded Lipschitz domain and for {lean}`Γ` missing $`\Omega`, the eigenspace of
$`(-\Delta_{\Gamma} + 1)^{-1}` for the eigenvalue $`(\kappa + 1)^{-1}` has dimension the number of
$`k` with $`\lambda_k(\Gamma) = \kappa`. -/
theorem finrank_eigenspace_mixedSolutionOperator_laplacian_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (hΓ : Disjoint Γ Omega) (kappa : ℝ) :
    finrank ℝ (End.eigenspace (mixedSolutionOperator
        (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ
        isCoercive_mixedForm_laplacian_one :
          Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) (kappa + 1)⁻¹) =
      {k | mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = kappa}.ncard :=
  finrank_eigenspace_mixedSolutionOperator _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _)
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega kappa

end PDE

end TauCeti
