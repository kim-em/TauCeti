/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Schmidt
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet eigenvalues as a sequence

Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a nonempty bounded open set and let $`L` be a
divergence-form operator whose energy form $`a` is symmetric and coercive on $`H^1_0(\Omega)`, for
instance $`-\Delta`. The Dirichlet eigenvalues of $`L` then form a sequence

$`0 < \lambda_0 \le \lambda_1 \le \lambda_2 \le \cdots \to \infty`,

repeated according to multiplicity, and there is an orthonormal basis $`(e_k)` of $`L^2(\Omega)`,
indexed by $`\mathbb{N}`, in which $`e_k` is the value of a weak solution $`u_k \in H^1_0(\Omega)`
of $`L u_k = \lambda_k u_k`
({forward}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone`). The sequence
exhausts the Dirichlet spectrum: a real number is a Dirichlet eigenvalue exactly when it is some
$`\lambda_k`, and the first term $`\lambda_0` is the first Dirichlet eigenvalue, the minimum of the
Rayleigh quotient. For $`-\Delta` on a nonempty bounded open subset of $`\mathbb{R}^{n+1}` this is
{forward}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone`, which also
records that $`\lambda_0` is the optimal constant in the Poincaré inequality
$`C \|u\|^2_{L^2(\Omega)} \le a(u, u)` on $`H^1_0(\Omega)`.

The eigenvalues are indexed by $`\mathbb{N}` with $`\lambda_k \to \infty` because

* $`L^2(\Omega)` is infinite-dimensional, $`\Omega` being a nonempty open set in positive dimension
  ({name}`MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen`), so every orthonormal basis of
  $`L^2(\Omega)` is infinite;
* the solution operator $`S` of the Dirichlet problem is compact on a bounded domain and acts on the
  eigenbasis by $`S e_k = \lambda_k^{-1} e_k`, so only finitely many basis vectors have
  $`\lambda_k^{-1}` above any positive threshold ({name}`Orthonormal.finite_setOf_le_norm_apply`),
  that is, every sublevel set of the eigenvalues is finite.

Any infinite family with finite sublevel sets can be listed in nondecreasing order
({name (scope := "TauCeti.Order.Northcott.Enumeration")}`TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le`),
and reindexing the eigenbasis along that enumeration gives the sequence. This is the abstract
{name}`IsCoercive.exists_hilbertBasis_nat_monotone`, applied to the energy form on $`H^1_0(\Omega)`
and the value map $`H^1_0(\Omega) \to L^2(\Omega)`. In dimension zero $`L^2(\Omega)` is
one-dimensional and the spectrum is a single eigenvalue, which is why positive dimension is assumed.

## Main declarations

* {forward}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone`: the Dirichlet
  eigenvalues of a symmetric coercive energy form on a nonempty bounded domain, as a nondecreasing
  sequence tending to infinity with an orthonormal eigenbasis of $`L^2(\Omega)`.
* {forward}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone`: the same
  for $`-\Delta`, with $`\lambda_0 > 0` the optimal Poincaré constant.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.5.1, Theorem 1; D. Gilbarg and
N. Trudinger, _Elliptic Partial Differential Equations of Second Order_, Section 8.12.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- *The Dirichlet eigenvalues form a sequence
$`0 < \lambda_0 \le \lambda_1 \le \cdots \to \infty`.* Let $`\Omega \subseteq \mathbb{R}^n`,
$`n \ge 1`, be a nonempty bounded open set and let the energy form {lean}`a` of $`L` be symmetric
and coercive on $`H^1_0(\Omega)`. Then there are a nondecreasing sequence $`\lambda_k` tending to
infinity and an orthonormal basis $`(e_k)` of $`L^2(\Omega)` such that $`e_k` is the value of some
$`u_k \in H^1_0(\Omega)` with

$`a(u_k, v) = \lambda_k \int_\Omega u_k v` for every $`v \in H^1_0(\Omega)`.

The sequence lists the Dirichlet spectrum with multiplicity: $`\kappa` is a Dirichlet eigenvalue
exactly when $`\kappa = \lambda_k` for some $`k`, and $`\lambda_0` is the first Dirichlet
eigenvalue, positive by {name}`TauCeti.PDE.firstDirichletEigenvalue_pos`. In this basis the solution
operator of the Dirichlet problem is diagonal,
$`S f = \sum_k \lambda_k^{-1} \langle e_k, f \rangle e_k`. -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_monotone [Nonempty ι]
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) (kappa : ℕ → ℝ)
      (u : ℕ → W1p0 mu Omega 2),
      Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      kappa 0 = firstDirichletEigenvalue hcoeff hcoercive ∧
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
          kappa k * ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      (∀ kappa' : ℝ, IsDirichletEigenvalue mu Omega a b c kappa' ↔ ∃ k, kappa k = kappa') ∧
      ∀ f : Lp ℝ 2 (mu.restrict Omega),
        HasSum (fun k ↦ (kappa k)⁻¹ • basis.repr f k • basis k)
          (dirichletSolutionOperator hcoeff hcoercive f) := by
  obtain ⟨basis, kappa, u, he, htendsto, -, hvalue, heq, hiff, hsum⟩ :=
    hcoercive.exists_hilbertBasis_nat_monotone (W1p0.isCompactOperator_valueL (by simp) hOmega)
      W1p0.denseRange_valueL_two (energyFormH1L0_comm hcoeff hsymm)
      (L2.not_finiteDimensional_restrict_of_isOpen mu Omega.isOpen hOmega_nonempty)
  have hvalue' (k : ℕ) : W1p.value (u k : W1p mu Omega 2) = basis k := by
    simpa only [W1p0.valueL_apply] using hvalue k
  have heq' (k : ℕ) (v : W1p0 mu Omega 2) :
      energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
    simpa only [energyFormH1L0_apply, W1p0.valueL_apply] using heq k v
  have hiff' (kappa' : ℝ) :
      IsDirichletEigenvalue mu Omega a b c kappa' ↔ ∃ k, kappa k = kappa' := by
    simpa only [isDirichletEigenvalue_iff, energyFormH1L0_apply, W1p0.valueL_apply] using
      hiff kappa'
  refine ⟨basis, kappa, u, he, htendsto, ?_, hvalue', heq', hiff', by
    rwa [dirichletSolutionOperator_def]⟩
  obtain ⟨k, hk⟩ := (hiff' _).1
    (isDirichletEigenvalue_first hcoeff hcoercive hOmega hsymm hOmega_nonempty)
  exact le_antisymm (hk ▸ he (Nat.zero_le k)) (firstDirichletEigenvalue_le hcoeff hcoercive
    ((hiff' _).2 ⟨0, rfl⟩))

end Domain

/-! ### The Dirichlet spectrum of $`-\Delta` -/

section Laplacian

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- *The Dirichlet eigenvalues of $`-\Delta`.* On a nonempty bounded open set
$`\Omega \subseteq \mathbb{R}^{n+1}` the Dirichlet eigenvalues of $`-\Delta` form a sequence
$`0 < \lambda_0 \le \lambda_1 \le \cdots \to \infty`, repeated according to multiplicity, with an
orthonormal basis $`(e_k)` of $`L^2(\Omega)` such that $`e_k` is the value of a weak solution
$`u_k \in H^1_0(\Omega)` of $`-\Delta u_k = \lambda_k u_k`. Every Dirichlet eigenvalue of $`-\Delta`
is some $`\lambda_k`, and $`\lambda_0` is the optimal constant $`C` in the Poincaré inequality
$`C \|u\|^2_{L^2(\Omega)} \le \int_\Omega \|\nabla u\|^2` on $`H^1_0(\Omega)`, the Dirichlet energy
$`\int_\Omega \|\nabla u\|^2` being the energy form $`a(u, u)` of $`-\Delta`. -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) (kappa : ℕ → ℝ)
      (u : ℕ → W1p0 volume Omega 2),
      0 < kappa 0 ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume Omega 2,
          C * ‖W1p.value (v : W1p volume Omega 2)‖ ^ 2 ≤
            energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Omega 2) (v : W1p volume Omega 2)}
        (kappa 0) ∧
      (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
          kappa k * ⟪W1p.value (u k : W1p volume Omega 2),
            W1p.value (v : W1p volume Omega 2)⟫_ℝ) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 kappa' ↔
        ∃ k, kappa k = kappa' := by
  have hsymm (u v : W1p0 volume Omega 2) :
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  -- Destructuring with `obtain` or rewriting with `rw` makes elaboration of this large goal time
  -- out, while `Exists.elim` and `simpa` do not.
  refine (exists_isCoercive_laplacian_of_isBounded hOmega).elim fun hcoeff hcoercive ↦ ?_
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
    hOmega_nonempty).elim fun basis h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦
      ⟨basis, kappa, u, ?_, h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · simpa only [h.2.2.1] using
      firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hOmega_nonempty
  · simpa only [h.2.2.1] using
      isGreatest_firstDirichletEigenvalue hcoeff hcoercive hsymm hOmega_nonempty

end Laplacian

end PDE

end TauCeti
