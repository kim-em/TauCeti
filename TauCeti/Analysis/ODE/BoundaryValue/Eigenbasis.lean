/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.ODE.BoundaryValue.Rellich
public import TauCeti.Analysis.ODE.BoundaryValue.Symmetric
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenbasis of the asymptotic operator of a chord

Let $`X` be a finite-dimensional real inner product space with a skew-adjoint invertible operator
$`J`, such as $`\mathbb{C}^n` with multiplication by $`i`, and let $`F_0` and $`F_1` be subspaces of
$`X` isotropic for $`\omega(u, v) = \langle J u, v \rangle`, such as two Lagrangian subspaces. For a
$`J`-symmetric coefficient $`A`, the operator

$`B = J (d/dt - A) : (w, w') \mapsto J (w' - A w)`

from the Sobolev space $`H_1 F_0 F_1` of paths on $`[0, 1]` with $`w 0 \in F_0` and $`w 1 \in F_1`
to $`L^2((0, 1], X)` is the asymptotic operator of the stationary Floer strip over a chord from
$`F_0` to $`F_1`, written in a unitary trivialization. This file shows that it is diagonalizable
with real eigenvalues bounded away from $`0` when the chord is nondegenerate. It is the strip
counterpart of
{name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis")}`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`
for loops.

Suppose that $`w' - A w` is invertible, which for a continuous coefficient is the nondegeneracy of
the chord ({name}`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff`). Then $`B` is
invertible, and its inverse followed by the value map $`H_1 F_0 F_1 \to L^2` is a compact (Rellich,
{name}`TauCeti.PathSobolev.isCompactOperator_valueL`), symmetric
({name}`TauCeti.PathSobolev.inner_compLpL_comp_boundaryValueOperator_valueL`) and injective operator
$`K` on $`L^2`. The spectral theorem for compact self-adjoint operators
({name}`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`, in the form
{name}`ContinuousLinearMap.exists_hilbertBasis_apply_eq_smul_of_isCompactOperator`) gives a Hilbert
basis of $`L^2((0, 1], X)` of eigenvectors of $`K` with nonzero eigenvalues $`\mu`. They are the
values of elements of $`H_1 F_0 F_1`, which are eigenvectors of $`B` with eigenvalues
$`\lambda = \mu^{-1}`, and $`|\lambda| \ge (\|K\| + 1)^{-1}`. For $`A = 0` and $`J^2 = -1` an
eigenvector of $`B` for $`\lambda` solves $`w' = -\lambda J w`, so when $`F_0 \cap F_1 = 0` and
$`\dim F_0 + \dim F_1 = \dim X` it is a classical solution
({name}`TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`).

## Main results

* {forward}`TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`: the
  orthonormal eigenbasis of $`J (d/dt - A)` at a nondegenerate chord.

## References

* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. *28* (1988),
  513–547 (the operator $`J \, d/dt` with Lagrangian boundary conditions and its spectrum).
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33 (the self-adjoint operators $`J (d/dt) + S(t)` with Lagrangian boundary
  conditions).
-/

public section

noncomputable section

open Module.End MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

universe u

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {F₀ F₁ : Submodule ℝ X}

/-- *The orthonormal eigenbasis of the asymptotic operator of a nondegenerate chord.* Let {lean}`J`
be skew-adjoint and invertible, let {lean}`F₀` and {lean}`F₁` be isotropic for
{lean}`fun u v : X => ⟪J u, v⟫`, let the coefficient {lean}`A` be {lean}`J`-symmetric, and let
$`w \mapsto w' - A w` be invertible from {lean}`H1 F₀ F₁` onto $`L^2`. Then $`L^2((0, 1], X)` has a
Hilbert basis $`b` of eigenvectors of $`B = J (d/dt - A)`: each $`b(i)` is the value of some
$`x i \in H_1 F_0 F_1` with $`B(x(i)) = \lambda(i) \cdot b(i)`, and the real eigenvalues satisfy
$`c \le |\lambda(i)|` for a constant $`c > 0`. -/
theorem exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul [FiniteDimensional ℝ X]
    {J : X →L[ℝ] X} (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    {A : Lp (X →L[ℝ] X) ∞ μ₁}
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
    (hA : (boundaryValueOperator F₀ F₁ A).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp X 2 μ₁)) (x : ι → H1 F₀ F₁) (lam : ι → ℝ) (c : ℝ),
      0 < c ∧ ∀ i, valueL F₀ F₁ (x i) = b i ∧ c ≤ |lam i| ∧
        ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) (x i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℝ X
  set B : H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁ := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)
    with hBdef
  obtain ⟨e, he⟩ := (hJinv.compLpL 2 μ₁).comp hA
  -- `R = B⁻¹`, and `R` followed by the value map is compact and symmetric.
  set R : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁ := (e.symm : Lp X 2 μ₁ →L[ℝ] H1 F₀ F₁) with hR
  have hBR (y : Lp X 2 μ₁) : B (R y) = y := by
    rw [hBdef, ← he, hR]
    exact e.apply_symm_apply y
  obtain ⟨s, b, x, lam, c, hc, hx⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_apply_eq_smul_of_isCompactOperator B (valueL F₀ F₁) R
      hBR valueL_injective (isCompactOperator_valueL.comp_clm R) fun y z ↦ by
        have h := inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm (R y) (R z)
        rw [← hBdef, hBR, hBR] at h
        simpa using h.symm
  exact ⟨s, b, x, lam, c, hc, hx⟩

end PathSobolev

end TauCeti
