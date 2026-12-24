/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive.Darboux
public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Carathéodory–Jacobi–Lie theorem

Let $`\sigma` be a symplectic form on a manifold $`M` of dimension $`2n`, with the conventions
$`\iota_{X_f} \sigma = df` and $`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`. The
*Carathéodory–Jacobi–Lie theorem* says that any $`k \le n` smooth functions $`F_1, \ldots, F_k`
which Poisson-commute near a point $`x` and have independent differentials at $`x` are the first
$`k` momenta of Darboux coordinates $`(q, p)` near $`x`, in which
$`\sigma = \sum_i dq_i \wedge dp_i`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_castAdd_eq`). The dimension is
written $`2(k + m)`, and the momenta $`F` are indexed by {forward_lean}`Fin.castAdd m`, so that the
remaining $`m` momenta and all $`k + m` positions are supplied by the theorem.

The proof extends $`F` by $`m` further functions to an involutive family of $`k + m` independent
functions ({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_isRegularPoint_castLE`) and takes the
Darboux chart whose momenta are that family
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_eq`).

The positions of every Darboux chart are canonical conjugate variables of its momenta
({module}`TauCeti.Geometry.Symplectic.Hamiltonian.DarbouxChart`). Applied to the chart of the
Carathéodory–Jacobi–Lie theorem with the function $`F_i`, which equals the momentum
$`p_{\operatorname{Fin.castAdd}(m, i)}` on the source, this says that the Hamiltonian
vector field of $`F_i` is $`\partial/\partial q_{\operatorname{Fin.castAdd}(m, i)}`
({name}`TauCeti.SmoothTwoForm.IsDarbouxChart.mvfderiv_hamiltonianVectorField_eq_of_eqOn_snd`), that
$`\{q_{\operatorname{Fin.castAdd}(m, i)}, F_j\} = \delta_{ij}`
({name}`TauCeti.SmoothTwoForm.IsDarbouxChart.poissonBracket_eq_ite_of_eqOn_fst_of_eqOn_snd`), and
that the flow of $`F_i` is translation in $`q_{\operatorname{Fin.castAdd}(m, i)}`
({name}`TauCeti.SmoothTwoForm.IsDarbouxChart`.
{name (full := TauCeti.SmoothTwoForm.IsDarbouxChart.apply_eq_add_smul_single_of_isMIntegralCurveOn_hamiltonianVectorField)}`apply_eq_add_smul_single_of_isMIntegralCurveOn_hamiltonianVectorField`).
No compactness of the levels of $`F` and no completeness of the Hamiltonian vector fields is needed.

## References

* P. Libermann and C.-M. Marle, _Symplectic Geometry and Analytical Mechanics_, Mathematics and
  its Applications 35, D. Reidel, 1987, Chapter III (the Carathéodory–Jacobi–Lie theorem).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
-/

public section

open Set Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

/-! ### Commuting functions as momenta -/

namespace IsSymplectic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {σ : SmoothTwoForm I M} {x : M}

/-- *The Carathéodory–Jacobi–Lie theorem.* On a boundaryless Hausdorff symplectic manifold of
dimension $`2(k + m)`, let {lean}`F : M → (Fin k → ℝ)` be smooth, with components Poisson-commuting
near {lean}`x` and with independent differentials at {lean}`x`. Then the $`F_i` are momenta of
Darboux coordinates near {lean}`x`: there is a smooth partial diffeomorphism $`\operatorname{chart}`
from {lean}`M` to {lean}`(Fin (k + m) → ℝ) × (Fin (k + m) → ℝ)` whose source contains {lean}`x`,
with positions $`0` at {lean}`x` and momenta $`p_{\operatorname{Fin.castAdd}(m, i)} = F_i`,
pulling the standard form
$`\sum_j dq_j \wedge dp_j` back to {lean}`σ` ({name}`TauCeti.SmoothTwoForm.IsDarbouxChart`). Its
positions $`q_{\operatorname{Fin.castAdd}(m, i)}` are conjugate to the $`F_i`, by
{name}`TauCeti.SmoothTwoForm.IsDarbouxChart.poissonBracket_eq_ite_of_eqOn_fst_of_eqOn_snd`. -/
theorem exists_darbouxChart_snd_castAdd_eq (hσ : σ.IsSymplectic) {k m : ℕ}
    (hdim : 2 * (k + m) = finrank ℝ E) {F : M → Fin k → ℝ}
    (hF : ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ F)
    (hcomm : ∀ i j, σ.poissonBracket (F · i) (F · j) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hreg : IsRegularPoint I 𝓘(ℝ, Fin k → ℝ) F x) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, (Fin (k + m) → ℝ) × (Fin (k + m) → ℝ)) M
        ((Fin (k + m) → ℝ) × (Fin (k + m) → ℝ)) ∞,
      x ∈ chart.source ∧ (chart x).1 = 0 ∧
        (∀ y ∈ chart.source, ∀ i, (chart y).2 (Fin.castAdd m i) = F y i) ∧
        σ.IsDarbouxChart chart := by
  -- Extend `F` to `k + m` involutive independent functions `G`, and take the Darboux chart with
  -- momenta `G`.
  obtain ⟨G, hG, hGc, hGr, hGF⟩ :=
    hσ.exists_isRegularPoint_castLE hdim.le (Nat.le_add_right k m) hF hcomm hreg
  obtain ⟨chart, hx, hcx, hsnd, hform⟩ :=
    hσ.exists_darbouxChart_snd_eq hG hGc hGr (by rw [Fintype.card_fin, hdim])
  refine ⟨chart, hx, by rw [hcx], fun y hy i ↦ ?_, hform⟩
  rw [hsnd y hy]
  exact congrFun (hGF i) y

end IsSymplectic

end SmoothTwoForm

end TauCeti
