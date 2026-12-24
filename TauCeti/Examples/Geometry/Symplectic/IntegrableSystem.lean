/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Symplectic.HamiltonianVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.DarbouxChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the coordinates of $`\mathbb{R}^4` as integrals

On $`\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})`, with
coordinates $`((q_1, p_1), (q_2, p_2))` and the symplectic form
$`\omega = dq_1 \land dp_1 + dq_2 \land dp_2`
({name}`TauCeti.Examples.HamiltonianVectorField.prodStdSymplecticForm`), the Hamiltonian vector
fields of the first coordinates are $`X_{q_1} = -\partial_{p_1}` and $`X_{p_1} = \partial_{q_1}`,
and $`\{q_1, p_1\} = 1`
({name (full := TauCeti.Examples.HamiltonianVectorField.poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst)}`poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst`,
in the same namespace). These coordinates show that two hypotheses of the theory of integrable
systems cannot be dropped. All declarations of this file are in the namespace of
{forward}`TauCeti.Examples.IntegrableSystem.firstPosition`.

* *The dimension clause of an integrable system.* The single function $`F = q_1`
  ({forward (full := TauCeti.Examples.IntegrableSystem.firstPosition)}`firstPosition`) is smooth,
  Poisson-commutes with itself and is regular at every point
  ({forward (full := TauCeti.Examples.IntegrableSystem.isRegularPoint_firstPosition)}`isRegularPoint_firstPosition`).
  So it satisfies every condition of {name}`TauCeti.SmoothTwoForm.IsIntegrableSystem` except the
  count of integrals, $`2 \cdot 1 \ne 4`, and it is not an integrable system
  ({forward (full := TauCeti.Examples.IntegrableSystem.not_isIntegrableSystem_firstPosition)}`not_isIntegrableSystem_firstPosition`).
  The tangent space $`\ker dq_1` of its three-dimensional levels is coisotropic
  ({forward (full := TauCeti.Examples.IntegrableSystem.isCoisotropic_ker_mfderiv_firstPosition)}`isCoisotropic_ker_mfderiv_firstPosition`):
  its symplectic complement is the line spanned by $`X_{q_1}`
  ({forward (full := TauCeti.Examples.IntegrableSystem.orthogonal_ker_mfderiv_firstPosition)}`orthogonal_ker_mfderiv_firstPosition`),
  which is tangent to the levels
  ({forward (full := TauCeti.Examples.IntegrableSystem.hamiltonianVectorField_firstPosition_mem_ker_mfderiv)}`hamiltonianVectorField_firstPosition_mem_ker_mfderiv`).
  It is not Lagrangian
  ({forward (full := TauCeti.Examples.IntegrableSystem.not_isLagrangian_ker_mfderiv_firstPosition)}`not_isLagrangian_ker_mfderiv_firstPosition`).
  Without the dimension clause, a single integral in two degrees of freedom would count as
  integrable.
* *The commuting hypothesis of the Carathéodory–Jacobi–Lie theorem.* The functions $`q_1` and $`p_1`
  ({forward (full := TauCeti.Examples.IntegrableSystem.firstPair)}`firstPair`) have independent
  differentials at every point
  ({forward (full := TauCeti.Examples.IntegrableSystem.isRegularPoint_firstPair)}`isRegularPoint_firstPair`),
  but they do not Poisson-commute. Momenta of a Darboux chart Poisson-commute
  ({name}`TauCeti.SmoothTwoForm.IsDarbouxChart.poissonBracket_eq_zero_of_eqOn_snd`), so $`q_1` and
  $`p_1` are never both momenta of a Darboux chart
  ({forward (full := TauCeti.Examples.IntegrableSystem.not_eqOn_snd_comp_fst_of_eqOn_fst_comp_fst)}`not_eqOn_snd_comp_fst_of_eqOn_fst_comp_fst`).
  In particular no Darboux chart has momenta $`(q_1, p_1)`
  ({forward (full := TauCeti.Examples.IntegrableSystem.not_exists_isDarbouxChart_snd_eq_firstPair)}`not_exists_isDarbouxChart_snd_eq_firstPair`):
  the hypothesis of
  {name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Involutive.NormalForm")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_castAdd_eq`
  that the functions Poisson-commute is not removable.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
* P. Libermann and C.-M. Marle, _Symplectic Geometry and Analytical Mechanics_, Mathematics and
  its Applications 35, D. Reidel, 1987, Chapter III.
-/

public section

noncomputable section

open ContinuousLinearMap Module Set
open scoped ContDiff Manifold

namespace TauCeti.Examples.IntegrableSystem

open HamiltonianVectorField

/-- The phase space `ℝ⁴ = (ℝ × ℝ) × (ℝ × ℝ)`, with coordinates `((q₁, p₁), (q₂, p₂))`. -/
local notation "ℝ⁴" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ### One integral in two degrees of freedom -/

/-- The position $`q_1` on $`\mathbb{R}^4`, as a family of one function. -/
def firstPosition (y : ℝ⁴) : Fin 1 → ℝ :=
  fun _ ↦ y.1.1

@[simp]
theorem firstPosition_apply (y : ℝ⁴) (i : Fin 1) : firstPosition y i = y.1.1 :=
  (rfl)

/-- The derivative of $`F = q_1` is the projection to the coordinate $`q_1`. -/
theorem fderiv_firstPosition (x : ℝ⁴) :
    fderiv ℝ firstPosition x =
      ContinuousLinearMap.pi fun _ ↦ (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
  -- `firstPosition` is this continuous linear map, by definition.
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).fderiv

/-- The position $`q_1` is smooth. -/
theorem contMDiff_firstPosition : ContMDiff 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) ∞ firstPosition :=
  -- `firstPosition` is a continuous linear map, by definition.
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦
    (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).contDiff.contMDiff

/-- The single integral $`q_1` Poisson-commutes with itself. -/
theorem poissonBracket_firstPosition (i j : Fin 1) (x : ℝ⁴) :
    prodStdSymplecticForm.poissonBracket (firstPosition · i) (firstPosition · j) x = 0 :=
  prodStdSymplecticForm.poissonBracket_self _ x

/-- *The position $`q_1` is regular everywhere*: its differential never vanishes. -/
theorem isRegularPoint_firstPosition (x : ℝ⁴) :
    IsRegularPoint 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x := by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_firstPosition]
  intro w
  exact ⟨((w 0, 0), (0, 0)), funext fun i ↦ by simp [Subsingleton.elim i 0]⟩

/-- *One integral in two degrees of freedom is not an integrable system.* The function $`q_1` on
$`\mathbb{R}^4` is smooth, involutive and regular everywhere, but an integrable system on
$`\mathbb{R}^4` needs two integrals. -/
theorem not_isIntegrableSystem_firstPosition :
    ¬ prodStdSymplecticForm.IsIntegrableSystem firstPosition := fun h ↦ by
  have := h.two_mul_card_eq_finrank
  simp at this

/-- The Hamiltonian vector field $`X_{q_1} = -\partial_{p_1}` is tangent to the levels of $`q_1`. -/
theorem hamiltonianVectorField_firstPosition_mem_ker_mfderiv (x : ℝ⁴) :
    prodStdSymplecticForm.hamiltonianVectorField (firstPosition · 0) x ∈
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker :=
  (SmoothTwoForm.hamiltonianVectorField_mem_ker_mfderiv_iff
    (contMDiff_firstPosition.mdifferentiableAt (by simp)) (σ := prodStdSymplecticForm) 0).2
    fun i ↦ poissonBracket_firstPosition i 0 x

/-- *The symplectic complement of the levels of $`q_1`* is the line spanned by
$`X_{q_1} = -\partial_{p_1}`. -/
theorem orthogonal_ker_mfderiv_firstPosition (x : ℝ⁴) :
    (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).orthogonal
        (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker =
      ℝ ∙ (((0 : ℝ), (-1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by
  rw [isNondegenerate_prodStdSymplecticForm.orthogonal_ker_mfderiv
    (contMDiff_firstPosition.mdifferentiableAt (by simp)), Set.range_unique]
  simp only [firstPosition_apply]
  rw [hamiltonianVectorField_prodStdSymplecticForm_fst_comp_fst]
  -- The constant field evaluated at `x` is `-∂_{p₁}`, and the tangent space
  -- `TangentSpace 𝓘(ℝ, ℝ⁴) x` is `ℝ⁴` itself, so both sides are the same span.
  rfl

/-- *The levels of $`q_1` are coisotropic.* -/
theorem isCoisotropic_ker_mfderiv_firstPosition (x : ℝ⁴) :
    (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).IsCoisotropic
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker :=
  (isNondegenerate_prodStdSymplecticForm.isCoisotropic_ker_mfderiv_iff
    (contMDiff_firstPosition.mdifferentiableAt (by simp))).2
    fun i j ↦ poissonBracket_firstPosition i j x

/-- *The levels of $`q_1` are not Lagrangian*: they are three-dimensional in $`\mathbb{R}^4`. -/
theorem not_isLagrangian_ker_mfderiv_firstPosition (x : ℝ⁴) :
    ¬ (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).IsLagrangian
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker := by
  rw [isNondegenerate_prodStdSymplecticForm.isLagrangian_ker_mfderiv_iff
    (isRegularPoint_firstPosition x) fun i j ↦ poissonBracket_firstPosition i j x]
  simp

/-! ### Noncommuting functions are not momenta of a Darboux chart -/

/-- The first position and momentum $`(q_1, p_1)` on $`\mathbb{R}^4`, as a family of two functions.
-/
def firstPair (y : ℝ⁴) : Fin 2 → ℝ :=
  ![y.1.1, y.1.2]

@[simp]
theorem firstPair_zero (y : ℝ⁴) : firstPair y 0 = y.1.1 :=
  (rfl)

@[simp]
theorem firstPair_one (y : ℝ⁴) : firstPair y 1 = y.1.2 :=
  (rfl)

/-- The derivative of $`(q_1, p_1)` is the projection to the first phase plane. -/
theorem fderiv_firstPair (x : ℝ⁴) :
    fderiv ℝ firstPair x =
      ContinuousLinearMap.pi ![(fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
        (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))] := by
  convert (ContinuousLinearMap.pi ![(fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
    (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))]).fderiv using 2
  funext y i
  fin_cases i <;> simp [ContinuousLinearMap.pi_apply]

/-- The pair $`(q_1, p_1)` is smooth. -/
theorem contMDiff_firstPair : ContMDiff 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 2 → ℝ) ∞ firstPair := by
  refine contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, firstPair_zero, firstPair_one] <;>
    fun_prop

/-- *The functions $`q_1` and $`p_1` are independent at every point of $`\mathbb{R}^4`.* -/
theorem isRegularPoint_firstPair (x : ℝ⁴) :
    IsRegularPoint 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 2 → ℝ) firstPair x := by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_firstPair]
  intro w
  refine ⟨((w 0, w 1), (0, 0)), funext fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- *$`q_1` and $`p_1` are never both momenta of a Darboux chart.* If, on the source of a Darboux
chart of $`\mathbb{R}^4` containing a point, $`q_1` is the momentum $`p_i`, then $`p_1` is not the
momentum $`p_j`: momenta Poisson-commute, while $`\{q_1, p_1\} = 1`. -/
theorem not_eqOn_snd_comp_fst_of_eqOn_fst_comp_fst {ι : Type*} [Fintype ι]
    {chart : PartialDiffeomorph 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) ℝ⁴ ((ι → ℝ) × (ι → ℝ)) ∞}
    (hform : prodStdSymplecticForm.IsDarbouxChart chart) {x : ℝ⁴} (hx : x ∈ chart.source)
    {i j : ι} (hq : EqOn (fun y : ℝ⁴ ↦ y.1.1) (fun z ↦ (chart z).2 i) chart.source) :
    ¬ EqOn (fun y : ℝ⁴ ↦ y.1.2) (fun z ↦ (chart z).2 j) chart.source := fun hp ↦ by
  have h := hform.poissonBracket_eq_zero_of_eqOn_snd hq hp hx
  rw [poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst] at h
  exact one_ne_zero h

/-- *The commuting hypothesis of the Carathéodory–Jacobi–Lie theorem is not removable.* The
functions $`(q_1, p_1)` on $`\mathbb{R}^4` are smooth with independent differentials everywhere
({name}`isRegularPoint_firstPair`), but no Darboux chart of $`\mathbb{R}^4` near a point has them as
its momenta. -/
theorem not_exists_isDarbouxChart_snd_eq_firstPair (x : ℝ⁴) :
    ¬ ∃ chart : PartialDiffeomorph 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ⁴
        ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞,
      x ∈ chart.source ∧ (∀ y ∈ chart.source, ∀ i, (chart y).2 i = firstPair y i) ∧
        prodStdSymplecticForm.IsDarbouxChart chart := by
  rintro ⟨chart, hx, hsnd, hform⟩
  exact not_eqOn_snd_comp_fst_of_eqOn_fst_comp_fst hform hx (i := 0) (j := 1)
    (fun y hy ↦ ((hsnd y hy 0).trans (firstPair_zero y)).symm)
    (fun y hy ↦ ((hsnd y hy 1).trans (firstPair_one y)).symm)

end TauCeti.Examples.IntegrableSystem
