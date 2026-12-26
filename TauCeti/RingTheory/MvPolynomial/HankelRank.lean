/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Hankel ranks of linear functionals on multivariate polynomials

For a linear functional $`L` on the real polynomials in the variables $`\iota` and a degree $`n`,
the Hankel form {forward_lean}`TauCeti.hankelForm L n` is the bilinear form
$`(p, q) \mapsto L(p * q)` on the polynomials of total degree at most $`n`, and the rank
{forward_lean}`TauCeti.hankelRank L n` of $`L` in degree $`n` is the {name}`Module.finrank` of the
range of this form. When that range is finite-dimensional (always so for finitely many variables
$`\iota`) this is the rank of the form, in coordinates the rank of the moment matrix
$`(L (x^{\alpha + \beta}))_{|\alpha|, |\beta| \le n}`; otherwise it is $`0` by the convention of
{name}`Module.finrank`.

If $`L` is integration against a finitely atomic signed measure $`\sum_{x \in s} w(x) \delta_x` with
all weights nonzero, the Hankel form is the sum $`\sum_{x \in s} w(x) l_x \otimes l_x` of the
rank-one forms of the evaluations $`l_x`. Hence its rank is at most $`|s|`, with equality exactly
when the evaluations at the points of $`s` are linearly independent on the polynomials of degree at
most $`n`.

## Main results

* {forward}`TauCeti.hankelForm_eq_comp`: for an atomic functional, the Hankel form factors as
  $`p \mapsto (w(x) l_x(p))_x \mapsto \sum_x w(x) l_x(p) l_x` through $`s \to \mathbb{R}`.
* {forward}`TauCeti.hankelRank_le_card_and_eq_iff`: $`\operatorname{hankelRank}(L, n) \le |s|`, with
  equality if and only if the evaluations at the points of $`s` are linearly independent in degree
  $`n`.

## References

* K. Schmüdgen, _The Moment Problem_, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 17.16, Proposition 17.17 and Proposition 17.21.
-/

public section

noncomputable section

open MvPolynomial Module

namespace TauCeti

variable {ι : Type*}

/-- The Hankel form of a linear functional {lean}`L` in degree {lean}`n`: the bilinear form
$`(p, q) \mapsto L(p * q)` on the polynomials of total degree at most {lean}`n`. -/
def hankelForm (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    restrictTotalDegree ι ℝ n →ₗ[ℝ] Module.Dual ℝ (restrictTotalDegree ι ℝ n) :=
  ((LinearMap.mul ℝ (MvPolynomial ι ℝ)).compr₂ L).domRestrict₁₂
    (restrictTotalDegree ι ℝ n) (restrictTotalDegree ι ℝ n)

/-- The rank of a linear functional {lean}`L` in degree {lean}`n`: the {name}`Module.finrank` of the
range of its Hankel form. When that range is finite-dimensional (always so for finitely many
variables {lean}`ι`), this is the rank of the moment matrix
$`(L (x^{\alpha + \beta}))_{|\alpha|, |\beta| \le n}`; otherwise it is $`0` by convention. -/
def hankelRank (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (hankelForm L n))

@[simp]
theorem hankelForm_apply (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (p q : restrictTotalDegree ι ℝ n) :
    hankelForm L n p q = L ((p : MvPolynomial ι ℝ) * q) :=
  (rfl)

theorem hankelRank_def (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    hankelRank L n = Module.finrank ℝ (LinearMap.range (hankelForm L n)) :=
  (rfl)

/-- *The Hankel form of an atomic functional.* If $`L p = \sum_{x \in s} w(x) p(x)`, the Hankel form
of {lean}`L` in degree {lean}`n` is the composition of $`p \mapsto (w(x) p(x))_{x \in s}` with the
linear combination $`c \mapsto \sum_x c(x) l_x` of the evaluations $`l_x` at the points of
{lean}`s`. -/
theorem hankelForm_eq_comp (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (s : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ) (hL : ∀ p, L p = ∑ x ∈ s, w x * eval x p) (n : ℕ) :
    hankelForm L n = (Fintype.linearCombination ℝ fun x : s ↦
        (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)) ∘ₗ
      LinearMap.pi fun x : s ↦
        w x • (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict
          (restrictTotalDegree ι ℝ n) := by
  ext p q
  rw [hankelForm_apply, hL, ← Finset.sum_coe_sort s]
  simp [Fintype.linearCombination_apply, mul_assoc]

/-- *Hankel ranks of atomic functionals.* If {lean}`L` is integration against
$`\sum_{x \in s} w(x) \delta_x` with all $`w(x) \ne 0`, the rank of {lean}`L` in degree {lean}`n` is
at most $`|s|`, with equality exactly when the evaluations at the points of {lean}`s` are linearly
independent on the polynomials of total degree at most {lean}`n`. -/
theorem hankelRank_le_card_and_eq_iff (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (s : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ) (hw : ∀ x ∈ s, w x ≠ 0) (hL : ∀ p, L p = ∑ x ∈ s, w x * eval x p)
    (n : ℕ) :
    hankelRank L n ≤ s.card ∧
      (hankelRank L n = s.card ↔
        LinearIndependent ℝ fun x : s ↦
          ((MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict
            (restrictTotalDegree ι ℝ n) : Module.Dual ℝ (restrictTotalDegree ι ℝ n))) := by
  set E := Fintype.linearCombination ℝ fun x : s ↦
    (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)
  set T : restrictTotalDegree ι ℝ n →ₗ[ℝ] s → ℝ := LinearMap.pi fun x : s ↦
    w x • (MvPolynomial.aeval (x : ι → ℝ)).toLinearMap.domRestrict (restrictTotalDegree ι ℝ n)
  have hH : hankelForm L n = E ∘ₗ T := hankelForm_eq_comp L s w hL n
  have hEcard : finrank ℝ (LinearMap.range E) ≤ s.card := by
    simpa using LinearMap.finrank_range_le E
  have hle : hankelRank L n ≤ finrank ℝ (LinearMap.range E) := by
    rw [hankelRank_def, hH]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range T E)
  refine ⟨hle.trans hEcard, ⟨fun heq ↦ ?_, fun hli ↦ ?_⟩⟩
  · -- Equality forces the span of the evaluations, the range of `E`, to have dimension `|s|`.
    have h1 : finrank ℝ (LinearMap.range E) = s.card := le_antisymm hEcard (heq ▸ hle)
    rw [Fintype.range_linearCombination] at h1
    exact linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_coe]; exact h1.symm)
  · have hinj : Function.Injective E :=
      linearIndependent_iff_injective_fintypeLinearCombination.1 hli
    -- Nonzero weights keep the evaluations independent, so `T` is onto.
    have hT : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 <|
      (hli.units_smul fun x ↦ Units.mk0 (w x) (hw x x.property)).pi_surjective
    rw [hankelRank_def, hH, LinearMap.range_comp_of_range_eq_top E hT,
      LinearMap.finrank_range_of_inj hinj]
    simp

end TauCeti
