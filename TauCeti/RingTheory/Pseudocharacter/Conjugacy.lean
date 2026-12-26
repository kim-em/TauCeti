/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.RankTwoConjugacy
public import TauCeti.RingTheory.GeneralizedMatrixAlgebra.Pseudocharacter
public import TauCeti.RingTheory.Pseudocharacter.Realization
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Realizations of a rank-two pseudocharacter over a local ring

Let $`\tau : S \to A` be a $`2`-dimensional pseudocharacter over a commutative local ring $`A`, and
let $`e \in S` be an idempotent with $`\tau(e) = 1` such that the off-diagonal pairing
$`x(y_0, z_0) = \tau(e y_0 (1 - e) z_0)` takes a unit value. Then $`\tau` is the trace of an algebra
map $`S \to M_2(A)`, the matrix model of {name}`TauCeti.IsPseudocharacter.matrixModel`, and by
{name}`Matrix.exists_innerAut_eq_of_trace_eq` any two algebra maps with trace $`\tau` are conjugate.
This file adds the deformation-theoretic form: for every ideal $`I` of $`A`, every algebra map
$`S \to M_2(A / I)` with trace $`\tau` modulo $`I` is the reduction of an algebra map with trace
$`\tau` ({forward}`TauCeti.IsPseudocharacter.exists_algHom_trace_eq_map_eq`), and by
{name}`Matrix.exists_innerAut_eq_of_trace_eq_of_map_eq` two such lifts of the same reduction are
conjugate by a matrix congruent to $`1` modulo $`I`. So at such a point a lift of the trace is the
same thing as a lift of the realization up to strict equivalence: pseudodeformations are
deformations.

In Pan's setting $`2` is invertible and $`e = (1 + c) / 2` for an involution $`c` of trace zero. The
values $`x(\sigma, \sigma') = a(\sigma\sigma') - a(\sigma) a(\sigma')` of the pairing generate the
reducibility ideal of the generalized matrix algebra {name}`TauCeti.IsPseudocharacter.oddGMAData`,
so over a local ring, if that ideal is the unit ideal, the pairing takes a unit value
({forward}`TauCeti.IsPseudocharacter.exists_isUnit_of_reducibilityIdeal_oddGMAData_eq_top`). In that
case $`\tau` is the trace of an algebra map sending $`c` to $`\operatorname{diag}(1, -1)`
({forward (full := TauCeti.IsPseudocharacter.exists_algHom_trace_eq_apply_eq_of_reducibilityIdeal_oddGMAData_eq_top)}`IsPseudocharacter.exists_algHom_trace_eq_apply_eq_of_reducibilityIdeal_oddGMAData_eq_top`).

## Main results

* {forward}`TauCeti.IsPseudocharacter.exists_algHom_trace_eq_map_eq`: realizations of $`\tau` modulo
  $`I` lift to realizations of $`\tau`.
* {forward}`TauCeti.IsPseudocharacter.exists_isUnit_of_reducibilityIdeal_oddGMAData_eq_top`: if the
  reducibility ideal of Pan's GMA data is the unit ideal, the pairing takes a unit value.
* {forward (full := TauCeti.IsPseudocharacter.exists_algHom_trace_eq_apply_eq_of_reducibilityIdeal_oddGMAData_eq_top)}`IsPseudocharacter.exists_algHom_trace_eq_apply_eq_of_reducibilityIdeal_oddGMAData_eq_top`:
  then $`\tau` is the trace of an algebra map with $`c \mapsto \operatorname{diag}(1, -1)`.

## References

* L. Pan, _The Fontaine–Mazur conjecture in the residually reducible case_, J. Amer. Math. Soc. 35
  (2022), §§2.1.3–2.1.6.
* H. Carayol, *Formes modulaires et représentations galoisiennes à valeurs dans un anneau local
  complet*, Contemp. Math. 165 (1994), 213–237, Théorème 1.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

namespace IsPseudocharacter

variable {A S : Type*} [CommRing A] [IsLocalRing A] [Ring S] [Algebra A S] {τ : S →ₗ[A] A}
  (hτ : IsPseudocharacter τ 2)
include hτ

/-- *Residual realizations lift.* Over a local ring {lean}`A`, let {lean}`e` be an idempotent with
$`\tau(e) = 1` such that the pairing value $`\tau(e y_0 (1 - e) z_0)` is a unit. Then for every
ideal {lean}`I`, every algebra map {lean}`ρbar` from {lean}`S` to $`M_2(A/I)` with trace
{lean}`τ` modulo {lean}`I` is the reduction of an algebra map $`\rho : S \to M_2(A)` with
trace {lean}`τ`. -/
theorem exists_algHom_trace_eq_map_eq {e : S} (he : IsIdempotentElem e) (he1 : τ e = 1)
    {y₀ z₀ : S} (hu : IsUnit (τ (e * y₀ * (1 - e) * z₀))) (I : Ideal A)
    (ρbar : S →ₐ[A] Matrix (Fin 2) (Fin 2) (A ⧸ I))
    (hρbar : ∀ u, (ρbar u).trace = Ideal.Quotient.mk I (τ u)) :
    ∃ ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A,
      (∀ u, (ρ u).trace = τ u) ∧ ∀ u, (ρ u).map (Ideal.Quotient.mk I) = ρbar u := by
  set ρ₀ := hτ.matrixModel he he1 (.inl hu)
  obtain ⟨g, hg⟩ := exists_map_innerAut_eq_of_trace_eq I ρ₀ ρbar
    (fun u => by rw [hρbar, hτ.trace_matrixModel]) he (by rw [hτ.trace_matrixModel, he1])
    (by rwa [hτ.trace_matrixModel])
  exact ⟨(innerAut g : Matrix (Fin 2) (Fin 2) A →ₐ[A] Matrix (Fin 2) (Fin 2) A).comp ρ₀,
    fun u => by
      rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, trace_innerAut, hτ.trace_matrixModel],
    hg⟩

variable [Invertible (2 : A)] {c : S} (hc : c * c = 1) (hc0 : τ c = 0)

/-- *A unit value of the pairing in Pan's setting.* Over a local ring {lean}`A` in which $`2` is
invertible, for an involution {lean}`c` of trace zero and $`e = (1 + c) / 2`: if the reducibility
ideal of {name}`TauCeti.IsPseudocharacter.oddGMAData` is the unit ideal, then some value
$`\tau(e y_0 (1 - e) z_0) = a(y_0 z_0) - a(y_0) a(z_0)` of the off-diagonal pairing is a unit. -/
theorem exists_isUnit_of_reducibilityIdeal_oddGMAData_eq_top
    (hJ : (hτ.oddGMAData hc hc0).reducibilityIdeal 0 1 = ⊤) :
    ∃ y₀ z₀ : S, IsUnit (τ (halfOneAdd A c * y₀ * (1 - halfOneAdd A c) * z₀)) := by
  rw [hτ.reducibilityIdeal_oddGMAData hc hc0 Submodule.span_univ] at hJ
  -- In a local ring, a set generating the unit ideal contains a unit.
  obtain ⟨t, ⟨y₀, -, z₀, -, rfl⟩, ht⟩ : ∃ t ∈ {t | ∃ σ ∈ (Set.univ : Set S), ∃ σ' ∈ Set.univ,
      τ (halfOneAdd A c * (σ * σ')) - τ (halfOneAdd A c * σ) * τ (halfOneAdd A c * σ') = t},
      IsUnit t := by
    by_contra! h
    refine (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (hJ ▸ ?_))
    exact Ideal.span_le.2 fun t ht => (IsLocalRing.mem_maximalIdeal t).2 (h t ht)
  refine ⟨y₀, z₀, ?_⟩
  rwa [hτ.map_mul_mul (isIdempotentElem_halfOneAdd A hc) (hτ.map_halfOneAdd_eq_one hc0),
    add_sub_cancel_left] at ht

/-- *A realization adapted to an odd involution.* Over a local ring {lean}`A` in which $`2` is
invertible, let {lean}`c` be an involution of trace zero. If the reducibility ideal of
{name}`TauCeti.IsPseudocharacter.oddGMAData` is the unit ideal, then {lean}`τ` is the trace of an
algebra map $`\rho : S \to M_2(A)` with $`\rho(c) = \operatorname{diag}(1, -1)`. -/
theorem exists_algHom_trace_eq_apply_eq_of_reducibilityIdeal_oddGMAData_eq_top
    (hJ : (hτ.oddGMAData hc hc0).reducibilityIdeal 0 1 = ⊤) :
    ∃ ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A, (∀ u, (ρ u).trace = τ u) ∧ ρ c = !![1, 0; 0, -1] := by
  obtain ⟨y₀, z₀, hu⟩ := hτ.exists_isUnit_of_reducibilityIdeal_oddGMAData_eq_top hc hc0 hJ
  have he := isIdempotentElem_halfOneAdd A hc
  have he1 := hτ.map_halfOneAdd_eq_one hc0
  refine ⟨hτ.matrixModel he he1 (.inl hu), hτ.trace_matrixModel he he1 _, ?_⟩
  -- `c = e - (1 - e)` for `e = (1 + c) / 2`, and the model sends `e` to `diag(1, 0)`.
  have h := congrArg (hτ.matrixModel he he1 (.inl hu)) (halfOneAdd_sub_halfOneAdd_neg A c)
  simp only [halfOneAdd_neg_eq_one_sub, map_sub, hτ.matrixModel_apply_idempotent he he1] at h
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [one_fin_two]

end IsPseudocharacter

end TauCeti
