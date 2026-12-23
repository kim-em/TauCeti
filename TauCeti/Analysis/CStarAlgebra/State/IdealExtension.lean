/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import TauCeti.Analysis.CStarAlgebra.State.Extension
import TauCeti.RingTheory.TraceFunctional.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of tracial states from closed ideals

Let $`I` be a closed two-sided ideal of a possibly nonunital C⋆-algebra $`A`, a nonunital C⋆-algebra
in its own right ({name}`TwoSidedIdeal.nonUnitalCStarAlgebra`) with the order induced from $`A`
({name}`TwoSidedIdeal.instStarOrderedRingOfIsClosed`). Every positive functional $`\tau` of $`I`
extends uniquely to a positive functional $`\gamma` of $`A` of the same norm, in particular every
state to a state, with $`\gamma(a) = \lim_e \tau(eae)` along every increasing approximate unit $`e`
of $`I`, and the extension of a tracial functional is tracial. The extension formula, uniqueness and
existence are first proved along a star homomorphism $`f : B \to A` of C⋆-algebras, and specialized
to the inclusion of $`I`.

## Main declarations

The estimates for positive contractions
({name}`PositiveContinuousLinearMap.norm_apply_sub_apply_mul_sq_le` and its variants) are in
{module}`TauCeti.Analysis.CStarAlgebra.State.Unitization`, and the extension formula, uniqueness and
existence along a star homomorphism
({name}`PositiveContinuousLinearMap.tendsto_apply_map_mul_mul_map`,
{name (full := PositiveContinuousLinearMap.eq_of_apply_map_eq)}`eq_of_apply_map_eq`,
{name (full := PositiveContinuousLinearMap.exists_apply_map_eq)}`exists_apply_map_eq`) in
{module}`TauCeti.Analysis.CStarAlgebra.State.Extension`. This file specializes them to a closed
ideal. The unitization case $`A \subseteq \operatorname{Unitization}(\mathbb{C}, A)`
({name}`PositiveContinuousLinearMap.eq_unitization_of_apply_inr_eq`) is in the latter file.

* {forward}`PositiveContinuousLinearMap.tendsto_apply_mul_mul_of_apply_coe_eq` and
  {forward (full := PositiveContinuousLinearMap.tendsto_apply_mul_mul_of_apply_coe_eq')}`tendsto_apply_mul_mul_of_apply_coe_eq'`:
  a positive functional $`\gamma` with $`\|\gamma\| \le \|\tau\|` restricting to $`\tau` on $`I`
  satisfies $`\gamma(a) = \lim_e \gamma(eae) = \lim_e \tau(eae)` along every increasing approximate
  unit of $`I`.
* {forward}`PositiveContinuousLinearMap.eq_of_apply_coe_eq`: uniqueness of the extension from a
  closed ideal.
* {forward}`PositiveContinuousLinearMap.exists_apply_coe_eq`: a positive functional extends from a
  closed ideal without increasing its norm.
* {forward}`PositiveContinuousLinearMap.existsUnique_apply_coe_eq`: a positive functional of $`I`
  has exactly one extension to a positive functional of $`A` of the same norm; for a state, exactly
  one extension to a state.
* {forward}`PositiveContinuousLinearMap.re_apply_mul_star_le_of_apply_coe_eq`: an extension
  $`\gamma` of a positive tracial functional of $`I` satisfies
  $`\operatorname{Re} \gamma(a a^\star) \le \operatorname{Re} \gamma(a^\star a)`.
* {forward}`PositiveContinuousLinearMap.map_mul_comm_of_apply_coe_eq`: the extension of a positive
  tracial functional is tracial.
* {forward}`PositiveContinuousLinearMap.isTracialState_of_apply_coe_eq`: the extension of a tracial
  state is a tracial state.
* {forward}`PositiveContinuousLinearMap.IsTracialState.existsUnique_isTracialState_apply_coe_eq`: a
  tracial state of $`I` extends uniquely to a tracial state of $`A`.

## Implementation notes

Existence is {name (full := PositiveContinuousLinearMap.exists_apply_map_eq)}`exists_apply_map_eq`
applied to the inclusion {name}`TwoSidedIdeal.starAlgHom` of $`I`, which extends the state
$`\tau / \|\tau\|` with {name}`TauCeti.surjOn_pullbackFunctional_stateSpace` and rescales (the zero
functional when $`\tau = 0`). The rest rests on one estimate: for a positive functional $`\gamma`
and a positive contraction $`e`, the Cauchy–Schwarz inequality for the extension of $`\gamma` to
$`A^{+1}` and $`(1 - e)^2 \le 1 - e` give
$`\|\gamma(y) - \gamma(y e)\|^2 \le \|\gamma\| (\|\gamma\| - \operatorname{Re} \gamma(e)) \|y\|^2`.
Along an increasing approximate unit of $`I`, $`\tau e \to \|\tau\|`, so
$`\gamma(a) = \lim_e \gamma(eae) = \lim_e \tau(eae)` for every extension $`\gamma` of norm at most
$`\|\tau\|`, which gives uniqueness. Traciality follows from the polarization criterion: for
$`a \in A`,
$`\gamma(a a^\star) = \lim_e \tau((ea)(ea)^\star) = \lim_e \tau((ea)^\star(ea)) = \lim_e \gamma(a^\star e^2 a) \le \gamma(a^\star a)`,
using only the traciality of $`\tau` on $`I`, and the reverse inequality is the same statement for
$`a^\star`. This argument replaces the GNS construction of Brown's proof and uses no von Neumann
algebra.

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, Proposition 3.5.12.
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section Ideal

variable {I : TwoSidedIdeal A} [IsClosed (I : Set A)]

/-- *The extension formula* for a closed ideal: if {lean}`γ` is a positive functional of norm at
most $`\|\tau\|` on {lean}`A` that restricts to a positive functional {lean}`τ` of a closed ideal
{lean}`I`, then $`\gamma(a) = \lim_e \gamma(eae)` along every increasing approximate unit $`e` of
{lean}`I`. See {forward}`tendsto_apply_mul_mul_of_apply_coe_eq'` for the same limit written with
{lean}`τ`. -/
theorem tendsto_apply_mul_mul_of_apply_coe_eq {τ : I →P[ℂ] ℂ}
    {γ : A →P[ℂ] ℂ} (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖) (h : ∀ c : I, γ c = τ c)
    {l : Filter I} (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : I ↦ γ ((e : A) * a * e)) l (𝓝 (γ a)) := by
  simpa [TwoSidedIdeal.starAlgHom_apply] using
    tendsto_apply_map_mul_mul_map I.starAlgHom hγ (by simpa using h) hl a

/-- *The extension formula* for a closed ideal, written with {lean}`τ`:
$`\gamma(a) = \lim_e \tau(eae)` along every increasing approximate unit $`e` of {lean}`I`. -/
theorem tendsto_apply_mul_mul_of_apply_coe_eq' {τ : I →P[ℂ] ℂ}
    {γ : A →P[ℂ] ℂ} (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖) (h : ∀ c : I, γ c = τ c)
    {l : Filter I} (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : I ↦ τ ⟨(e : A) * a * e, I.mul_mem_left _ _ e.property⟩) l (𝓝 (γ a)) :=
  (tendsto_apply_mul_mul_of_apply_coe_eq hγ h hl a).congr fun _ ↦ h _

/-- *Uniqueness of the extension* from a closed ideal: two positive functionals of norm at most
$`\|\tau\|` on {lean}`A` that restrict to the same positive functional {lean}`τ` of a closed ideal
are equal. -/
theorem eq_of_apply_coe_eq {τ : I →P[ℂ] ℂ} {γ₁ γ₂ : A →P[ℂ] ℂ}
    (hγ₁ : ‖(γ₁ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖) (hγ₂ : ‖(γ₂ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖)
    (h₁ : ∀ c : I, γ₁ c = τ c) (h₂ : ∀ c : I, γ₂ c = τ c) : γ₁ = γ₂ :=
  eq_of_apply_map_eq I.starAlgHom
    (fun e a ↦ ⟨⟨(e : A) * a * e, I.mul_mem_left _ _ e.property⟩,
      by simp [TwoSidedIdeal.starAlgHom_apply]⟩) hγ₁ hγ₂
    (by simpa using h₁) (by simpa using h₂)

/-- *Existence of the extension* from a closed ideal: every positive functional on a closed ideal
{lean}`I` of {lean}`A` is the restriction of a positive functional on {lean}`A` of the same norm. -/
theorem exists_apply_coe_eq (τ : I →P[ℂ] ℂ) :
    ∃ γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : I →L[ℂ] ℂ)‖ ∧ ∀ c : I, γ c = τ c := by
  simpa using exists_apply_map_eq I.starAlgHom I.starAlgHom_injective τ

/-- *Extension of positive functionals from closed ideals.* A positive functional {lean}`τ` of a
closed ideal {lean}`I` of {lean}`A` is the restriction of exactly one positive functional on
{lean}`A` of the same norm, given by $`\lim_e \tau(eae)` along every increasing approximate unit of
{lean}`I` ({name}`tendsto_apply_mul_mul_of_apply_coe_eq'`). For a state {lean}`τ`, this is the
unique extension to a state of {lean}`A`. -/
theorem existsUnique_apply_coe_eq (τ : I →P[ℂ] ℂ) :
    ∃! γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : I →L[ℂ] ℂ)‖ ∧ ∀ c : I, γ c = τ c := by
  obtain ⟨γ, hγ, h⟩ := exists_apply_coe_eq τ
  exact ⟨γ, ⟨hγ, h⟩, fun γ' ⟨hγ', h'⟩ ↦ eq_of_apply_coe_eq hγ'.le hγ.le h' h⟩

/-- A positive functional {lean}`γ` on {lean}`A` with $`\|\gamma\| \le \|\tau\|` restricting to a
positive functional {lean}`τ` of a closed ideal {lean}`I` with $`\tau(x \cdot y) = \tau(y \cdot x)`
satisfies $`\operatorname{Re} \gamma(a a^\star) \le \operatorname{Re} \gamma(a^\star a)`. -/
theorem re_apply_mul_star_le_of_apply_coe_eq {τ : I →P[ℂ] ℂ}
    (hτ : ∀ x y : I, τ (x * y) = τ (y * x)) {γ : A →P[ℂ] ℂ}
    (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖) (h : ∀ c : I, γ c = τ c) (a : A) :
    (γ (a * star a)).re ≤ (γ (star a * a)).re := by
  -- `γ(a a⋆) = lim_e τ((ea)(ea)⋆) = lim_e τ((ea)⋆(ea)) = lim_e γ(a⋆ e² a) ≤ γ(a⋆ a)`
  have hl := CStarAlgebra.increasingApproximateUnit (A := I)
  have := hl.neBot
  have hlim := (Complex.continuous_re.tendsto _).comp
    (tendsto_apply_mul_mul_of_apply_coe_eq hγ h hl (a * star a))
  refine le_of_tendsto hlim ?_
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he he1
  have he' : 0 ≤ (e : A) := by exact_mod_cast he
  have he1' : ‖(e : A)‖ ≤ 1 := by exact_mod_cast he1
  let x : I := ⟨(e : A) * a, I.mul_mem_right _ _ e.property⟩
  have hx : γ ((e : A) * (a * star a) * e) = γ (star a * ((e : A) * e) * a) := by
    have h1 : (e : A) * (a * star a) * e = ((x * star x : I) : A) := by
      simp only [MulMemClass.coe_mul, TwoSidedIdeal.coe_star, x, star_mul, he'.star_eq]
      noncomm_ring
    have h2 : star a * ((e : A) * e) * a = ((star x * x : I) : A) := by
      simp only [MulMemClass.coe_mul, TwoSidedIdeal.coe_star, x, star_mul, he'.star_eq]
      noncomm_ring
    rw [h1, h2, h, h, hτ]
  have hee : ‖(e : A) * e‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul he1' he1' (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  have hsa : IsSelfAdjoint ((e : A) * e) := by
    simpa [he'.star_eq] using IsSelfAdjoint.star_mul_self (e : A)
  have hmono : (γ (star a * ((e : A) * e) * a)).re ≤ (γ (‖(e : A) * e‖ • (star a * a))).re :=
    (Complex.le_def.mp (γ.mono (CStarAlgebra.star_left_conjugate_le_norm_smul a _ hsa))).1
  have hnn : 0 ≤ (γ (star a * a)).re :=
    (Complex.le_def.mp (γ.map_nonneg (star_mul_self_nonneg a))).1
  simp only [Function.comp_apply, hx]
  refine hmono.trans ?_
  rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_of_le_one_left hnn hee

/-- *The extension of a tracial functional is tracial.* If a positive functional {lean}`γ` on
{lean}`A` with $`\|\gamma\| \le \|\tau\|` restricts to a positive functional {lean}`τ` of a closed
ideal {lean}`I` with $`\tau(x \cdot y) = \tau(y \cdot x)`, then {lean}`γ (a * b) = γ (b * a)`. -/
theorem map_mul_comm_of_apply_coe_eq {τ : I →P[ℂ] ℂ} (hτ : ∀ x y : I, τ (x * y) = τ (y * x))
    {γ : A →P[ℂ] ℂ} (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖) (h : ∀ c : I, γ c = τ c)
    (a b : A) : γ (a * b) = γ (b * a) := by
  have hle := re_apply_mul_star_le_of_apply_coe_eq hτ hγ h
  have hstar (a : A) : γ (star a * a) = γ (a * star a) := by
    refine Complex.ext ?_ ?_
    · simpa using le_antisymm (by simpa using hle (star a)) (hle a)
    · rw [← (Complex.le_def.mp (γ.map_nonneg (star_mul_self_nonneg a))).2,
        ← (Complex.le_def.mp (γ.map_nonneg (mul_star_self_nonneg a))).2]
  exact (LinearMap.forall_map_mul_comm_iff_forall_map_star_mul_self (γ : A →ₗ[ℂ] ℂ)).mpr
    hstar a b

/-- *The extension of a tracial state is tracial.* If a positive functional {lean}`γ` of norm at
most one on {lean}`A` restricts to a tracial state of a closed ideal {lean}`I`, then {lean}`γ` is a
tracial state. -/
theorem isTracialState_of_apply_coe_eq {τ : I →P[ℂ] ℂ} (hτ : τ.IsTracialState)
    {γ : A →P[ℂ] ℂ} (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ 1) (h : ∀ c : I, γ c = τ c) :
    γ.IsTracialState := by
  have hγτ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : I →L[ℂ] ℂ)‖ := hγ.trans hτ.norm_eq_one.ge
  exact isTracialState_iff.mpr
    ⟨(norm_eq_of_apply_map_eq I.starAlgHom hγτ (by simpa using h)).trans hτ.norm_eq_one,
      map_mul_comm_of_apply_coe_eq hτ.map_mul_comm hγτ h⟩

/-- *Extension of tracial states from closed ideals.* Every tracial state of a closed ideal
{lean}`I` of {lean}`A` extends uniquely to a tracial state of {lean}`A`. -/
theorem IsTracialState.existsUnique_isTracialState_apply_coe_eq {τ : I →P[ℂ] ℂ}
    (hτ : τ.IsTracialState) : ∃! γ : A →P[ℂ] ℂ, γ.IsTracialState ∧ ∀ c : I, γ c = τ c := by
  obtain ⟨γ, ⟨hγ, h⟩, huniq⟩ := existsUnique_apply_coe_eq (A := A) τ
  exact ⟨γ, ⟨isTracialState_of_apply_coe_eq hτ (hγ.trans hτ.norm_eq_one).le h, h⟩,
    fun γ' ⟨hγ', h'⟩ ↦ huniq γ' ⟨hγ'.norm_eq_one.trans hτ.norm_eq_one.symm, h'⟩⟩

end Ideal

end PositiveContinuousLinearMap
