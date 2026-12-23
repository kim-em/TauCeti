/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RowCompact
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Topology.WithTopology
import TauCeti.Analysis.SpecificLimits.MonomialWeight
import TauCeti.Order.Filter.Cofinite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Improvement of radius is compact

Let $`R` be an ultrametric normed commutative ring and $`\sigma` a finite set of variables.
Restricting a series converging on the closed polydisc of polyradii $`s` to a strictly smaller
polydisc of polyradii $`r` (so $`r_i < s_i` for every $`i`) is a completely continuous $`R`-linear
map ({forward}`TauCeti.MvPowerSeries.isCompletelyContinuous_restrictedRadiusCLM`). Its approximants
are truncations to finitely many monomials: outside a finite set of exponents $`t` the weight ratio
$`\prod_i (r_i / s_i)^{t_i}` is small, and the coefficient $`a_t` of a series $`f` satisfies
$`\|a_t\| r^t = \|a_t\| s^t \prod_i (r_i / s_i)^{t_i} \le \|f\|_s \prod_i (r_i / s_i)^{t_i}`. No
completeness of $`R`, no discreteness of its value group and no assumption that the radii are norms
of scalars is needed: the weights are real numbers throughout.

Strictness is essential. Over a complete nontrivial ring, the identity of a restricted-series
algebra in at least one variable is not completely continuous
({forward}`TauCeti.MvPowerSeries.not_isCompletelyContinuous_id_isRestrictedSubring`), because the
monomials are linearly independent, so the algebra is not a finitely generated module
({name}`TauCeti.MvPowerSeries.not_finite_isRestrictedSubring`).

The matrix form of the same phenomenon is the row criterion for maps into the unit-radius
coefficient model $`C_0(\sigma \to_0 \mathbb{N}, R)`. If the image of $`x` under $`u`, a continuous
$`R`-linear map from $`C_0(J, R)` to $`C_0(\sigma \to_0 \mathbb{N}, R)`, is the coefficient family
of a series $`v(x)` restricted at polyradii $`c` with $`\|v x\| \le C \|x\|`, then row $`t` of the
matrix of $`u` is bounded by $`C \|1\| c^{-t}`
({forward}`TauCeti.MvPowerSeries.norm_matrixCoeff_le_of_apply_eq_coeff`, stated for a single row of
an arbitrary target). When every $`c_i > 1` this row majorant tends to zero, so $`u` is row compact
({forward}`TauCeti.MvPowerSeries.isRowCompact_of_apply_eq_coeff`). This applies to $`u` the
coefficient isometry composed with restriction to unit radius and any bounded map into series
restricted at $`c`. Equal polyradii $`c_i = c` give the total-degree bound $`C \|1\| c^{-|t|}`.

The same holds on finitely many charts: for a target $`C_0(\Sigma_k\, \tau_k \to_0 \mathbb{N}, R)`
whose summand $`k` is the coefficient model of a chart in finitely many variables $`\tau_k`, a map
that factors on each chart through series restricted at polyradii $`c_k > 1` is row compact
({forward}`TauCeti.MvPowerSeries.isRowCompact_of_apply_sigma_eq_coeff`). Its row majorants decay
chart by chart, and there are only finitely many charts. Charts without variables contribute a
single row each, so a finite set of such charts gives a finite coefficient model.

## Main results

* {forward}`TauCeti.MvPowerSeries.isCompletelyContinuous_restrictedRadiusCLM`: strict radius
  restriction is completely continuous.
* {forward}`TauCeti.MvPowerSeries.not_isCompletelyContinuous_id_isRestrictedSubring`: equal radii
  give no compactness.
* {forward}`TauCeti.MvPowerSeries.isRowCompact_of_apply_eq_coeff`: maps into the unit-radius
  coefficient model that factor through a strictly larger radius are row compact.
* {forward}`TauCeti.MvPowerSeries.isRowCompact_of_apply_sigma_eq_coeff`: the same on finitely many
  charts.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §§2–3.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127*
  (1997), 417–479, Appendix A.
* S. Bosch, U. Güntzer and R. Remmert, _Non-Archimedean Analysis_, §5.1.1.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]

section Finiteness

/-- Over a complete nontrivial ring, the identity of a restricted-series algebra in at least one
variable is not completely continuous. Hence radius restriction is not completely continuous for
equal polyradii. -/
theorem not_isCompletelyContinuous_id_isRestrictedSubring [Nontrivial R] [CompleteSpace R]
    [Nonempty σ] (c : σ → ℝ) [∀ i, Fact (0 < c i)] :
    ¬(ContinuousLinearMap.id R (IsRestricted.subring (R := R) c)).IsCompletelyContinuous := by
  rw [ContinuousLinearMap.isCompletelyContinuous_id_iff]
  exact not_finite_isRestrictedSubring c

end Finiteness

section Truncation

variable {r : σ → ℝ}

/-- Truncation of a restricted series to the monomials with exponents in a finite set {lean}`S`, as
a linear map. -/
private noncomputable def truncLinearMap (S : Finset (σ →₀ ℕ)) :
    IsRestricted.subring (R := R) r →ₗ[R] IsRestricted.subring (R := R) r :=
  (polynomialToRestricted r).toLinearMap ∘ₗ truncFinset R S ∘ₗ
    { toFun f := (f : MvPowerSeries σ R)
      map_add' _ _ := rfl
      map_smul' a f := coe_smul_isRestrictedSubring a f }

private theorem coeff_truncLinearMap [DecidableEq σ] (S : Finset (σ →₀ ℕ))
    (f : IsRestricted.subring (R := R) r) (t : σ →₀ ℕ) :
    coeff t (truncLinearMap S f : MvPowerSeries σ R) =
      if t ∈ S then coeff t (f : MvPowerSeries σ R) else 0 := by
  simp [truncLinearMap, coeff_truncFinset]

variable [∀ i, Fact (0 < r i)]

/-- Truncation of a restricted series to the monomials with exponents in a finite set {lean}`S`, as
a contractive continuous linear map. -/
private noncomputable def truncCLM (S : Finset (σ →₀ ℕ)) :
    IsRestricted.subring (R := R) r →L[R] IsRestricted.subring (R := R) r where
  toLinearMap := truncLinearMap S
  cont := AddMonoidHomClass.continuous_of_bound (truncLinearMap S) 1 fun f ↦ by
    classical
    rw [one_mul, norm_le_iff]
    intro t
    rw [coeff_truncLinearMap]
    split_ifs
    · exact norm_coeff_mul_prod_le f t
    · simp

private theorem coeff_truncCLM [DecidableEq σ] (S : Finset (σ →₀ ℕ))
    (f : IsRestricted.subring (R := R) r) (t : σ →₀ ℕ) :
    coeff t (truncCLM S f : MvPowerSeries σ R) =
      if t ∈ S then coeff t (f : MvPowerSeries σ R) else 0 :=
  coeff_truncLinearMap S f t

/-- A truncation has finite rank: its values are combinations of the monomials indexed by {lean}`S`.
-/
private theorem isFiniteRank_truncCLM (S : Finset (σ →₀ ℕ)) :
    ((truncCLM S : IsRestricted.subring (R := R) r →L[R] IsRestricted.subring (R := R) r) :
      IsRestricted.subring (R := R) r →ₗ[R] IsRestricted.subring (R := R) r).IsFiniteRank := by
  refine LinearMap.isFiniteRank_iff_forall_mem.2
    ⟨_, Submodule.fg_span (S.finite_toSet.image
      fun t ↦ polynomialToRestricted r (MvPolynomial.monomial t (1 : R))), fun f ↦ ?_⟩
  simp only [truncCLM, truncLinearMap, LinearMap.coe_comp,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, AlgHom.toLinearMap_apply,
    truncFinset_apply, map_sum]
  refine Submodule.sum_mem _ fun t ht ↦ ?_
  rw [← mul_one (coeff t _), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

end Truncation

section RadiusRestriction

variable {r s : σ → ℝ} [∀ i, Fact (0 < r i)] [∀ i, Fact (0 < s i)]

/-- *Improvement of radius is completely continuous.* Over finitely many variables, restricting
series from polyradii {lean}`s` to polyradii {lean}`r` with $`r_i < s_i` for every $`i` is a uniform
limit of continuous linear maps of finite rank, namely truncations to finitely many monomials. -/
theorem isCompletelyContinuous_restrictedRadiusCLM [Finite σ] (hrs : ∀ i, r i < s i) :
    (restrictedRadiusCLM (R := R) fun i ↦ (hrs i).le).IsCompletelyContinuous := by
  classical
  rw [ContinuousLinearMap.isCompletelyContinuous_iff]
  intro ε hε
  have hs (i : σ) : 0 < s i := Fact.out
  -- Outside a finite set `S` of exponents, the weight ratio `∏ (rᵢ / sᵢ) ^ tᵢ` is at most `ε`.
  have hS := eventually_cofinite.1 ((Finsupp.tendsto_prod_pow_cofinite_nhds_zero
    (w := fun i ↦ r i / s i) (fun i ↦ div_nonneg (Fact.out : 0 < r i).le (hs i).le)
    fun i ↦ (div_lt_one (hs i)).2 (hrs i)).eventually (ge_mem_nhds hε))
  refine ⟨(truncCLM hS.toFinset).comp (restrictedRadiusCLM fun i ↦ (hrs i).le),
    (isFiniteRank_truncCLM _).comp_right _, fun f ↦ ?_⟩
  rw [norm_le_iff]
  intro t
  simp only [AddSubgroupClass.coe_sub, map_sub, ContinuousLinearMap.comp_apply, coeff_truncCLM,
    restrictedRadiusCLM_apply, coe_restrictedRadiusHom, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  -- The truncation keeps exactly the coefficients whose weight ratio exceeds `ε`.
  split_ifs with ht
  · rw [sub_zero]
    have hrst : t.prod (r · ^ ·) = t.prod (s · ^ ·) * t.prod fun i n ↦ (r i / s i) ^ n := by
      rw [← Finsupp.prod_mul]
      exact Finsupp.prod_congr fun i _ ↦ by rw [← mul_pow, mul_div_cancel₀ _ (hs i).ne']
    rw [hrst, ← mul_assoc, mul_comm ε]
    exact mul_le_mul (norm_coeff_mul_prod_le f t) ht
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (div_nonneg (Fact.out : 0 < r i).le (hs i).le) _)
      (norm_nonneg f)
  · rw [sub_self, norm_zero, zero_mul]
    positivity

end RadiusRestriction

section RowCompact

variable {J : Type*} [TopologicalSpace J] [DiscreteTopology J] [DecidableEq J]
  {c : σ → ℝ} [∀ i, Fact (0 < c i)]

/-- *Row bound from a larger radius.* Let {lean}`u : C₀(J, R) →L[R] C₀(I, R)` and let {lean}`i` be
an output index at which $`u(x)` is the coefficient of $`X^t` in a series $`v(x)` restricted at
polyradii {lean}`c`, with $`\|v x\| \le C \|x\|`. Then the entries of row {lean}`i` of the matrix of
{lean}`u` are bounded by $`C \|1\| c^{-t}`. -/
theorem norm_matrixCoeff_le_of_apply_eq_coeff {I : Type*} [TopologicalSpace I]
    {u : C₀(J, R) →L[R] C₀(I, R)} {i : I} {t : σ →₀ ℕ}
    (v : C₀(J, R) → IsRestricted.subring (R := R) c)
    (hu : ∀ x, u x i = coeff t (v x : MvPowerSeries σ R))
    {C : ℝ} (hv : ∀ x, ‖v x‖ ≤ C * ‖x‖) (j : J) :
    ‖u.matrixCoeff i j‖ ≤ C * ‖(1 : R)‖ * (t.prod (c · ^ ·))⁻¹ := by
  rw [ContinuousLinearMap.matrixCoeff_apply, hu, le_mul_inv_iff₀ (prod_pow_pos t)]
  calc _ ≤ ‖v (ZeroAtInftyContinuousMap.single j 1)‖ := norm_coeff_mul_prod_le _ t
    _ ≤ _ := by
      simpa [ZeroAtInftyContinuousMap.norm_single] using hv (ZeroAtInftyContinuousMap.single j 1)

omit [IsUltrametricDist R] in
/-- Over finitely many variables and polyradii $`c_i > 1`, the row majorants $`C \|1\| c^{-t}` tend
to zero along the cofinite filter of the exponents $`t`. -/
private theorem tendsto_mul_inv_prod_pow [Finite σ] (hc : ∀ i, 1 < c i) (C : ℝ) :
    Tendsto (fun t : WithDiscreteTopology (σ →₀ ℕ) ↦
      C * ‖(1 : R)‖ * (t.ofTopology.prod (c · ^ ·))⁻¹) cofinite (𝓝 0) := by
  have hc0 (i : σ) : 0 < c i := Fact.out
  have hw := Finsupp.tendsto_prod_pow_cofinite_nhds_zero (w := fun i ↦ (c i)⁻¹)
    (fun i ↦ (inv_pos.2 (hc0 i)).le) fun i ↦ inv_lt_one_of_one_lt₀ (hc i)
  have h := (hw.comp (WithTopology.ofTopology_injective (t := ⊥)).tendsto_cofinite).const_mul
    (C * ‖(1 : R)‖)
  rw [mul_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply, Finsupp.prod, inv_pow, Finset.prod_inv_distrib]

/-- *Maps factoring through a larger radius are row compact.* Over finitely many variables, let
$`u`, a continuous $`R`-linear map from $`C_0(J, R)` to $`C_0(\sigma \to_0 \mathbb{N}, R)`, send
each $`x` to the coefficient family of a series $`v(x)` restricted at polyradii {lean}`c` with every
$`c_i > 1`, where $`\|v x\| \le C \|x\|`. Then {lean}`u` is row compact. In other words, a bounded
map into series restricted at {lean}`c`, followed by restriction to unit radius and the coefficient
isometry, is row compact. -/
theorem isRowCompact_of_apply_eq_coeff [Finite σ] (hc : ∀ i, 1 < c i)
    {u : C₀(J, R) →L[R] C₀(WithDiscreteTopology (σ →₀ ℕ), R)}
    (v : C₀(J, R) → IsRestricted.subring (R := R) c)
    (hu : ∀ x t, u x (.toTopology ⊥ t) = coeff t (v x : MvPowerSeries σ R))
    {C : ℝ} (hv : ∀ x, ‖v x‖ ≤ C * ‖x‖) : u.IsRowCompact :=
  ContinuousLinearMap.isRowCompact_of_norm_matrixCoeff_le (tendsto_mul_inv_prod_pow hc C)
    fun i j ↦ by
      rcases i with ⟨t⟩
      exact norm_matrixCoeff_le_of_apply_eq_coeff v (hu · t) hv j

/-- *Maps factoring through a larger radius on finitely many charts are row compact.* Let
$`u \colon C_0(J, R) \to_{L[R]} C_0(\Sigma_k\, (\tau_k \to_0 \mathbb{N}), R)` be a continuous
$`R`-linear map into the coefficient models of finitely many charts, each in
finitely many variables $`\tau_k`. Suppose that on chart $`k` each $`u(x)` is the
coefficient family of a series $`v_k x` restricted at polyradii $`c_k` with every $`c_{ki} > 1`,
where $`\|v_k x\| \le C_k \|x\|`. Then {lean}`u` is row compact: row $`(k, t)` is bounded by
$`C_k \|1\| c_k^{-t}` ({name}`TauCeti.MvPowerSeries.norm_matrixCoeff_le_of_apply_eq_coeff`). -/
theorem isRowCompact_of_apply_sigma_eq_coeff {ι : Type*} [Finite ι] {τ : ι → Type*}
    [∀ k, Finite (τ k)] {c : (k : ι) → τ k → ℝ} [∀ k i, Fact (0 < c k i)]
    (hc : ∀ k i, 1 < c k i)
    {u : C₀(J, R) →L[R] C₀(Σ k, WithDiscreteTopology (τ k →₀ ℕ), R)}
    (v : (k : ι) → C₀(J, R) → IsRestricted.subring (R := R) (c k))
    (hu : ∀ x k t, u x ⟨k, .toTopology ⊥ t⟩ = coeff t (v k x : MvPowerSeries (τ k) R))
    {C : ι → ℝ} (hv : ∀ k x, ‖v k x‖ ≤ C k * ‖x‖) : u.IsRowCompact :=
  ContinuousLinearMap.isRowCompact_of_norm_matrixCoeff_le
    (r := fun i ↦ C i.1 * ‖(1 : R)‖ * (i.2.ofTopology.prod (c i.1 · ^ ·))⁻¹)
    (tendsto_cofinite_sigma_iff.2 fun k ↦ tendsto_mul_inv_prod_pow (hc k) (C k)) fun i j ↦ by
      rcases i with ⟨k, ⟨t⟩⟩
      exact norm_matrixCoeff_le_of_apply_eq_coeff (v k) (hu · k t) (hv k) j

end RowCompact

end TauCeti.MvPowerSeries
