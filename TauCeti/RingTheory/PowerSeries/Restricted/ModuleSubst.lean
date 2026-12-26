/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.Restricted
import scripts.DocRoles

set_option doc.verso true

/-!
# Substituting an integral restricted series into a module-valued restricted series

Let $`E` be a complete ultrametric normed $`\mathbb{Z}_p`-module on which $`\mathbb{Z}_p` acts
contractively, and let $`c : \mathbb{N} \to E` tend to zero, so that $`f(y) = \sum_k y^k \cdot c_k`
is a restricted series on the closed unit disc $`\mathbb{Z}_p` with coefficients in $`E`. Let
$`G = \sum_n g_n X^n` be a power series over $`\mathbb{Z}_p` whose coefficients tend to zero, so
that $`G` maps $`\mathbb{Z}_p` to itself. Then $`f \circ G` is again a restricted series with
coefficients in $`E`: its $`n`-th coefficient is

$`(f \circ G)_n = \sum_k [X^n](G^k) \cdot c_k` ({forward}`PowerSeries.substCoeff` applied to $`G`,
$`c` and $`n`),

these coefficients tend to zero ({forward}`PowerSeries.tendsto_substCoeff`), and at every
$`w \in \mathbb{Z}_p`

$`\sum_n w^n \cdot (f \circ G)_n = \sum_k G(w)^k \cdot c_k = f(G(w))`
({forward}`PowerSeries.hasSum_pow_smul_substCoeff`).

The coefficients $`[X^n] (G^k)` lie in $`\mathbb{Z}_p`, so they have norm at most one, and for each
fixed $`k` they tend to zero in $`n`. Hence the double family $`[X^n] (G^k) \cdot c_k` tends to zero
along the cofinite filter of $`\mathbb{N} \times \mathbb{N}`, and in the complete ultrametric module
$`E` it can be summed in either order. Summing over $`n` first evaluates $`G^k` at $`w`, which is
$`G(w)^k` because evaluation of restricted series is multiplicative
({name}`PowerSeries.IsRestricted.evalAt_mul`).

The coefficient module $`E` is only a $`\mathbb{Z}_p`-module, and need not be commutative or even a
ring: this is the form in which the substitution acts on the power series of the analytic stages
$`\operatorname{AnalyticStage}(p, h, E)`, whose coefficients lie in such a module. It changes the
coordinate of a disc by an integral analytic map, as in the passage between the multiplicative
coordinate $`1 + p^m w` and the logarithmic coordinate $`\log(1 + p^m(w)) / p^m` on the principal
units of $`\mathbb{Z}_p`.

## Main definitions

* {forward}`PowerSeries.substCoeff` applied to $`G` and $`c`: the coefficients of
  $`\sum_k G^k \cdot c_k`.

## Main results

* {forward}`PowerSeries.norm_substCoeff_le`: a uniform bound on the $`c_k` bounds the new
  coefficients.
* {forward}`PowerSeries.tendsto_substCoeff`: the new coefficients tend to zero.
* {forward}`PowerSeries.hasSum_pow_smul_substCoeff`: the new series evaluates to
  $`\sum_k G(w)^k \cdot c_k`.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.4.
-/

public section

open Filter Topology

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E]

/-- The coefficients of the substitution of $`G \in \mathbb{Z}_p[\![X]\!]` into the {lean}`E`-valued
series $`\sum_k c_k X^k`: the {lean}`n`-th coefficient of $`\sum_k G^k \cdot c_k` is
$`\sum_k [X^n](G^k) \cdot c_k`. -/
noncomputable def substCoeff (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n : ℕ) : E :=
  ∑' k, coeff n (G ^ k) • c k

theorem substCoeff_def (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n : ℕ) :
    G.substCoeff c n = ∑' k, coeff n (G ^ k) • c k :=
  (rfl)

variable [IsBoundedSMul ℤ_[p] E]

/-- Every term $`[X^n] (G^k) \cdot c_k` has norm at most $`\|c_k\|`, since $`\mathbb{Z}_p` lies in
the unit ball. -/
private theorem norm_coeff_pow_smul_le (G : ℤ_[p]⟦X⟧) (c : ℕ → E) (n k : ℕ) :
    ‖coeff n (G ^ k) • c k‖ ≤ ‖c k‖ :=
  (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))

/-- *Joint decay.* If {lean}`G` is restricted at the unit radius and $`c_k \to 0`, then
$`[X^n] (G^k) \cdot c_k` tends to zero along the cofinite filter of $`\mathbb{N} \times \mathbb{N}`.
-/
private theorem tendsto_coeff_pow_smul {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c cofinite (𝓝 0)) :
    Tendsto (fun kn : ℕ × ℕ ↦ coeff kn.2 (G ^ kn.1) • c kn.1) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hbig : {k | ¬‖c k‖ < ε}.Finite :=
    eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp hc ε hε)
  -- For each of the finitely many `k` with `‖cₖ‖ ≥ ε`, only finitely many `n` give a large term.
  have hfin : ∀ k, {n | ¬‖coeff n (G ^ k) • c k‖ < ε}.Finite := fun k ↦ by
    have ht : Tendsto (fun n ↦ coeff n (G ^ k) • c k) cofinite (𝓝 0) := by
      -- The coefficients of `Gᵏ` are its terms at `x = 1`.
      have h1 := (tendsto_smul_pow_cofinite_iff_isRestricted (x := (1 : ℤ_[p]))).mpr
        (by simpa using hG.pow k)
      simpa only [one_pow, smul_eq_mul, mul_one, zero_smul] using h1.smul_const (c k)
    exact eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp ht ε hε)
  refine eventually_cofinite.mpr <| (hbig.biUnion fun k _ ↦
    (hfin k).image (Prod.mk k)).subset fun kn hkn ↦ ?_
  have hk : ¬‖c kn.1‖ < ε := fun hk ↦ hkn ((norm_coeff_pow_smul_le G c _ _).trans_lt hk)
  exact Set.mem_biUnion hk ⟨kn.2, hkn, rfl⟩

variable [IsUltrametricDist E]

/-- A uniform bound $`\|c_k\| \le C` bounds every coefficient of the substituted series by
{name}`C`. -/
theorem norm_substCoeff_le (G : ℤ_[p]⟦X⟧) {c : ℕ → E} {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ k, ‖c k‖ ≤ C) (n : ℕ) : ‖G.substCoeff c n‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun k ↦
    (norm_coeff_pow_smul_le G c n k).trans (hc k)

/-- *The substituted coefficients tend to zero.* If $`G \in \mathbb{Z}_p[\![X]\!]` is restricted at
the unit radius and $`c_k \to 0`, then the coefficients $`\sum_k [X^n](G^k) \cdot c_k` of
$`\sum_k G^k \cdot c_k` tend to zero. -/
theorem tendsto_substCoeff {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c cofinite (𝓝 0)) : Tendsto (G.substCoeff c) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  -- Only finitely many terms of the double family have norm at least `ε / 2`; beyond the largest
  -- column index among them, every term of the column is smaller.
  have hbad := eventually_cofinite.mp
    (NormedAddGroup.tendsto_nhds_zero.mp (tendsto_coeff_pow_smul hG hc) (ε / 2) (half_pos hε))
  filter_upwards [(hbad.image Prod.snd).eventually_cofinite_notMem] with n hn
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le
    fun k ↦ ?_).trans_lt (half_lt_self hε)
  by_contra hlt
  exact hn ⟨(k, n), fun h ↦ hlt h.le, rfl⟩

variable [CompleteSpace E]

/-- *Evaluation of the substituted series.* If $`G \in \mathbb{Z}_p[\![X]\!]` is restricted at the
unit radius and $`c_k \to 0`, then at every $`w \in \mathbb{Z}_p` the series
$`\sum_n w^n \cdot \left(\sum_k [X^n](G^k) \cdot c_k\right)` converges to
$`\sum_k G(w)^k \cdot c_k`, the value of $`\sum_k y^k \cdot c_k` at $`y = G(w)`. -/
theorem hasSum_pow_smul_substCoeff {G : ℤ_[p]⟦X⟧} (hG : G.IsRestricted 1) {c : ℕ → E}
    (hc : Tendsto c cofinite (𝓝 0)) (w : ℤ_[p]) :
    HasSum (fun n ↦ w ^ n • G.substCoeff c n) (∑' k, G.evalAt w ^ k • c k) := by
  set F : ℕ × ℕ → E := fun kn ↦ w ^ kn.2 • (coeff kn.2 (G ^ kn.1) • c kn.1) with hF
  have hFt : Tendsto F cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun kn ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_coeff_pow_smul hG hc))
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))
  have hFs : HasSum F (∑' kn, F kn) :=
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hFt).hasSum
  have hw : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
  -- Summing each row `k` evaluates `Gᵏ` at `w`.
  have hrow : ∀ k, HasSum (fun n ↦ F (k, n)) (G.evalAt w ^ k • c k) := fun k ↦ by
    have hGk : (G ^ k).IsRestricted 1 := hG.pow k
    rw [← hG.evalAt_pow k hw]
    refine ((hGk.hasSum_evalAt hw).smul_const (c k)).congr_fun fun n ↦ ?_
    simp only [hF, smul_eq_mul, mul_comm (coeff n (G ^ k)), mul_smul]
  -- Summing each column `n` gives `wⁿ` times the substituted coefficient.
  have hcol : ∀ n, HasSum (fun k ↦ F (k, n)) (w ^ n • G.substCoeff c n) := fun n ↦ by
    have hs : Summable fun k ↦ coeff n (G ^ k) • c k :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
        squeeze_zero_norm (norm_coeff_pow_smul_le G c n) (tendsto_zero_iff_norm_tendsto_zero.mp hc)
    exact hs.hasSum.const_smul (w ^ n)
  have h₁ := hFs.prod_fiberwise hrow
  have h₂ := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hFs).prod_fiberwise hcol
  rwa [← h₁.tsum_eq] at h₂

end PowerSeries
