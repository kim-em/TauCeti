/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak continuity of free cumulants and free additive convolution

The free cumulants $`\kappa_n(\mu)` of a measure $`\mu` on $`\mathbb{R}` and its moments
$`m_k(\mu) = \int x^k \, d\mu` determine each other through finitely many terms: for $`n \ge 1`,
$`\kappa_n(\mu)` is a polynomial in the moments of orders $`1, \ldots, n` and $`m_n(\mu)` is a
polynomial in the free cumulants of orders $`1, \ldots, n`, while $`\kappa_0(\mu) = 1` for every
$`\mu`. Hence the moments of positive order of a family of measures converge if and only if their
free cumulants of positive order do. This turns the method of moments into a _method of free
cumulants_: a family of probability measures whose even moments are eventually finite and whose free
cumulants converge to those of a moment-determinate law converges weakly to it.

Free cumulants linearize free additive convolution:
$`\kappa_n(\mu \boxplus \nu) = \kappa_n(\mu) + \kappa_n(\nu)` for $`n \ge 1` and compactly supported
probability measures $`\mu` and $`\nu`. This gives the continuity of $`\boxplus`. For compactly
supported probability measures, convergence of the moments of positive order of $`\mu_i` and
$`\nu_i` to those of $`\mu` and $`\nu` implies convergence of the moments of $`\mu_i \boxplus \nu_i`
to those of $`\mu \boxplus \nu`, and so weak convergence of $`\mu_i \boxplus \nu_i` to
$`\mu \boxplus \nu`; no common bound on the supports is needed. When the supports of the $`\mu_i`
and the $`\nu_i` lie in a common compact set, weak convergence of the factors implies convergence of
their moments, so free additive convolution is weakly continuous on probability measures with
uniformly bounded supports. The same holds for the free convolution powers $`\mu^{\boxplus N}`.

## Main results

* {forward}`MeasureTheory.Measure.tendsto_freeCumulant_of_tendsto_integral_pow` and
  {forward}`MeasureTheory.Measure.tendsto_integral_pow_of_tendsto_freeCumulant`: the free cumulant
  of order $`n` converges when the moments of orders $`1, \ldots, n` do; conversely, for $`n \ge 1`
  the moment of order $`n` converges when the free cumulants of orders $`1, \ldots, n` do.
* {forward}`MeasureTheory.ProbabilityMeasure.tendsto_freeCumulant_of_tendsto`: free cumulants
  converge along a weakly convergent family of probability measures concentrated on a common compact
  set.
* {forward}`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_freeCumulant`: the method of free
  cumulants for a moment-determinate limit and a family whose even moments are eventually
  finite.
* {forward}`MeasureTheory.ProbabilityMeasure.tendsto_integral_pow_freeConv` and
  {forward}`MeasureTheory.ProbabilityMeasure.tendsto_freeConv_of_tendsto_integral_pow`: convergence
  of the moments, and weak convergence, of $`\mu_i \boxplus \nu_i` from convergence of the moments
  of positive order of compactly supported factors.
* {forward}`MeasureTheory.ProbabilityMeasure.tendsto_freeConv`: weak continuity of free additive
  convolution on probability measures supported in a common compact set.
* {forward}`MeasureTheory.ProbabilityMeasure.tendsto_freeConvPow_of_tendsto_integral_pow` and
  {forward}`MeasureTheory.ProbabilityMeasure.tendsto_freeConvPow`: the same for the free convolution
  powers $`\mu \mapsto \mu^{\boxplus N}`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lectures 11 and 12.
* H. Bercovici, D. Voiculescu, _Free convolution of measures with unbounded support_, Indiana
  Univ. Math. J. 42 (1993), for the continuity of $`\boxplus` without a bound on the supports.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι}

namespace MeasureTheory.Measure

/-! ### Free cumulants and moments -/

/-- *Free cumulants are continuous in the moments.* If the moments of orders $`1, \ldots, n` of
measures $`\mu_i` on $`\mathbb{R}` converge to those of {lean}`μ`, then
$`\kappa_n(\mu_i) \to \kappa_n(\mu)`. The moments of order $`0` need not converge: the blocks of a
partition are nonempty, so $`\kappa_n` involves only moments of positive order. -/
theorem tendsto_freeCumulant_of_tendsto_integral_pow {μs : ι → Measure ℝ} {μ : Measure ℝ}
    {n : ℕ}
    (h : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂μs i) l (𝓝 (∫ x, x ^ k ∂μ))) :
    Tendsto (fun i ↦ (μs i).freeCumulant n) l (𝓝 (μ.freeCumulant n)) := by
  simp_rw [freeCumulant_eq_sum_mu_mul_prod_integral_pow]
  exact tendsto_finsetSum _ fun π _ ↦ (tendsto_finsetProd _ fun B hB ↦
    h _ (π.val.nonempty_of_mem_parts hB).card_ne_zero
      ((card_le_univ B).trans (Fintype.card_fin n).le)).const_mul _

/-- *Moments are continuous in the free cumulants.* If $`n \ge 1` and the free cumulants of orders
$`1, \ldots, n` of measures $`\mu_i` on $`\mathbb{R}` converge to those of {lean}`μ`, then
$`\int x^n \, d\mu_i \to \int x^n \, d\mu`. For $`n = 0` the moment is the total mass, which the
free cumulants do not see. -/
theorem tendsto_integral_pow_of_tendsto_freeCumulant {μs : ι → Measure ℝ} {μ : Measure ℝ}
    {n : ℕ} (hn : n ≠ 0)
    (h : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ (μs i).freeCumulant k) l (𝓝 (μ.freeCumulant k))) :
    Tendsto (fun i ↦ ∫ x, x ^ n ∂μs i) l (𝓝 (∫ x, x ^ n ∂μ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have key (ν : Measure ℝ) : ∫ x, x ^ n ∂ν =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin n)),
        ∏ B ∈ π.val.parts, ν.freeCumulant #B := by
    simpa using integral_pow_card_eq_sum_prod_freeCumulant ν (univ_nonempty (α := Fin n))
  simp_rw [key]
  exact tendsto_finsetSum _ fun π _ ↦ tendsto_finsetProd _ fun B hB ↦
    h _ (π.val.nonempty_of_mem_parts hB).card_ne_zero
      ((card_le_univ B).trans (Fintype.card_fin n).le)

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-! ### Free cumulants and weak convergence -/

/-- *Free cumulants along weak convergence.* If probability measures $`\mu_i \to \mu` weakly on
$`\mathbb{R}` and eventually every $`\mu_i` is concentrated on a fixed compact set {lean}`K`, then
every free cumulant converges: $`\kappa_n(\mu_i) \to \kappa_n(\mu)`. -/
theorem tendsto_freeCumulant_of_tendsto {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {K : Set ℝ} (hK : IsCompact K)
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0) (n : ℕ) :
    Tendsto (fun i ↦ (μs i : Measure ℝ).freeCumulant n) l
      (𝓝 ((μ : Measure ℝ).freeCumulant n)) :=
  Measure.tendsto_freeCumulant_of_tendsto_integral_pow fun k _ _ ↦
    tendsto_integral_pow_of_tendsto h hK hμs k

/-- *The method of free cumulants.* Let $`\mu_i` and {lean}`μ` be probability measures on
$`\mathbb{R}` such that {lean}`μ` is determined by its moments, every even moment of $`\mu_i` is
eventually finite, and $`\kappa_n(\mu_i) \to \kappa_n(\mu)` for every $`n \ge 1`. Then
$`\mu_i \to \mu` weakly. -/
theorem tendsto_of_tendsto_freeCumulant {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ).IsMomentDeterminate)
    (hμs : ∀ n, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ (2 * n)) (μs i : Measure ℝ))
    (h : ∀ n ≠ 0, Tendsto (fun i ↦ (μs i : Measure ℝ).freeCumulant n) l
      (𝓝 ((μ : Measure ℝ).freeCumulant n))) :
    Tendsto μs l (𝓝 μ) := by
  refine tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hμ hμs fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using tendsto_const_nhds
  · exact Measure.tendsto_integral_pow_of_tendsto_freeCumulant hn fun k hk _ ↦ h k hk

/-! ### Free additive convolution -/

/-- *Moments of free convolutions.* Let $`\mu_i`, $`\nu_i`, {lean}`μ` and {lean}`ν` be probability
measures on $`\mathbb{R}`, with {lean}`μ` and {lean}`ν` compactly supported and $`\mu_i` and
$`\nu_i` eventually compactly supported. If the moments of orders $`1, \ldots, n` of $`\mu_i` and
$`\nu_i` converge to those of {lean}`μ` and {lean}`ν`, then the moment of order {lean}`n` of
$`\mu_i \boxplus \nu_i` converges to that of $`\mu \boxplus \nu`. No common bound on the supports is
needed. -/
theorem tendsto_integral_pow_freeConv {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ᶠ i in l, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ᶠ i in l, IsCompact (νs i : Measure ℝ).support)
    (hμ : IsCompact (μ : Measure ℝ).support) (hν : IsCompact (ν : Measure ℝ).support) {n : ℕ}
    (hμn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    (hνn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ)))) :
    Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ).freeConv (νs i)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ).freeConv ν)) := by
  have := Measure.isProbabilityMeasure_freeConv hμ hν
  rcases eq_or_ne n 0 with rfl | hn
  · -- The moment of order `0` is the total mass `1`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμs, hνs] with i hi hj
    have := Measure.isProbabilityMeasure_freeConv hi hj
    simp
  refine Measure.tendsto_integral_pow_of_tendsto_freeCumulant hn fun k hk₀ hk ↦ ?_
  -- Free cumulants of order `k ≥ 1` add up under free convolution.
  rw [Measure.freeCumulant_freeConv hμ hν hk₀]
  refine ((Measure.tendsto_freeCumulant_of_tendsto_integral_pow fun j hj₀ hj ↦
    hμn j hj₀ (hj.trans hk)).add (Measure.tendsto_freeCumulant_of_tendsto_integral_pow
    fun j hj₀ hj ↦ hνn j hj₀ (hj.trans hk))).congr' ?_
  filter_upwards [hμs, hνs] with i hi hj
  rw [Measure.freeCumulant_freeConv hi hj hk₀]

/-- *Weak convergence of free convolutions from convergence of moments.* Let $`\mu_i`, $`\nu_i`,
{lean}`μ` and {lean}`ν` be compactly supported probability measures on $`\mathbb{R}`. If every
moment of positive order of $`\mu_i` and of $`\nu_i` converges to the corresponding moment of
{lean}`μ` and of {lean}`ν`, then $`\mu_i \boxplus \nu_i \to \mu \boxplus \nu` weakly. No common
bound on the supports is needed. -/
theorem tendsto_freeConv_of_tendsto_integral_pow {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hν : IsCompact (ν : Measure ℝ).support)
    (hμn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ))))
    (hνn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(ν : Measure ℝ)))) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConv (νs i),
        Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConv ν, Measure.isProbabilityMeasure_freeConv hμ hν⟩) := by
  refine tendsto_of_tendsto_integral_pow (Measure.isCompact_support_freeConv _ _)
    Measure.measure_compl_support (fun n ↦ .of_forall fun i ↦ ?_) fun n ↦
      tendsto_integral_pow_freeConv (.of_forall hμs) (.of_forall hνs) hμ hν
        (fun k hk _ ↦ hμn k hk) fun k hk _ ↦ hνn k hk
  have := Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)
  exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero
    (Measure.isCompact_support_freeConv _ _) Measure.measure_compl_support (by fun_prop)

/-- *Weak continuity of free additive convolution on uniformly bounded supports.* Let $`\mu_i`,
$`\nu_i`, {lean}`μ` and {lean}`ν` be compactly supported probability measures on $`\mathbb{R}`, with
$`\mu_i` and $`\nu_i` eventually concentrated on a common compact set {lean}`K`. If $`\mu_i \to \mu`
and $`\nu_i \to \nu` weakly, then $`\mu_i \boxplus \nu_i \to \mu \boxplus \nu` weakly. -/
theorem tendsto_freeConv {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hν : IsCompact (ν : Measure ℝ).support) {K : Set ℝ} (hK : IsCompact K)
    (hμK : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0) (hνK : ∀ᶠ i in l, (νs i : Measure ℝ) Kᶜ = 0)
    (hμt : Tendsto μs l (𝓝 μ)) (hνt : Tendsto νs l (𝓝 ν)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConv (νs i),
        Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConv ν, Measure.isProbabilityMeasure_freeConv hμ hν⟩) :=
  tendsto_freeConv_of_tendsto_integral_pow hμs hνs hμ hν
    (fun n _ ↦ tendsto_integral_pow_of_tendsto hμt hK hμK n)
    fun n _ ↦ tendsto_integral_pow_of_tendsto hνt hK hνK n

/-! ### Free convolution powers -/

/-- *Weak convergence of free convolution powers from convergence of moments.* Let $`\mu_i` and
{lean}`μ` be compactly supported probability measures on $`\mathbb{R}`. If every moment of positive
order of $`\mu_i` converges to the corresponding moment of {lean}`μ`, then
$`\mu_i^{\boxplus N} \to \mu^{\boxplus N}` weakly for every {lean}`N`. No common bound on the
supports is needed. -/
theorem tendsto_freeConvPow_of_tendsto_integral_pow {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hμ : IsCompact (μ : Measure ℝ).support)
    (h : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ)))) (N : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConvPow N,
        Measure.isProbabilityMeasure_freeConvPow (hμs i) N⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow hμ N⟩) := by
  have := Measure.isProbabilityMeasure_freeConvPow hμ N
  have hdet : ((μ : Measure ℝ).freeConvPow N).IsMomentDeterminate :=
    .of_isCompact_of_measure_compl_eq_zero (Measure.isCompact_support_freeConvPow _ N)
      Measure.measure_compl_support
  refine tendsto_of_tendsto_freeCumulant hdet (fun n ↦ .of_forall fun i ↦ ?_) fun n hn ↦ ?_
  · have := Measure.isProbabilityMeasure_freeConvPow (hμs i) N
    exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero
      (Measure.isCompact_support_freeConvPow _ N) Measure.measure_compl_support (by fun_prop)
  -- `κ_n(μ^{⊞N}) = N κ_n(μ)` for `n ≥ 1`.
  have hlim := (Measure.tendsto_freeCumulant_of_tendsto_integral_pow (n := n) fun k hk _ ↦
    h k hk).const_mul (N : ℝ)
  rw [← Measure.freeCumulant_freeConvPow hμ hn N] at hlim
  exact hlim.congr fun i ↦ (Measure.freeCumulant_freeConvPow (hμs i) hn N).symm

/-- *Weak continuity of free convolution powers on uniformly bounded supports.* Let $`\mu_i` and
{lean}`μ` be compactly supported probability measures on $`\mathbb{R}`, with $`\mu_i` eventually
concentrated on a common compact set {lean}`K`. If $`\mu_i \to \mu` weakly, then
$`\mu_i^{\boxplus N} \to \mu^{\boxplus N}` weakly for every {lean}`N`. -/
theorem tendsto_freeConvPow {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    {K : Set ℝ} (hK : IsCompact K) (hμK : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0)
    (h : Tendsto μs l (𝓝 μ)) (N : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConvPow N,
        Measure.isProbabilityMeasure_freeConvPow (hμs i) N⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow hμ N⟩) :=
  tendsto_freeConvPow_of_tendsto_integral_pow hμs hμ
    (fun n _ ↦ tendsto_integral_pow_of_tendsto h hK hμK n) N

end MeasureTheory.ProbabilityMeasure
