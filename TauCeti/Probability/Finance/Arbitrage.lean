/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Arbitrage and martingale measures for simple strategies

A trade with initial cost $`v` and terminal wealth $`V` is an *arbitrage* under a probability
measure $`P` ({forward}`TauCeti.Finance.IsArbitrage`) if it costs nothing almost surely, never ends
with a loss almost surely, and ends with a gain with positive probability. The notion depends only
on the null sets of $`P` ({forward}`TauCeti.Finance.isArbitrage_iff_of_absolutelyContinuous`) and
not on the unit of account ({forward}`TauCeti.Finance.isArbitrage_mul_iff`); in particular an
arbitrage by a self-financing strategy can be measured in bonds
({forward}`TauCeti.Finance.IsSelfFinancing.isArbitrage_iff_discounted`). An arbitrage with
integrable terminal wealth has positive expected terminal wealth
({forward}`TauCeti.Finance.IsArbitrage.integral_pos`).

This file proves the easy half of the fundamental theorem of asset pricing for the simple strategies
of {module}`TauCeti.Probability.Finance.SimpleStrategy.Basic`. Suppose that, under a measure $`Q`,
the discounted stock price $`X = S / \beta` is a martingale along the trading dates
$`\tau 0, \ldots, \tau n`: each $`X(\tau(j))` is integrable and $`\mathcal{F}(\tau(j))`-measurable,
and $`E_Q[X (\tau (j + 1)) | \mathcal{F} (\tau j)] = X (\tau j)`. Then for a stock holding $`a(j)`
chosen at $`\tau j` with integrable trading gains:

* the gains $`\int a \, dX` are a $`Q`-martingale along the trading dates
  ({forward}`TauCeti.Finance.condExp_simpleGains`) with mean zero
  ({forward}`TauCeti.Finance.integral_simpleGains`);
* if moreover the discounted initial cost is $`Q`-integrable and known at $`\tau 0`, the discounted
  wealth of a self-financing strategy at each trading date is the conditional expectation of its
  discounted terminal wealth ({forward}`TauCeti.Finance.IsSelfFinancing.condExp_discounted_wealth`),
  so the terminal wealth determines the wealth at every trading date;
* if moreover $`Q` and $`P` have the same null sets and the bond price is positive, no
  self-financing strategy is an arbitrage under $`P`
  ({forward}`TauCeti.Finance.IsSelfFinancing.not_isArbitrage`).

More generally, if the wealth $`V` of any trading strategy, measured in units of a numeraire $`N`
that is positive at the later date, is a supermartingale under a measure $`Q` with the same null
sets as $`P`, then trading between two dates is not an arbitrage under $`P`
({forward}`MeasureTheory.Supermartingale.not_isArbitrage`). In particular this applies when the
wealth in units of $`N` is a $`Q`-martingale; then, at every earlier date $`t` at which $`N_t` is
almost surely nonzero, the wealth is also determined by its terminal value through the conditional
pricing formula $`V_t = N_t E_Q[V_T / N_T | \mathcal{F}_t]`
({name}`MeasureTheory.Martingale.ae_eq_mul_condExp_div`), which gives the law of one price at such
dates ({name}`MeasureTheory.Martingale.ae_eq_of_ae_eq_of_div`), both in
{module}`TauCeti.Probability.Martingale.Basic`.

No integrability of the holdings themselves is assumed beyond that of each trading gain
$`a(j) (X(\tau(j + 1)) - X(\tau(j)))`, and apart from the integrability and measurability of the
discounted initial cost in the wealth representation, the bond holdings need no integrability or
measurability at all.

## References

* J. M. Harrison, S. R. Pliska, *Martingales and stochastic integrals in the theory of continuous
  trading*, Stochastic Process. Appl. 11 (1981), 215–260, §2–§3.
* H. Föllmer, A. Schied, _Stochastic Finance: An Introduction in Discrete Time_, 4th ed.,
  de Gruyter, 2016, §5.2.
* S. E. Shreve, _Stochastic Calculus for Finance II: Continuous-Time Models_, Springer, 2004,
  §5.4.3.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Finance

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {v V c₀ c : Ω → ℝ}

/-! ### Arbitrage -/

/-- A trade with initial cost {lean}`v` and terminal wealth {lean}`V` is an *arbitrage* under
{lean}`P` if it costs nothing almost surely, its terminal wealth is nonnegative almost surely, and
its terminal wealth is positive with positive probability. -/
def IsArbitrage (P : Measure Ω) (v V : Ω → ℝ) : Prop :=
  v =ᵐ[P] 0 ∧ 0 ≤ᵐ[P] V ∧ 0 < P {ω | 0 < V ω}

/-- Unfolding lemma for {name}`IsArbitrage`. -/
theorem isArbitrage_iff :
    IsArbitrage P v V ↔ v =ᵐ[P] 0 ∧ 0 ≤ᵐ[P] V ∧ 0 < P {ω | 0 < V ω} :=
  Iff.rfl

/-- Arbitrage depends only on the null sets of the measure: it is the same under equivalent
measures. -/
theorem isArbitrage_iff_of_absolutelyContinuous (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    IsArbitrage P v V ↔ IsArbitrage Q v V := by
  refine and_congr ⟨hQP.ae_eq, hPQ.ae_eq⟩
    (and_congr ⟨fun h ↦ hQP.ae_le h, fun h ↦ hPQ.ae_le h⟩ ?_)
  simp only [pos_iff_ne_zero]
  exact ⟨mt fun h ↦ hPQ h, mt fun h ↦ hQP h⟩

/-- Arbitrage does not depend on the unit of account: rescaling the initial cost by an almost surely
nonvanishing factor and the terminal wealth by an almost surely positive factor preserves it. -/
theorem isArbitrage_mul_iff (hc₀ : ∀ᵐ ω ∂P, c₀ ω ≠ 0) (hc : ∀ᵐ ω ∂P, 0 < c ω) :
    IsArbitrage P (c₀ * v) (c * V) ↔ IsArbitrage P v V := by
  have hv : ∀ᵐ ω ∂P, (c₀ * v) ω = 0 ↔ v ω = 0 := by
    filter_upwards [hc₀] with ω hω
    simp [hω]
  have hV : ∀ᵐ ω ∂P, 0 ≤ (c * V) ω ↔ 0 ≤ V ω := by
    filter_upwards [hc] with ω hω
    simp [mul_nonneg_iff_of_pos_left hω]
  have hV' : {ω | 0 < (c * V) ω} =ᵐ[P] {ω | 0 < V ω} := by
    filter_upwards [hc] with ω hω
    simp [mul_pos_iff_of_pos_left hω]
  simp only [isArbitrage_iff, Filter.EventuallyEq, Filter.EventuallyLE, Pi.zero_apply,
    measure_congr hV']
  exact and_congr (Filter.eventually_congr hv) (and_congr_left' (Filter.eventually_congr hV))

/-- *Arbitrage measured in bonds.* For a self-financing strategy $`(a, b)` against a bond price
{lean}`β` that is positive on {lean}`[τ 0, τ (n + 1)]`, an arbitrage from the initial cost to the
terminal wealth is the same as an arbitrage from the discounted initial cost to the discounted
initial cost plus the gains from the discounted stock $`S / \beta`. -/
theorem IsSelfFinancing.isArbitrage_iff_discounted [LinearOrder ι] {τ : ℕ → ι} {n : ℕ}
    {a b : ℕ → Ω → ℝ} {S β : ι → Ω → ℝ} (h : IsSelfFinancing τ (n + 1) a b S β)
    (hτ : MonotoneOn τ (Set.Iic (n + 1)))
    (hβ : ∀ t ∈ Set.Icc (τ 0) (τ (n + 1)), ∀ ω, 0 < β t ω) :
    IsArbitrage P (fun ω ↦ a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω)
        (fun ω ↦ a n ω * S (τ (n + 1)) ω + b n ω * β (τ (n + 1)) ω) ↔
      IsArbitrage P (fun ω ↦ (β (τ 0) ω)⁻¹ * (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω))
        (fun ω ↦ (β (τ 0) ω)⁻¹ * (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) +
          simpleGains τ (n + 1) a (S / β) (τ (n + 1)) ω) := by
  have h₀ : τ 0 ∈ Set.Icc (τ 0) (τ (n + 1)) :=
    ⟨le_rfl, hτ (Set.mem_Iic.2 (Nat.zero_le _)) Set.self_mem_Iic (Nat.zero_le _)⟩
  have hT : τ (n + 1) ∈ Set.Icc (τ 0) (τ (n + 1)) := ⟨h₀.2, le_rfl⟩
  rw [← isArbitrage_mul_iff (c₀ := fun ω ↦ (β (τ 0) ω)⁻¹) (c := fun ω ↦ (β (τ (n + 1)) ω)⁻¹)
    (.of_forall fun ω ↦ inv_ne_zero (hβ _ h₀ ω).ne') (.of_forall fun ω ↦ inv_pos.2 (hβ _ hT ω))]
  -- Measured in bonds, the terminal wealth is the initial cost plus the discounted gains.
  refine Iff.of_eq (congrArg _ (funext fun ω ↦ ?_))
  simpa only [Pi.mul_apply, inv_mul_eq_div] using
    h.discounted_terminal_wealth_eq hτ (fun t ht ω ↦ (hβ t ht ω).ne') ω

/-- An arbitrage with integrable terminal wealth has positive expected terminal wealth. -/
theorem IsArbitrage.integral_pos (h : IsArbitrage P v V) (hV : Integrable V P) :
    0 < ∫ ω, V ω ∂P :=
  (integral_pos_iff_support_of_nonneg_ae h.2.1 hV).2 <|
    h.2.2.trans_le (measure_mono fun _ hω ↦ ne_of_gt hω)

/-! ### Gains from trading a martingale -/

section Gains

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} {τ : ℕ → ι} {n k m : ℕ} {a : ℕ → Ω → ℝ}
  {X : ι → Ω → ℝ} [IsFiniteMeasure Q]

/-- *Gains from trading a martingale form a martingale.* If {lean}`X` is a {lean}`Q`-martingale
along the trading dates of a simple strategy whose holdings $`a(j)` are chosen at $`\tau j` and
whose trades have integrable gains, then for $`k \le m \le n` the conditional expectation given
{lean}`ℱ (τ k)` of the gains up to {lean}`τ m` is the gains up to {lean}`τ k`. -/
theorem condExp_simpleGains (hτ : MonotoneOn τ (Set.Iic n))
    (hXm : ∀ j ≤ n, StronglyMeasurable[ℱ (τ j)] (X (τ j)))
    (hXi : ∀ j ≤ n, Integrable (X (τ j)) Q)
    (hX : ∀ j < n, Q[X (τ (j + 1)) | ℱ (τ j)] =ᵐ[Q] X (τ j))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hint : ∀ j < n, Integrable (a j * (X (τ (j + 1)) - X (τ j))) Q) (hkm : k ≤ m) (hm : m ≤ n) :
    Q[simpleGains τ n a X (τ m) | ℱ (τ k)] =ᵐ[Q] simpleGains τ n a X (τ k) := by
  have hle : ∀ i j, i ≤ j → j ≤ n → ℱ (τ i) ≤ ℱ (τ j) := fun i j hij hj ↦
    ℱ.mono (hτ (hij.trans hj) hj hij)
  -- Each trade has conditional mean zero given the information at its start.
  have htrade : ∀ i < n, Q[a i * (X (τ (i + 1)) - X (τ i)) | ℱ (τ i)] =ᵐ[Q] 0 := fun i hi ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (ha i hi) (hint i hi)
        ((hXi _ hi).sub (hXi _ hi.le)), condExp_sub (hXi _ hi) (hXi _ hi.le) (ℱ (τ i)), hX i hi]
      with ω h₁ h₂ h₃
    rw [h₁, Pi.mul_apply, h₂, Pi.sub_apply, h₃,
      condExp_of_stronglyMeasurable (ℱ.le _) (hXm i hi.le) (hXi i hi.le), sub_self, mul_zero,
      Pi.zero_apply]
  -- So does every later trade, given the information at `τ k`.
  have hlater : ∀ i ∈ Ico k m, Q[a i * (X (τ (i + 1)) - X (τ i)) | ℱ (τ k)] =ᵐ[Q] 0 :=
    fun i hi ↦ by
      obtain ⟨hki, him⟩ := mem_Ico.1 hi
      have hin : i < n := him.trans_le hm
      refine (condExp_condExp_of_le (hle k i hki hin.le) (ℱ.le _)).symm.trans ?_
      exact (condExp_congr_ae (htrade i hin)).trans (by rw [condExp_zero])
  -- The gains up to `τ m` are the gains up to `τ k` plus the trades in between.
  have hsplit : simpleGains τ n a X (τ m) =
      simpleGains τ n a X (τ k) + ∑ i ∈ Ico k m, a i * (X (τ (i + 1)) - X (τ i)) := by
    ext ω
    simp only [simpleGains_apply_eq_sum hτ hm, simpleGains_apply_eq_sum hτ (hkm.trans hm),
      Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, sum_range_add_sum_Ico _ hkm]
  have hGk := stronglyMeasurable_simpleGains hτ hXm ha (hkm.trans hm)
  have hGki := integrable_simpleGains hτ hint (hkm.trans hm)
  have htradei : ∀ i ∈ Ico k m, Integrable (a i * (X (τ (i + 1)) - X (τ i))) Q :=
    fun i hi ↦ hint i ((mem_Ico.1 hi).2.trans_le hm)
  rw [hsplit]
  filter_upwards [condExp_add hGki (integrable_finsetSum' _ htradei) (ℱ (τ k)),
    condExp_finsetSum htradei (ℱ (τ k)), (Filter.eventually_all_finset _).2 hlater] with ω h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le _) hGk hGki, Finset.sum_apply,
    sum_eq_zero h₃, add_zero]

/-- *Gains from trading a martingale have mean zero.* Under the hypotheses of
{name}`TauCeti.Finance.condExp_simpleGains`, the gains up to every trading date {lean}`τ m` have
{lean}`Q`-expectation zero. -/
theorem integral_simpleGains (hτ : MonotoneOn τ (Set.Iic n))
    (hXm : ∀ j ≤ n, StronglyMeasurable[ℱ (τ j)] (X (τ j)))
    (hXi : ∀ j ≤ n, Integrable (X (τ j)) Q)
    (hX : ∀ j < n, Q[X (τ (j + 1)) | ℱ (τ j)] =ᵐ[Q] X (τ j))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hint : ∀ j < n, Integrable (a j * (X (τ (j + 1)) - X (τ j))) Q) (hm : m ≤ n) :
    ∫ ω, simpleGains τ n a X (τ m) ω ∂Q = 0 := by
  rw [← integral_condExp (ℱ.le (τ 0)),
    integral_congr_ae (condExp_simpleGains hτ hXm hXi hX ha hint (Nat.zero_le m) hm)]
  simp [simpleGains_of_le hτ le_rfl]

end Gains

/-! ### Self-financing strategies under a martingale measure -/

section SelfFinancing

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} {τ : ℕ → ι} {n k : ℕ} {a b : ℕ → Ω → ℝ}
  {S β : ι → Ω → ℝ} [IsFiniteMeasure Q]

/-- *The discounted wealth process is a martingale.* Let the discounted stock price $`S / \beta` be
a {lean}`Q`-martingale along the trading dates of a self-financing simple strategy whose stock
holdings $`a(j)` are chosen at $`\tau j` and whose trades in the discounted stock have integrable
gains, and let the discounted initial cost be integrable and known at {lean}`τ 0`. Then for every
$`k \le n` the discounted cost of the portfolio formed at {lean}`τ k` is the conditional expectation
given {lean}`ℱ (τ k)` of the discounted terminal wealth. In particular the terminal wealth
determines the wealth at every trading date. -/
theorem IsSelfFinancing.condExp_discounted_wealth (h : IsSelfFinancing τ (n + 1) a b S β)
    (hτ : MonotoneOn τ (Set.Iic (n + 1))) (hβ : ∀ t ∈ Set.Icc (τ 0) (τ (n + 1)), ∀ ω, β t ω ≠ 0)
    (hvm : StronglyMeasurable[ℱ (τ 0)]
      fun ω ↦ (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) / β (τ 0) ω)
    (hvi : Integrable (fun ω ↦ (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) / β (τ 0) ω) Q)
    (hXm : ∀ j ≤ n + 1, StronglyMeasurable[ℱ (τ j)] ((S / β) (τ j)))
    (hXi : ∀ j ≤ n + 1, Integrable ((S / β) (τ j)) Q)
    (hX : ∀ j < n + 1, Q[(S / β) (τ (j + 1)) | ℱ (τ j)] =ᵐ[Q] (S / β) (τ j))
    (ha : ∀ j < n + 1, StronglyMeasurable[ℱ (τ j)] (a j))
    (hint : ∀ j < n + 1, Integrable (a j * ((S / β) (τ (j + 1)) - (S / β) (τ j))) Q)
    (hk : k ≤ n) :
    Q[fun ω ↦ (a n ω * S (τ (n + 1)) ω + b n ω * β (τ (n + 1)) ω) / β (τ (n + 1)) ω | ℱ (τ k)]
      =ᵐ[Q] fun ω ↦ (a k ω * S (τ k) ω + b k ω * β (τ k) ω) / β (τ k) ω := by
  have hk' : τ k ≤ τ (k + 1) :=
    hτ (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (Nat.le_succ k)
  -- Both sides are the discounted initial cost plus the gains from the discounted stock.
  have hT : (fun ω ↦ (a n ω * S (τ (n + 1)) ω + b n ω * β (τ (n + 1)) ω) / β (τ (n + 1)) ω) =
      (fun ω ↦ (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) / β (τ 0) ω) +
        simpleGains τ (n + 1) a (S / β) (τ (n + 1)) := by
    ext ω
    rw [Pi.add_apply]
    exact h.discounted_terminal_wealth_eq hτ hβ ω
  have hK : (fun ω ↦ (a k ω * S (τ k) ω + b k ω * β (τ k) ω) / β (τ k) ω) =
      (fun ω ↦ (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) / β (τ 0) ω) +
        simpleGains τ (n + 1) a (S / β) (τ k) := by
    ext ω
    rw [Pi.add_apply]
    exact (isSelfFinancing_iff_discounted hτ hβ).1 h k (by omega) ω _ ⟨le_rfl, hk'⟩
  have hvk := hvm.mono (ℱ.mono (hτ (Nat.zero_le _) (Set.mem_Iic.2 (by omega)) (Nat.zero_le k)))
  rw [hT, hK]
  filter_upwards [condExp_add hvi (integrable_simpleGains hτ hint le_rfl) (ℱ (τ k)),
    condExp_simpleGains hτ hXm hXi hX ha hint (by omega : k ≤ n + 1) le_rfl] with ω h₁ h₂
  rw [h₁, Pi.add_apply, Pi.add_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le _) hvk hvi]

/-- *No arbitrage under an equivalent martingale measure.* Let {lean}`Q` have the same null sets as
{lean}`P`, let the bond price be positive and let the discounted stock price $`S / \beta` be a
{lean}`Q`-martingale along the trading dates. Then no self-financing simple strategy whose stock
holdings $`a(j)` are chosen at $`\tau j` and whose trades in the discounted stock have
{lean}`Q`-integrable gains is an arbitrage under {lean}`P`. -/
theorem IsSelfFinancing.not_isArbitrage (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (h : IsSelfFinancing τ (n + 1) a b S β) (hτ : MonotoneOn τ (Set.Iic (n + 1)))
    (hβ : ∀ t ∈ Set.Icc (τ 0) (τ (n + 1)), ∀ ω, 0 < β t ω)
    (hXm : ∀ j ≤ n + 1, StronglyMeasurable[ℱ (τ j)] ((S / β) (τ j)))
    (hXi : ∀ j ≤ n + 1, Integrable ((S / β) (τ j)) Q)
    (hX : ∀ j < n + 1, Q[(S / β) (τ (j + 1)) | ℱ (τ j)] =ᵐ[Q] (S / β) (τ j))
    (ha : ∀ j < n + 1, StronglyMeasurable[ℱ (τ j)] (a j))
    (hint : ∀ j < n + 1, Integrable (a j * ((S / β) (τ (j + 1)) - (S / β) (τ j))) Q) :
    ¬ IsArbitrage P (fun ω ↦ a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω)
      (fun ω ↦ a n ω * S (τ (n + 1)) ω + b n ω * β (τ (n + 1)) ω) := by
  intro harb
  -- Measured in bond shares, the trade is still an arbitrage, now under `Q`.
  have hdarb := (h.isArbitrage_iff_discounted hτ hβ).1
    ((isArbitrage_iff_of_absolutelyContinuous hPQ hQP).1 harb)
  -- Its discounted terminal wealth is the discounted initial cost, zero, plus the gains.
  have hgains : (fun ω ↦ (β (τ 0) ω)⁻¹ * (a 0 ω * S (τ 0) ω + b 0 ω * β (τ 0) ω) +
      simpleGains τ (n + 1) a (S / β) (τ (n + 1)) ω) =ᵐ[Q]
        simpleGains τ (n + 1) a (S / β) (τ (n + 1)) := by
    filter_upwards [hdarb.1] with ω hω
    rw [hω, Pi.zero_apply, zero_add]
  have hG := integrable_simpleGains hτ hint le_rfl
  have hpos := hdarb.integral_pos (hG.congr hgains.symm)
  rw [integral_congr_ae hgains, integral_simpleGains hτ hXm hXi hX ha hint le_rfl] at hpos
  exact lt_irrefl 0 hpos

end SelfFinancing

end TauCeti.Finance

/-! ### Wealth that is a supermartingale in units of a numeraire -/

namespace MeasureTheory

open TauCeti.Finance

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι mΩ} {V N : ι → Ω → ℝ} {i j : ι}

/-- *No arbitrage under an equivalent supermartingale measure.* If the wealth {lean}`V` of a
strategy, measured in units of a numeraire {lean}`N` that is positive at the later date {lean}`j`,
is a supermartingale under a measure {lean}`Q` equivalent to {lean}`P`, then trading from {lean}`i`
to $`j \ge i` is not an arbitrage under {lean}`P`. -/
theorem Supermartingale.not_isArbitrage [SigmaFiniteFiltration Q ℱ]
    (hV : Supermartingale (V / N) ℱ Q) (hPQ : P ≪ Q) (hQP : Q ≪ P) (hN : ∀ᵐ ω ∂P, 0 < N j ω)
    (hij : i ≤ j) : ¬IsArbitrage P (V i) (V j) := fun h ↦ by
  -- Measured in units of `N`, the trade is still an arbitrage, now under `Q`.
  have hA : IsArbitrage Q (V i) ((V / N) j) := by
    have h' := (isArbitrage_mul_iff (c₀ := 1) (c := (N j)⁻¹) (.of_forall fun _ ↦ one_ne_zero)
      (hQP.ae_le (hN.mono fun ω hω ↦ by simpa using hω))).2
      ((isArbitrage_iff_of_absolutelyContinuous hPQ hQP).1 h)
    rwa [one_mul, ← div_eq_inv_mul] at h'
  -- It costs nothing, so its expected value in units of `N` is zero at `i`, and cannot grow.
  have hi : ∫ ω, (V / N) i ω ∂Q = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hA.1] with ω hω
    simp [hω]
  have hle : ∫ ω, (V / N) j ω ∂Q ≤ ∫ ω, (V / N) i ω ∂Q := by
    simpa only [setIntegral_univ] using hV.setIntegral_le hij MeasurableSet.univ
  exact (hA.integral_pos (hV.integrable j)).not_ge (hle.trans hi.le)

end MeasureTheory
