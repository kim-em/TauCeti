/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Balakrishnan integral of the parametrix of $`1 - r p`

Let $`p` be a symbol of order $`d`, parameter-elliptic on an open set $`R` of reciprocal spectral
parameters $`r = 1 / \lambda` containing the open negative real axis. For $`0 < \sigma < 1` the
negative power $`A^{-\sigma}` of a strictly positive operator $`A` with symbol $`p` is
Balakrishnan's integral
$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} t (A + t)^{-1} \, dt` of its normalized
resolvent $`t (A + t)^{-1} = (1 - r A)^{-1}` at $`r = -t^{-1}`. Seeley's construction of the symbol
of $`A^{-\sigma}` replaces the normalized resolvent by a parametrix of $`1 - r p` and integrates it
in the same way ({name}`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). That integral is only
defined for symbols that _decay in the parameter_
({name}`TauCeti.WeakParameterSymbol.HasParameterDecay`): $`r a(x, \xi, r)` must be weakly
parameter-dependent of order $`m - d`, which controls the integrand near $`t = 0`.

This file shows that the parametrices of $`1 - r p` in the weakly parametric calculus
({name}`TauCeti.WeakParameterSymbol.leftNormalizedResolventTerms`,
{name}`TauCeti.WeakParameterSymbol.rightNormalizedResolventTerms`) decay in the parameter, term by
term, so that their Balakrishnan integrals exist, and computes the leading part of these integrals.

* *Decay of the composition terms.* The terms $`\operatorname{sharpTerm}(b, a, k)` of the
  composition expansion decay in the parameter as soon as one of the two factors does
  ({forward}`TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_left`,
  {forward}`TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_right`). The parameter $`r` is a
  passive variable of the expansion, so
  $`r \operatorname{sharpTerm}(b, a, k) = \operatorname{sharpTerm}(r b, a, k)`; formally this
  follows from the recursion defining {name}`TauCeti.WeakParameterSymbol.sharpTerm`, since decay is
  preserved by pointwise composition, by derivatives in the position and the frequency and by finite
  sums.
* *Decay of the parametrix.* The leading term $`q_0 = (1 - r p)^{-1}` decays, since
  $`r (1 - r p)^{-1}` is the resolvent symbol of order $`-d`. The recursion
  $`q_{N+1} = \left(\sum_{j \le N} \operatorname{sharpTerm}(q_j, p, N + 1 - j)\right) \circ r (1 - r p)^{-1}`
  builds every further term of the left parametrix from composition terms of the earlier ones with
  $`p`, so every term decays by induction; symmetrically on the right. Hence so do the truncations
  $`B_n = \sum_{j < N} q_j`
  ({forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventParametrix`,
  {forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`). The
  resolvent factor $`r (1 - r p)^{-1}` itself does not decay: $`r^2 (1 - r p)^{-1}` grows like
  $`\|r\|`.
* *The integral of the parametrix.* The Balakrishnan integral of $`B_n` is the sum of the integrals
  of its terms, the $`j`-th of order $`-j - d \sigma`, since the integral respects linear relations
  between symbols of different orders
  ({name}`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_sub_sum`). So for $`N \ge 1`
  it is the integral of the normalized resolvent plus a symbol of order $`-1 - d \sigma`, and at
  every $`(x, \xi)` where $`p(x, \xi)` is a strictly positive operator on a Hilbert space it is
  $`p(x, \xi)^{-\sigma}` plus that symbol
  ({forward (full := TauCeti.WeakParameterSymbol.exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add)}`exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add`
  and its right counterpart, in the namespace {name}`TauCeti.WeakParameterSymbol`). In this sense
  the integral of the parametrix has principal part $`p^{-\sigma}`, the expected symbol of
  $`A^{-\sigma}`.
* *The full parametrix and its classical integral.* Since every term decays, the terms have an
  asymptotic sum $`b \sim \sum_j q_j` whose remainders decay in the parameter
  ({name}`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum`), a full parametrix of
  $`1 - r p`. If $`p` is homogeneous of degree $`d` at large frequencies, the $`q_j` are
  quasi-homogeneous of degree $`-j` there
  ({name}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_leftNormalizedResolventTerms`), so the
  Balakrishnan integral of $`b` is a classical symbol of order $`-d \sigma`
  ({name}`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`): its homogeneous terms are the
  integrals of the $`q_j` at large frequencies, and its principal symbol is the integral of the
  normalized resolvent of $`p`: $`p^{-\sigma}` where $`p` is strictly positive, and
  $`T A^{-\sigma} T^{-1}` where $`p = T A T^{-1}` for a strictly positive $`A` read through an
  isomorphism $`T` of Hilbert spaces. So the symbol that Seeley's construction assigns to
  $`A^{-\sigma}`, $`0 < \sigma < 1`, is classical when $`p` is homogeneous at large frequencies. The
  comparison of its quantization with the operator $`A^{-\sigma}` is not made here.
* *Truncated against full parametrices.* The integral of a truncation $`B_n` differs from that of a
  full parametrix $`b` by a symbol of order $`-N - d \sigma`, the integral of the decaying remainder
  $`b - B_n`
  ({forward (full := TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub)}`IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub`
  and its right counterpart, in the namespace {name}`TauCeti.WeakParameterSymbol`). The truncations
  are the parametrices whose remainders have finite order, as needed to compare them with
  resolvents; this relation is what replaces their integrals by the one symbol, independent of $`N`,
  of $`b`.
* *The classical symbol of the truncations.* Combining the last two points, for any symbols $`B_n`
  with the coefficients of the truncations $`\sum_{j < N} t_j` of terms $`t_j` that decay and are
  quasi-homogeneous at large frequencies, with $`t_0` the normalized resolvent of $`p`, there is one
  classical symbol $`c` of order $`-d \sigma` such that the integral of every $`B_n` is $`c` up to a
  symbol of order $`-N - d \sigma`
  ({forward}`TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`).
  The same holds after multiplication by a smooth function $`\psi` of the position, with a classical
  symbol that vanishes where $`\psi = 0` and whose principal symbol is $`\psi` times the integral of
  the normalized resolvent, and remainders vanishing where $`\psi = 0`
  ({forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub`
  in the namespace {name}`TauCeti.WeakParameterSymbol`). The truncations of the parametrices of an
  expansion $`1 - r (p + a_0 + a_1 + \cdots)` are the case of interest
  ({module -checked}`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.NegativePower`).

## Main results

* {forward}`TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_left`,
  {forward}`TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_right`: the composition terms of
  a decaying symbol with any symbol decay.
* {forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventTerms`,
  {forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventTerms`: every term
  of the formal parametrices of $`1 - r p` decays in the parameter.
* {forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventParametrix`,
  {forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`: so do
  the truncated parametrices, whose Balakrishnan integrals are therefore defined.
* {forward (full := TauCeti.WeakParameterSymbol.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add)}`exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add)}`exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the integral of a truncated parametrix with
  at least one term is the integral of the normalized resolvent up to a symbol of order
  $`-1 - d \sigma`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add)}`exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_coefficient_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_rpow_add)}`exists_coefficient_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_rpow_add`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: where $`p(x, \xi)` is strictly positive,
  that integral is $`p(x, \xi)^{-\sigma}` up to the same symbol of order $`-1 - d \sigma`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms)}`exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms)}`exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the full parametrices, asymptotic sums of
  all the terms with remainders decaying in the parameter.
* {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_right)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_right`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: for $`p` homogeneous at large frequencies,
  the Balakrishnan integral of a full parametrix is a classical symbol of order $`-d \sigma` whose
  principal symbol at nonzero frequencies above the radius of homogeneity is the integral of the
  normalized resolvent of $`p`.
* {forward (full := TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub)}`IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub`
  and
  {forward (full := TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_sub)}`IsDecayingAsymptoticSum.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_sub`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the integral of a truncated parametrix with
  $`N` terms is that of a full parametrix up to a symbol of order $`-N - d \sigma`.
* {forward}`TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`:
  one classical symbol of order $`-d \sigma` is the integral of every truncation up to order
  $`-N - d \sigma`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the same for the truncations cut off by a
  smooth function of the position.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, _Complex powers of resolvents of pseudodifferential operators_,
  Comm. Partial Differential Equations 27 (2002), §§2 and 4.
-/

public section

noncomputable section

open Finset

open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' σ : ℝ}

/-! ### Decay under the operations of the calculus -/

section Calculus

variable [CompleteSpace W] [CompleteSpace U]

/-- The terms {lean}`sharpTerm b a k` of the composition expansion decay in the parameter if the
left factor {lean}`b` does. -/
theorem HasParameterDecay.sharpTerm_left {b : WeakParameterSymbol n R W U d m'}
    (hb : b.HasParameterDecay) (a : WeakParameterSymbol n R V W d m) (k : ℕ) :
    (b.sharpTerm a k).HasParameterDecay := by
  induction k generalizing m' b a with
  | zero =>
    rw [sharpTerm_zero]
    exact (hb.comp_left a).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    exact (HasParameterDecay.sum _ fun l _ ↦
      (ih (hb.frequencyDeriv l) (WeakParameterSymbol.spatialDeriv l a)).inclusion _).smul _

/-- The terms {lean}`sharpTerm b a k` of the composition expansion decay in the parameter if the
right factor {lean}`a` does. -/
theorem HasParameterDecay.sharpTerm_right (b : WeakParameterSymbol n R W U d m')
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) (k : ℕ) :
    (b.sharpTerm a k).HasParameterDecay := by
  induction k generalizing m' b a with
  | zero =>
    rw [sharpTerm_zero]
    exact (ha.comp_right b).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    exact (HasParameterDecay.sum _ fun l _ ↦
      (ih (WeakParameterSymbol.frequencyDeriv l b) (ha.spatialDeriv l)).inclusion _).smul _

end Calculus

/-! ### Decay of the parametrices of $`1 - r p` -/

section Parametrix

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

omit [CompleteSpace V] in
/-- *The remainder of the truncated parametrices decays.* If the weakly parameter-dependent symbols
$`\sigma_{jk}` decay in the parameter, so does the sum {lean}`remainderTermSum σ N K` of those with
$`j < N`, $`k < K` and $`j + k \ge \min N K`, which the composition terms of the truncated
parametrices leave over ({name}`TauCeti.WeakParameterSymbol.sum_range_sum_range_eq_id_add_smul`). -/
theorem HasParameterDecay.remainderTermSum
    {σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))}
    (hσ : ∀ j k, (σ j k).HasParameterDecay) (N K : ℕ) :
    (remainderTermSum σ N K).HasParameterDecay := by
  rw [remainderTermSum_def]
  exact HasParameterDecay.sum _ fun j _ ↦ HasParameterDecay.sum _ fun l _ ↦ (hσ _ _).inclusion _

/-- *The terms of the left parametrix decay in the parameter.* Every term $`q_j` of the formal left
parametrix of $`1 - r p` decays in the parameter: $`r q_j` is weakly parameter-dependent of order
$`-j - d`. -/
theorem hasParameterDecay_leftNormalizedResolventTerms (N : ℕ) :
    (leftNormalizedResolventTerms p hp N).HasParameterDecay := by
  -- The definition of `qⱼ` is not exposed outside its module, so we compare coefficients.
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · exact (hasParameterDecay_normalizedResolvent hp).of_coefficient_eq (by simp)
        (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r)
    · -- `q_{N+1} = X ∘ r (1 - r p)⁻¹`, where `X = ∑_{j ≤ N} sharpTerm qⱼ p (N + 1 - j)` decays.
      have hX := HasParameterDecay.sum univ fun j (_ : j ∈ (univ : Finset (Fin (N + 1)))) ↦
        ((ih j j.isLt).sharpTerm_left (ofSymbol p : WeakParameterSymbol n R V V d d)
          (N + 1 - j)).inclusion (m' := d - ((N + 1 : ℕ) : ℝ))
          (by rw [Nat.cast_sub j.isLt.le]; push_cast; linarith)
      refine (hX.comp_left (resolvent p hp)).of_coefficient_eq (le_of_eq (by ring)) ?_
      funext q r
      simp [coefficient_leftNormalizedResolventTerms_succ, coefficient_sum,
        ← Fin.sum_univ_eq_sum_range]

/-- *The terms of the right parametrix decay in the parameter.* Every term $`q_j` of the formal
right parametrix of $`1 - r p` decays in the parameter: $`r q_j` is weakly parameter-dependent of
order $`-j - d`. -/
theorem hasParameterDecay_rightNormalizedResolventTerms (N : ℕ) :
    (rightNormalizedResolventTerms p hp N).HasParameterDecay := by
  -- The definition of `qⱼ` is not exposed outside its module, so we compare coefficients.
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · exact (hasParameterDecay_normalizedResolvent hp).of_coefficient_eq (by simp)
        (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r)
    · -- `q_{N+1} = r (1 - r p)⁻¹ ∘ X`, where `X = ∑_{j ≤ N} sharpTerm p qⱼ (N + 1 - j)` decays.
      have hX := HasParameterDecay.sum univ fun j (_ : j ∈ (univ : Finset (Fin (N + 1)))) ↦
        ((ih j j.isLt).sharpTerm_right (ofSymbol p : WeakParameterSymbol n R V V d d)
          (N + 1 - j)).inclusion (m' := d - ((N + 1 : ℕ) : ℝ))
          (by rw [Nat.cast_sub j.isLt.le]; push_cast; linarith)
      refine (hX.comp_right (resolvent p hp)).of_coefficient_eq (le_of_eq (by ring)) ?_
      funext q r
      simp [coefficient_rightNormalizedResolventTerms_succ, coefficient_sum,
        ← Fin.sum_univ_eq_sum_range]

/-- The truncation $`B_n = \sum_{j < N} q_j` of the formal left parametrix of $`1 - r p` decays in
the parameter. -/
theorem hasParameterDecay_leftNormalizedResolventParametrix (N : ℕ) :
    (leftNormalizedResolventParametrix p hp N).HasParameterDecay := by
  induction N with
  | zero => simpa using hasParameterDecay_zero
  | succ N ih =>
    rw [leftNormalizedResolventParametrix_succ]
    exact ih.add ((hasParameterDecay_leftNormalizedResolventTerms hp N).inclusion _)

/-- The truncation $`B_n = \sum_{j < N} q_j` of the formal right parametrix of $`1 - r p` decays in
the parameter. -/
theorem hasParameterDecay_rightNormalizedResolventParametrix (N : ℕ) :
    (rightNormalizedResolventParametrix p hp N).HasParameterDecay := by
  induction N with
  | zero => simpa using hasParameterDecay_zero
  | succ N ih =>
    rw [rightNormalizedResolventParametrix_succ]
    exact ih.add ((hasParameterDecay_rightNormalizedResolventTerms hp N).inclusion _)

/-- *The full left parametrix.* The terms of the formal left parametrix of $`1 - r p` have an
asymptotic sum $`b \sim \sum_j q_j` whose remainders decay in the parameter. It is in particular a
full left parametrix ({name}`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum`,
{name}`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms`),
and its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_leftNormalizedResolventTerms hp)

/-- *The full right parametrix.* The terms of the formal right parametrix of $`1 - r p` have an
asymptotic sum $`b \sim \sum_j q_j` whose remainders decay in the parameter. It is in particular a
full right parametrix ({name}`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum`,
{name}`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_rightNormalizedResolventTerms`),
and its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_rightNormalizedResolventTerms hp)

end Parametrix

/-! ### The Balakrishnan integral of the parametrices -/

section Integral

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- The bookkeeping shared by the truncated left and right parametrices: if the coefficients of
{lean}`a` are those of $`\sum_{j \le N} t_j`, for decaying symbols $`t_j` of frequency orders $`-j`,
then the Balakrishnan integral of {lean}`a` is that of $`t_0` (or of any {lean}`b` with the
coefficients of $`t_0`) plus a symbol of order $`-1 - d \sigma`. -/
private theorem exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum
    {a : WeakParameterSymbol n R V W d 0} (ha : a.HasParameterDecay)
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    {N : ℕ} (h : a.coefficient = ∑ j ∈ range (N + 1), (t j).coefficient)
    {b : WeakParameterSymbol n R V W d 0} (hb : b.HasParameterDecay)
    (hb0 : (t 0).coefficient = b.coefficient) :
    ∃ c : Symbol n V W (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 ha =
        balakrishnanIntegral hR hσ0 hσ1 hb + Symbol.inclusion (by linarith) c := by
  -- `a - ∑_{j < N} t_{j+1}` has the coefficients of `t₀`, hence those of `b`.
  have hab : a.coefficient - ∑ j ∈ range N, (t (j + 1)).coefficient = b.coefficient := by
    rw [h, sum_range_succ', add_sub_cancel_left, hb0]
  refine ⟨∑ j ∈ range N, Symbol.inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    (balakrishnanIntegral hR hσ0 hσ1 (ht (j + 1))), Symbol.ext ?_⟩
  -- The integrals satisfy the same relation, by linearity of the Balakrishnan integral.
  rw [Symbol.coefficient_add, ← coefficient_balakrishnanIntegral_sub_sum hR hσ0 hσ1 (range N) ha
    (fun j ↦ ht (j + 1)) hb hab]
  simp [Symbol.coefficient_sum]

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

/-- *The Balakrishnan integral of the truncated left parametrix.* For every {lean}`N` the
Balakrishnan integral of the truncation $`B_{N+1} = \sum_{j \le N} q_j` of the formal left
parametrix of $`1 - r p`, a symbol of order $`-d \sigma`, is the integral of the normalized
resolvent $`(1 - r p)^{-1}` plus a symbol of order $`-1 - d \sigma`, the sum of the integrals of the
terms $`q_j`, $`1 \le j \le N`. -/
theorem exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventParametrix hp (N + 1)) =
        balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp) +
          Symbol.inclusion (by linarith) c :=
  exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum hR hσ0 hσ1 _
    (hasParameterDecay_leftNormalizedResolventTerms hp)
    (coefficient_leftNormalizedResolventParametrix (N + 1)) _
    (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r)

/-- *The Balakrishnan integral of the truncated right parametrix.* For every {lean}`N` the
Balakrishnan integral of the truncation $`B_{N+1} = \sum_{j \le N} q_j` of the formal right
parametrix of $`1 - r p`, a symbol of order $`-d \sigma`, is the integral of the normalized
resolvent $`(1 - r p)^{-1}` plus a symbol of order $`-1 - d \sigma`, the sum of the integrals of the
terms $`q_j`, $`1 \le j \le N`. -/
theorem exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventParametrix hp (N + 1)) =
        balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp) +
          Symbol.inclusion (by linarith) c :=
  exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum hR hσ0 hσ1 _
    (hasParameterDecay_rightNormalizedResolventTerms hp)
    (coefficient_rightNormalizedResolventParametrix (N + 1)) _
    (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r)

/-- *The truncated and the full left parametrix.* If $`b \sim \sum_j q_j` is an asymptotic sum, with
remainders decaying in the parameter, of the terms of the formal left parametrix of $`1 - r p`
({name}`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms`),
then for every {lean}`N` the Balakrishnan integral of the truncation $`B_n = \sum_{j < N} q_j` is
that of {lean}`b` minus a symbol of order $`-N - d \sigma`. -/
theorem
    IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp)) (N : ℕ) :
    ∃ e : Symbol n V V (-N - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_leftNormalizedResolventParametrix hp N) =
        Symbol.inclusion (le_of_eq (by simp))
            (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay) -
          Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) (hasParameterDecay_leftNormalizedResolventTerms hp) _
    (coefficient_leftNormalizedResolventParametrix N)

/-- *The truncated and the full right parametrix.* If $`b \sim \sum_j q_j` is an asymptotic sum,
with remainders decaying in the parameter, of the terms of the formal right parametrix of $`1 - r p`
({name}`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms`),
then for every {lean}`N` the Balakrishnan integral of the truncation $`B_n = \sum_{j < N} q_j` is
that of {lean}`b` minus a symbol of order $`-N - d \sigma`. So the Balakrishnan integrals of the
truncations, which come from parametrices of $`1 - r A` with remainders of finite order, all agree
with one symbol, independent of {lean}`N`, up to orders tending to $`-\infty`. -/
theorem
    IsDecayingAsymptoticSum.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_sub
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp)) (N : ℕ) :
    ∃ e : Symbol n V V (-N - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_rightNormalizedResolventParametrix hp N) =
        Symbol.inclusion (le_of_eq (by simp))
            (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay) -
          Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) (hasParameterDecay_rightNormalizedResolventTerms hp) _
    (coefficient_rightNormalizedResolventParametrix N)

end Integral

/-! ### The principal part $`p^{-\sigma}` -/

section Power

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

/-- *The Balakrishnan integral of the left parametrix is $`p^{-\sigma}` up to lower order.* For
every {lean}`N` there is a symbol $`c` of order $`-1 - d \sigma` such that at every $`q = (x, \xi)`
where $`p(q)` is a strictly positive operator, the Balakrishnan integral of the truncation
$`B_{N+1} = \sum_{j \le N} q_j` of the formal left parametrix of $`1 - r p` is
$`p(q)^{-\sigma} + c(q)`. -/
theorem exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add
    (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ), ∀ q, IsStrictlyPositive (p.coefficient q) →
      (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventParametrix hp (N + 1))).coefficient q =
        p.coefficient q ^ (-σ) + c.coefficient q := by
  obtain ⟨c, hc⟩ := exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add hR hσ0 hσ1
    hp N
  exact ⟨c, fun q hq ↦ by
    rw [hc, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
      coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 hp hq]⟩

/-- *The Balakrishnan integral of the right parametrix is $`p^{-\sigma}` up to lower order.* For
every {lean}`N` there is a symbol $`c` of order $`-1 - d \sigma` such that at every $`q = (x, \xi)`
where $`p(q)` is a strictly positive operator, the Balakrishnan integral of the truncation
$`B_{N+1} = \sum_{j \le N} q_j` of the formal right parametrix of $`1 - r p` is
$`p(q)^{-\sigma} + c(q)`. -/
theorem exists_coefficient_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_rpow_add
    (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ), ∀ q, IsStrictlyPositive (p.coefficient q) →
      (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventParametrix hp (N + 1))).coefficient q =
        p.coefficient q ^ (-σ) + c.coefficient q := by
  obtain ⟨c, hc⟩ := exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add hR hσ0
    hσ1 hp N
  exact ⟨c, fun q hq ↦ by
    rw [hc, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
      coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 hp hq]⟩

end Power

/-! ### The classical symbol of the negative power -/

section Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R) {ρ : ℝ}

/-- *The classical Balakrishnan integral of a resolvent parametrix.* Let $`b \sim \sum_j t_j` be an
asymptotic sum, with remainders decaying in the parameter, of terms $`t_j` of orders $`-j` that
decay in the parameter and are quasi-homogeneous of degree $`-j` above every radius larger than
{lean}`ρ`, with $`t_0` the normalized resolvent of {lean}`p`, homogeneous of degree {lean}`d` above
{lean}`ρ`. Then the Balakrishnan integral of {lean}`b` is a classical symbol of order $`-d \sigma`,
whose homogeneous terms are the integrals of the $`t_j` at large frequencies and whose principal
symbol is the integral of the normalized resolvent of {lean}`p` at nonzero frequencies of norm at
least {lean}`ρ`: $`p(x, \xi)^{-\sigma}` where $`p(x, \xi)` is strictly positive
({name}`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), and
$`T A^{-\sigma} T^{-1}` where $`p(x, \xi) = T A T^{-1}` for a strictly positive $`A` read through an
isomorphism $`T` of Hilbert spaces
({name}`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`). This
is the common part of the classical integrals of the full left and right parametrices of $`1 - r p`
and of an expansion $`1 - r (p + a_0 + a_1 + \cdots)`. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum t) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (ht j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) := by
  -- Reindex the expansion by the orders `0 - j` of `classicalBalakrishnanIntegral`.
  set bs : ∀ j : ℕ, WeakParameterSymbol n R V V d (0 - j) := fun j ↦
    inclusion (le_of_eq (by ring)) le_rfl (t j)
  set b₀ : WeakParameterSymbol n R V V d 0 := inclusion (by simp) le_rfl b
  have hb' : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ 0 - j) (inclusion (by simp) le_rfl b₀)
      bs := by
    refine isDecayingAsymptoticSum_iff.2 fun N ↦ ?_
    obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb N
    exact ⟨inclusion (le_of_eq (by ring)) le_rfl c, hc.inclusion _, by simpa [bs, b₀] using hbc⟩
  have hbq : ∀ j ρ', ρ < ρ' → (bs j).IsQuasiHomogeneousAbove (0 - j) ρ' := fun j ρ' hρ' ↦
    ((htq j ρ' hρ').inclusion _).congr_degree (by ring)
  have hbs : ∀ j, ∃ ρ', (bs j).IsQuasiHomogeneousAbove (0 - j) ρ' := fun j ↦
    ⟨ρ + 1, hbq j _ (lt_add_one ρ)⟩
  have hρ : (bs 0).IsQuasiHomogeneousAbove (0 - ((0 : ℕ) : ℝ)) ρ :=
    isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr s hs hsr ↦ by
      simpa [bs, ht0] using isQuasiHomogeneousAbove_iff.1
        (isQuasiHomogeneousAbove_normalizedResolvent (hp := hp) hpd) x ξ hξ r hr s hs hsr
  refine ⟨classicalBalakrishnanIntegral hR hσ0 hσ1 b₀ bs hbs hb', ?_,
    fun j ρ' hρ' x ξ hξ hξ0 ↦ ?_, fun x ξ hξ hξ0 ↦ ?_⟩
  · rw [toSymbol_classicalBalakrishnanIntegral]
    funext q
    simp [coefficient_balakrishnanIntegral, b₀]
  · rw [coefficient_term_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb' j (hbq j ρ' hρ') hξ hξ0]
    simp [coefficient_balakrishnanIntegral, bs]
  · rw [coefficient_principal_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb' hρ hξ hξ0]
    simp [coefficient_balakrishnanIntegral, bs, ht0]

/-- *The Balakrishnan integrals of truncated parametrices are classical up to any order.* In the
setting of {name}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum` (namespace
{name}`TauCeti.WeakParameterSymbol`), let $`B_n` be symbols of frequency order $`0` that decay in
the parameter and have the coefficients of the truncations $`\sum_{j < N} t_j`. Then there is one
classical symbol $`c` of order $`-d \sigma`, whose homogeneous terms are the integrals of the $`t_j`
at large frequencies and whose principal symbol is the integral of the normalized resolvent of
{lean}`p` at nonzero frequencies of norm at least {lean}`ρ`, such that for every $`N` the
Balakrishnan integral of $`B_n` is $`c` minus a symbol of order $`-N - d \sigma`. No asymptotic sum
of the $`t_j` appears in the statement: the truncations, whose remainders as parametrices have
finite order, are the symbols that operator identities produce, and the same $`c` describes the
integrals of all of them. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {B : ℕ → WeakParameterSymbol n R V V d 0}
    (hB : ∀ N, (B N).HasParameterDecay)
    (hBt : ∀ N, (B N).coefficient = ∑ j ∈ range N, (t j).coefficient) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (ht j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1 (hB N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e := by
  -- The integral of an asymptotic sum `b ∼ ∑ⱼ tⱼ` is classical, and that of every truncation
  -- differs from it by the integral of the remainder `b - ∑_{j < N} tⱼ`.
  obtain ⟨b, hb⟩ := exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) ht
  obtain ⟨c, hc, hterm, hprin⟩ :=
    exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp ht htq
      ht0 hpd hb
  refine ⟨c, hterm, hprin, fun N ↦ ?_⟩
  obtain ⟨e, he⟩ := hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) ht (hB N) (hBt N)
  refine ⟨e, Symbol.ext ?_⟩
  simp [he, hc]

/-- *The Balakrishnan integrals of truncated parametrices, cut off in the position.* In the setting
of {name}`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub` (namespace
{name}`TauCeti.WeakParameterSymbol`), let {lean}`ψ` be a smooth real function of the position. There
is one classical symbol $`c` of order $`-d \sigma`, vanishing at the positions where $`\psi = 0`,
whose principal symbol at nonzero frequencies of norm at least {lean}`ρ` is $`\psi(x)` times the
integral of the normalized resolvent of {lean}`p`, such that for every $`N` the Balakrishnan
integral of $`\psi B_n` is $`c` minus a symbol of order $`-N - d \sigma` vanishing where
$`\psi = 0`. These are the symbols whose quantizations, between cutoffs of a chart, appear in
Balakrishnan's formula for the negative powers of an operator on a manifold. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {B : ℕ → WeakParameterSymbol n R V V d 0}
    (hB : ∀ N, (B N).HasParameterDecay)
    (hBt : ∀ N, (B N).coefficient = ∑ j ∈ range N, (t j).coefficient)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const))) (hB N))).coefficient =
          c.toSymbol.coefficient - e.coefficient := by
  obtain ⟨c, -, hprin, hc⟩ :=
    exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp ht htq ht0 hpd hB hBt
  have hψc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := Complex.ofRealCLM.contDiff.comp hψ
  refine ⟨c.smulLeft hψc, fun x ξ hξ hξ0 ↦ ?_, fun x hx ξ ↦ by simp [hx], fun N ↦ ?_⟩
  · simp [ClassicalSymbol.coefficient_principal_smulLeft, hprin x ξ hξ hξ0, Complex.coe_smul]
  -- Multiplying by `ψ` commutes with the integral, so it passes to `c` and to the remainder.
  obtain ⟨e, he⟩ := hc N
  refine ⟨Symbol.smulLeft hψc e, fun x hx ξ ↦ by simp [hx], funext fun q ↦ ?_⟩
  rw [balakrishnanIntegral_ofSymbol_comp (ha := hB N)]
  simp [he, Complex.coe_smul]

/-- *Seeley's symbol of the negative power is classical (left parametrix).* Let {lean}`p` be a
symbol of order {lean}`d` with values in the operators on a complex Hilbert space,
parameter-elliptic on a set of reciprocal parameters containing the open negative real axis and
homogeneous of degree {lean}`d` above the radius {lean}`ρ`, and let $`0 < \sigma < 1`. For every
asymptotic sum $`b \sim \sum_j q_j` of the terms of the formal left parametrix of $`1 - r p` whose
remainders decay in the parameter (such sums exist,
{name}`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms`),
the Balakrishnan integral of {lean}`b`, the symbol of $`A^{-\sigma}` in Seeley's construction, is a
classical symbol of order $`-d \sigma`:

* its homogeneous term of degree $`-d \sigma - j` is the Balakrishnan integral of $`q_j` at
  frequencies of norm at least any radius larger than {lean}`ρ`;
* its principal symbol at every nonzero frequency of norm at least {lean}`ρ` is the Balakrishnan
  integral of the normalized resolvent of {lean}`p`, which is $`p(x, \xi)^{-\sigma}` where
  $`p(x, \xi)` is strictly positive. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp)) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventTerms hp j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_leftNormalizedResolventTerms hp)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_leftNormalizedResolventTerms hpd hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r) hpd hb

/-- *Seeley's symbol of the negative power is classical (right parametrix).* The counterpart of
{name}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left` for an
asymptotic sum $`b \sim \sum_j q_j`, with remainders decaying in the parameter, of the terms of the
formal right parametrix of $`1 - r p`: the Balakrishnan integral of {lean}`b` is a classical symbol
of order $`-d \sigma`, with homogeneous terms the integrals of the $`q_j` at large frequencies and
principal symbol the integral of the normalized resolvent of {lean}`p`, which is
$`p(x, \xi)^{-\sigma}` where $`p(x, \xi)` is strictly positive. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_right
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp)) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventTerms hp j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_rightNormalizedResolventTerms hp)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_rightNormalizedResolventTerms hpd hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r) hpd hb

end Classical

end WeakParameterSymbol

/-! ### Large negative spectral parameters -/

/-- *Large negative spectral parameters.* Let {lean}`R` be a set of reciprocal spectral parameters
containing the open negative real axis, and $`r_{0i} > 0` finitely many radii. For
$`\tau > \sum_i r_{0i}^{-1}`, the spectral parameter $`-\tau` is nonzero and its reciprocal lies in
every $`R \cap \{\|r\| < r_{0i}\}`. Parametrices built from symbols that are elliptic with parameter
only for small reciprocal parameters, in each of finitely many charts, are thus available on the
half-line $`\{-\tau \mid \tau > \sum_i r_{0i}^{-1}\}`, as Balakrishnan's formula for the negative
powers needs. -/
theorem neg_ofReal_ne_zero_and_inv_mem_of_sum_inv_lt {ι : Type*} [Fintype ι] {r₀ : ι → ℝ}
    (hr₀ : ∀ i, 0 < r₀ i) {R : TopologicalSpace.Opens ℂ} (hR : ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R)
    {τ : ℝ} (hτ : ∑ i, (r₀ i)⁻¹ < τ) :
    -(τ : ℂ) ≠ 0 ∧ ∀ i, (-(τ : ℂ))⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens ℂ) := by
  have hτ0 : 0 < τ := (sum_nonneg fun i _ ↦ (inv_pos.2 (hr₀ i)).le).trans_lt hτ
  refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ0.ne'), fun i ↦ ?_⟩
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    TopologicalSpace.Opens.coe_mk]
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_neg, ← Complex.ofReal_inv]
    exact hR _ (inv_neg_iff.2 (neg_neg_iff_pos.2 hτ0))
  · simp only [Metric.mem_ball, dist_zero_right, inv_neg, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hτ0.le]
    refine (inv_lt_comm₀ hτ0 (hr₀ i)).2 (lt_of_le_of_lt ?_ hτ)
    exact single_le_sum (fun j _ ↦ (inv_pos.2 (hr₀ j)).le) (mem_univ i)

/-- *Negative spectral parameters.* Let $`R_i` be sets of reciprocal spectral parameters containing
the open negative real axis. For $`\tau > 0`, the spectral parameter $`-\tau` is nonzero and its
reciprocal lies in every $`R_i`. Parametrices built from symbols that are elliptic with parameter on
the whole of the $`R_i` are thus available on the whole half-line {lean}`{-τ | τ > 0}`. -/
theorem neg_ofReal_ne_zero_and_forall_inv_mem {ι : Type*} {R : ι → TopologicalSpace.Opens ℂ}
    (hR : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {τ : ℝ} (hτ : 0 < τ) :
    -(τ : ℂ) ≠ 0 ∧ ∀ i, (-(τ : ℂ))⁻¹ ∈ R i := by
  refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ.ne'), fun i ↦ ?_⟩
  rw [inv_neg, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  exact hR i _ (neg_neg_iff_pos.2 (inv_pos.2 hτ))

end TauCeti
