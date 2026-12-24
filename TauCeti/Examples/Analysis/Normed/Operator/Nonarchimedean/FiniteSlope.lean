/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.Diagonal
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.NumberTheory.NewtonPolygon.Roots
import TauCeti.RingTheory.Valuation.NormNormalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-slope and pure-slope summands of diagonal operators

Let $`K` be a complete ultrametric field whose norm is recovered from a real additive valuation $`v`
by $`\|x\| = b^{-v x}` with $`b > 1`, and let $`u = \operatorname{diag}(d(i))` act on
$`C_0(\mathbb{N}, K)`, with entries tending to zero. The Fredholm slopes of $`u` are the valuations
$`v(d(i))`, the multiplicity of a slope being the number of entries of that valuation
({name}`ZeroAtInftyContinuousMap.newtonSlopeMultiplicity_charPowerSeries_diagonalCLM`). This file
identifies the spectral summands attached to these slopes as spans of unit vectors:

* the finite-slope summand $`M_{\le h} = \ker Q_{\le h}\cdot(u)`, the range of a Riesz–Coleman
  projection of $`u` for the polynomial factor $`Q_{\le h}` of the normalised entire preparation of
  $`H_u` at the radius $`b^h`, is spanned by the unit vectors $`e_i` with $`v(d(i)) \le h`, since
  the projection is the coordinate projection onto these indices
  ({name}`ZeroAtInftyContinuousMap.eq_indicatorCLM_of_isEntirePreparation_diagonalCLM`);
* if the entries have strictly decreasing norms, the pure-slope summand of a slope $`\sigma`, the
  range of a Riesz–Coleman projection of $`u` for a nonzero polynomial all of whose slopes equal
  $`\sigma`, with range of dimension at least the multiplicity of $`\sigma`, is spanned by the
  $`e_i` with $`v(d(i)) = \sigma`. The pure-slope summands of
  {name}`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_pureSlope` are of this
  form. Here the range is spanned by the $`e_i` for which $`d(i)` is a root of the reversed factor
  ({name}`ContinuousLinearMap.IsRieszColemanProjection.range_eq_span_of_diagonalCLM`).

Two diagonal examples follow, with $`v \varpi = 1`:

* for $`\operatorname{diag}(\varpi^i)`, with slopes $`0, 1, 2, \ldots`, the summand $`M_{\le h}` is
  spanned by the $`e_i` with $`i \le h`, and is zero for $`h < 0`;
* $`u = \operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` has the negative slope $`-1`
  and norm greater than one. Its finite-slope summand $`M_{\le0}` is spanned by $`e_0` and $`e_1`,
  while its unit-root summand $`M_{=0}` is spanned by $`e_1`. So the two differ: the hypothesis
  $`\|u\| \le 1` of
  {name (scope := "TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.UnitRoot")}`ContinuousLinearMap.IsPrCompact.eq_of_dvd_of_norm_le_one`,
  which identifies them, cannot be dropped.

In both examples the projectors themselves are identified: they are the coordinate projections
onto the indices spanning the summand.

## Main results

* {forward}`TauCeti.FiniteSlopeExample.range_eq_span_of_isEntirePreparation`: the finite-slope
  summand $`M_{\le h}` of $`\operatorname{diag}(d(i))` is spanned by the $`e_i` with
  $`v(d(i)) \le h`, for any null family $`d`.
* {forward}`TauCeti.FiniteSlopeExample.range_eq_span_of_forall_mem_newtonSlopes_eq`: the pure-slope
  summand of a slope $`\sigma` is spanned by the $`e_i` with $`v(d(i)) = \sigma`.
* {forward}`TauCeti.FiniteSlopeExample.range_eq_span_of_forall_apply_eq_pow`,
  {forward}`TauCeti.FiniteSlopeExample.range_eq_bot_of_forall_apply_eq_pow`: the summands
  $`M_{\le h}` of $`\operatorname{diag}(\varpi^i)`;
  {forward}`TauCeti.FiniteSlopeExample.eq_indicatorCLM_of_forall_apply_eq_pow` and
  {forward}`TauCeti.FiniteSlopeExample.eq_zero_of_forall_apply_eq_pow` identify their projectors.
* {forward}`TauCeti.FiniteSlopeExample.range_eq_span_pair_of_forall_apply_eq_inv_mul_pow`,
  {forward}`TauCeti.FiniteSlopeExample.range_eq_span_singleton_of_forall_apply_eq_inv_mul_pow`,
  {forward}`TauCeti.FiniteSlopeExample.range_ne_range_of_forall_apply_eq_inv_mul_pow`: $`M_{\le0}`
  and $`M_{=0}` of $`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`, and that they
  differ; {forward}`TauCeti.FiniteSlopeExample.eq_indicatorCLM_pair_of_forall_apply_eq_inv_mul_pow`,
  {forward}`TauCeti.FiniteSlopeExample.eq_indicatorCLM_singleton_of_forall_apply_eq_inv_mul_pow` and
  {forward}`TauCeti.FiniteSlopeExample.ne_of_forall_apply_eq_inv_mul_pow` do the same for their
  projectors, the slope-$`0` factor being given as a divisor of the finite-slope factor.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §7.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127* (1997),
  417–479, Appendix A.
-/

public section

open Filter Topology Polynomial ContinuousLinearMap ZeroAtInftyContinuousMap
open TauCeti.PowerSeries (IsEntirePreparation)
open scoped ZeroAtInfty BoundedContinuousFunction PowerSeries

namespace TauCeti.FiniteSlopeExample

variable {K : Type*} [NontriviallyNormedField K] (v : AddValuation K (WithTop ℝ)) {d : ℕ →ᵇ K}

/-- If {lean}`d i` is nonzero and a root of the reversal of a nonzero polynomial {lean}`P`, its
valuation is a finite slope of {lean}`P`. -/
private theorem untop₀_mem_newtonSlopes {P : K[X]} (hP : P ≠ 0) {i : ℕ}
    (hdec : StrictAnti fun i ↦ ‖d i‖) (hi : P.reverse.IsRoot (d i)) :
    (v (d i)).untop₀ ∈ P.newtonSlopes v :=
  untop₀_mem_newtonSlopes_of_isRoot_reverse (fun _ ↦ v.top_iff.mp) hP
    (TauCeti.ne_zero_of_strictAnti_norm hdec i) hi

/-- The valuation of a nonzero entry is the real number it unfolds to. -/
private theorem coe_untop₀ (hdec : StrictAnti fun i ↦ ‖d i‖) (i : ℕ) :
    (((v (d i)).untop₀ : ℝ) : WithTop ℝ) = v (d i) :=
  WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (TauCeti.ne_zero_of_strictAnti_norm hdec i))

omit [NontriviallyNormedField K] in
/-- The range of the coordinate projection onto a finite set {lean}`S` of indices is spanned by the
unit vectors $`e_i` with $`i \in S`. -/
private theorem range_indicatorCLM {K : Type*} [NormedField K] {S : Set ℕ} (hS : S.Finite) :
    (indicatorCLM K S : C₀(ℕ, K) →L[K] C₀(ℕ, K)).range =
      Submodule.span K ((fun i ↦ single i (1 : K)) '' S) := by
  ext x
  rw [mem_span_image_single_one_iff hS, LinearMap.mem_range]
  refine ⟨?_, fun hx ↦ ⟨x, indicatorCLM_eq_self hx⟩⟩
  rintro ⟨y, rfl⟩ i hi
  simp [coe_indicatorCLM, hi]

variable [IsUltrametricDist K] [CompleteSpace K] {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))

include hb hv

/-- The multiplicity of a slope {lean}`σ` of the Fredholm series of $`\operatorname{diag}(d(i))` is
the number of entries of valuation {lean}`σ`. -/
private theorem newtonSlopeMultiplicity_eq_ncard (hd₀ : Tendsto d atTop (𝓝 0)) (σ : ℝ) :
    (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ = {i | v (d i) = σ}.ncard :=
  newtonSlopeMultiplicity_charPowerSeries_diagonalCLM v hb hv (by rwa [Nat.cofinite_eq_atTop]) σ

/-- *Pure-slope summands of a diagonal operator.* Let the entries of {lean}`d` have strictly
decreasing norms tending to zero. If {lean}`g` is a nonzero polynomial all of whose finite slopes
equal {lean}`σ`, and {lean}`E` is a Riesz–Coleman projection of $`\operatorname{diag}(d(i))` for
{lean}`g` whose range has dimension at least the multiplicity of {lean}`σ` as a slope of the
Fredholm series, then the range of {lean}`E` is spanned by the unit vectors $`e_i` with
$`v(d(i)) = \sigma`. -/
theorem range_eq_span_of_forall_mem_newtonSlopes_eq (hdec : StrictAnti fun i ↦ ‖d i‖)
    (hd₀ : Tendsto d atTop (𝓝 0)) {σ : ℝ} {g : K[X]} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hg : g ≠ 0) (hgσ : ∀ s ∈ g.newtonSlopes v, s = σ)
    (hE : IsRieszColemanProjection (diagonalCLM d) g E)
    (hrank : (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v σ ≤
      Module.finrank K E.range) :
    E.range = Submodule.span K ((fun i ↦ single i (1 : K)) '' {i | v (d i) = σ}) := by
  set Z := {i | g.reverse.IsRoot (d i)}
  set T := {i | v (d i) = (σ : WithTop ℝ)}
  have hZT : Z ⊆ T := fun i hi ↦ by
    rw [Set.mem_ofPred_eq, ← coe_untop₀ v hdec i, hgσ _ (untop₀_mem_newtonSlopes v hg hdec hi)]
  -- At most one entry has valuation `σ`, since the norms of the entries are distinct.
  have hT : T.Finite := Set.Subsingleton.finite fun i hi j hj ↦ hdec.injective <| by
    rw [hv _ (TauCeti.ne_zero_of_strictAnti_norm hdec i),
      hv _ (TauCeti.ne_zero_of_strictAnti_norm hdec j), Set.mem_ofPred_eq.mp hi,
      Set.mem_ofPred_eq.mp hj]
  have hZ := hT.subset hZT
  have hrange := hE.range_eq_span_of_diagonalCLM hZ
  -- The dimension count `|T| = dim (range E) ≤ |Z|` upgrades `Z ⊆ T` to an equality.
  have hcard : T.ncard ≤ Z.ncard := by
    rw [← newtonSlopeMultiplicity_eq_ncard v hb hv hd₀]
    refine hrank.trans ?_
    rw [hrange]
    exact (finrank_span_le_ncard _ (hZ.image _)).trans (Set.ncard_image_le hZ)
  rw [hrange]
  congr 2
  exact Set.eq_of_subset_of_ncard_le hZT hcard hT

/-- *Finite-slope summands of a diagonal operator.* Let the entries of {lean}`d` tend to zero, and
let $`H_u = Q \cdot S` be the normalised entire preparation of the Fredholm series of
$`u = \operatorname{diag}(d(i))` at the radius $`b^h`, in the degree given by the number of slopes
at most {lean}`h`. Then the range $`M_{\le h} = \ker Q\cdot(u)` of any Riesz–Coleman projection of
$`u` for {lean}`Q` is spanned by the unit vectors $`e_i` with $`v(d(i)) \le h`. -/
theorem range_eq_span_of_isEntirePreparation (hd₀ : Tendsto d atTop (𝓝 0)) {h : ℝ} {Q : K[X]}
    {S : K⟦X⟧} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E.range = Submodule.span K ((fun i ↦ single i (1 : K)) '' {i | v (d i) ≤ h}) := by
  rw [Nat.cofinite_eq_atTop.symm] at hd₀
  rw [eq_indicatorCLM_of_isEntirePreparation_diagonalCLM v hb hv hd₀ hQS hE,
    range_indicatorCLM (v.finite_setOf_le_of_tendsto_zero hb hv hd₀ h)]

section Examples

variable {ϖ : K} (hϖ : v ϖ = (1 : ℝ))
include hϖ

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- A scalar {lean}`ϖ` with {lean}`v ϖ = 1` satisfies $`0 < \|\varpi\| < 1`. -/
private theorem norm_pos_and_lt_one : 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 :=
  ⟨norm_pos_iff.2 fun h ↦ by simp [h] at hϖ,
    (v.norm_lt_one_iff hb hv).2 (hϖ ▸ WithTop.coe_pos.2 one_pos)⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The entries $`d(i) = c \cdot \varpi^i`, for $`c \ne 0` and {lean}`v ϖ = 1`, have strictly
decreasing norms tending to zero. -/
private theorem strictAnti_norm_and_tendsto {c : K} (hc : c ≠ 0) (hd : ∀ i, d i = c * ϖ ^ i) :
    (StrictAnti fun i ↦ ‖d i‖) ∧ Tendsto d atTop (𝓝 0) := by
  obtain ⟨hϖ0, hϖ1⟩ := norm_pos_and_lt_one v hb hv hϖ
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · simpa only [hd, norm_mul, norm_pow] using
      mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hϖ0 hϖ1 hij) (norm_pos_iff.2 hc)
  · have hd' : ⇑d = fun i ↦ c * ϖ ^ i := funext hd
    rw [hd', ← mul_zero c]
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1).const_mul c

/-- *Finite-slope summands of $`\operatorname{diag}(\varpi^i)`.* If {lean}`v ϖ = 1` and
$`d i = \varpi^i`, the slopes of $`\operatorname{diag}(d(i))` are $`0, 1, 2, \ldots`, and the
finite-slope summand $`M_{\le h}` is spanned by the unit vectors $`e_i` with $`i \le h`. -/
theorem range_eq_span_of_forall_apply_eq_pow (hd : ∀ i, d i = ϖ ^ i) {h : ℝ} {Q : K[X]}
    {S : K⟦X⟧} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E.range = Submodule.span K ((fun i ↦ single i (1 : K)) '' {i : ℕ | (i : ℝ) ≤ h}) := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto v hb hv hϖ one_ne_zero (by simpa using hd)
  rw [range_eq_span_of_isEntirePreparation v hb hv hd₀ hQS hE]
  congr 2
  ext i
  simp [hd, hϖ, ← WithTop.coe_natCast]

/-- For a negative cutoff {lean}`h`, the finite-slope summand $`M_{\le h}` of
$`\operatorname{diag}(\varpi^i)` is zero. -/
theorem range_eq_bot_of_forall_apply_eq_pow (hd : ∀ i, d i = ϖ ^ i) {h : ℝ} (hh : h < 0)
    {Q : K[X]} {S : K⟦X⟧} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E.range = ⊥ := by
  rw [range_eq_span_of_forall_apply_eq_pow v hb hv hϖ hd hQS hE, Submodule.span_eq_bot]
  rintro _ ⟨i, hi, -⟩
  exact absurd (hh.trans_le' hi) (Nat.cast_nonneg i).not_gt

/-- *Finite-slope projectors of $`\operatorname{diag}(\varpi^i)`.* If {lean}`v ϖ = 1` and
$`d i = \varpi^i`, the Riesz–Coleman projection of $`\operatorname{diag}(d(i))` for the polynomial
factor of the normalised entire preparation of its Fredholm series at $`b^h` is the coordinate
projection onto the $`i \le h`. -/
theorem eq_indicatorCLM_of_forall_apply_eq_pow (hd : ∀ i, d i = ϖ ^ i) {h : ℝ} {Q : K[X]}
    {S : K⟦X⟧} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E = indicatorCLM K {i : ℕ | (i : ℝ) ≤ h} := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto v hb hv hϖ one_ne_zero (by simpa using hd)
  rw [eq_indicatorCLM_of_isEntirePreparation_diagonalCLM v hb hv
    (by rwa [Nat.cofinite_eq_atTop]) hQS hE]
  congr 1
  ext i
  simp [hd, hϖ, ← WithTop.coe_natCast]

/-- For a negative cutoff {lean}`h`, the finite-slope projector of $`\operatorname{diag}(\varpi^i)`
is zero. -/
theorem eq_zero_of_forall_apply_eq_pow (hd : ∀ i, d i = ϖ ^ i) {h : ℝ} (hh : h < 0)
    {Q : K[X]} {S : K⟦X⟧} {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E = 0 := by
  rw [eq_indicatorCLM_of_forall_apply_eq_pow v hb hv hϖ hd hQS hE,
    Set.eq_empty_of_forall_notMem (s := {i : ℕ | (i : ℝ) ≤ h}) fun i hi ↦
      (Nat.cast_nonneg (α := ℝ) i).not_gt (Set.mem_ofPred_eq ▸ hi |>.trans_lt hh),
    indicatorCLM_empty]

section InvMulPow

variable (hd : ∀ i, d i = ϖ⁻¹ * ϖ ^ i)
include hd

omit [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- The entries $`\varpi^{-1} \cdot \varpi^i` of
$`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` have valuation $`i - 1`. -/
private theorem addValuation_apply_eq (i : ℕ) : v (d i) = ((i - 1 : ℝ) : WithTop ℝ) := by
  simp [hd, hϖ, sub_eq_add_neg, add_comm]

omit [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- The entries of $`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` of nonpositive
valuation are those at $`0` and $`1`. -/
private theorem setOf_le_zero_eq : {i | v (d i) ≤ ((0 : ℝ) : WithTop ℝ)} = {0, 1} := by
  ext i
  simp only [Set.mem_ofPred_eq, addValuation_apply_eq v hϖ hd, WithTop.coe_le_coe, sub_nonpos,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_cast
  omega

omit [IsUltrametricDist K] [CompleteSpace K] hb hv in
/-- The only entry of $`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` of valuation
zero is the one at $`1`. -/
private theorem setOf_eq_zero_eq : {i | v (d i) = ((0 : ℝ) : WithTop ℝ)} = {1} := by
  ext i
  simp [addValuation_apply_eq v hϖ hd]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem strictAnti_norm_and_tendsto_inv_mul_pow :
    (StrictAnti fun i ↦ ‖d i‖) ∧ Tendsto d atTop (𝓝 0) :=
  strictAnti_norm_and_tendsto v hb hv hϖ (inv_ne_zero fun h ↦ by simp [h] at hϖ) hd

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- If {lean}`v ϖ = 1` and $`d(i) = \varpi^{-1} \cdot \varpi^i`, the operator
$`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` has norm greater than one: its
entry $`\varpi^{-1}` has norm {lean}`‖ϖ‖⁻¹ > 1`. -/
theorem one_lt_norm_diagonalCLM_of_forall_apply_eq_inv_mul_pow : 1 < ‖diagonalCLM d‖ := by
  obtain ⟨hϖ0, hϖ1⟩ := norm_pos_and_lt_one v hb hv hϖ
  have hnorm : 1 < ‖d 0‖ := by
    rw [hd, pow_zero, mul_one, norm_inv]
    exact (one_lt_inv₀ hϖ0).2 hϖ1
  exact hnorm.trans_le <| (d.norm_coe_le_norm 0).trans_eq <|
    (ringOpNorm_diagonalCLM d).symm.trans (ringOpNorm_eq_opNorm _)

/-- *A negative slope.* If {lean}`v ϖ = 1` and $`d(i) = \varpi^{-1} \cdot \varpi^i`, the Fredholm
series of
$`\operatorname{diag}(d(i)) = \operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)` has the
slope $`-1`, with multiplicity one. -/
theorem newtonSlopeMultiplicity_neg_one_of_forall_apply_eq_inv_mul_pow :
    (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v (-1) = 1 := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto_inv_mul_pow v hb hv hϖ hd
  rw [newtonSlopeMultiplicity_eq_ncard v hb hv hd₀, Set.ncard_eq_one]
  refine ⟨0, Set.ext fun i ↦ ?_⟩
  rw [Set.mem_ofPred_eq, addValuation_apply_eq v hϖ hd, WithTop.coe_eq_coe]
  simp

/-- *The finite-slope summand at $`0` of
$`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`.* If {lean}`v ϖ = 1` and
$`d(i) = \varpi^{-1} \cdot \varpi^i`, the summand $`M_{\le0}` of $`\operatorname{diag}(d(i))` is
spanned by $`e_0` and $`e_1`: it contains the eigenvector $`e_0` of slope $`-1`. -/
theorem range_eq_span_pair_of_forall_apply_eq_inv_mul_pow {Q : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E.range = Submodule.span K {single 0 (1 : K), single 1 1} := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto_inv_mul_pow v hb hv hϖ hd
  rw [range_eq_span_of_isEntirePreparation v hb hv hd₀ hQS hE, setOf_le_zero_eq v hϖ hd,
    Set.image_pair]

/-- *The unit-root summand of $`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`.* If
{lean}`v ϖ = 1` and $`d(i) = \varpi^{-1} \cdot \varpi^i`, the pure-slope summand $`M_{=0}` of
$`\operatorname{diag}(d(i))` at the slope $`0`, the range of a Riesz–Coleman projection for a
nonzero polynomial {lean}`g` all of whose slopes are $`0`, with range of dimension at least the
multiplicity of $`0`, is spanned by $`e_1`. -/
theorem range_eq_span_singleton_of_forall_apply_eq_inv_mul_pow {g : K[X]}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)} (hg : g ≠ 0) (hg0 : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hE : IsRieszColemanProjection (diagonalCLM d) g E)
    (hrank : (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v 0 ≤
      Module.finrank K E.range) :
    E.range = K ∙ single 1 (1 : K) := by
  obtain ⟨hdec, hd₀⟩ := strictAnti_norm_and_tendsto_inv_mul_pow v hb hv hϖ hd
  rw [range_eq_span_of_forall_mem_newtonSlopes_eq v hb hv hdec hd₀ hg hg0 hE hrank,
    setOf_eq_zero_eq v hϖ hd, Set.image_singleton]

/-- *The finite-slope and unit-root summands can differ.* If {lean}`v ϖ = 1` and
$`d(i) = \varpi^{-1} \cdot \varpi^i`, the operator
$`u = \operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`, of norm greater than one, has
$`M_{\le0} \ne M_{=0}`: the first is spanned by $`e_0` and $`e_1`, the second by $`e_1`. So the
identification $`M_{\le0} = M_{=0}` of
{name (scope := "TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.UnitRoot")}`ContinuousLinearMap.IsPrCompact.eq_of_dvd_of_norm_le_one`
needs its hypothesis $`\|u\| \le 1`. -/
theorem range_ne_range_of_forall_apply_eq_inv_mul_pow {Q : K[X]} {S : K⟦X⟧} {g : K[X]}
    {E E' : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E)
    (hg : g ≠ 0) (hg0 : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hE' : IsRieszColemanProjection (diagonalCLM d) g E')
    (hrank : (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v 0 ≤
      Module.finrank K E'.range) :
    E.range ≠ E'.range := by
  rw [range_eq_span_pair_of_forall_apply_eq_inv_mul_pow v hb hv hϖ hd hQS hE,
    range_eq_span_singleton_of_forall_apply_eq_inv_mul_pow v hb hv hϖ hd hg hg0 hE' hrank]
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (h ▸ Submodule.subset_span (Set.mem_insert _ _) : single 0 (1 : K) ∈ K ∙ single 1 (1 : K))
  simpa using congr($ha 0)

/-- *The finite-slope projector at $`0` of
$`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`.* If {lean}`v ϖ = 1` and
$`d(i) = \varpi^{-1} \cdot \varpi^i`, the Riesz–Coleman projection of $`\operatorname{diag}(d(i))`
for the polynomial factor of the normalised entire preparation of its Fredholm series at $`b^0` is
the coordinate projection onto {lean}`({0, 1} : Set ℕ)`. -/
theorem eq_indicatorCLM_pair_of_forall_apply_eq_inv_mul_pow {Q : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E) :
    E = indicatorCLM K {0, 1} := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto_inv_mul_pow v hb hv hϖ hd
  rw [eq_indicatorCLM_of_isEntirePreparation_diagonalCLM v hb hv
    (by rwa [Nat.cofinite_eq_atTop]) hQS hE, setOf_le_zero_eq v hϖ hd]

/-- *The unit-root projector of $`\operatorname{diag}(\varpi^{-1}, 1, \varpi, \varpi^2, \ldots)`.*
If {lean}`v ϖ = 1` and $`d(i) = \varpi^{-1} \cdot \varpi^i`, let $`H = Q \cdot S` be the normalised
entire preparation of the Fredholm series of $`\operatorname{diag}(d(i))` at $`b^0`, and let
$`g \mid Q` have only the slope $`0` and degree the multiplicity of $`0`. Then the Riesz–Coleman
projection for {lean}`g` is the coordinate projection onto {lean}`({1} : Set ℕ)`. -/
theorem eq_indicatorCLM_singleton_of_forall_apply_eq_inv_mul_pow {Q g : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hgQ : g ∣ Q) (hg0 : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hgdeg : g.natDegree = (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v 0)
    (hE : IsRieszColemanProjection (diagonalCLM d) g E) :
    E = indicatorCLM K {1} := by
  obtain ⟨-, hd₀⟩ := strictAnti_norm_and_tendsto_inv_mul_pow v hb hv hϖ hd
  rw [eq_indicatorCLM_of_dvd_diagonalCLM v hb hv (by rwa [Nat.cofinite_eq_atTop]) le_rfl hQS hgQ
    hg0 hgdeg hE, setOf_eq_zero_eq v hϖ hd]

/-- *The finite-slope and unit-root projectors differ.* If {lean}`v ϖ = 1` and
$`d(i) = \varpi^{-1} \cdot \varpi^i`, the finite-slope projector of $`\operatorname{diag}(d(i))` at
the cutoff $`0` and the projector of a slope-$`0` divisor {lean}`g` of its finite-slope factor, of
degree the multiplicity of $`0`, differ: the first fixes the eigenvector $`e_0` of slope $`-1`,
which the second kills. -/
theorem ne_of_forall_apply_eq_inv_mul_pow {Q g : K[X]} {S : K⟦X⟧}
    {E E' : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v s)
      (diagonalCLM d).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM d) Q E)
    (hgQ : g ∣ Q) (hg0 : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hgdeg : g.natDegree = (diagonalCLM d).charPowerSeries.newtonSlopeMultiplicity v 0)
    (hE' : IsRieszColemanProjection (diagonalCLM d) g E') :
    E ≠ E' := by
  rw [eq_indicatorCLM_pair_of_forall_apply_eq_inv_mul_pow v hb hv hϖ hd hQS hE,
    eq_indicatorCLM_singleton_of_forall_apply_eq_inv_mul_pow v hb hv hϖ hd hQS hgQ hg0 hgdeg hE']
  intro h
  simpa using congr($h (single 0 1) 0)

end InvMulPow

end Examples

end TauCeti.FiniteSlopeExample
