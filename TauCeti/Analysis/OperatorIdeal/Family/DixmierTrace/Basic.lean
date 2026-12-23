/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.GeneralizedLimit
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
public import TauCeti.Analysis.OperatorIdeal.Family.Logarithmic
public import TauCeti.Analysis.SpecificLimits.LogarithmicTauberian
import Mathlib.NumberTheory.Harmonic.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Dixmier traces

Let $`\omega` be a generalized limit on bounded real sequences ({name}`TauCeti.GeneralizedLimit`).
The _Dixmier trace_ of an operator $`T` in the logarithmic ideal $`L^{1,\infty}` is the generalized
limit of its logarithmic Ky Fan means,

$`\operatorname{Tr}_{\omega}(T) = \operatorname{Lim}_{\omega} \left((\log (1 + N))^{-1} \sum_{j < N} a_j(T)\right)`,

where $`a_j(T)` are the approximation numbers of $`T`. The means are indexed from $`N = 1`: the
sequence {name}`ContinuousLinearMap.kyFanLogMean` of $`T` takes the value
$`(\log (N + 2))^{-1} K_{N+1}(T)` at $`N`, matching the indexing of the logarithmic gauge. An
operator lies in $`L^{1,\infty}` exactly when these means are bounded, and outside $`L^{1,\infty}`
the definition takes the junk value $`0`.

For a positive operator $`T` this is Dixmier's trace $`\operatorname{Tr}_{\omega}(T)`. The means
only see approximation numbers, so for a general operator the value is
$`\operatorname{Tr}_{\omega}(|T|)` ({forward}`TauCeti.dixmierTrace_modulus`).

The properties proved here hold for every generalized limit $`\omega`. The functional
$`\operatorname{Tr}_{\omega}` is nonnegative, bounded by the logarithmic gauge, positively
homogeneous and subadditive. It is monotone under Ky Fan domination, hence invariant under adjoints,
moduli and unitary changes of coordinates, and
$`\operatorname{Tr}_{\omega}(A T B) \le \|A\| \operatorname{Tr}_{\omega}(T) \|B\|`. It vanishes on
trace-class operators, and when the logarithmic means converge, $`\operatorname{Tr}_{\omega}(T)` is
their limit for every $`\omega`. The diagonal operator with approximation numbers $`1 / (j + 1)` has
Dixmier trace $`1`, by the logarithmic growth of the harmonic numbers.

The logarithmic means converge to $`L` exactly when the singular-value zeta function
$`\zeta_T(s) = \sum_j a_j(T)^s`, which converges for $`s > 1` on $`L^{1,\infty}`, has residue
$`\lim_{s \downarrow 1} (s - 1) \zeta_T(s) = L`. In that case every Dixmier trace of $`T` is this
residue.

Additivity on positive operators,
$`\operatorname{Tr}_{\omega}(S + T) = \operatorname{Tr}_{\omega}(S) + \operatorname{Tr}_{\omega}(T)`,
needs in addition that $`\omega` is dilation invariant
({name}`TauCeti.GeneralizedLimit.IsDilationInvariant`), together with the superadditivity
$`K_N(S) + K_N(T) \le K_{2N}(S + T)` of the Ky Fan sums of positive operators.

## Main declarations

* {forward}`TauCeti.dixmierTrace`: the Dixmier trace $`\operatorname{Tr}_{\omega}`.
* {forward}`TauCeti.dixmierTrace_eq_apply`: $`\operatorname{Tr}_{\omega}(T) = \omega f` for the
  bounded sequence $`f` of logarithmic means.
* {forward}`TauCeti.dixmierTrace_eq_of_tendsto`: convergent logarithmic means give
  $`\operatorname{Tr}_{\omega}(T)` their limit.
* {forward}`TauCeti.dixmierTrace_smul`, {forward}`TauCeti.dixmierTrace_add_le`: positive homogeneity
  and subadditivity.
* {forward}`TauCeti.dixmierTrace_le_apply_of_forall_le`: domination of the logarithmic means by a
  bounded sequence $`g` gives $`\operatorname{Tr}_{\omega}(T) \le \omega g`.
* {forward}`TauCeti.dixmierTrace_le_of_forall_kyFanGauge_le`,
  {forward}`TauCeti.dixmierTrace_comp_comp_le`: monotonicity under Ky Fan domination and the
  two-sided ideal bound.
* {forward}`TauCeti.dixmierTrace_eq_zero_of_mem_traceClass`: $`\operatorname{Tr}_{\omega}` vanishes
  on trace-class operators.
* {forward}`TauCeti.tendsto_kyFanLogMean_of_singularValue_eq`,
  {forward}`TauCeti.dixmierTrace_eq_one_of_singularValue_eq`: approximation numbers $`1 / (j + 1)`
  give logarithmic means tending to $`1` and Dixmier trace $`1`.
* {forward}`TauCeti.dixmierTrace_diagonalCLM_eq_one`: a diagonal operator on $`\mathcal{l}^2` whose
  coefficients have modulus $`1 / (j + 1)` has Dixmier trace $`1`.
* {forward}`TauCeti.tendsto_kyFanLogMean_iff_tendsto_sub_one_mul_tsum_rpow`: on $`L^{1,\infty}`,
  convergence of the logarithmic means is equivalent to the same residue of the singular-value zeta
  function.
* {forward}`TauCeti.dixmierTrace_eq_of_tendsto_sub_one_mul_tsum_rpow`: a zeta residue $`L` gives
  $`\operatorname{Tr}_{\omega}(T) = L` for every $`\omega`.

## References

* J. Dixmier, _Existence de traces non normales_, C. R. Acad. Sci. Paris Sér. A-B 262 (1966),
  A1107–A1108.
* A. Connes, _Noncommutative Geometry_, Academic Press, 1994, Chapter IV, §2.β.
-/

public section

open Filter Topology

open scoped NNReal ENNReal lp BoundedContinuousFunction

namespace TauCeti

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

open ContinuousLinearMap OperatorIdealFamily

open Classical in
/-- The *Dixmier trace*
$`\operatorname{Tr}_{\omega}(T) = \operatorname{Lim}_{\omega} \left((\log (1 + N))^{-1} \sum_{j < N} a_j(T)\right)`
of an operator {lean}`T` in the logarithmic ideal $`L^{1,\infty}`, for a generalized limit
{lean}`ω`. For positive {lean}`T` this is Dixmier's trace; in general it is the Dixmier trace of the
modulus $`|T|`. Outside $`L^{1,\infty}` the value is $`0`. -/
noncomputable def dixmierTrace (ω : GeneralizedLimit) (T : E →L[𝕜] F) : ℝ :=
  if hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule then
    ω (exists_coe_eq_kyFanLogMean hT).choose
  else 0

variable (ω : GeneralizedLimit)

/-- *Characterization of the Dixmier trace.* If the logarithmic means of {lean}`T` form the bounded
sequence {lean}`f`, then $`\operatorname{Tr}_{\omega}(T) = \omega f`. -/
theorem dixmierTrace_eq_apply {T : E →L[𝕜] F} (f : ℕ →ᵇ ℝ) (hf : ⇑f = T.kyFanLogMean) :
    dixmierTrace ω T = ω f := by
  have hT := mem_finiteSubmodule_logarithmic_of_forall_kyFanLogMean_le f fun N ↦ (congrFun hf N).ge
  rw [dixmierTrace, dite_eq_left hT]
  congr 1
  ext N
  rw [(exists_coe_eq_kyFanLogMean hT).choose_spec, hf]

/-- Outside $`L^{1,\infty}` the Dixmier trace takes the junk value $`0`. -/
theorem dixmierTrace_of_notMem {T : E →L[𝕜] F}
    (hT : T ∉ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) : dixmierTrace ω T = 0 :=
  dite_eq_right hT

/-- The Dixmier trace is nonnegative. -/
theorem dixmierTrace_nonneg (T : E →L[𝕜] F) : 0 ≤ dixmierTrace ω T := by
  by_cases hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule
  · obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
    rw [dixmierTrace_eq_apply ω f hf]
    exact ω.le_apply_of_eventually_le (Eventually.of_forall fun N ↦ hf ▸ T.kyFanLogMean_nonneg N)
  · rw [dixmierTrace_of_notMem ω hT]

/-- The Dixmier trace is at most the logarithmic gauge:
$`\operatorname{Tr}_{\omega}(T) \le \|T\|_{1,\infty}`. -/
theorem dixmierTrace_le_toReal_gauge_logarithmic (T : E →L[𝕜] F) :
    dixmierTrace ω T ≤ ((logarithmic 𝕜).gauge T).toReal := by
  by_cases hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule
  · obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
    rw [dixmierTrace_eq_apply ω f hf]
    exact ω.apply_le_of_eventually_le
      (Eventually.of_forall fun N ↦ hf ▸ kyFanLogMean_le_toReal_gauge_logarithmic hT N)
  · rw [dixmierTrace_of_notMem ω hT]
    exact ENNReal.toReal_nonneg

/-- The Dixmier trace is at least the {name}`liminf` of the logarithmic means. -/
theorem liminf_kyFanLogMean_le_dixmierTrace {T : E →L[𝕜] F}
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) :
    liminf T.kyFanLogMean atTop ≤ dixmierTrace ω T := by
  obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
  rw [dixmierTrace_eq_apply ω f hf, ← hf]
  exact ω.liminf_le_apply f

/-- The Dixmier trace is at most the {name}`limsup` of the logarithmic means. -/
theorem dixmierTrace_le_limsup_kyFanLogMean {T : E →L[𝕜] F}
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) :
    dixmierTrace ω T ≤ limsup T.kyFanLogMean atTop := by
  obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
  rw [dixmierTrace_eq_apply ω f hf, ← hf]
  exact ω.apply_le_limsup f

/-- *Convergent logarithmic means.* If the logarithmic means of {lean}`T` converge to {lean}`L`,
then every Dixmier trace of {lean}`T` equals {lean}`L`. -/
theorem dixmierTrace_eq_of_tendsto {T : E →L[𝕜] F} {L : ℝ}
    (h : Tendsto T.kyFanLogMean atTop (𝓝 L)) : dixmierTrace ω T = L := by
  obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean
    ((mem_finiteSubmodule_logarithmic_iff_bddAbove T).2 h.bddAbove_range)
  rw [dixmierTrace_eq_apply ω f hf]
  exact ω.map_of_tendsto (hf ▸ h)

/-- *Positive homogeneity.*
$`\operatorname{Tr}_{\omega}(c T) = \|c\| \operatorname{Tr}_{\omega}(T)`. -/
@[simp]
theorem dixmierTrace_smul (c : 𝕜) (T : E →L[𝕜] F) :
    dixmierTrace ω (c • T) = ‖c‖ * dixmierTrace ω T := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul, dixmierTrace_eq_apply ω 0 (funext fun N ↦ by simp), map_zero]
  by_cases hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule
  · obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
    rw [dixmierTrace_eq_apply ω f hf, dixmierTrace_eq_apply ω (‖c‖ • f)
      (funext fun N ↦ by simp [hf]), map_smul, smul_eq_mul]
  · have hcT : c • T ∉ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule := fun h ↦
      hT (by simpa [hc] using Submodule.smul_mem _ c⁻¹ h)
    rw [dixmierTrace_of_notMem ω hT, dixmierTrace_of_notMem ω hcT, mul_zero]

/-- The Dixmier trace of the zero operator vanishes. -/
@[simp]
theorem dixmierTrace_zero : dixmierTrace ω (0 : E →L[𝕜] F) = 0 := by
  simpa using dixmierTrace_smul ω (0 : 𝕜) (0 : E →L[𝕜] F)

/-- *Domination by a bounded sequence.* If the logarithmic means of {lean}`S` are bounded by the
bounded sequence {lean}`g`, then $`\operatorname{Tr}_{\omega}(S) \le \omega g`. In particular
{lean}`S` lies in $`L^{1,\infty}`
({name}`TauCeti.OperatorIdealFamily.mem_finiteSubmodule_logarithmic_of_forall_kyFanLogMean_le`). -/
theorem dixmierTrace_le_apply_of_forall_le {S : E →L[𝕜] F} (g : ℕ →ᵇ ℝ)
    (h : ∀ N, S.kyFanLogMean N ≤ g N) : dixmierTrace ω S ≤ ω g := by
  obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean
    (mem_finiteSubmodule_logarithmic_of_forall_kyFanLogMean_le g h)
  rw [dixmierTrace_eq_apply ω f hf]
  exact OrderHomClass.mono ω fun N ↦ (congrFun hf N).trans_le (h N)

/-- *Subadditivity.*
$`\operatorname{Tr}_{\omega}(S + T) \le \operatorname{Tr}_{\omega}(S) + \operatorname{Tr}_{\omega}(T)`
for {lean}`S` and {lean}`T` in $`L^{1,\infty}`. -/
theorem dixmierTrace_add_le {S T : E →L[𝕜] F}
    (hS : S ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule)
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) :
    dixmierTrace ω (S + T) ≤ dixmierTrace ω S + dixmierTrace ω T := by
  obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hS
  obtain ⟨g, hg⟩ := exists_coe_eq_kyFanLogMean hT
  rw [dixmierTrace_eq_apply ω f hf, dixmierTrace_eq_apply ω g hg, ← map_add]
  exact dixmierTrace_le_apply_of_forall_le ω _ fun N ↦ by
    simpa [hf, hg] using kyFanLogMean_add_le S T N

/-- *Monotonicity under Ky Fan domination.* If {lean}`T` lies in $`L^{1,\infty}` and
$`K_k(S) \le K_k(T)` for every $`k`, then
$`\operatorname{Tr}_{\omega}(S) \le \operatorname{Tr}_{\omega}(T)`. The operators may act between
different spaces. -/
theorem dixmierTrace_le_of_forall_kyFanGauge_le {S : G →L[𝕜] H} {T : E →L[𝕜] F}
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule)
    (h : ∀ k, S.kyFanGauge k ≤ T.kyFanGauge k) : dixmierTrace ω S ≤ dixmierTrace ω T := by
  obtain ⟨g, hg⟩ := exists_coe_eq_kyFanLogMean hT
  rw [dixmierTrace_eq_apply ω g hg]
  exact dixmierTrace_le_apply_of_forall_le ω g fun N ↦
    (kyFanLogMean_le_of_forall_kyFanGauge_le h N).trans (congrFun hg N).ge

/-- Operators with the same approximation numbers have the same Dixmier trace. -/
theorem dixmierTrace_eq_of_sameSingularValues {S : G →L[𝕜] H} {T : E →L[𝕜] F}
    (h : SameSingularValues S T) : dixmierTrace ω S = dixmierTrace ω T := by
  by_cases hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule
  · obtain ⟨f, hf⟩ := exists_coe_eq_kyFanLogMean hT
    rw [dixmierTrace_eq_apply ω f hf, dixmierTrace_eq_apply ω f (hf.trans h.kyFanLogMean_eq.symm)]
  · rw [dixmierTrace_of_notMem ω (mt h.mem_finiteSubmodule_logarithmic_iff.1 hT),
      dixmierTrace_of_notMem ω hT]

/-- *Adjoint invariance.* $`\operatorname{Tr}_{\omega}(T^\dagger) = \operatorname{Tr}_{\omega}(T)`.
-/
@[simp]
theorem dixmierTrace_adjoint (T : E →L[𝕜] F) : dixmierTrace ω (adjoint T) = dixmierTrace ω T :=
  dixmierTrace_eq_of_sameSingularValues ω ((sameSingularValues_iff _ _).2 (singularValue_adjoint T))

/-- *Modulus invariance.* $`\operatorname{Tr}_{\omega}(|T|) = \operatorname{Tr}_{\omega}(T)`: the
Dixmier trace of an operator is that of its modulus. -/
@[simp]
theorem dixmierTrace_modulus (T : E →L[𝕜] F) : dixmierTrace ω T.modulus = dixmierTrace ω T :=
  dixmierTrace_eq_of_sameSingularValues ω (sameSingularValues_modulus T)

/-- *Unitary invariance.* The Dixmier trace is invariant under linear isometric changes of
coordinates on the source and the target. -/
@[simp]
theorem dixmierTrace_comp_linearIsometryEquiv (T : E →L[𝕜] F) (e : G ≃ₗᵢ[𝕜] E)
    (f : F ≃ₗᵢ[𝕜] H) :
    dixmierTrace ω (f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.toLinearIsometry.toContinuousLinearMap) = dixmierTrace ω T :=
  dixmierTrace_eq_of_sameSingularValues ω (sameSingularValues_comp_linearIsometryEquiv T e f)

/-- *The two-sided ideal bound.*
$`\operatorname{Tr}_{\omega}(A T B) \le \|A\| \operatorname{Tr}_{\omega}(T) \|B\|` for {lean}`T` in
$`L^{1,\infty}`. -/
theorem dixmierTrace_comp_comp_le (A : G →L[𝕜] H) {T : F →L[𝕜] G} (B : E →L[𝕜] F)
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge F G).finiteSubmodule) :
    dixmierTrace ω (A ∘L T ∘L B) ≤ ‖A‖ * dixmierTrace ω T * ‖B‖ := by
  obtain ⟨g, hg⟩ := exists_coe_eq_kyFanLogMean hT
  rw [dixmierTrace_eq_apply ω g hg, mul_right_comm, ← smul_eq_mul, ← map_smul]
  exact dixmierTrace_le_apply_of_forall_le ω _ fun N ↦ by
    simpa [hg, mul_right_comm] using kyFanLogMean_comp_comp_le A T B N

/-- *Dixmier traces vanish on the trace class.* -/
theorem dixmierTrace_eq_zero_of_mem_traceClass {T : E →L[𝕜] F}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge E F).finiteSubmodule) : dixmierTrace ω T = 0 :=
  dixmierTrace_eq_of_tendsto ω
    (tendsto_kyFanLogMean_of_summable ((mem_finiteSubmodule_traceClass_iff T).1 hT))

/-- *Dixmier traces vanish on finite-rank operators.* -/
theorem dixmierTrace_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    dixmierTrace ω T = 0 :=
  dixmierTrace_eq_zero_of_mem_traceClass ω <| (mem_finiteSubmodule_traceClass_iff T).2 <|
    (T.nuclearENorm_ne_top_iff_summable).1 (T.nuclearENorm_ne_top_of_rank_le hT)

/-- *The harmonic model.* An operator with approximation numbers $`a_j(T) = 1 / (j + 1)` has
logarithmic Ky Fan means converging to $`1`: its Ky Fan sums are the harmonic numbers, which grow
like $`\log N`. -/
theorem tendsto_kyFanLogMean_of_singularValue_eq {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : ∀ j, T.singularValue j = ((j : ℝ≥0) + 1)⁻¹) :
    Tendsto T.kyFanLogMean atTop (𝓝 1) := by
  have hpos (N : ℕ) : 0 < Real.log (N + 2) := Real.log_natCast_add_pos one_lt_two N
  have hK (N : ℕ) : (T.kyFanGauge (N + 1) : ℝ) = harmonic (N + 1) := by
    simp [kyFanGauge_def, hT, harmonic]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (Real.tendsto_log_natCast_add_atTop 2).inv_tendsto_atTop.const_add 1)
    (fun N ↦ ?_) (fun N ↦ ?_)
  · -- `log (N + 2) ≤ H_(N+1)`.
    rw [kyFanLogMean_def, hK, le_div_iff₀ (hpos N), one_mul]
    simpa [add_assoc, one_add_one_eq_two] using log_add_one_le_harmonic (N + 1)
  · -- `H_(N+1) ≤ 1 + log (N + 1) ≤ 1 + log (N + 2)`.
    have hH : (harmonic (N + 1) : ℝ) ≤ 1 + Real.log (N + 2) :=
      (harmonic_le_one_add_log (N + 1)).trans (by
        gcongr
        push_cast
        linarith)
    rw [kyFanLogMean_def, hK, div_le_iff₀ (hpos N)]
    calc (harmonic (N + 1) : ℝ) ≤ 1 + Real.log (N + 2) := hH
      _ = _ := by rw [add_mul, one_mul, inv_mul_cancel₀ (hpos N).ne', add_comm]

/-- An operator with approximation numbers $`a_j(T) = 1 / (j + 1)` has Dixmier trace $`1` for every
generalized limit {lean}`ω`. -/
theorem dixmierTrace_eq_one_of_singularValue_eq {T : E →L[𝕜] F}
    (hT : ∀ j, T.singularValue j = ((j : ℝ≥0) + 1)⁻¹) : dixmierTrace ω T = 1 :=
  dixmierTrace_eq_of_tendsto ω (tendsto_kyFanLogMean_of_singularValue_eq hT)

/-- *A Dixmier trace equal to $`1`.* On $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})`, a diagonal
operator whose coefficients have modulus $`1 / (j + 1)` has Dixmier trace $`1` for every generalized
limit {lean}`ω`. -/
theorem dixmierTrace_diagonalCLM_eq_one (d : ℓ^∞(ℕ, 𝕜)) (hd : ∀ j, ‖d j‖ = ((j : ℝ) + 1)⁻¹) :
    dixmierTrace ω (lp.diagonalCLM (p := 2) d) = 1 := by
  have hanti : Antitone fun j ↦ ‖d j‖ := fun i j hij ↦ by
    simp only [hd]
    gcongr
  refine dixmierTrace_eq_one_of_singularValue_eq ω fun j ↦ ?_
  rw [lp.singularValue_diagonalCLM d hanti, ← NNReal.coe_inj]
  simp [hd]

/-! ### Zeta residues -/

/-- *The logarithmic Tauberian theorem on $`L^{1,\infty}`.* For {lean}`T` in the logarithmic ideal,
the logarithmic means of {lean}`T` tend to {lean}`L` exactly when $`(s - 1) \sum_j a_j(T)^s` tends
to {lean}`L` as $`s \downarrow 1`; the series converges for every $`s > 1`. -/
theorem tendsto_kyFanLogMean_iff_tendsto_sub_one_mul_tsum_rpow {T : E →L[𝕜] F}
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) {L : ℝ} :
    Tendsto T.kyFanLogMean atTop (𝓝 L) ↔
      Tendsto (fun s : ℝ ↦ (s - 1) * ∑' j, (T.singularValue j : ℝ) ^ s) (𝓝[>] 1) (𝓝 L) := by
  have hmean : T.kyFanLogMean = fun N : ℕ ↦
      (∑ j ∈ Finset.range (N + 1), (T.singularValue j : ℝ)) / Real.log ((N : ℝ) + 2) := by
    ext N
    rw [kyFanLogMean_def, kyFanGauge_def, NNReal.coe_sum]
  have hanti : Antitone fun j ↦ (T.singularValue j : ℝ) := fun i j hij ↦
    NNReal.coe_le_coe.2 (T.antitone_singularValue hij)
  have hsum (s : ℝ) (hs : 1 < s) : Summable fun j ↦ (T.singularValue j : ℝ) ^ s :=
    summable_rpow_of_sum_le_mul_log (fun j ↦ NNReal.coe_nonneg _) hanti (fun N ↦ by
      rw [← div_le_iff₀ (Real.log_natCast_add_pos one_lt_two N), ← congrFun hmean N]
      exact kyFanLogMean_le_toReal_gauge_logarithmic hT N) hs
  rw [hmean]
  exact (tendsto_sub_one_mul_tsum_rpow_iff_tendsto_sum_div_log
    (fun j ↦ NNReal.coe_nonneg _) hanti hsum).symm

/-- *Dixmier traces as zeta residues.* If $`T \in L^{1,\infty}` and $`(s - 1) \sum_j a_j(T)^s` tends
to {lean}`L` as $`s \downarrow 1`, then $`\operatorname{Tr}_{\omega}(T) = L` for every generalized
limit {lean}`ω`. -/
theorem dixmierTrace_eq_of_tendsto_sub_one_mul_tsum_rpow {T : E →L[𝕜] F}
    (hT : T ∈ ((logarithmic 𝕜).operatorGauge E F).finiteSubmodule) {L : ℝ}
    (h : Tendsto (fun s : ℝ ↦ (s - 1) * ∑' j, (T.singularValue j : ℝ) ^ s) (𝓝[>] 1) (𝓝 L)) :
    dixmierTrace ω T = L :=
  dixmierTrace_eq_of_tendsto ω ((tendsto_kyFanLogMean_iff_tendsto_sub_one_mul_tsum_rpow hT).2 h)

end TauCeti
