/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Distribution.TestFunction.FourierAtom
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# The wave front set under differentiation and differential operators

This file proves that the wave front set of a complex distribution does not grow under
differentiation: $`\operatorname{WF}(\partial_v T) \subseteq \operatorname{WF}(T)`, and hence
$`\operatorname{WF}(\partial^m T) \subseteq \operatorname{WF}(T)` for iterated derivatives.

Combining this with the sum rule {name}`Distribution.waveFrontSet_add_subset` and the smooth
multiplication rule {name}`Distribution.waveFrontSet_smulLeftCLM_subset`, a differential operator
$`P = \sum c_{\alpha} a_{\alpha} \partial^{\alpha}` with smooth real coefficients $`a_{\alpha}` and
complex constants $`c_{\alpha}`, which covers every operator with smooth complex coefficients,
satisfies $`\operatorname{WF}(P T) \subseteq \operatorname{WF}(T)`
({forward}`Distribution.waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset`). This is the
microlocality of differential operators, the first case of that of pseudodifferential operators.

The proof goes through the localized Fourier transform $`\eta \mapsto T(\varphi e_{\eta})`, where
$`e_{\eta}(x) = \mathbf{e}(-\langle x, \eta \rangle)`. The product rule
{name}`TestFunction.lineDerivOp_bilinLeftCLM_fourierAtom` gives

$`(\partial_v T)(\varphi e_{\eta}) = 2\pi i \langle v, \eta \rangle T(\varphi e_{\eta}) - T((\partial_v \varphi) e_{\eta})`

({forward}`Distribution.localFourier_lineDerivOp`), and the polynomial factor
$`\langle v, \eta \rangle` is absorbed by rapid decay of every order.

## Main results

* {forward}`Distribution.localFourier_lineDerivOp`: the localized Fourier transform of a derivative.
* {forward}`Distribution.one_add_norm_pow_mul_norm_localFourier_lineDerivOp_le`: its decay estimate.
* {forward}`Distribution.IsMicrolocallySmoothAt.lineDerivOp`,
  {forward}`Distribution.IsMicrolocallySmoothAt.iteratedLineDerivOp`,
  {forward}`Distribution.waveFrontSet_lineDerivOp_subset`,
  {forward}`Distribution.waveFrontSet_iteratedLineDerivOp_subset`: the wave front set of a
  derivative.
* {forward}`Distribution.waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset`: differential
  operators with smooth coefficients do not enlarge the wave front set.
* {forward}`Distribution.waveFrontSet_sum_smul_iteratedLineDerivOp_subset`: the same for constant
  coefficients.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §8.1.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter LineDeriv Metric Real Set TopologicalSpace TestFunction
open scoped Distributions Topology RealInnerProductSpace ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- *The localized Fourier transform of a derivative.* By the product rule
$`\partial_v (\varphi e_{\eta}) = (\partial_v \varphi) e_{\eta} - 2\pi i \langle v, \eta \rangle \varphi e_{\eta}`,

$`(\partial_v T)(\varphi e_{\eta}) = 2\pi i \langle v, \eta \rangle T(\varphi e_{\eta}) - T((\partial_v \varphi) e_{\eta})`.
-/
@[simp]
theorem localFourier_lineDerivOp (T : 𝓓'(Ω, ℂ)) (v : E) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (∂_{v} T).localFourier φ η =
      2 * π * I * ⟪v, η⟫ * T.localFourier φ η - T.localFourier (∂_{v} φ) η := by
  rw [localFourier_def, localFourier_def, localFourier_def, complexPairing_lineDerivOp,
    lineDerivOp_bilinLeftCLM_fourierAtom, map_sub, map_smul, smul_eq_mul]
  ring

/-- The factor $`2\pi i \langle v, \eta \rangle` of the localized Fourier transform of a derivative
$`\partial_v T` ({name}`Distribution.localFourier_lineDerivOp`) is bounded by
$`2\pi \|v\| (1 + \|\eta\|)`, so it costs one order of decay. -/
theorem _root_.TauCeti.norm_two_pi_I_mul_inner_le (v η : E) :
    ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ ≤ 2 * π * ‖v‖ * (1 + ‖η‖) := by
  calc ‖(2 * π * I * ⟪v, η⟫ : ℂ)‖ = 2 * π * |⟪v, η⟫| := by
        simp [abs_of_pos Real.pi_pos]
    _ ≤ 2 * π * (‖v‖ * (1 + ‖η‖)) := by
        gcongr
        exact (abs_real_inner_le_norm v η).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg v))
    _ = 2 * π * ‖v‖ * (1 + ‖η‖) := by ring

/-- *The decay estimate for the localized Fourier transform of a derivative.* By
{name}`Distribution.localFourier_lineDerivOp`, the factor $`2\pi i \langle v, \eta \rangle` costs
one order of decay:

$`(1 + \|\eta\|)^N \|(\partial_v T)(\varphi e_{\eta})\| \le 2\pi \|v\| (1 + \|\eta\|)^{N+1} \|T(\varphi e_{\eta})\| + (1 + \|\eta\|)^N \|T((\partial_v \varphi) e_{\eta})\|`.
-/
theorem one_add_norm_pow_mul_norm_localFourier_lineDerivOp_le (T : 𝓓'(Ω, ℂ)) (v : E)
    (φ : 𝓓(Ω, ℂ)) (N : ℕ) (η : E) :
    (1 + ‖η‖) ^ N * ‖(∂_{v} T).localFourier φ η‖ ≤
      2 * π * ‖v‖ * ((1 + ‖η‖) ^ (N + 1) * ‖T.localFourier φ η‖) +
        (1 + ‖η‖) ^ N * ‖T.localFourier (∂_{v} φ) η‖ := by
  rw [localFourier_lineDerivOp]
  calc (1 + ‖η‖) ^ N *
        ‖2 * π * I * ⟪v, η⟫ * T.localFourier φ η - T.localFourier (∂_{v} φ) η‖
      ≤ (1 + ‖η‖) ^ N * (2 * π * ‖v‖ * (1 + ‖η‖) * ‖T.localFourier φ η‖) +
          (1 + ‖η‖) ^ N * ‖T.localFourier (∂_{v} φ) η‖ := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
        rw [norm_mul]
        gcongr
        exact TauCeti.norm_two_pi_I_mul_inner_le v η
    _ = 2 * π * ‖v‖ * ((1 + ‖η‖) ^ (N + 1) * ‖T.localFourier φ η‖) +
          (1 + ‖η‖) ^ N * ‖T.localFourier (∂_{v} φ) η‖ := by ring

section FiniteDimensional

variable [FiniteDimensional ℝ E] {T : 𝓓'(Ω, ℂ)} {x ξ : E}

/-! ### Differentiation -/

/-- A derivative $`\partial_v T` of a distribution microlocally smooth at $`(x, \xi)` is
microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.lineDerivOp (hT : T.IsMicrolocallySmoothAt x ξ) (v : E) :
    (∂_{v} T).IsMicrolocallySmoothAt x ξ := by
  have hx : x ∈ Ω := by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySmoothAt_iff.1 hT
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hdecay⟩ := hT.exists_nhds_cone
  obtain ⟨φ, hφU', hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) hU hx (1 : ℂ)
  refine isMicrolocallySmoothAt_iff.2 ⟨φ, by simp [hφx], Γ, hΓ, hξ, hcone, fun N ↦ ?_⟩
  -- Both terms of `localFourier_lineDerivOp` decay; the factor `⟪v, η⟫` costs one order.
  obtain ⟨C₁, hC₁⟩ := hdecay φ hφU' (N + 1)
  obtain ⟨C₂, hC₂⟩ := hdecay (∂_{v} φ) ((tsupport_fderiv_apply_subset ℝ v).trans hφU') N
  refine ⟨2 * π * ‖v‖ * C₁ + C₂, fun η hη ↦
    (one_add_norm_pow_mul_norm_localFourier_lineDerivOp_le T v φ N η).trans ?_⟩
  gcongr
  exacts [hC₁ η hη, hC₂ η hη]

/-- An iterated derivative {lean}`∂^{m} T` of a distribution microlocally smooth at $`(x, \xi)` is
microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.iteratedLineDerivOp (hT : T.IsMicrolocallySmoothAt x ξ) {n : ℕ}
    (m : Fin n → E) : (∂^{m} T).IsMicrolocallySmoothAt x ξ := by
  induction n with
  | zero => simpa using hT
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left]
    exact (ih _).lineDerivOp _

/-- *The wave front set of a derivative* lies in the wave front set of the distribution. -/
theorem waveFrontSet_lineDerivOp_subset (T : 𝓓'(Ω, ℂ)) (v : E) :
    (∂_{v} T).waveFrontSet ⊆ T.waveFrontSet := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hvT⟩ := mem_waveFrontSet_iff.1 hp
  exact mem_waveFrontSet_iff.2 ⟨hx, hξ, fun hT ↦ hvT (hT.lineDerivOp v)⟩

/-- The wave front set of an iterated derivative {lean}`∂^{m} T` lies in the wave front set of
{lean}`T`. -/
theorem waveFrontSet_iteratedLineDerivOp_subset (T : 𝓓'(Ω, ℂ)) {n : ℕ} (m : Fin n → E) :
    (∂^{m} T).waveFrontSet ⊆ T.waveFrontSet := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left]
    exact (waveFrontSet_lineDerivOp_subset _ _).trans (ih _)

/-- *Differential operators do not enlarge the wave front set* (Hörmander I, §8.1). For finitely
many smooth real coefficients $`a(i)`, complex constants $`c(i)` and iterated directions $`m(i)`,
the operator $`P T = \sum_{i \in s} c(i) \cdot a(i) \, \partial^{m(i)} T` satisfies
$`\operatorname{WF}(P T) \subseteq \operatorname{WF}(T)`. Writing a smooth complex coefficient as
$`u + i v`, this covers every linear differential operator with smooth complex coefficients. -/
theorem waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) {a : ι → E → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → E) (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ s, c i • smulLeftCLM Ω ℂ ⊤ (a i) (∂^{m i} T)).waveFrontSet ⊆ T.waveFrontSet :=
  (waveFrontSet_sum_subset s _).trans <| iUnion₂_subset fun i _ ↦
    (waveFrontSet_smul_subset _ _).trans <| (waveFrontSet_smulLeftCLM_subset _ (ha i)).trans <|
      inter_subset_left.trans (waveFrontSet_iteratedLineDerivOp_subset T (m i))

/-- *Constant-coefficient differential operators do not enlarge the wave front set*: for
$`P T = \sum_{i \in s} c(i) \cdot \partial^{m(i)} T`,
$`\operatorname{WF}(P T) \subseteq \operatorname{WF}(T)`. -/
theorem waveFrontSet_sum_smul_iteratedLineDerivOp_subset {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) {k : ι → ℕ} (m : ∀ i, Fin (k i) → E) (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ s, c i • ∂^{m i} T).waveFrontSet ⊆ T.waveFrontSet :=
  (waveFrontSet_sum_subset s _).trans <| iUnion₂_subset fun i _ ↦
    (waveFrontSet_smul_subset _ _).trans (waveFrontSet_iteratedLineDerivOp_subset T (m i))

end FiniteDimensional

end Distribution
