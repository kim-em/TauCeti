/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Distribution.TestFunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth multiplication of test forms and the Leibniz rule for currents

For an open set $`\Omega` of a real normed space $`E`, a smooth function $`f : E \to \mathbb{R}`
acts on test functions on $`\Omega` by pointwise multiplication, and a smooth covector field
$`\alpha`, a map from $`E` to the continuous $`\mathbb{R}`-linear maps from $`E` to $`\mathbb{R}`
acts on test $`k`-forms by the wedge product $`\omega \mapsto \alpha \land \omega`, with values in
test $`(k + 1)`-forms. Both are continuous linear maps for the LF topology: the first is Mathlib's
{name}`TestFunction.smulLeftCLM`, the second is built from Mathlib's
{name}`TestFunction.bilinLeftCLM`. They do not enlarge supports and commute with extension of test
functions to a larger open set. In a finite-dimensional space, multiplication by a function that is
$`C^n` on $`\Omega` only, with no condition off $`\Omega`, is also a continuous linear map: on the
tests supported in a compact $`K \subseteq \Omega` it is multiplication by a globally $`C^n`
function equal to it near $`K`.

The exterior derivative satisfies the Leibniz rule $`d(f \omega) = df \land \omega + f\, d\omega` on
test forms. Transposing, for a current $`T` (a continuous linear functional on test
$`(k + 1)`-forms), the current $`fT = T \circ (f\, \cdot)` has boundary
$`\partial(fT) = f\, \partial T - T \llcorner df`, where $`\partial T = T \circ d` and
$`(T \llcorner df)(\omega) = T(df \land \omega)`.

The wedge $`\alpha \land \omega` with a one-form is the alternatization of
$`v \mapsto \alpha v \cdot \omega`, the operation through which Mathlib's {name}`extDeriv` is
defined, so that it lands in degree $`k + 1` like the exterior derivative.
{name (scope := "TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry")}`ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply`
identifies it with the paired wedge
{name (scope := "TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic")}`ContinuousAlternatingMap.pairedWedge`
of the one-form $`\alpha` with $`\omega`.

## Main declarations

* {forward}`TestFunction.tsupport_smulLeftCLM_subset`, {forward}`TestFunction.smulLeftCLM_monoCLM`:
  Mathlib's multiplication $`\varphi \mapsto f \varphi` of test functions does not enlarge supports
  and commutes with extension of test functions.
* {forward}`TestFunction.smulLeftCLM_of_not_contDiff`: Mathlib's multiplication is zero on a
  multiplier that is not $`C^n`.
* {forward}`TestFunction.smulLeftCLM_const`: multiplication by a constant function is scalar
  multiplication.
* {forward}`TestFunction.smulLeftCLMOfContDiffOn`: multiplication $`\varphi \mapsto g \varphi` of
  test functions on $`\Omega` by a function $`C^n` on $`\Omega` only, which depends only on the
  values of the multiplier on $`\Omega` ({forward}`TestFunction.smulLeftCLMOfContDiffOn_congr`).
* {forward}`TestFunction.norm_iteratedFDeriv_smulLeftCLM_le`: the Leibniz bound for $`a \Psi` when
  the derivatives of $`a` are only controlled on a set containing the support of $`\Psi`.
* {forward}`TestFunction.exists_mul_eq_of_forall_ne_zero`: a test function divided by a smooth
  function that does not vanish near its support is a test function, with derivative bounds.
* {forward}`TestFunction.exists_sum_mul_eq_ite_of_forall_det_ne_zero`: the same for a matrix of
  smooth functions whose determinant does not vanish near the support: the columns of
  $`A^{-1} \varphi` are test functions, with derivative bounds.
* {forward}`TestFunction.hasTemperateGrowth_mul`: the product $`\chi f` of a complex test function
  with a smooth function has temperate growth.
* {forward}`TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset`: the pairing
  $`x \mapsto A(x)(\varphi(x))` of a test function on $`\Omega'` with a smooth operator field is a
  test function on any open $`\Omega` containing $`\operatorname{tsupport}(A) \cap \Omega'`.
* {forward}`TestFunction.exists_divergenceCLM_smul_eq`: the bounded test field for the divergence
  product rule.
* {forward}`TestFunction.oneFormWedgeCLM`: the wedge $`\omega \mapsto \alpha \land \omega` of test
  forms with a smooth one-form.
* {forward}`TestFunction.norm_oneFormWedgeCLM_apply_le`: the pointwise bound
  $`\|(\alpha \land \omega) x\| \le (k + 1) \|\alpha x\| \|\omega x\|`, with its extended-norm form
  {forward}`TestFunction.enorm_oneFormWedgeCLM_apply_le`.
* {forward}`TestFunction.extDerivCLM_smulLeftCLM`: the Leibniz rule
  $`d(f \omega) = df \land \omega + f\, d\omega`.
* {forward}`ContinuousLinearMap.comp_smulLeftCLM_comp_extDerivCLM`: the boundary of a smooth
  multiple of a current, $`\partial(fT) = f\, \partial T - T \llcorner df`.
* {forward}`ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le`: the Leibniz bound
  $`N_i(\chi g) \le 2^k N_k(\chi) M` for the product of a complex smooth function $`\chi` supported
  in a compact set with a smooth function $`g` whose derivatives of order at most $`k` are bounded
  by $`M`.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7.
* L. Simon, _Introduction to Geometric Measure Theory_, Chapter 6.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E} {n : ℕ∞} {k : ℕ}

section SmulLeft

/-- Mathlib's {name}`TestFunction.smulLeftCLM` takes the junk value $`0` on a multiplier that is not
$`C^n`. -/
@[simp]
theorem smulLeftCLM_of_not_contDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ¬ ContDiff ℝ n g) :
    smulLeftCLM Ω F n g = 0 := by
  simp [smulLeftCLM, hg]

variable {f g : E → ℝ}

/-- Multiplying by a function does not enlarge the support of a test function. This holds for every
{lean}`f`, since Mathlib's {name}`TestFunction.smulLeftCLM` is zero when {lean}`f` is not $`C^n`. -/
theorem tsupport_smulLeftCLM_subset (f : E → ℝ) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (smulLeftCLM Ω F n f φ : E → F) ⊆ tsupport f ∩ tsupport φ := by
  by_cases hf : ContDiff ℝ n f
  · exact tsupport_subset_inter_of_apply_eq_smul (smulLeftCLM_apply_apply hf φ)
  · simp [smulLeftCLM_of_not_contDiff hf]

/-- Multiplying by a constant function is scalar multiplication. -/
@[simp]
theorem smulLeftCLM_const (c : ℝ) :
    smulLeftCLM Ω F n (fun _ ↦ c) = c • ContinuousLinearMap.id ℝ 𝓓^{n}(Ω, F) := by
  ext φ x
  simp [contDiff_const]

/-- Multiplication by a smooth function is homogeneous in the multiplier. -/
theorem smulLeftCLM_smul (hf : ContDiff ℝ n f) (c : ℝ) :
    smulLeftCLM Ω F n (c • f) = c • smulLeftCLM Ω F n f := by
  have hcf : ContDiff ℝ n (c • f) := hf.const_smul c
  ext φ x
  simp [hcf, hf, smul_smul]

/-- Multiplication by a function commutes with extending test functions from {lean}`Ω'` to
{lean}`Ω`. This holds for every {lean}`f`, since Mathlib's {name}`TestFunction.smulLeftCLM` is zero
when {lean}`f` is not $`C^n`. -/
@[simp]
theorem smulLeftCLM_monoCLM (f : E → ℝ) (φ : 𝓓^{n}(Ω', F)) :
    smulLeftCLM Ω F n f (monoCLM ℝ φ) = monoCLM ℝ (smulLeftCLM Ω' F n f φ) := by
  by_cases hf : ContDiff ℝ n f
  · ext x
    by_cases h : Ω' ≤ Ω <;> simp [monoCLM_apply, h, hf]
  · simp [smulLeftCLM_of_not_contDiff hf]

open scoped ContDiff in
/-- The product of a complex test function with a smooth function has temperate growth: it is
smooth with compact support. Such products are the multipliers that localize a differential
operator near the support of the test function. -/
theorem hasTemperateGrowth_mul (χ : 𝓓(Ω, ℂ)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x ↦ χ x * f x).HasTemperateGrowth :=
  χ.hasCompactSupport.mul_right.hasTemperateGrowth (χ.contDiff.mul hf)

end SmulLeft

section Bounds

open Set
open scoped ContDiff

/-- *Dividing a test function by a smooth function.* Let {lean}`φ` be a test function supported in
{lean}`K`, and let {lean}`p` be smooth and nonvanishing on an open set $`W \supseteq K`. Then
$`\varphi / p` is a test function $`\Psi` supported in {lean}`K` with $`p \Psi = \varphi`. If the
derivatives of order at most {lean}`n` of $`p^{-1}` are bounded by $`Q \ge 0` on {lean}`K` and those
of {lean}`φ` by {lean}`B`, then those of $`\Psi` are bounded by $`2^n Q B`. -/
theorem exists_mul_eq_of_forall_ne_zero (φ : 𝓓(Ω, ℂ)) {K W : Set E} (hW : IsOpen W)
    (hKW : K ⊆ W) (hφK : tsupport φ ⊆ K) {p : E → ℂ} (hp : ContDiffOn ℝ ∞ p W)
    (hpW : ∀ y ∈ W, p y ≠ 0) {n : ℕ} {Q B : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ i ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (fun z ↦ (p z)⁻¹) y‖ ≤ Q)
    (hB : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ B) :
    ∃ Ψ : 𝓓(Ω, ℂ), tsupport Ψ ⊆ K ∧ (∀ y, p y * Ψ y = φ y) ∧
      ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i Ψ y‖ ≤ 2 ^ n * Q * B := by
  have hinv : ContDiffOn ℝ ∞ (fun y ↦ (p y)⁻¹) W := hp.inv hpW
  have hcd : ContDiff ℝ ∞ (fun y ↦ (p y)⁻¹ * φ y) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hinv φ.contDiff.contDiffOn
      hW (hφK.trans hKW)
  have hts : tsupport (fun y ↦ (p y)⁻¹ * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
  refine ⟨⟨fun y ↦ (p y)⁻¹ * φ y, hcd, φ.hasCompactSupport.mono' (subset_tsupport _ |>.trans hts),
    hts.trans φ.tsupport_subset⟩, hts.trans hφK, fun y ↦ ?_, fun i hi y ↦ ?_⟩
  · by_cases hy : y ∈ W
    · exact mul_inv_cancel_left₀ (hpW y hy) (φ y)
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hKW (hφK h))]
  · refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset hW hKW hinv φ.contDiff hφK
      (by exact_mod_cast le_top) hQ0
      (fun l hl z hz ↦ hQ l (hl.trans hi) z hz) (fun l hl z ↦ hB l (hl.trans hi) z) y).trans ?_
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
    gcongr
    exact one_le_two

/-- *Dividing a test function by a matrix of smooth functions.* Let {lean}`φ` be a test function
supported in {lean}`K`, and let {lean}`A` be a matrix of functions smooth on an open set
$`W \supseteq K` whose determinant does not vanish on {lean}`W`. For each {lean}`k` there are test
functions $`\Psi j` supported in {lean}`K` with
$`\sum_j A(y)_{ij}\, (\Psi j)(y) = \delta_{ik}\, \varphi(y)`, namely
$`\Psi j = (A^{-1}) j k \varphi`. If the derivatives of order at most {lean}`n` of the reciprocal of
the determinant are bounded by $`Q \ge 0` on {lean}`K`, those of the entries of the adjugate by
$`G \ge 0` on {lean}`K`, and those of {lean}`φ` by {lean}`B`, then those of every $`\Psi j` are
bounded by $`2^n Q (2^n G B)`. -/
theorem exists_sum_mul_eq_ite_of_forall_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : 𝓓(Ω, ℂ)) {K W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) (hφK : tsupport φ ⊆ K)
    {A : E → Matrix ι ι ℂ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ A z i j) W)
    (hAW : ∀ y ∈ W, (A y).det ≠ 0) {n : ℕ} {Q G B : ℝ} (hQ0 : 0 ≤ Q) (hG0 : 0 ≤ G)
    (hQ : ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun z ↦ ((A z).det)⁻¹) y‖ ≤ Q)
    (hG : ∀ j k, ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun z ↦ (A z).adjugate j k) y‖ ≤ G)
    (hB : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l φ y‖ ≤ B) (k : ι) :
    ∃ Ψ : ι → 𝓓(Ω, ℂ), (∀ j, tsupport (Ψ j) ⊆ K) ∧
      (∀ i y, ∑ j, A y i j * Ψ j y = if i = k then φ y else 0) ∧
      ∀ j, ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (Ψ j) y‖ ≤ 2 ^ n * Q * (2 ^ n * G * B) := by
  have hadj (j : ι) := ContDiffOn.matrix_adjugate hA j k
  -- The test functions `adj(A) j k φ`.
  choose φ' hφ' using fun j ↦ exists_coe_eq_of_tsupport_subset
    (f := fun z ↦ (A z).adjugate j k * φ z)
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right (hadj j)
      φ.contDiff.contDiffOn hW (hφK.trans hKW)).contDiffOn
    (tsupport_mul_subset_right (f := fun z ↦ (A z).adjugate j k))
  have hφ'K (j : ι) : tsupport (φ' j) ⊆ K := by
    rw [hφ' j]
    exact tsupport_mul_subset_right.trans hφK
  have hφ'B (j : ι) : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (φ' j) y‖ ≤ 2 ^ n * G * B := by
    intro l hl y
    rw [hφ' j]
    refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset hW hKW
      (hadj j) φ.contDiff hφK (by exact_mod_cast le_top) hG0
      (fun l' hl' z hz ↦ hG j k l' (hl'.trans hl) z hz) (fun l' hl' z ↦ hB l' (hl'.trans hl) z)
      y).trans ?_
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
    gcongr
    exact one_le_two
  -- Divide them by the determinant.
  choose Ψ hΨK hΨ hΨB using fun j ↦ (φ' j).exists_mul_eq_of_forall_ne_zero hW hKW (hφ'K j)
    (ContDiffOn.matrix_det hA) hAW hQ0 hQ (hφ'B j)
  refine ⟨Ψ, hΨK, fun i y ↦ ?_, hΨB⟩
  by_cases hy : y ∈ W
  · refine mul_left_cancel₀ (hAW y hy) ?_
    have h := congrFun (Matrix.mul_adjugate (A y)) i
    have h' := congrFun h k
    rw [Matrix.mul_apply] at h'
    calc (A y).det * ∑ j, A y i j * Ψ j y = ∑ j, A y i j * (A y).adjugate j k * φ y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun (hφ' j) y
          rw [← hΨ j y] at hj
          rw [mul_assoc, ← hj]
          ring
      _ = (A y).det * if i = k then φ y else 0 := by
          rw [← Finset.sum_mul, h']
          split_ifs with hik <;> simp [hik]
  · have hy' : y ∉ K := fun h ↦ hy (hKW h)
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hφK h)
    have hΨy (j : ι) : Ψ j y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hΨK j h)
    simp [hφy, hΨy]

/-- The derivatives of order at most {lean}`n` of a smooth multiple $`a \Psi` of a test function
supported in {lean}`K` are bounded by $`2^n G B`, if those of {lean}`a` are bounded by $`G \ge 0` on
{lean}`K` and those of {lean}`Ψ` by {lean}`B`. -/
theorem norm_iteratedFDeriv_smulLeftCLM_le {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (Ψ : 𝓓(Ω, ℂ)) {K : Set E} (hΨK : tsupport Ψ ⊆ K) {n : ℕ} {G B : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun z ↦ (a z : ℂ)) y‖ ≤ G)
    (hB : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l Ψ y‖ ≤ B) :
    ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (smulLeftCLM Ω ℂ ⊤ a Ψ) y‖ ≤ 2 ^ n * G * B := by
  intro l hl y
  have hcoe : ⇑(smulLeftCLM Ω ℂ ⊤ a Ψ) = fun z ↦ (a z : ℂ) * Ψ z := by
    ext z
    simp [ha, Complex.real_smul]
  rw [hcoe]
  refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset isOpen_univ (subset_univ K)
    (Complex.ofRealCLM.contDiff.comp ha).contDiffOn Ψ.contDiff hΨK (by exact_mod_cast le_top) hG0
    (fun l' hl' z hz ↦ hG l' (hl'.trans hl) z hz) (fun l' hl' z ↦ hB l' (hl'.trans hl) z)
    y).trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
  gcongr
  exact one_le_two

end Bounds

section SmulLeftOfContDiffOn

open Set

variable [FiniteDimensional ℝ E] {f g : E → ℝ}

/-- A globally $`C^n` function that agrees with {lean}`g` near the compact set
$`K \subseteq \Omega`. -/
private noncomputable def extendOn (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) : E → ℝ :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose

private theorem contDiff_extendOn (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) : ContDiff ℝ n (extendOn hg hK) :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec.1

private theorem extendOn_eventuallyEq (hg : ContDiffOn ℝ n g Ω) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) {x : E} (hx : x ∈ (K : Set E)) : extendOn hg hK =ᶠ[nhds x] g := by
  obtain ⟨-, -, -, -, h⟩ :=
    (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec
  exact h x hx

/-- *Multiplication by a function $`C^n` on {lean}`Ω`*, $`\varphi \mapsto g \varphi`, as a
continuous linear map on the $`C^n` test functions on {lean}`Ω`. Nothing is required of {lean}`g`
off {lean}`Ω`; when {lean}`g` is $`C^n` on all of {lean}`E` this is {name}`TestFunction.smulLeftCLM`
({forward}`TestFunction.smulLeftCLMOfContDiffOn_eq_smulLeftCLM`). On the tests supported in a
compact $`K \subseteq \Omega` it is multiplication by a globally $`C^n` function that agrees with
{lean}`g` near $`K`. -/
noncomputable def smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) :
    𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F) :=
  TestFunction.limitCLM ℝ (fun φ ↦ (exists_coe_eq_smul_of_contDiffOn hg φ).choose)
    (fun K hK ↦ smulLeftCLM Ω F n (extendOn hg hK) ∘L ofSupportedInCLM ℝ hK)
    (fun K hK φ ↦ by
      ext x
      rw [ContinuousLinearMap.comp_apply, smulLeftCLM_apply_apply (contDiff_extendOn hg hK),
        (exists_coe_eq_smul_of_contDiffOn hg _).choose_spec, coe_ofSupportedInCLM]
      by_cases hx : x ∈ (K : Set E)
      · rw [(extendOn_eventuallyEq hg hK hx).eq_of_nhds, coe_ofSupportedIn]
      · simp [φ.zero_on_compl hx])

@[simp]
theorem smulLeftCLMOfContDiffOn_apply (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) (x : E) :
    smulLeftCLMOfContDiffOn hg φ x = g x • φ x := by
  rw [smulLeftCLMOfContDiffOn, limitCLM_apply, (exists_coe_eq_smul_of_contDiffOn hg φ).choose_spec]

/-- A multiple of a test function by a function $`C^n` on {lean}`Ω`, as a function, is the pointwise
product. -/
theorem coe_smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    (smulLeftCLMOfContDiffOn hg φ : E → F) = g • ⇑φ :=
  funext (smulLeftCLMOfContDiffOn_apply hg φ)

/-- Multiplying by a function $`C^n` on {lean}`Ω` does not enlarge the support of a test function.
-/
theorem tsupport_smulLeftCLMOfContDiffOn_subset (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (smulLeftCLMOfContDiffOn hg φ : E → F) ⊆ tsupport g ∩ tsupport φ :=
  tsupport_subset_inter_of_apply_eq_smul (smulLeftCLMOfContDiffOn_apply hg φ)

/-- For a function $`C^n` on all of {lean}`E`, multiplication by it is
{name}`TestFunction.smulLeftCLM`. -/
theorem smulLeftCLMOfContDiffOn_eq_smulLeftCLM (hg : ContDiff ℝ n g) :
    (smulLeftCLMOfContDiffOn hg.contDiffOn : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      smulLeftCLM Ω F n g := by
  ext φ x
  simp [hg]

/-- Multiplication by a function $`C^n` on {lean}`Ω` depends only on the values of the multiplier on
{lean}`Ω`. -/
theorem smulLeftCLMOfContDiffOn_congr (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω)
    (hfg : EqOn f g Ω) :
    (smulLeftCLMOfContDiffOn hf : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) = smulLeftCLMOfContDiffOn hg := by
  ext φ x
  by_cases hx : x ∈ (Ω : Set E)
  · simp [hfg hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- Multiplication by a function $`C^n` on {lean}`Ω` is additive in the multiplier. -/
theorem smulLeftCLMOfContDiffOn_add (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω) :
    (smulLeftCLMOfContDiffOn (hf.add hg) : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      smulLeftCLMOfContDiffOn hf + smulLeftCLMOfContDiffOn hg := by
  ext φ x
  simp [add_smul]

/-- Multiplication by a function $`C^n` on {lean}`Ω` is homogeneous in the multiplier. -/
theorem smulLeftCLMOfContDiffOn_smul (hf : ContDiffOn ℝ n f Ω) (c : ℝ) :
    (smulLeftCLMOfContDiffOn (hf.const_smul c) : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      c • smulLeftCLMOfContDiffOn hf := by
  ext φ x
  simp [smul_smul]

/-- Multiplying by two functions $`C^n` on {lean}`Ω` in turn is multiplying by their product. -/
@[simp]
theorem smulLeftCLMOfContDiffOn_smulLeftCLMOfContDiffOn (hf : ContDiffOn ℝ n f Ω)
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLMOfContDiffOn hf (smulLeftCLMOfContDiffOn hg φ) =
      smulLeftCLMOfContDiffOn (hf.mul hg) φ := by
  ext x
  simp [smul_smul]

/-- Multiplication by a function $`C^n` on {lean}`Ω` commutes with extending test functions from
$`\Omega' \le \Omega` to {lean}`Ω`. -/
@[simp]
theorem smulLeftCLMOfContDiffOn_monoCLM (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω)
    (φ : 𝓓^{n}(Ω', F)) :
    smulLeftCLMOfContDiffOn hg (monoCLM ℝ φ : 𝓓^{n}(Ω, F)) =
      monoCLM ℝ (smulLeftCLMOfContDiffOn (hg.mono h) φ) := by
  ext x
  simp [monoCLM_apply, h]

end SmulLeftOfContDiffOn

section ClmApply

open Function Set
open scoped ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- *Pairing a test function with a $`C^n` operator field from a smaller open set.* If
{lean}`A : E → F →L[ℝ] G` is $`C^n` with {lean}`tsupport A ∩ Ω' ⊆ Ω` and {lean}`φ` is a $`C^n` test
function on {lean}`Ω'`, then $`x \mapsto A(x)(\varphi(x))` is a $`C^n` test function on {lean}`Ω`,
whether or not $`\Omega' \le \Omega`. This covers a scalar multiple $`f \varphi` (take
$`A x = f x \cdot id`) and the pairing $`Df\, \varphi` with a derivative. -/
theorem exists_coe_eq_clm_apply_of_tsupport_inter_subset {A : E → F →L[ℝ] G}
    (hA : ContDiff ℝ n A) (h : tsupport A ∩ Ω' ⊆ Ω) (φ : 𝓓^{n}(Ω', F)) :
    ∃ ψ : 𝓓^{n}(Ω, G), ⇑ψ = fun x => A x (φ x) := by
  have hsupp : support (fun x => A x (φ x)) ⊆ support A ∩ support φ :=
    fun x hx => ⟨fun h0 => hx (by simp [h0]), fun h0 => hx (by simp [h0])⟩
  exact ⟨⟨fun x => A x (φ x), hA.clm_apply φ.contDiff,
    φ.hasCompactSupport.mono fun x hx => (hsupp hx).2,
    (closure_mono hsupp |>.trans (closure_inter_subset_inter_closure _ _)).trans
      ((inter_subset_inter_right _ φ.tsupport_subset).trans h)⟩, rfl⟩

end ClmApply

section OneFormWedge

variable {α : E → E →L[ℝ] ℝ}

/-- The wedge $`\alpha \land \omega` of a test {lean}`k`-form $`\omega` on {lean}`Ω` with a $`C^n`
one-form {lean}`α`, as a continuous linear map into test $`(k + 1)`-forms. Pointwise,
$`\alpha \land \omega` is the alternatization of $`v \mapsto \alpha v \cdot \omega`, see
{forward}`TestFunction.oneFormWedgeCLM_apply`. -/
noncomputable def oneFormWedgeCLM (hα : ContDiff ℝ n α) :
    𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) :=
  bilinLeftCLM
    ((ContinuousLinearMap.compL ℝ (E →L[ℝ] ℝ) _ _ (alternatizeUncurryFinCLM ℝ E F)) ∘L
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E [⋀^Fin k]→L[ℝ] F)).flip) hα

@[simp]
theorem oneFormWedgeCLM_apply (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    oneFormWedgeCLM hα ω x = alternatizeUncurryFin ((α x).smulRight (ω x)) := by
  simp [oneFormWedgeCLM]

/-- Pointwise, the wedge $`\alpha \land \omega` is bounded in operator norm by
$`(k + 1) \|\alpha x\| \|\omega x\|`. -/
theorem norm_oneFormWedgeCLM_apply_le (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F))
    (x : E) : ‖oneFormWedgeCLM hα ω x‖ ≤ (k + 1) * ‖α x‖ * ‖ω x‖ := by
  rw [oneFormWedgeCLM_apply, mul_assoc, ← ContinuousLinearMap.norm_smulRight_apply]
  exact norm_alternatizeUncurryFin_le _

/-- The pointwise bound
$`\|(\alpha \land \omega)(x)\|_e \le (k + 1) \|\alpha(x)\|_e \|\omega(x)\|_e` in extended norms. -/
theorem enorm_oneFormWedgeCLM_apply_le (hα : ContDiff ℝ n α)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    ‖oneFormWedgeCLM hα ω x‖ₑ ≤ (k + 1) * ‖α x‖ₑ * ‖ω x‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast norm_oneFormWedgeCLM_apply_le hα ω x

/-- The wedge with a smooth one-form does not enlarge the support of a test form. -/
theorem tsupport_oneFormWedgeCLM_subset (hα : ContDiff ℝ n α)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    tsupport (oneFormWedgeCLM hα ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) ⊆ tsupport α ∩ tsupport ω := by
  have h₀ : alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) = 0 :=
    map_zero (alternatizeUncurryFinCLM ℝ E F)
  refine Set.subset_inter (closure_mono fun x hx ↦ ?_) (closure_mono fun x hx ↦ ?_) <;>
    contrapose hx <;> simp [Function.notMem_support.1 hx, h₀]

/-- The wedge with a smooth one-form commutes with extending test forms from {lean}`Ω'` to
{lean}`Ω`. -/
@[simp]
theorem oneFormWedgeCLM_monoCLM (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω', E [⋀^Fin k]→L[ℝ] F)) :
    oneFormWedgeCLM hα (monoCLM ℝ ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) =
      monoCLM ℝ (oneFormWedgeCLM hα ω) := by
  have h₀ : alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) = 0 :=
    map_zero (alternatizeUncurryFinCLM ℝ E F)
  ext x : 1
  by_cases h : Ω' ≤ Ω <;> simp [monoCLM_apply, h, h₀]

end OneFormWedge

section Leibniz

variable {f : E → ℝ}

/-- *The Leibniz rule* for test forms: $`d(f \omega) = df \land \omega + f\, d\omega` for a smooth
function {lean}`f`. -/
theorem extDerivCLM_smulLeftCLM (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (smulLeftCLM Ω _ ⊤ f ω) =
      oneFormWedgeCLM (contDiff_infty_iff_fderiv.1 hf).2 ω +
        smulLeftCLM Ω _ ⊤ f (extDerivCLM ω) := by
  ext x : 1
  rw [extDerivCLM_apply, smulLeftCLM_apply hf, ← Pi.smul_def',
    TauCeti.extDeriv_function_smul (hf.differentiable (by simp) x)
      (ω.contDiff.differentiable (by simp) x)]
  simp [hf, add_comm]

end Leibniz

end TestFunction

namespace ContinuousLinearMap

open TestFunction
open scoped Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] {Ω : TopologicalSpace.Opens E} {k : ℕ} {f : E → ℝ}

/-- *The boundary of a smooth multiple of a current*: for a continuous linear functional {lean}`T`
on test $`(k + 1)`-forms and a smooth function {lean}`f`,
$`\partial(fT) = f\, \partial T - T \llcorner df`. Here $`fT = T \circ (f\, \cdot)`, the boundary is
$`\partial T = T \circ d`, and $`(T \llcorner df)(\omega) = T(df \land \omega)`. -/
theorem comp_smulLeftCLM_comp_extDerivCLM
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (T ∘L smulLeftCLM Ω _ ⊤ f) ∘L extDerivCLM =
      (T ∘L extDerivCLM) ∘L smulLeftCLM Ω _ ⊤ f -
        T ∘L oneFormWedgeCLM (contDiff_infty_iff_fderiv.1 hf).2 := by
  ext ω
  simp [extDerivCLM_smulLeftCLM hf ω]

end ContinuousLinearMap

namespace ContDiffMapSupportedIn

open TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- The $`C^i` seminorms, $`i \le k`, of $`\chi g` are bounded by $`2^k N_k(\chi) M` when {lean}`M`
bounds the derivatives of {lean}`g` of order at most {lean}`k`. -/
theorem seminorm_bilinLeftCLM_mul_le (χ : 𝓓_{K}(E, ℂ)) {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    {k : ℕ} {M : ℝ} (hM : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) {i : ℕ} (hi : i ≤ k) :
    N[ℂ]_{K, i} (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg χ) ≤
      2 ^ k * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le k) 0)
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i _).2 fun x _ ↦ ?_
  rw [bilinLeftCLM_apply]
  simp only [ContinuousLinearMap.mul_apply']
  refine (norm_iteratedFDeriv_mul_le χ.contDiff hg x (mod_cast le_top)).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
        gcongr with j hj
        · exact (norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
            (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2
              ((Finset.mem_range_succ_iff.1 hj).trans hi)))
        · exact hM _ ((Nat.sub_le i j).trans hi) x
    _ = 2 ^ i * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ _ := by gcongr; exact one_le_two

end ContDiffMapSupportedIn

namespace TestFunction

open Function Set TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bounded multiplier sends a test vector field to the specified open region, with
pointwise value $`\chi x \cdot \varphi x`, a controlled norm and the divergence product rule. -/
theorem exists_divergenceCLM_smul_eq {W U : Opens E} (φ : 𝓓(W, E))
    (hφ : ∀ x, ‖φ x‖ ≤ 1) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {c : ℝ} (hχc : ∀ x, |χ x| ≤ c) (hU : tsupport χ ∩ W ⊆ U) :
    ∃ (ψ : 𝓓(U, E)) (η : 𝓓(U, ℝ)), (∀ x, ψ x = χ x • φ x) ∧
      (∀ x, ‖ψ x‖ ≤ c) ∧
      (∀ x, η x = fderiv ℝ χ x (φ x)) ∧
      ∀ x, divergenceCLM ψ x = χ x * divergenceCLM φ x + η x := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ χ x • ContinuousLinearMap.id ℝ E) (hχ.smul contDiff_const)
    ((inter_subset_inter_left _ (tsupport_smul_subset_left χ fun _ ↦ ContinuousLinearMap.id ℝ E)
      ).trans hU) φ
  obtain ⟨η, hη⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (hχ.fderiv_right le_rfl) ((inter_subset_inter_left _ (tsupport_fderiv_subset ℝ)).trans hU) φ
  have hψ' : (ψ : E → E) = fun x ↦ χ x • φ x := by
    funext x
    simp [hψ]
  refine ⟨ψ, η, fun x ↦ congrFun hψ' x, ?_, fun x ↦ congrFun hη x, fun x ↦ ?_⟩
  · intro x
    rw [hψ', norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφ x)).trans (hχc x)
  · rw [divergenceCLM_apply, divergenceCLM_apply, hψ', hη,
      TauCeti.trace_fderiv_smul (hχ.differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x)]

end TestFunction
