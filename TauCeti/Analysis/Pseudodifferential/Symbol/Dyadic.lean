/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Littlewood–Paley decomposition of symbols

Let $`\varphi` be a smooth bump function on $`\mathbb{R}^n` and
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` the inhomogeneous Littlewood–Paley partition built from
it ({name}`ContDiffBump.inhomogeneousLittlewoodPaley`): $`\psi_0` is supported in a ball, each
$`\psi_j` with $`j \ge 1` in the annulus
$`2^{j-1} \operatorname{rIn}(\varphi) \le \|\xi\| \le 2^j \operatorname{rOut}(\varphi)`, and
$`\sum_j \psi_j = 1`. Cutting a symbol $`a(x, \xi)` of order $`m` by this partition in the frequency
gives its *Littlewood–Paley pieces* $`a_j(x, \xi) = \psi_j(\xi) a(x, \xi)`. This is the frequency
decomposition behind the $`L^2` boundedness of operators with symbols of order zero
(Calderón–Vaillancourt): each piece is frequency-localized at scale $`2^j`, and its estimates are
uniform in $`j` after rescaling.

The derivatives of the cutoffs satisfy $`\|D^k \psi_j \xi\| \le B 2^{-jk}`, and
$`\langle\xi\rangle \le C 2^j` on the support of $`\psi_j`, so
$`\|D^k \psi_j \xi\| \langle\xi\rangle^k` is bounded independently of $`j`: the cutoffs form a
bounded family of symbols of order zero
({name}`ContDiffBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le`). The
Leibniz rule ({name}`TauCeti.norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight`) then gives symbol
estimates for the pieces with constants independent of $`j`.

## Main declarations

* {name}`TauCeti.Symbol.littlewoodPaleyPiece` φ a j: the piece $`\psi_j(\xi) a(x, \xi)`, a symbol of
  order $`m`.
* {forward}`TauCeti.Symbol.hasSum_coefficient_littlewoodPaleyPiece`: the pieces sum to $`a`
  pointwise, with finitely many nonzero terms at each point.
* {forward}`TauCeti.Symbol.isSmoothing_littlewoodPaleyPiece`: each piece is smoothing; it vanishes
  for $`\|\xi\| \ge 2^j \operatorname{rOut}(\varphi)` and, for $`j \ge 1`, for
  $`\|\xi\| \le 2^{j-1} \operatorname{rIn}(\varphi)`.
* {forward}`TauCeti.Symbol.exists_norm_mixedDeriv_littlewoodPaleyPiece_le` and
  {forward}`TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_littlewoodPaleyPiece_le`: the pieces
  form a bounded family of symbols of order $`m`, uniform in the position when $`a` is.
* {forward}`TauCeti.Symbol.IsUniform.ofBoundedFrequencySupport`: a uniform symbol with bounded
  frequency support, such as a piece of a uniform symbol, is a uniform symbol of every order.
* {name}`TauCeti.Symbol.littlewoodPaleyPieceOfOrder` φ a j: the piece $`\psi_j(\xi) a(x, \xi)` as a
  symbol of order $`-(n + 1)`, at which its kernel is integrable.
* {forward}`TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow`: the
  dyadic estimates $`\|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \le C (2^j)^{m - |\beta|}`
  for a uniform symbol.
* {forward}`TauCeti.Symbol.IsUniform.exists_integral_norm_mixedDeriv_littlewoodPaleyPiece_le`: the
  integrated estimates
  $`\int \|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \, d\xi \le C (2^j)^{m - |\beta| + n}`.
  For $`m = 0` they read $`\int \|\partial_\xi^\beta a_j(x, \xi)\| \, d\xi \le A R^{|\beta|}` with
  $`A = C 2^{jn}` and $`R = 2^{-j}`, the scale-invariant form in which they control the kernels of
  the pieces.
* {forward}`TauCeti.Symbol.IsUniform.exists_integral_norm_coefficient_littlewoodPaleyPiece_le`: the
  case $`\alpha = \beta = []`, $`\int \|a_j(x, \xi)\| \, d\xi \le C (2^j)^{m + n}`.
* {forward}`TauCeti.Symbol.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow`: the dyadic
  estimates for positions in a compact set, for any symbol.
* {forward}`TauCeti.Symbol.hasSum_coefficient_frequencyLaplacianPow_littlewoodPaleyPiece`: the
  frequency Laplacian powers $`\Delta_{\xi}^N a_j` of the pieces sum to $`\Delta_{\xi}^N a`.
* {forward}`TauCeti.Symbol.exists_integral_norm_coefficient_frequencyLaplacianPow_littlewoodPaleyPiece_le`:
  the integrated estimates $`\int \|\Delta_\xi^N a_j(x, \xi)\| \, d\xi \le C (2^j)^{m - 2N + n}` on
  compact sets of positions. Together these give the Littlewood–Paley decomposition of the kernel of
  a symbol off the diagonal, where it is computed from $`\Delta_{\xi}^N a`.

{name (scope := "TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley")}`ContDiffBump.littlewoodPaleyPiece`
is the analogous decomposition of a Fourier multiplier satisfying Mihlin's condition, with the
homogeneous partition of $`\mathbb{R}^n \setminus \{0\}`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §3.
* E. M. Stein, _Harmonic Analysis_, Princeton University Press, 1993, Chapter VII, §2.
-/

public noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ} (φ : ContDiffBump (0 : CoordinateSpace n))

/-! ### The Leibniz constant -/

/-- The constant in {name}`norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight`. -/
private def leibnizConst (B : ℕ → ℝ) (D : List (Fin n) → ℝ) (β : List (Fin n)) : ℝ :=
  ∑ i ∈ Finset.range (β.length + 1), (β.length.choose i : ℝ) * B i *
    ∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)

private theorem leibnizConst_nonneg {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) {D : List (Fin n) → ℝ}
    (hD : ∀ w, 0 ≤ D w) (β : List (Fin n)) : 0 ≤ leibnizConst B D β :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hB i))
    (Finset.sum_nonneg fun w _ => hD _)

/-! ### The Littlewood–Paley pieces of a symbol -/

/-- The {lean}`j`-th *Littlewood–Paley piece* $`\psi_j(\xi) a(x, \xi)` of a symbol {lean}`a`, for
the inhomogeneous Littlewood–Paley partition $`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` built from
the bump function {lean}`φ`. It is a symbol of the order of {lean}`a`, with estimates uniform in
{lean}`j` ({forward}`Symbol.exists_norm_mixedDeriv_littlewoodPaleyPiece_le`); it is smoothing
({forward}`Symbol.isSmoothing_littlewoodPaleyPiece`), and the pieces sum to {lean}`a`
({forward}`Symbol.hasSum_coefficient_littlewoodPaleyPiece`). -/
def littlewoodPaleyPiece (a : Symbol n V W m) (j : ℕ) : Symbol n V W m where
  coefficient p := φ.inhomogeneousLittlewoodPaley j p.2 • a.coefficient p
  contDiff_coefficient :=
    ((φ.contDiff_inhomogeneousLittlewoodPaley j).comp contDiff_snd).smul a.contDiff_coefficient
  exists_bound K hK α β := by
    choose B hB0 hB using φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le
    choose D hD0 hD using fun w => a.exists_bound K hK α w
    exact ⟨leibnizConst B D β, leibnizConst_nonneg hB0 hD0 β, fun x hx ξ =>
      (norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight
        (φ.contDiff_inhomogeneousLittlewoodPaley j) a.contDiff_coefficient (fun i => hB i j ξ)
        (fun w => hD w x hx ξ) β).trans_eq (by rw [leibnizConst])⟩

@[simp]
theorem coefficient_littlewoodPaleyPiece (a : Symbol n V W m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.littlewoodPaleyPiece φ j).coefficient p =
      φ.inhomogeneousLittlewoodPaley j p.2 • a.coefficient p :=
  (rfl)

/-- *The Littlewood–Paley decomposition of a symbol.* At every point the pieces sum to the
symbol, with only finitely many nonzero terms. -/
theorem hasSum_coefficient_littlewoodPaleyPiece (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j => (a.littlewoodPaleyPiece φ j).coefficient p) (a.coefficient p) := by
  simpa using (φ.hasSum_inhomogeneousLittlewoodPaley p.2).smul_const (a.coefficient p)

/-- The {lean}`j`-th piece vanishes at frequencies of norm at least {lean}`2 ^ j * φ.rOut`. -/
theorem coefficient_littlewoodPaleyPiece_eq_zero_of_le_norm (a : Symbol n V W m) {j : ℕ}
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : 2 ^ j * φ.rOut ≤ ‖ξ‖) :
    (a.littlewoodPaleyPiece φ j).coefficient (x, ξ) = 0 := by
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ]

/-- The piece of index $`j + 1` vanishes at frequencies of norm at most {lean}`2 ^ j * φ.rIn`. -/
theorem coefficient_littlewoodPaleyPiece_succ_eq_zero_of_norm_le (a : Symbol n V W m) {j : ℕ}
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) :
    (a.littlewoodPaleyPiece φ (j + 1)).coefficient (x, ξ) = 0 := by
  simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ]

/-- Each piece is smoothing, since its frequency support is bounded. -/
theorem isSmoothing_littlewoodPaleyPiece (a : Symbol n V W m) (j : ℕ) :
    (a.littlewoodPaleyPiece φ j).IsSmoothing :=
  isSmoothing_iff.2 fun _ => ⟨ofBoundedFrequencySupport _
    (a.littlewoodPaleyPiece φ j).contDiff_coefficient (2 ^ j * φ.rOut)
    fun x _ hξ => a.coefficient_littlewoodPaleyPiece_eq_zero_of_le_norm φ x hξ,
    coefficient_ofBoundedFrequencySupport _ _ _ _⟩

/-- Away from the support of $`\psi_j`, every mixed derivative of the {lean}`j`-th piece vanishes.
-/
theorem mixedDeriv_littlewoodPaleyPiece_eq_zero_of_notMem_tsupport (a : Symbol n V W m) {j : ℕ}
    (α β : List (Fin n)) (x : CoordinateSpace n) {ξ : CoordinateSpace n}
    (hξ : ξ ∉ tsupport (φ.inhomogeneousLittlewoodPaley j)) :
    mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ = 0 :=
  mixedDeriv_comp_snd_smul_eq_zero_of_notMem_tsupport α β x hξ

/-- *The pieces form a bounded family of symbols of order {lean}`m`.* On a compact set of positions,
the symbol estimates of the pieces hold with constants independent of $`j`. -/
theorem exists_norm_mixedDeriv_littlewoodPaleyPiece_le (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ), ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le
  choose D hD0 hD using fun w => a.exists_bound K hK α w
  exact ⟨leibnizConst B D β, leibnizConst_nonneg hB0 hD0 β, fun j x hx ξ =>
    (norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight (φ.contDiff_inhomogeneousLittlewoodPaley j)
      a.contDiff_coefficient (fun i => hB i j ξ) (fun w => hD w x hx ξ) β).trans_eq
      (by rw [leibnizConst])⟩

/-- *The pieces of a uniform symbol form a bounded family of uniform symbols.* The symbol
estimates of the pieces hold with constants independent of both the position and $`j`. -/
theorem IsUniform.exists_norm_mixedDeriv_littlewoodPaleyPiece_le {a : Symbol n V W m}
    (ha : a.IsUniform) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ) x ξ,
      ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le
  choose D hD0 hD using fun w => isUniform_iff.1 ha α w
  exact ⟨leibnizConst B D β, leibnizConst_nonneg hB0 hD0 β, fun j x ξ =>
    (norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight (φ.contDiff_inhomogeneousLittlewoodPaley j)
      a.contDiff_coefficient (fun i => hB i j ξ) (fun w => hD w x ξ) β).trans_eq
      (by rw [leibnizConst])⟩

/-- The Littlewood–Paley pieces of a uniform symbol are uniform. -/
theorem IsUniform.littlewoodPaleyPiece {a : Symbol n V W m} (ha : a.IsUniform) (j : ℕ) :
    (a.littlewoodPaleyPiece φ j).IsUniform :=
  isUniform_iff.2 fun α β => by
    obtain ⟨C, hC0, hC⟩ := ha.exists_norm_mixedDeriv_littlewoodPaleyPiece_le φ α β
    exact ⟨C, hC0, hC j⟩

/-- A uniform symbol vanishing at every frequency of norm at least {lean}`R` is a uniform symbol of
every order {lean}`m'`: its mixed derivatives vanish for $`\|\xi\| > R`, and on the ball
$`\|\xi\| \le R` the weights of any two orders are comparable. -/
theorem IsUniform.ofBoundedFrequencySupport {m' : ℝ} {a : Symbol n V W m} (ha : a.IsUniform)
    (R : ℝ) (hR : ∀ x ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) :
    (ofBoundedFrequencySupport a.coefficient a.contDiff_coefficient R hR :
      Symbol n V W m').IsUniform := by
  refine isUniform_iff.2 fun α β => ?_
  obtain ⟨C, hC, hCa⟩ := isUniform_iff.1 ha α β
  refine ⟨C * (1 + R ^ 2) ^ (|m - m'| / 2), by positivity, fun x ξ => ?_⟩
  rw [coefficient_ofBoundedFrequencySupport]
  rcases le_or_gt ‖ξ‖ R with hξ | hξ
  · have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) ≤
        (1 + R ^ 2) ^ (|m - m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
      have hexp : (m - β.length) / 2 = (m - m') / 2 + (m' - β.length) / 2 := by ring
      rw [hexp, Real.rpow_add (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2)
          ≤ (1 + ‖ξ‖ ^ 2) ^ (|m - m'| / 2) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self (m - m')])
        _ ≤ (1 + R ^ 2) ^ (|m - m'| / 2) := by gcongr
    calc ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
          hCa x ξ
      _ ≤ C * ((1 + R ^ 2) ^ (|m - m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) := by
          gcongr
      _ = _ := by ring
  · have hzero : a.coefficient =ᶠ[nhds (x, ξ)] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const
        (continuous_norm.comp continuous_snd)).mem_nhds hξ) fun p hp => hR p.1 p.2 hp.le
    rw [hzero.mixedDeriv_eq, mixedDeriv_zero, norm_zero]
    positivity

/-- The {lean}`j`-th Littlewood–Paley piece of a symbol, as a symbol of order $`-(n + 1)`: its
frequency support is bounded, so it is a symbol of every order. -/
def littlewoodPaleyPieceOfOrder (a : Symbol n V W m) (j : ℕ) : Symbol n V W (-(n + 1)) :=
  ofBoundedFrequencySupport (a.littlewoodPaleyPiece φ j).coefficient
    (a.littlewoodPaleyPiece φ j).contDiff_coefficient (2 ^ j * φ.rOut)
    fun x _ hξ => a.coefficient_littlewoodPaleyPiece_eq_zero_of_le_norm φ x hξ

@[simp]
theorem coefficient_littlewoodPaleyPieceOfOrder (a : Symbol n V W m) (j : ℕ) :
    (a.littlewoodPaleyPieceOfOrder φ j).coefficient = (a.littlewoodPaleyPiece φ j).coefficient :=
  coefficient_ofBoundedFrequencySupport _ _ _ _

/-- The Littlewood–Paley pieces of a uniform symbol are uniform symbols of order $`-(n + 1)`. -/
theorem IsUniform.littlewoodPaleyPieceOfOrder {a : Symbol n V W m} (ha : a.IsUniform) (j : ℕ) :
    (a.littlewoodPaleyPieceOfOrder φ j).IsUniform :=
  (ha.littlewoodPaleyPiece φ j).ofBoundedFrequencySupport _ _

/-! ### Dyadic estimates -/

/-- Symbol estimates of the pieces, uniform in $`j` for positions in a set {lean}`S`, give the
dyadic estimates $`\|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \le C (2^j)^{m - |\beta|}`
for positions in {lean}`S`, since $`\langle\xi\rangle` is comparable to $`2^j` on the support of
$`\psi_j`. -/
private theorem exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow_of_le (a : Symbol n V W m)
    {S : Set (CoordinateSpace n)} (α β : List (Fin n)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (j : ℕ), ∀ x ∈ S, ∀ ξ, ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    ∃ C', 0 ≤ C' ∧ ∀ (j : ℕ), ∀ x ∈ S, ∀ ξ,
      ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C' * ((2 : ℝ) ^ j) ^ (m - β.length) := by
  obtain ⟨c, hc0, hc⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (m - β.length)
  refine ⟨C * c, by positivity, fun j x hx ξ => ?_⟩
  by_cases hξ : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
  · calc ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖
        ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := hC j x hx ξ
      _ ≤ C * (c * ((2 : ℝ) ^ j) ^ (m - β.length)) := by gcongr; exact hc j ξ hξ
      _ = C * c * ((2 : ℝ) ^ j) ^ (m - β.length) := by ring
  · rw [a.mixedDeriv_littlewoodPaleyPiece_eq_zero_of_notMem_tsupport φ α β x hξ, norm_zero]
    positivity

/-- *Dyadic estimates.* For a uniform symbol of order {lean}`m`, the $`j`-th piece and its mixed
derivatives satisfy
$`\|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \le C (2^j)^{m - |\beta|}` uniformly in $`x`,
$`\xi` and $`j`: each frequency derivative gains a factor $`2^{-j}`. -/
theorem IsUniform.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow {a : Symbol n V W m}
    (ha : a.IsUniform) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ) x ξ,
      ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C * ((2 : ℝ) ^ j) ^ (m - β.length) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_mixedDeriv_littlewoodPaleyPiece_le φ α β
  obtain ⟨C', hC', h⟩ := a.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow_of_le φ
    (S := univ) α β hC0 fun j x _ ξ => hC j x ξ
  exact ⟨C', hC', fun j x ξ => h j x (mem_univ x) ξ⟩

/-- *Integrated dyadic estimates.* For a uniform symbol of order {lean}`m` on $`\mathbb{R}^n`, the
frequency integrals of the mixed derivatives of the $`j`-th piece satisfy
$`\int \|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \, d\xi \le C (2^j)^{m - |\beta| + n}`
uniformly in $`x` and $`j`: the piece is supported in a ball of radius
$`2^j \operatorname{rOut}(\varphi)`, of volume proportional to $`2^{jn}`. For $`m = 0` these are the
bounds $`\int \|\partial_\xi^\beta a_j(x, \xi)\| \, d\xi \le A R^{|\beta|}` with $`A = C 2^{jn}` and
$`R = 2^{-j}`. -/
theorem IsUniform.exists_integral_norm_mixedDeriv_littlewoodPaleyPiece_le {a : Symbol n V W m}
    (ha : a.IsUniform) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ) x,
      ∫ ξ, ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C * ((2 : ℝ) ^ j) ^ (m - β.length + n) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow φ α β
  have := φ.rOut_pos
  refine ⟨C * φ.rOut ^ n * (volume : Measure (CoordinateSpace n)).real (ball 0 1),
    by positivity, fun j x => ?_⟩
  refine (integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall (by positivity) φ.rOut_pos.le
    (mu := volume) (fun ξ _ => hC j x ξ) fun ξ hξ =>
      a.mixedDeriv_littlewoodPaleyPiece_eq_zero_of_notMem_tsupport φ α β x
        fun h => hξ (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j h)).trans_eq ?_
  rw [finrank_euclideanSpace_fin]

/-- *Dyadic estimates on compact sets.* For a symbol of order {lean}`m` and a compact set {lean}`K`
of positions, the $`j`-th piece and its mixed derivatives satisfy
$`\|\partial_x^\alpha \partial_\xi^\beta a_j(x, \xi)\| \le C (2^j)^{m - |\beta|}` for $`x \in K`,
uniformly in $`\xi` and $`j`. -/
theorem exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ), ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a.littlewoodPaleyPiece φ j).coefficient x ξ‖ ≤
        C * ((2 : ℝ) ^ j) ^ (m - β.length) := by
  obtain ⟨C, hC0, hC⟩ := a.exists_norm_mixedDeriv_littlewoodPaleyPiece_le φ hK α β
  exact a.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow_of_le φ α β hC0 hC

/-! ### Frequency Laplacians of the pieces -/

/-- *The frequency Laplacian powers of the pieces sum to that of the symbol.* At every point
$`\sum_j \Delta_\xi^N a_j = \Delta_\xi^N a`, with only finitely many nonzero terms. -/
theorem hasSum_coefficient_frequencyLaplacianPow_littlewoodPaleyPiece (a : Symbol n V W m)
    (N : ℕ) (x ξ : CoordinateSpace n) :
    HasSum (fun j => (frequencyLaplacianPow N (a.littlewoodPaleyPiece φ j)).coefficient (x, ξ))
      ((frequencyLaplacianPow N a).coefficient (x, ξ)) := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (‖ξ‖ / φ.rIn) (one_lt_two (α := ℝ))
  -- On the ball of radius `2^J φ.rIn`, a neighbourhood of `ξ`, the partition is finite.
  have hξ : ξ ∈ ball (0 : CoordinateSpace n) (2 ^ J * φ.rIn) :=
    mem_ball_zero_iff.2 ((div_lt_iff₀ φ.rIn_pos).1 hJ)
  have hsum := Filter.EventuallyEq.coefficient_frequencyLaplacianPow
    (a := ∑ j ∈ Finset.range (J + 1), a.littlewoodPaleyPiece φ j) (b := a) (x := x) (ξ := ξ) ?_ N
  · rw [← hsum.eq_of_nhds, map_sum, coefficient_sum, Finset.sum_apply]
    refine hasSum_sum_of_ne_finset_zero fun j hj =>
      (a.littlewoodPaleyPiece φ j).coefficient_frequencyLaplacianPow_eq_zero_of_isOpen isOpen_ball x
        (fun η hη => ?_) N hξ
    rw [coefficient_littlewoodPaleyPiece, φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le
      (by simpa using hj) (mem_ball_zero_iff.1 hη).le, zero_smul]
  · filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
    simp only [coefficient_sum, Finset.sum_apply, coefficient_littlewoodPaleyPiece,
      ← Finset.sum_smul,
      φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le (mem_ball_zero_iff.1 hη).le,
      one_smul]

/-- Dyadic estimates $`\|\partial_\xi^\beta b_j(x, \xi)\| \le C (2^j)^{\mu - |\beta|}` of a family
of symbols, for positions in a set {lean}`S`, persist for their frequency Laplacian powers, with
{lean}`μ` lowered by $`2N`.
-/
private theorem exists_norm_mixedDeriv_frequencyLaplacianPow_le {μ : ℝ} (b : ℕ → Symbol n V W μ)
    {S : Set (CoordinateSpace n)}
    (hb : ∀ β : List (Fin n), ∃ C, 0 ≤ C ∧ ∀ (j : ℕ), ∀ x ∈ S, ∀ ξ,
      ‖mixedDeriv [] β (b j).coefficient x ξ‖ ≤ C * ((2 : ℝ) ^ j) ^ (μ - β.length))
    (N : ℕ) (β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ), ∀ x ∈ S, ∀ ξ,
      ‖mixedDeriv [] β (frequencyLaplacianPow N (b j)).coefficient x ξ‖ ≤
        C * ((2 : ℝ) ^ j) ^ (μ - 2 * N - β.length) := by
  induction N generalizing β with
  | zero => simpa using hb β
  | succ N ih =>
    choose C hC0 hC using fun k : Fin n => ih (β ++ [k, k])
    refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun j x hx ξ => ?_⟩
    rw [coefficient_frequencyLaplacianPow_succ', mixedDeriv_frequencyLaplacian, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hC k j x hx ξ).trans_eq ?_)
    simp only [List.length_append, List.length_cons, List.length_nil]
    push_cast
    ring_nf

/-- *Integrated dyadic estimates for the frequency Laplacians of the pieces.* For a symbol of order
{lean}`m` and a compact set {lean}`K` of positions,
$`\int \|\Delta_\xi^N a_j(x, \xi)\| \, d\xi \le C (2^j)^{m - 2N + n}` for $`x \in K`, uniformly in
$`j`. -/
theorem exists_integral_norm_coefficient_frequencyLaplacianPow_littlewoodPaleyPiece_le
    (a : Symbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ), ∀ x ∈ K,
      ∫ ξ, ‖(frequencyLaplacianPow N (a.littlewoodPaleyPiece φ j)).coefficient (x, ξ)‖ ≤
        C * ((2 : ℝ) ^ j) ^ (m - 2 * N + n) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_mixedDeriv_frequencyLaplacianPow_le
    (a.littlewoodPaleyPiece φ) (a.exists_norm_mixedDeriv_littlewoodPaleyPiece_le_two_pow φ hK [])
    N []
  have := φ.rOut_pos
  refine ⟨C * φ.rOut ^ n * (volume : Measure (CoordinateSpace n)).real (ball 0 1),
    by positivity, fun j x hx => ?_⟩
  -- The piece and all its frequency derivatives vanish outside the ball of radius `2^j φ.rOut`.
  refine (integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall (by positivity) φ.rOut_pos.le
    (mu := volume) (s := 2 ^ j) (μ := m - 2 * N) (fun ξ _ => by simpa using hC j x hx ξ)
    fun ξ hξ =>
      (a.littlewoodPaleyPiece φ j).coefficient_frequencyLaplacianPow_eq_zero_of_isOpen
        (U := {η | 2 ^ j * φ.rOut < ‖η‖}) (isOpen_lt continuous_const continuous_norm) x
        (fun ξ' hξ' => a.coefficient_littlewoodPaleyPiece_eq_zero_of_le_norm φ x (le_of_lt hξ'))
        N (by simpa using hξ)).trans_eq ?_
  rw [finrank_euclideanSpace_fin]

/-- *Integrated size of the pieces.* For a uniform symbol of order {lean}`m` on $`\mathbb{R}^n`, the
pieces satisfy $`\int \|a_j(x, \xi)\| \, d\xi \le C (2^j)^{m + n}` uniformly in $`x` and $`j`: the
case $`\alpha = \beta = []` of
{name}`IsUniform.exists_integral_norm_mixedDeriv_littlewoodPaleyPiece_le`.
-/
theorem IsUniform.exists_integral_norm_coefficient_littlewoodPaleyPiece_le {a : Symbol n V W m}
    (ha : a.IsUniform) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ) x,
      ∫ ξ, ‖(a.littlewoodPaleyPiece φ j).coefficient (x, ξ)‖ ≤ C * ((2 : ℝ) ^ j) ^ (m + n) := by
  simpa using ha.exists_integral_norm_mixedDeriv_littlewoodPaleyPiece_le φ [] []

end Symbol

end TauCeti
