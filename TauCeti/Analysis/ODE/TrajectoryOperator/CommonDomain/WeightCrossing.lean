/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ShiftPath
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the trajectory operator as a weight crosses an eigenvalue, on a common domain

Let $`\iota : D \to H`, a continuous $`\mathbb{R}`-linear map, be a compact operator from a Banach
space into a real Hilbert space and $`B : D \to H`, a continuous $`\mathbb{R}`-linear map, an
operator symmetric through $`\iota`, such as the asymptotic operator $`J_0 \partial_t + S` of the
Floer equation with $`D = H^1` and $`H = L^2`. Multiplying by $`\exp w` conjugates the trajectory
operator $`u \mapsto (\iota \circ u)' + B u` on the weighted spaces
$`\{u \mid \exp w \cdot u \in W^{1,2}\}` to the unweighted trajectory operator of the path of shifts
$`s \mapsto B - w'(s) \iota`, the operator studied here; the conjugation itself is carried out in
finite dimensions in {module -checked}`TauCeti.Analysis.ODE.EnergyEstimate.Weighted`. When the slope
$`w'` tends to $`c_-` at $`-\infty` and to $`c_+` at $`\infty`, with $`B - c_- \iota` and
$`B - c_+ \iota` invertible, the trajectory operator of the path of shifts is Fredholm
({forward}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul`), and this file
computes its index:

$`\operatorname{ind} = N(c_+, c_-) - N(c_-, c_+)`,

where $`N(x, y)` is the number of eigenvalues of the pencil $`B x = c \iota x` in the open interval
$`(x, y)`, counted with multiplicity
({forward}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`).
At most one of the two terms is nonzero. The index of a path of shifts is its spectral flow
({name (full := TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow)}`eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow`
in the namespace {name}`TauCeti.WeakDerivStep`), which counts the eigenvalues crossed by the slope
({name}`TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`); the slope approaches its
limits through intervals without eigenvalues, since the eigenvalues are isolated.

So the index only depends on the weight through the position of the limits of its slope relative to
the eigenvalues, and it changes only when one of them crosses an eigenvalue. A decay weight
$`\exp (\delta |s|)` has slopes $`c_+ = \delta` and $`c_- = -\delta`. Making it stronger moves
$`c_+` up and $`c_-` down, which decreases the index by the number of eigenvalues crossed by $`c_+`
and by $`c_-`, counted with multiplicity; this is proved below for families of operators, of which
the path of shifts of $`B` is the constant case. In particular, as the weight increases through one
eigenvalue at either end, the index decreases by its multiplicity. When the limits $`c_- < c_+` of
the slope enclose a single eigenvalue $`c`, the index is minus its multiplicity
({forward}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank`); for
$`c = 0` this is the index of a decay weight $`e^{\delta |s|}` at an end where $`B` has a kernel,
with $`\delta` inside the gap between $`0` and the other eigenvalues. This extends to a compactly
embedded common domain the finite-dimensional statement
{name (scope := "TauCeti.Analysis.ODE.EnergyEstimate.WeightCrossing")}`TauCeti.WeakDerivStep.index_trajectoryOperator_eq_add_finrank_pointSpectralSubspace_Ico`,
where the eigenvalues below a slope can be counted outright. For the Floer asymptotic operator,
whose eigenvalues accumulate at both $`\pm\infty`, the eigenvalues below a slope cannot be counted,
and only those between two slopes are.

*Families of operators.* The same jumps hold for the trajectory operator of
$`A(s) - \lambda(s) \iota`, for a family $`A(s)` converging to $`\iota`-symmetric operators $`B_-`
and $`B_+` at $`-\infty` and $`\infty` as in
{name}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`, such as the linearized
Floer operator along a trajectory between two orbits. If $`\lambda'` has the same limit as
$`\lambda` at $`-\infty`, the operators for $`\lambda` and $`\lambda'` differ, up to catenation
({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add`), by the path of shifts
of $`B_+` from $`c_+` to $`c_+'`, whose index is computed above. So, in the namespace
{name}`TauCeti.WeakDerivStep`, moving the limit of the slope at $`\infty` changes the index by the
signed number of eigenvalues of $`B_+` crossed
({forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`),
and likewise at $`-\infty` with the eigenvalues of $`B_-`, provided $`B_- - B_+` is bounded through
$`\iota`
({forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`).
Passing through an intermediate slope, which moves the limit at $`\infty` only, gives both ends at
once
({forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`).
In particular, as a decay weight increases through one eigenvalue at either end, the index decreases
by its multiplicity
({forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`,
{forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`).

## Main results

In the namespace {name}`TauCeti.WeakDerivStep`:

* {forward (full := TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul)}`isFredholm_familyDomainTrajectoryOperator_sub_smul`:
  the trajectory operator of the path of shifts $`B - \lambda(s) \iota` is Fredholm.
* {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`:
  the index of the trajectory operator of the path of shifts $`B - \lambda(s) \iota` is the signed
  number of eigenvalues between the limits of $`\lambda`.
* {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank)}`index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank`:
  limits of the slope enclosing a single eigenvalue give the index minus its multiplicity.
* {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`,
  {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`:
  for a family $`A(s) - \lambda(s) \iota`, moving the limit of the slope at one end changes the
  index by the signed number of eigenvalues of the limit of $`A` at that end crossed.
* {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`:
  the same with both limits of the slope moved.
* {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`,
  {forward (full := TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`:
  as a weight increases through a single eigenvalue at either end, the index of the family decreases
  by its multiplicity.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, §4.
* R. B. Lockhart and R. C. McOwen, _Elliptic differential operators on noncompact manifolds_,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) *12* (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic
  eigenspace).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7* (1999), 143--229, §2 (exponential weights at the ends of Floer trajectories).
-/

public section

namespace TauCeti.WeakDerivStep

open ContinuousLinearMap Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι B : D →L[ℝ] H}

omit [CompleteSpace D] in
/-- An invertible shift $`B - c \iota` has trivial kernel: {lean}`c` is not an eigenvalue of the
pencil. -/
private theorem ker_sub_smul_eq_bot {c : ℝ} (h : (B - c • ι).IsInvertible) :
    (B - c • ι).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 h.injective

/-- If $`\lambda` tends to {lean}`c` and $`B - c \iota` is invertible, then eventually every shift
$`B - c' \iota` with $`c'` between $`\lambda(s)` and {lean}`c` is invertible. -/
private theorem eventually_forall_mem_uIcc_isInvertible_sub_smul {l : Filter ℝ} {lam : ℝ → ℝ}
    {c : ℝ} (hlam : Tendsto lam l (𝓝 c)) (hc : (B - c • ι).IsInvertible) :
    ∀ᶠ s in l, ∀ c' ∈ uIcc (lam s) c, (B - c' • ι).IsInvertible := by
  have hcont : Continuous fun c' : ℝ ↦ B - c' • ι := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto c).eventually hc.eventually_nhds)
  filter_upwards [Metric.tendsto_nhds.1 hlam ε hε] with s hs c' hc'
  refine hball (lt_of_le_of_lt ?_ hs)
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_left_of_mem_uIcc (uIcc_comm (lam s) c ▸ hc')

omit [CompleteSpace D] in
/-- If $`X - Y` is bounded through {lean}`ι` with constant {lean}`C`, then so is the difference of
shifts $`(X - a \cdot \iota) - (Y - b \cdot \iota)`, with constant $`C + |b - a|`. -/
private theorem norm_sub_smul_sub_sub_smul_apply_le {X Y : D →L[ℝ] H} {C : ℝ}
    (h : ∀ x, ‖(X - Y) x‖ ≤ C * ‖ι x‖) (a b : ℝ) (x : D) :
    ‖((X - a • ι) - (Y - b • ι)) x‖ ≤ (C + |b - a|) * ‖ι x‖ := by
  rw [show ((X - a • ι) - (Y - b • ι)) x = (X - Y) x + (b - a) • ι x by
      simp only [sub_apply, smul_apply]; module, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h x) (le_of_eq ?_))
  rw [norm_smul, Real.norm_eq_abs]

omit [CompleteSpace D] in
/-- The difference of two shifts $`B - c \cdot \iota` and $`B - c' \cdot \iota` is bounded through
{lean}`ι`. -/
private theorem exists_norm_sub_smul_sub_sub_smul_apply_le (c c' : ℝ) :
    ∃ C, ∀ x, ‖((B - c • ι) - (B - c' • ι)) x‖ ≤ C * ‖ι x‖ :=
  ⟨_, norm_sub_smul_sub_sub_smul_apply_le (C := 0) (fun _ ↦ by simp) c c'⟩

omit [CompleteSpace D] in
/-- If $`A(s)` differs from $`B_+` on every bounded interval by an operator bounded through
{lean}`ι`, then for a continuous slope $`\lambda` so does $`A(s) - \lambda(s) \cdot \iota` from any
shift $`B_+ - c \cdot \iota`. -/
private theorem exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le {A : ℝ → D →L[ℝ] H}
    {Btop : D →L[ℝ] H}
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam : ℝ → ℝ} (hlam : Continuous lam) (c T : ℝ) :
    ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T →
      ∀ x, ‖((A s - lam s • ι) - (Btop - c • ι)) x‖ ≤ C * ‖ι x‖ := by
  obtain ⟨C, hC⟩ := hc T
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hlam.continuousOn
  refine ⟨C + (K + |c|), ?_⟩
  filter_upwards [hC] with s hs hsT x
  have hlamK : |c - lam s| ≤ K + |c| := by
    have := Real.norm_eq_abs _ ▸ hK s (Ioo_subset_Icc_self hsT)
    linarith [abs_sub c (lam s)]
  refine (norm_sub_smul_sub_sub_smul_apply_le (hs hsT) (lam s) c x).trans ?_
  gcongr

omit [CompleteSpace D] in
/-- A path of shifts $`B - \lambda(s) \cdot \iota` with $`\lambda` continuous differs from any shift
$`B - c \cdot \iota` on every bounded interval by an operator bounded through {lean}`ι`. -/
private theorem exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le {lam : ℝ → ℝ}
    (hlam : Continuous lam) (c T : ℝ) :
    ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T →
      ∀ x, ‖((B - lam s • ι) - (B - c • ι)) x‖ ≤ C * ‖ι x‖ :=
  exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le (A := fun _ ↦ B)
    (fun _ ↦ ⟨0, .of_forall fun _ _ _ ↦ by simp⟩) hlam c T

omit [CompleteSpace D] in
/-- If $`A(s) - \lambda(s) \cdot \iota` has an $`L^\infty` class and $`\mu - \lambda` is continuous
with limits at $`\pm\infty`, then $`A(s) - \mu(s) \cdot \iota` has an $`L^\infty` class. -/
private theorem exists_ae_eq_sub_smul {A : ℝ → D →L[ℝ] H} {lam mu : ℝ → ℝ}
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι)
    (hcont : Continuous fun s ↦ mu s - lam s)
    {a b : ℝ} (hbot : Tendsto (fun s ↦ mu s - lam s) atBot (𝓝 a))
    (htop : Tendsto (fun s ↦ mu s - lam s) atTop (𝓝 b)) :
    ∃ AL' : Lp (D →L[ℝ] H) ∞ μ₀, AL' =ᵐ[μ₀] fun s ↦ A s - mu s • ι := by
  have hcont' : Continuous fun s ↦ (mu s - lam s) • ι := hcont.smul continuous_const
  have hm := hcont'.memLp_top_of_tendsto (hbot.smul_const ι) (htop.smul_const ι) μ₀
  refine ⟨AL - hm.toLp _, ?_⟩
  filter_upwards [Lp.coeFn_sub AL (hm.toLp _), hAL, hm.coeFn_toLp] with s h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, sub_smul]
  abel

omit [CompleteSpace D] in
/-- A path of shifts $`B - \mu(s) \cdot \iota` of a fixed operator, with $`\mu` continuous with
limits at $`\pm\infty`, has an $`L^\infty` class. -/
private theorem exists_ae_eq_const_sub_smul (B : D →L[ℝ] H) {mu : ℝ → ℝ} (hmu : Continuous mu)
    {a b : ℝ} (hbot : Tendsto mu atBot (𝓝 a)) (htop : Tendsto mu atTop (𝓝 b)) :
    ∃ AL : Lp (D →L[ℝ] H) ∞ μ₀, AL =ᵐ[μ₀] fun s ↦ B - mu s • ι :=
  exists_ae_eq_sub_smul (A := fun _ ↦ B) (lam := fun _ ↦ 0)
    (AL := (memLp_top_const (μ := μ₀) B).toLp _)
    ((memLp_top_const (μ := μ₀) B).coeFn_toLp.mono fun s hs ↦ by rw [hs]; simp)
    (hmu.sub continuous_const) (hbot.sub_const 0) (htop.sub_const 0)

variable [CompleteSpace H]

/-- *The path of shifts of a symmetric operator is Fredholm.* Let $`\iota : D \to H` be a compact
operator from a Banach space into a real Hilbert space and $`B : D \to H` an operator symmetric
through {lean}`ι`. Let $`\lambda` be a continuous real function with limits $`c_-` at $`-\infty` and
$`c_+` at $`\infty`, at which the shifts $`B - c_- \cdot \iota` and $`B - c_+ \cdot \iota` are
invertible. Then $`u \mapsto (\iota \circ u)' + (B - \lambda(s) \cdot \iota) u` from
$`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` to $`L^2(\mathbb{R}, H)` is Fredholm. -/
theorem isFredholm_familyDomainTrajectoryOperator_sub_smul (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ} (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).IsFredholm :=
  isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι
    (fun s ↦ inner_sub_smul_apply_comm hSymm (lam s)) hBbot hBtop hAL
    (tendsto_const_nhds.sub (hbot.smul_const ι)) (tendsto_const_nhds.sub (htop.smul_const ι))
    (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hlam ctop)

/-- *The index of the trajectory operator of a path of shifts.* Let $`\iota : D \to H` be a compact
operator from a Banach space into a real Hilbert space and $`B : D \to H` an operator symmetric
through {lean}`ι`. Let $`\lambda` be a continuous real function with limits $`c_-` at $`-\infty` and
$`c_+` at $`\infty`, at which the shifts $`B - c_- \cdot \iota` and $`B - c_+ \cdot \iota` are
invertible. Then the index of $`u \mapsto (\iota \circ u)' + (B - \lambda(s) \cdot \iota) u` from
$`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` to $`L^2(\mathbb{R}, H)` is the number of
eigenvalues of the pencil $`B x = c \cdot \iota x` in $`(c_+, c_-)` minus the number in
$`(c_-, c_+)`, counted with multiplicity. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hBbot : (B - cbot • ι).IsInvertible)
    (hBtop : (B - ctop • ι).IsInvertible) (AL : Lp (D →L[ℝ] H) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (finrank ℝ (B - c • ι).ker : ℤ) := by
  -- For `a` far to the left and `b` far to the right, the index is the spectral flow from `a` to
  -- `b`, and no eigenvalue lies between `λ a` and `c₋` or between `λ b` and `c₊`.
  obtain ⟨⟨a, b⟩, hidx, ⟨ha, hb⟩, hab⟩ :=
    ((eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow hι hSymm
      hlam hbot htop hBbot hBtop AL hAL).and
      (((eventually_forall_mem_uIcc_isInvertible_sub_smul hbot hBbot).prod_mk
        (eventually_forall_mem_uIcc_isInvertible_sub_smul htop hBtop)).and
        ((eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)))).exists
  dsimp only at hidx hab ha hb
  have hla := ha (lam a) left_mem_uIcc
  have hlb := hb (lam b) left_mem_uIcc
  rw [hidx, domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum hι hSymm (hab.1.trans hab.2)
    hlam.continuousOn hla hlb]
  -- The signed count from `λ a` to `λ b` splits at `c₋` and `c₊`.
  have h₁ := finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot
    (ker_sub_smul_eq_bot hla) (ker_sub_smul_eq_bot hBbot) (ker_sub_smul_eq_bot hlb)
  have h₂ := finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot
    (ker_sub_smul_eq_bot hBbot) (ker_sub_smul_eq_bot hBtop) (ker_sub_smul_eq_bot hlb)
  -- There are no eigenvalues between `λ a` and `c₋` or between `λ b` and `c₊`.
  rw [(finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero ha).1,
    (finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero ha).2] at h₁
  rw [(finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hb).1,
    (finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hb).2] at h₂
  linarith

/-- *Crossing a single eigenvalue.* Let $`\lambda` be a continuous slope with limits $`c_-` at
$`-\infty` and $`c_+` at $`\infty`, and let $`c \in (c_-, c_+)` be the only possible eigenvalue of
the pencil $`B x = c' \cdot \iota x` in $`[c_-, c_+]`: every other shift $`B - c' \cdot \iota` with
$`c'` there is invertible. Then the trajectory operator of $`B - \lambda \iota` has index
$`-\dim \ker (B - c \cdot \iota)`. For $`c = 0` and {lean}`B` not invertible, these are the slopes
$`\mp\delta` of a decay weight $`e^{\delta |s|}` with $`\delta` smaller than the gap between $`0`
and the other eigenvalues. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot c ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hc : c ∈ Ioo cbot ctop)
    (hgap : ∀ c' ∈ Icc cbot ctop, c' ≠ c → (B - c' • ι).IsInvertible)
    (AL : Lp (D →L[ℝ] H) ∞ μ₀) (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = -(finrank ℝ (B - c • ι).ker : ℤ) := by
  have hle : cbot ≤ ctop := (hc.1.trans hc.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      (hgap cbot (left_mem_Icc.2 hle) hc.1.ne) (hgap ctop (right_mem_Icc.2 hle) hc.2.ne') AL hAL,
    Ioo_eq_empty_of_le hle, finsum_mem_empty, zero_sub,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hc fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]

/-! ### Weight crossing for a family of operators -/

section Family

variable {Bbot Btop : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}

/-- *Moving the weight at $`\infty` for a family of operators.* Let $`\iota : D \to H` be a compact
operator from a Banach space into a real Hilbert space, and let $`A(s)` converge to operators $`B_-`
at $`-\infty` and $`B_+` at $`\infty` which are symmetric through {lean}`ι`, differing from $`B_+`
on every bounded interval by an operator bounded through {lean}`ι`. Let $`\lambda` and $`\lambda'`
be continuous slopes with the same limit $`c_-` at $`-\infty`, and limits $`c_+` and $`c_+'` at
$`\infty`, such that $`B_- - c_- \cdot \iota`, $`B_+ - c_+ \cdot \iota` and
$`B_+ - c_+' \cdot \iota` are invertible. Then the index of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \cdot \iota) u` is that of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \cdot \iota) u` plus the number of eigenvalues of
the pencil $`B_+ x = c \cdot \iota x` in $`(c_+', c_+)` minus the number in $`(c_+, c_+')`, counted
with multiplicity: the index of the path of shifts of $`B_+` from $`c_+` to $`c_+'`
({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`).
-/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot ctop ctop' : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hBtop : (Btop - ctop • ι).IsInvertible)
    (hBtop' : (Btop - ctop' • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo ctop' ctop, (finrank ℝ (Btop - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop', (finrank ℝ (Btop - c • ι).ker : ℤ)) := by
  -- By catenation, `A - λ' ι` is `A - λ ι` followed by the path of shifts `B₊ - μ ι`, whose slope
  -- `μ = λ' - λ + c₊` runs from `c₊` to `c₊'`.
  set mu : ℝ → ℝ := fun s ↦ lam' s - lam s + ctop
  have hmu : Continuous mu := (hlam'.sub hlam).add continuous_const
  have hmubot : Tendsto mu atBot (𝓝 ctop) := by
    simpa [mu] using (hlbot'.sub hlbot).add_const ctop
  have hmutop : Tendsto mu atTop (𝓝 ctop') := by
    simpa [mu] using (hltop'.sub hltop).add_const ctop
  obtain ⟨PL, hPL⟩ := exists_ae_eq_const_sub_smul (ι := ι) Btop hmu hmubot hmutop
  rw [index_familyDomainTrajectoryOperator_eq_add hι (inner_sub_smul_apply_comm hSymmbot cbot)
      hBbot (inner_sub_smul_apply_comm hSymmtop ctop) hBtop
      (inner_sub_smul_apply_comm hSymmtop ctop') hBtop'
      (exists_norm_sub_smul_sub_sub_smul_apply_le ctop ctop') hAL
      (hbot.sub (hlbot.smul_const ι)) (htop.sub (hltop.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam ctop) hPL
      (tendsto_const_nhds.sub (hmubot.smul_const ι)) (tendsto_const_nhds.sub (hmutop.smul_const ι))
      (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hmu ctop') hAL'
      (hbot.sub (hlbot'.smul_const ι)) (htop.sub (hltop'.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam' ctop'),
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymmtop hmu hmubot
      hmutop hBtop hBtop' PL hPL]

/-- *Moving the weight at $`-\infty` for a family of operators.* Let $`\iota : D \to H` be a compact
operator from a Banach space into a real Hilbert space, and let $`A(s)` converge to operators $`B_-`
at $`-\infty` and $`B_+` at $`\infty` which are symmetric through {lean}`ι`, differing from $`B_+`
on every bounded interval by an operator bounded through {lean}`ι`, and with $`B_- - B_+` bounded
through {lean}`ι`. Let $`\lambda` and $`\lambda'` be continuous slopes with limits $`c_-` and
$`c_-'` at $`-\infty` and the same limit $`c_+` at $`\infty`, such that $`B_- - c_- \cdot \iota`,
$`B_- - c_-' \cdot \iota` and $`B_+ - c_+ \cdot \iota` are invertible. Then the index of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \cdot \iota) u` is that of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \cdot \iota) u` plus the number of eigenvalues of
the pencil $`B_- x = c \cdot \iota x` in $`(c_-, c_-')` minus the number in $`(c_-', c_-)`, counted
with multiplicity: the index of the path of shifts of $`B_-` from $`c_-'` to $`c_-`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot cbot' ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot'))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hBbot' : (Bbot - cbot' • ι).IsInvertible)
    (hBtop : (Btop - ctop • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot', (finrank ℝ (Bbot - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot, (finrank ℝ (Bbot - c • ι).ker : ℤ)) := by
  -- By catenation, `A - λ' ι` is the path of shifts `B₋ - μ ι`, whose slope `μ = λ' - λ + c₋`
  -- runs from `c₋'` to `c₋`, followed by `A - λ ι`. Catenating at `B₋ - c₋ ι` needs
  -- `B₋ - B₊` to be bounded through `ι`.
  set mu : ℝ → ℝ := fun s ↦ lam' s - lam s + cbot
  have hmu : Continuous mu := (hlam'.sub hlam).add continuous_const
  have hmubot : Tendsto mu atBot (𝓝 cbot') := by
    simpa [mu] using (hlbot'.sub hlbot).add_const cbot
  have hmutop : Tendsto mu atTop (𝓝 cbot) := by
    simpa [mu] using (hltop'.sub hltop).add_const cbot
  obtain ⟨PL, hPL⟩ := exists_ae_eq_const_sub_smul (ι := ι) Bbot hmu hmubot hmutop
  obtain ⟨C, hC⟩ := hB
  have h₁₂ : ∃ C, ∀ x, ‖((Bbot - cbot • ι) - (Btop - ctop • ι)) x‖ ≤ C * ‖ι x‖ :=
    ⟨_, norm_sub_smul_sub_sub_smul_apply_le hC cbot ctop⟩
  rw [index_familyDomainTrajectoryOperator_eq_add hι (inner_sub_smul_apply_comm hSymmbot cbot')
      hBbot' (inner_sub_smul_apply_comm hSymmbot cbot) hBbot
      (inner_sub_smul_apply_comm hSymmtop ctop) hBtop h₁₂ hPL
      (tendsto_const_nhds.sub (hmubot.smul_const ι)) (tendsto_const_nhds.sub (hmutop.smul_const ι))
      (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hmu cbot) hAL
      (hbot.sub (hlbot.smul_const ι)) (htop.sub (hltop.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam ctop) hAL'
      (hbot.sub (hlbot'.smul_const ι)) (htop.sub (hltop'.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam' ctop),
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymmbot hmu hmubot
      hmutop hBbot' hBbot PL hPL]
  ring

/-- *Moving the weights at both ends for a family of operators.* Let $`\iota : D \to H` be a compact
operator from a Banach space into a real Hilbert space, and let $`A(s)` converge to operators $`B_-`
at $`-\infty` and $`B_+` at $`\infty` which are symmetric through {lean}`ι`, differing from $`B_+`
on every bounded interval by an operator bounded through {lean}`ι`, and with $`B_- - B_+` bounded
through {lean}`ι`. Let $`\lambda` and $`\lambda'` be continuous slopes with limits $`c_-`, $`c_-'`
at $`-\infty` and $`c_+`, $`c_+'` at $`\infty`, at which the shifts of $`B_-` and of $`B_+` are
invertible. Then the index of $`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \cdot \iota) u` is
that of $`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \cdot \iota) u` plus the signed number of
eigenvalues of $`B_-` between $`c_-` and $`c_-'` and of $`B_+` between $`c_+'` and $`c_+`, counted
with multiplicity. So the index depends on the slope only through the positions of its limits
relative to the eigenvalues of the limits of {lean}`A`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop')) (hBbot : (Bbot - cbot • ι).IsInvertible)
    (hBbot' : (Bbot - cbot' • ι).IsInvertible) (hBtop : (Btop - ctop • ι).IsInvertible)
    (hBtop' : (Btop - ctop' • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot', (finrank ℝ (Bbot - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot, (finrank ℝ (Bbot - c • ι).ker : ℤ)) +
        (∑ᶠ c ∈ Ioo ctop' ctop, (finrank ℝ (Btop - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop', (finrank ℝ (Btop - c • ι).ker : ℤ)) := by
  -- The intermediate slope `μ = λ + χ (λ' - λ)` runs from `c₋` to `c₊'`, for a cutoff `χ` from
  -- `0` to `1`.
  set χ := Real.smoothTransition
  have hχbot : Tendsto χ atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_le_atBot 0).mono fun s hs ↦ (Real.smoothTransition.zero_of_nonpos hs).symm)
  have hχtop : Tendsto χ atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun s hs ↦ (Real.smoothTransition.one_of_one_le hs).symm)
  set mu : ℝ → ℝ := fun s ↦ lam s + χ s * (lam' s - lam s)
  have hmu : Continuous mu :=
    hlam.add (Real.smoothTransition.continuous.mul (hlam'.sub hlam))
  have hdbot : Tendsto (fun s ↦ mu s - lam s) atBot (𝓝 0) := by
    simpa [mu] using hχbot.mul (hlbot'.sub hlbot)
  have hdtop : Tendsto (fun s ↦ mu s - lam s) atTop (𝓝 (ctop' - ctop)) := by
    simpa [mu] using hχtop.mul (hltop'.sub hltop)
  have hmubot : Tendsto mu atBot (𝓝 cbot) := by
    simpa using hlbot.add hdbot
  have hmutop : Tendsto mu atTop (𝓝 ctop') := by
    simpa using hltop.add hdtop
  obtain ⟨ML, hML⟩ := exists_ae_eq_sub_smul hAL (hmu.sub hlam) hdbot hdtop
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot hι hSymmbot
      hSymmtop hB hbot htop hc hmu hlam' hmubot hlbot' hmutop hltop' hBbot hBbot' hBtop' hML hAL',
    index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop hι hSymmbot
      hSymmtop hbot htop hc hlam hmu hlbot hmubot hltop hmutop hBbot hBtop hBtop' hAL hML]
  ring

/-- *Crossing a single eigenvalue at $`\infty` for a family of operators.* In the setting of
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`, let the limit
of the slope at $`\infty` increase from $`c_+` to $`c_+'` through a single eigenvalue {lean}`c` of
the pencil $`B_+ x = c \cdot \iota x`: every other shift $`B_+ - c' \cdot \iota` with
$`c' \in [c_+, c_+']` is invertible. Then the index decreases by the multiplicity of {lean}`c`. For
a decay weight $`e^{\delta |s|}`, whose slope tends to $`\delta` at $`\infty`, this is the index
jump as $`\delta` increases through an eigenvalue of $`B_+`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot c ctop ctop' : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hcmem : c ∈ Ioo ctop ctop')
    (hgap : ∀ c' ∈ Icc ctop ctop', c' ≠ c → (Btop - c' • ι).IsInvertible)
    {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        (finrank ℝ (Btop - c • ι).ker : ℤ) := by
  have hle : ctop ≤ ctop' := (hcmem.1.trans hcmem.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop hι hSymmbot
      hSymmtop hbot htop hc hlam hlam' hlbot hlbot' hltop hltop' hBbot
      (hgap ctop (left_mem_Icc.2 hle) hcmem.1.ne) (hgap ctop' (right_mem_Icc.2 hle) hcmem.2.ne')
      hAL hAL',
    Ioo_eq_empty_of_le hle, finsum_mem_empty,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hcmem fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]
  ring

/-- *Crossing a single eigenvalue at $`-\infty` for a family of operators.* In the setting of
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`, let the limit
of the slope at $`-\infty` decrease from $`c_-` to $`c_-'` through a single eigenvalue {lean}`c` of
the pencil $`B_- x = c \cdot \iota x`: every other shift $`B_- - c' \cdot \iota` with
$`c' \in [c_-', c_-]` is invertible. Then the index decreases by the multiplicity of {lean}`c`. For
a decay weight $`e^{\delta |s|}`, whose slope tends to $`-\delta` at $`-\infty`, this is the index
jump as $`\delta` increases through $`-c`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot cbot' c ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot'))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    (hcmem : c ∈ Ioo cbot' cbot)
    (hgap : ∀ c' ∈ Icc cbot' cbot, c' ≠ c → (Bbot - c' • ι).IsInvertible)
    (hBtop : (Btop - ctop • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        (finrank ℝ (Bbot - c • ι).ker : ℤ) := by
  have hle : cbot' ≤ cbot := (hcmem.1.trans hcmem.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot hι hSymmbot
      hSymmtop hB hbot htop hc hlam hlam' hlbot hlbot' hltop hltop'
      (hgap cbot (right_mem_Icc.2 hle) hcmem.2.ne') (hgap cbot' (left_mem_Icc.2 hle) hcmem.1.ne)
      hBtop hAL hAL',
    Ioo_eq_empty_of_le hle, finsum_mem_empty,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hcmem fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]
  ring

end Family

end TauCeti.WeakDerivStep
