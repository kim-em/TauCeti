/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.ParameterElliptic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Cutoff
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Remainder
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameter-elliptic modifications of classical symbols with positive principal symbol

Let $`a` be a classical symbol of order $`d` with values in the operators on a complex Hilbert space
$`V`, such as the symbol of a chart compression of a positive elliptic operator. Suppose that over
an open set $`U` of positions its principal symbol $`\sigma(a)` is self-adjoint and uniformly
positive: $`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle \sigma(a)(x, \xi) v, v \rangle` for
$`x \in U` and $`\xi \ne 0`. The resolvent calculus of the weakly parametric symbols needs
$`1 - r a` to be invertible with the bound
$`\|(1 - r a)^{-1}\| \le C (1 + \|r\| \langle\xi\rangle^d)^{-1}` at every position
({name}`TauCeti.Symbol.IsParameterElliptic`), which $`a` itself need not satisfy outside $`U`, nor
at low frequencies. This file modifies $`a` away from a compact set $`K \subseteq U` to obtain such
a symbol.

* *A positive model*
  ({forward}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`). There
  is a symbol $`p` of order $`d`, homogeneous of degree $`d` above the radius $`2`, which is
  parameter-elliptic on every sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, equal to
  $`\sigma(a)` near $`K` at the frequencies of norm at least $`2`, and agrees with $`a` near $`K` up
  to a symbol $`q` of order $`d - 1` with compact spatial support. It blends the cut-off principal
  symbol $`\chi_0(x) \sigma(a)(x, \xi)` with the model $`(1 - \chi_0(x)) \|\xi\|^d` at high
  frequencies, for a cutoff $`\chi_0` equal to $`1` near $`K` and supported in $`U`, and replaces
  both by the Japanese bracket $`\langle\xi\rangle^d` at low frequencies. Its values are
  self-adjoint with
  $`\kappa \langle\xi\rangle^d \|v\|^2 \le \operatorname{re} \langle p(x, \xi) v, v \rangle`
  everywhere, for $`\kappa = \min \mu 1 \cdot 2^{-|d| / 2} > 0`, so it is parameter-elliptic on
  sectors ({name}`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint`).
* *Large spectral parameters*
  ({forward}`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq`). The symbol $`p + q`
  agrees with $`a` near $`K` and, $`q` having lower order, is parameter-elliptic on such a sector
  intersected with a ball $`\|r\| < r_0`, that is for spectral parameters $`\lambda = 1 / r` with
  $`\|\lambda\| > 1 / r_0` ({name}`TauCeti.Symbol.IsParameterElliptic.exists_pos_add_inclusion`).
  The restriction to large $`\|\lambda\|` cannot be removed in general, since the lower order part
  of $`a` may move the values of $`a` off the positive real axis at low frequencies, as for
  $`\|\xi\|^2 - 5`. A negative value $`a = \lambda` makes $`1 - r a` singular at $`r = 1 / \lambda`,
  which lies in the sector, and the value $`0` violates the bound for large $`\|r\|`.
* *The expansion around the positive model*
  ({forward}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add`,
  {forward (full := TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul)}`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul`
  in the namespace {name}`TauCeti.ClassicalSymbol`, and
  {forward}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos`).
  The lower-order part $`a - p` is itself classical near $`K`: with $`b_l` the cut-off homogeneous
  terms $`a_{d - (l + 1)}` of $`a`, homogeneous above the radius $`2`, for every $`k \ge 1`
  $`a = p + b_0 + \cdots + b_{k-2} + e` near $`K` with $`e` of order $`d - k`, since $`p` is
  $`\sigma(a)` near $`K` at the frequencies of norm at least $`2`
  ({name}`TauCeti.ClassicalSymbol.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add`). This
  is the expansion $`1 - r (p + b_0 + b_1 + \cdots)` whose weakly parametric parametrix inverts only
  $`1 - r p`
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix")}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`),
  so that it works on the whole sector, for all spectral parameters and not only the large ones.
  This is Seeley's route to the complex powers of an elliptic operator.
* *Symbols positive for a varying Hermitian form*
  ({forward (full := TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul)}`ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
  {forward}`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul`).
  Both constructions only need $`\sigma(a)` to be self-adjoint and uniformly positive for inner
  products $`\langle G(x) v, w \rangle` depending on the position, with $`G(x)` self-adjoint,
  bounded and uniformly positive on compact subsets of $`U`: $`G(x) \sigma(a)(x, \xi)` self-adjoint
  with $`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle G(x) \sigma(a)(x, \xi) v, v \rangle`
  over $`U`. The same symbols $`p` and $`q` work, since the identity is self-adjoint for every
  $`G(x)`. Outside the support of $`\chi_0`, where $`p` is a multiple of the identity, $`G` may be
  replaced by $`1`, and $`p` is then positive for $`\langle G(x) \cdot, \cdot \rangle` with a
  constant depending on the lower bound of $`G` on each compact set, which suffices for
  parameter-ellipticity ({name}`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint_mul`). The
  unweighted statements above are the case $`G = 1`. This is the form in which the principal symbol
  of a positive elliptic operator on a Hermitian bundle is known in an arbitrary frame, with $`G(x)`
  the Gram operator of the fibre metric in that frame.
* *Scalar symbols*
  ({forward}`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_pos`,
  {forward}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_principal_of_pos`,
  {forward}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos`).
  For $`V = \mathbb{C}` it suffices that the principal symbol be a positive real number at every
  nonzero frequency over $`U`: the uniform constant $`\mu` then exists near $`K` by compactness of
  the unit sphere ({name}`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`). This is the form
  in which the principal symbol of a positive elliptic pseudodifferential operator on a manifold is
  known.

Read in a chart, the symbol of a positive elliptic operator therefore admits the weakly parametric
resolvent parametrices near every compact set of the chart, for large spectral parameters
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix")}`TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`,
in the namespace {name}`TauCeti.WeakParameterSymbol`), and the parametrices of its expansion on the
whole sector
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix")}`TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`,
in the same namespace).

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §9 (operators elliptic with parameter) and §11 (complex powers).
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff Topology

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {d : ℝ}

/-- *The homogeneous blend.* Let $`G(x)` be self-adjoint, and {lean}`χ₀` a cutoff with values in
$`[0, 1]` supported in an open set {lean}`U` over which the homogeneous symbol {lean}`h` of degree
{lean}`d` is self-adjoint for $`\langle G(x) \cdot, \cdot \rangle` with
$`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle G(x) h(x, \xi) v, v \rangle`. The blend
$`\chi_0(x) h(x, \xi) + (1 - \chi_0(x)) \|\xi\|^d` is a homogeneous symbol of degree {lean}`d`,
self-adjoint for $`\langle G(x) \cdot, \cdot \rangle` at every position and positive there with the
constant $`\min \mu \gamma` wherever
$`\gamma \|v\|^2 \le \operatorname{re} \langle G(x) v, v \rangle`, which is {lean}`h` where
$`\chi_0 = 1`. -/
private theorem exists_homogeneousSymbol_blend
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d)
    {G : CoordinateSpace n → V →L[ℂ] V} (hG : ∀ x, IsSelfAdjoint (G x))
    {U : Set (CoordinateSpace n)} {χ₀ : CoordinateSpace n → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀)
    (hχ₀01 : ∀ x, χ₀ x ∈ Icc 0 1) (hχ₀U : ∀ x, χ₀ x ≠ 0 → x ∈ U)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * h.coefficient (x, ξ)))
    {μ : ℝ} (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (h.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ g : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d,
      (∀ x ξ, IsSelfAdjoint (G x * g.coefficient (x, ξ))) ∧
      (∀ x γ, (∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) → ∀ ξ, ξ ≠ 0 → ∀ v,
        min μ γ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (g.coefficient (x, ξ) v), v⟫_ℂ) ∧
      ∀ x, χ₀ x = 1 → ∀ ξ, g.coefficient (x, ξ) = h.coefficient (x, ξ) := by
  set f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun p ↦
    (χ₀ p.1 : ℂ) • h.coefficient p + (((1 - χ₀ p.1) * ‖p.2‖ ^ d : ℝ) : ℂ) •
      (1 : V →L[ℂ] V) with hf
  have hfs : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0} := by
    have hχ : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦ (χ₀ p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hχ₀.comp contDiff_fst)
    have hB : ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (((1 - χ₀ p.1) * ‖p.2‖ ^ d : ℝ) : ℂ)) {p | p.2 ≠ 0} := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.mul ?_ fun p hp ↦ ?_)
      · exact (contDiff_const.sub (hχ₀.comp contDiff_fst)).contDiffOn
      · exact ((contDiffAt_norm_rpow_of_ne d hp).comp p contDiffAt_snd).contDiffWithinAt
    exact (hχ.contDiffOn.smul h.contDiffOn_coefficient).add (hB.smul contDiffOn_const)
  have hfh : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ d • f (x, ξ) := by
    intro x ξ _ t ht
    have hn : ‖t • ξ‖ ^ d = t ^ d * ‖ξ‖ ^ d := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
    simp only [hf, h.homogeneous x ξ t ht, hn, smul_add, ← Complex.coe_smul, smul_smul]
    congr 1
    · rw [mul_comm]
    · push_cast
      ring_nf
  refine ⟨HomogeneousSymbol.mk' f hfs hfh, fun x ξ ↦ ?_, fun x γ hγ ξ hξ v ↦ ?_, fun x hx ξ ↦ ?_⟩
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one]
    refine IsSelfAdjoint.add ?_ (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hG x))
    by_cases hx : χ₀ x = 0
    · simp [hx]
    · exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (hsa x (hχ₀U x hx) ξ hξ)
  · rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, hf,
      ContinuousLinearMap.re_inner_apply_ofReal_smul_add_ofReal_smul_one]
    dsimp only
    obtain ⟨h0, h1⟩ := hχ₀01 x
    have hX : 0 ≤ ‖ξ‖ ^ d * ‖v‖ ^ 2 := by positivity
    -- `χ₀(x) re ⟪G h v, v⟫ ≥ χ₀(x) min μ γ ‖ξ‖ ^ d ‖v‖²`, trivially where `χ₀(x) = 0`.
    have hA : χ₀ x * (min μ γ * (‖ξ‖ ^ d * ‖v‖ ^ 2)) ≤
        χ₀ x * RCLike.re ⟪G x (h.coefficient (x, ξ) v), v⟫_ℂ := by
      by_cases hx : χ₀ x = 0
      · simp [hx]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have := hpos x (hχ₀U x hx) ξ hξ v
      nlinarith [min_le_left μ γ]
    -- `(1 - χ₀(x)) ‖ξ‖ ^ d re ⟪G v, v⟫ ≥ (1 - χ₀(x)) ‖ξ‖ ^ d min μ γ ‖v‖²`.
    have hB : (1 - χ₀ x) * ‖ξ‖ ^ d * (min μ γ * ‖v‖ ^ 2) ≤
        (1 - χ₀ x) * ‖ξ‖ ^ d * RCLike.re ⟪G x v, v⟫_ℂ := by
      refine mul_le_mul_of_nonneg_left ?_ (by have := sub_nonneg.2 h1; positivity)
      nlinarith [hγ v, min_le_right μ γ, sq_nonneg ‖v‖]
    nlinarith
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    simp [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, hf, hx]

/-- *The lower bound of the positive model at one frequency.* For $`0 \le \mu` and a weight
$`0 \le t \le 1` that vanishes unless $`\|\xi\| \ge 1`, if $`\mu \|\xi\|^d s \le A` wherever
$`t \ne 0` and $`\mu s \le S`, then
$`\mu 2^{-|d| / 2} \langle\xi\rangle^d s \le t A + (1 - t) \langle\xi\rangle^d S`. -/
private theorem le_blend {μ t s A S : ℝ} (hμ0 : 0 ≤ μ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {ξ : CoordinateSpace n} (hξ : t ≠ 0 → 1 ≤ ‖ξ‖) (hs : 0 ≤ s)
    (hA : t ≠ 0 → μ * ‖ξ‖ ^ d * s ≤ A) (hS : μ * s ≤ S) :
    μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s ≤
      t * A + (1 - t) * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * S := by
  have h2 : 0 < (2 : ℝ) ^ (|d| / 2) := by positivity
  have h21 : (2 ^ (|d| / 2))⁻¹ ≤ (1 : ℝ) :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
  have hW : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (d / 2) := by positivity
  -- Where `t ≠ 0`, `‖ξ‖ ≥ 1`, so `⟨ξ⟩ ^ d ≤ 2 ^ (|d| / 2) ‖ξ‖ ^ d`.
  have hA' : t * (μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s) ≤ t * A := by
    rcases eq_or_ne t 0 with ht | ht
    · simp [ht]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hA ht)) ht0
    have : (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) ≤ ‖ξ‖ ^ d := by
      rw [inv_mul_le_iff₀ h2]
      simpa only [abs_norm] using
        Real.one_add_sq_rpow_le_two_rpow_mul_abs_rpow (t := ‖ξ‖) (by rw [abs_norm]; exact hξ ht) d
    calc μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s
        = μ * ((2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) * s := by ring
      _ ≤ μ * ‖ξ‖ ^ d * s := by gcongr
  -- Elsewhere `μ 2 ^ (-|d| / 2) s ≤ μ s ≤ S`.
  have hS' : μ * (2 ^ (|d| / 2))⁻¹ * s ≤ S :=
    le_trans (by nlinarith [mul_nonneg hμ0 hs]) hS
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) hW) (sub_nonneg.2 hS')]

/-- *The symbol of the positive model.* For a homogeneous symbol {lean}`g` of degree {lean}`d` whose
values are self-adjoint for $`\langle G(x) \cdot, \cdot \rangle`, and a frequency cutoff {lean}`χ`,
the function $`\chi(\xi) g(x, \xi) + (1 - \chi(\xi)) \langle\xi\rangle^d` is a symbol of order
{lean}`d`, homogeneous above the radius $`2`, with values self-adjoint for
$`\langle G(x) \cdot, \cdot \rangle`. At a position where
$`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle G(x) g(x, \xi) v, v \rangle` and
$`\mu \|v\|^2 \le \operatorname{re} \langle G(x) v, v \rangle` for some $`\mu \ge 0`, it satisfies
$`\mu \, 2^{-|d| / 2} \langle\xi\rangle^d \|v\|^2 \le \operatorname{re} \langle G(x) p(x, \xi) v, v \rangle`
at every frequency. -/
private theorem exists_symbol_model
    (g : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d)
    (χ : FrequencyCutoff (CoordinateSpace n)) {G : CoordinateSpace n → V →L[ℂ] V}
    (hG : ∀ x, IsSelfAdjoint (G x)) (hgsa : ∀ x ξ, IsSelfAdjoint (G x * g.coefficient (x, ξ))) :
    ∃ p : Symbol n V V d,
      (∀ x ξ, p.coefficient (x, ξ) = (χ ξ : ℂ) • g.coefficient (x, ξ) +
        (((1 - χ ξ) * (1 + ‖ξ‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) • (1 : V →L[ℂ] V)) ∧
      p.IsHomogeneousAbove d 2 ∧ (∀ x ξ, IsSelfAdjoint (G x * p.coefficient (x, ξ))) ∧
      ∀ x {μ : ℝ}, 0 ≤ μ → (∀ v, μ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) →
        (∀ ξ, ξ ≠ 0 → ∀ v,
          μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (g.coefficient (x, ξ) v), v⟫_ℂ) →
        ∀ ξ v, μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * ‖v‖ ^ 2 ≤
          RCLike.re ⟪G x (p.coefficient (x, ξ) v), v⟫_ℂ := by
  set f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun q ↦
    (χ q.2 : ℂ) • g.coefficient q +
      (((1 - χ q.2) * (1 + ‖q.2‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) • (1 : V →L[ℂ] V) with hf
  have hfc : ContDiff ℝ ∞ f := by
    have hA : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
        (χ q.2 : ℂ) • g.coefficient q := by
      simpa [Complex.coe_smul] using g.contDiff_smul_coefficient χ
    have hB : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
        (((1 - χ q.2) * (1 + ‖q.2‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) := by
      refine Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub (χ.contDiff.comp contDiff_snd)).mul ?_)
      exact ContDiff.rpow_const_of_ne (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
        fun q ↦ by positivity
    exact hA.add (hB.smul contDiff_const)
  obtain ⟨p, hp⟩ := Symbol.exists_coefficient_eq_of_forall_le_norm hfc
    (HomogeneousSymbol.cutoffSymbol χ g) 2 fun x ξ hξ ↦ by
      simp [hf, χ.apply_eq_one_of_two_le_norm hξ, Complex.coe_smul]
  refine ⟨p, fun x ξ ↦ by rw [hp], Symbol.isHomogeneousAbove_iff.2 fun x ξ hξ t ht ↦ ?_,
    fun x ξ ↦ ?_, fun x μ hμ0 hGμ hgpos ξ v ↦ ?_⟩
  · have htξ : 2 ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    simp [hp, hf, χ.apply_eq_one_of_two_le_norm hξ, χ.apply_eq_one_of_two_le_norm htξ,
      g.homogeneous x ξ t (by linarith)]
  · rw [hp, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    exact (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hgsa x ξ)).add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hG x))
  · rw [hp, hf, ContinuousLinearMap.re_inner_apply_ofReal_smul_add_ofReal_smul_one]
    have hξ1 : χ ξ ≠ 0 → 1 ≤ ‖ξ‖ := fun hχ ↦ by
      by_contra h
      exact hχ (χ.apply_eq_zero_of_norm_le_one (not_le.1 h).le)
    have := le_blend hμ0 (χ.nonneg ξ) (χ.le_one ξ) hξ1 (by positivity)
      (fun hχ ↦ hgpos ξ (norm_pos_iff.1 (by linarith [hξ1 hχ])) v) (hGμ v)
    linarith

/-- *Extending a weight by the identity.* Let $`G(x)` be self-adjoint, bounded and uniformly
positive on compact subsets of {lean}`U`. For a closed set $`F \subseteq U`, the weight equal to
{lean}`G` on {lean}`F` and to $`1` elsewhere is self-adjoint at every position, and bounded and
uniformly positive on every compact set. -/
private theorem piecewise_one_weight {G : CoordinateSpace n → V →L[ℂ] V}
    {U F : Set (CoordinateSpace n)} [DecidablePred (· ∈ F)] (hFU : F ⊆ U) (hF : IsClosed F)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) :
    (∀ x, IsSelfAdjoint (F.piecewise G 1 x)) ∧
      ∀ K' : Set (CoordinateSpace n), IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K',
        ‖F.piecewise G 1 x‖ ≤ B ∧ ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪F.piecewise G 1 x v, v⟫_ℂ := by
  refine ⟨fun x ↦ ?_, fun L hL ↦ ?_⟩
  · by_cases hx : x ∈ F
    · simpa [hx] using hG x (hFU hx)
    · simp [hx]
  obtain ⟨γ, B, hγ, hGL⟩ := hGK (L ∩ F) (inter_subset_right.trans hFU) (hL.inter_right hF)
  refine ⟨min γ 1, max B 1, lt_min hγ one_pos, fun x hx ↦ ?_⟩
  by_cases hxF : x ∈ F
  · obtain ⟨hB, hγx⟩ := hGL x ⟨hx, hxF⟩
    simp only [piecewise_eq_of_mem _ _ _ hxF]
    exact ⟨hB.trans (le_max_left _ _), fun v ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hγx v)⟩
  · simp only [piecewise_eq_of_notMem _ _ _ hxF, Pi.one_apply]
    exact ⟨ContinuousLinearMap.norm_id_le.trans (le_max_right _ _), fun v ↦
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply v)⟩

omit [CompleteSpace V] in
/-- *The identity weight.* The weight $`G = 1` is bounded and uniformly positive on every set,
which is the hypothesis on $`G` of the weighted theorems below in the case $`G = 1`. -/
private theorem one_weight (U : Set (CoordinateSpace n)) :
    ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K',
      ‖(fun _ : CoordinateSpace n ↦ (1 : V →L[ℂ] V)) x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪(fun _ : CoordinateSpace n ↦ (1 : V →L[ℂ] V)) x v, v⟫_ℂ :=
  fun _ _ _ ↦ ⟨1, 1, one_pos, fun _ _ ↦ ⟨ContinuousLinearMap.norm_id_le,
    ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply⟩⟩

/-- *The positive model of a classical symbol whose principal symbol is positive for a varying
Hermitian form.* Let {lean}`a` be a classical symbol of order {lean}`d` with values in the operators
on a complex Hilbert space, and $`K \subseteq U` a compact subset of an open set of positions. Let
$`G(x)` be self-adjoint operators for $`x \in U`, bounded and uniformly positive on compact subsets
of {lean}`U`: $`\|G(x)\| \le B` and
$`\gamma \|v\|^2 \le \operatorname{re} \langle G(x) v, v \rangle` with $`\gamma > 0`. Suppose that
over {lean}`U` the principal symbol $`\sigma(a)` is self-adjoint for the inner products
$`\langle G(x) \cdot, \cdot \rangle`, that is $`G(x) \sigma(a)(x, \xi)` is self-adjoint, with
$`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle G(x) \sigma(a)(x, \xi) v, v \rangle` at
nonzero frequencies, for some $`\mu > 0`. Then there is a symbol $`p` of order {lean}`d`,
homogeneous of degree {lean}`d` above the radius $`2` and parameter-elliptic on every set of
reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, equal to the
principal symbol $`\sigma(a)` near {lean}`K` at the frequencies of norm at least $`2`, and a symbol
$`q` of order $`d - 1` with compact spatial support, such that $`a = p + q` near {lean}`K`. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
        ∀ᶠ x in 𝓝ˢ K, ∀ ξ,
          a.toSymbol.coefficient (x, ξ) = p.coefficient (x, ξ) + q.coefficient (x, ξ) := by
  -- A cutoff `χ₀ = 1` near `K`, supported in `U`.
  obtain ⟨χ₀, hχ₀, hχ₀r, hχ₀1, -, hχ₀U⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  -- Replace `G` by `1` outside the support of `χ₀`, where the blend is a multiple of `1`.
  classical
  set G' := (tsupport χ₀).piecewise G 1
  obtain ⟨hG', hGK'⟩ := piecewise_one_weight hχ₀U (isClosed_tsupport χ₀) hG hGK
  obtain ⟨g, hgsa, hgpos, hgh⟩ := exists_homogeneousSymbol_blend a.principal hG' hχ₀
    (fun x ↦ hχ₀r ⟨x, rfl⟩) (fun x hx ↦ subset_tsupport _ hx)
    (fun x hx ↦ by simpa [G', hx] using hsa x (hχ₀U hx))
    (fun x hx ↦ by simpa [G', hx] using hpos x (hχ₀U hx))
  set χ : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨p, hpf, hph, hpsa, hppos⟩ := exists_symbol_model g χ hG' hgsa
  -- Where `χ₀ = 1` and `χ = 1`, the model is the blend `g`, which is `σ(a)` there.
  have hpσ : ∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ →
      p.coefficient (x, ξ) = a.principal.coefficient (x, ξ) :=
    (eventually_nhdsSet_iff_forall.2 hχ₀1).mono fun x hx ξ hξ ↦ by
      simp [hpf, χ.apply_eq_one_of_two_le_norm hξ, hgh x hx]
  -- On a compact set where `γ ‖v‖² ≤ re ⟪G' v, v⟫`, the model is positive with the constant
  -- `min μ γ * 2 ^ (-|d| / 2)`.
  refine ⟨p, hph, fun hc hR ↦ Symbol.isParameterElliptic_of_isSelfAdjoint_mul hG' hGK' hpsa
    (fun L hL ↦ ?_) hc hR, hpσ, ?_⟩
  · obtain ⟨γ, _, hγ, hGL⟩ := hGK' L hL
    refine ⟨min μ γ * (2 ^ (|d| / 2))⁻¹, by have := lt_min hμ hγ; positivity,
      fun x hx ξ v ↦ ?_⟩
    have hGx := (hGL x hx).2
    refine hppos x (lt_min hμ hγ).le (fun v ↦ ?_) (hgpos x γ hGx) ξ v
    exact le_trans (by gcongr; exact min_le_right _ _) (hGx v)
  -- `q` is the remainder of the expansion around `p` with no lower-order terms.
  obtain ⟨q, hq, hapq⟩ := a.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add hK hpσ χ 0
  exact ⟨Symbol.inclusion (by simp) q, hq.inclusion _, hapq.mono fun x hx ξ ↦ by simp [hx ξ]⟩

/-- *The positive model of a classical symbol with positive principal symbol.* Let {lean}`a` be a
classical symbol of order {lean}`d` with values in the operators on a complex Hilbert space, and
$`K \subseteq U` a compact subset of an open set of positions over which the principal symbol
$`\sigma(a)` is self-adjoint with
$`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle \sigma(a)(x, \xi) v, v \rangle` at nonzero
frequencies, for some $`\mu > 0`. Then there is a symbol $`p` of order {lean}`d`, homogeneous of
degree {lean}`d` above the radius $`2` and parameter-elliptic on every set of reciprocal parameters
in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, equal to $`\sigma(a)` near {lean}`K`
at the frequencies of norm at least $`2`, and a symbol $`q` of order $`d - 1` with compact spatial
support, such that $`a = p + q` near {lean}`K`. This is the case $`G = 1` of
{name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`.
-/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add (a : ClassicalSymbol n V V d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
        ∀ᶠ x in 𝓝ˢ K, ∀ ξ,
          a.toSymbol.coefficient (x, ξ) = p.coefficient (x, ξ) + q.coefficient (x, ξ) :=
  a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul (G := fun _ ↦ 1)
    hK hU hKU (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ (by simpa using hpos)

/-- *A classical symbol whose principal symbol is positive for a varying Hermitian form agrees near
{lean}`K` with a symbol that is parameter-elliptic for large spectral parameters.* Under the
hypotheses of
{name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
for every set {lean}`R` of reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|` with
$`c < 1` there are $`r_0 > 0` and a symbol $`a'` of order {lean}`d`, equal to {lean}`a` near
{lean}`K`, which is parameter-elliptic on the parameters $`r \in R` with $`\|r\| < r_0`, that is for
the spectral parameters $`\lambda = 1 / r` with $`\|\lambda\| > 1 / r_0`. -/
theorem exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n V V d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) := by
  obtain ⟨p, -, hp, -, q, hq, hapq⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul hK hU hKU hG hGK
      hsa hμ hpos
  obtain ⟨r₀, hr₀, h⟩ := (hp hc hR).exists_pos_add_inclusion (by linarith : d - 1 < d) hq
  exact ⟨r₀, hr₀, _, h, hapq.mono fun x hx ξ ↦ by simp [hx ξ]⟩

/-- *A classical symbol with positive principal symbol agrees near {lean}`K` with a symbol that is
parameter-elliptic for large spectral parameters.* Under the hypotheses of
{name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`, for every set
{lean}`R` of reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`
there are $`r_0 > 0` and a symbol $`a'` of order {lean}`d`, equal to {lean}`a` near {lean}`K`, which
is parameter-elliptic on the parameters $`r \in R` with $`\|r\| < r_0`, that is for the spectral
parameters $`\lambda = 1 / r` with $`\|\lambda\| > 1 / r_0`. -/
theorem exists_isParameterElliptic_inter_ball_eq (a : ClassicalSymbol n V V d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n V V d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) :=
  a.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul (G := fun _ ↦ 1) hK hU hKU
    (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ (by simpa using hpos) hc hR

/-! ### The expansion around the positive model -/

/-- *A classical symbol as an expansion around a positive model.* Under the hypotheses of
{name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
there are a symbol $`p` of order {lean}`d`, homogeneous of degree {lean}`d` above the radius $`2`,
equal to $`\sigma(a)` near {lean}`K` at the frequencies of norm at least $`2`, and
parameter-elliptic on every set of reciprocal parameters in a sector
$`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and symbols $`b_l` of orders $`d - (l + 1)`,
homogeneous of these degrees above the radius $`2`, where they are the homogeneous terms
$`a_{d - (l + 1)}` of {lean}`a`, such that for every $`k \ge 1`

$`a = p + b_0 + \cdots + b_{k-2} + e`

near {lean}`K`, for a symbol $`e` of order $`d - k` with compact spatial support. This is the form
of a classical symbol that Seeley's construction of complex powers needs, and that the weakly
parametric parametrix of an expansion inverts
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix")}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`):
only $`p` has to be parameter-elliptic, and its Balakrishnan integral is classical because $`p` and
the $`b_l` are homogeneous above a radius
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Basic")}`TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`,
in the namespace {name}`TauCeti.WeakParameterSymbol`). -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n V V (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) := by
  obtain ⟨p, hph, hpe, hpσ, -⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul hK hU hKU hG hGK
      hsa hμ hpos
  -- `bₗ` is the cut-off term `χ a_{d - (l + 1)}`, and `e` the remainder of the expansion around
  -- `p` with `k - 1` lower-order terms.
  set χ : FrequencyCutoff (CoordinateSpace n) := default
  refine ⟨p, hph, hpe, hpσ, fun l ↦ HomogeneousSymbol.cutoffSymbol χ (a.term (l + 1)),
    fun l ↦ Symbol.isHomogeneousAbove_cutoffSymbol χ _,
    fun l x ξ hξ ↦ HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm χ _ hξ,
    fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  simp only [Nat.add_sub_cancel]
  exact a.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add hK hpσ χ j

/-- *A classical symbol with positive principal symbol as an expansion around a positive model.*
Under the hypotheses of
{name}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`, there are a
symbol $`p` of order {lean}`d`, homogeneous of degree {lean}`d` above the radius $`2`, equal to
$`\sigma(a)` near {lean}`K` at the frequencies of norm at least $`2`, and parameter-elliptic on
every set of reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and
symbols $`b_l` of orders $`d - (l + 1)`, homogeneous of these degrees above the radius $`2`, where
they are the homogeneous terms $`a_{d - (l + 1)}` of {lean}`a`, such that for every $`k \ge 1`,
$`a = p + b_0 + \cdots + b_{k-2} + e` near {lean}`K` for a symbol $`e` of order $`d - k` with
compact spatial support. This is the case $`G = 1` of
{name}`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul`, in the
namespace {name}`TauCeti.ClassicalSymbol`. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add
    (a : ClassicalSymbol n V V d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n V V (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) :=
  a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul
    (G := fun _ ↦ 1) hK hU hKU (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ
    (by simpa using hpos)

/-! ### Scalar symbols -/

section Scalar

open scoped ComplexOrder

/-- A scalar principal symbol that is a positive real number at the nonzero frequencies over
{lean}`U` is, over an open set $`U'` with $`K \subseteq U' \subseteq U`, self-adjoint and uniformly
positive: $`\mu \|\xi\|^d \|v\|^2 \le \operatorname{re} \langle \sigma(a)(x, \xi) v, v \rangle` with
$`\mu > 0`, by compactness of the unit sphere. -/
private theorem exists_isOpen_isSelfAdjoint_and_mul_le_of_pos (a : ClassicalSymbol n ℂ ℂ d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ U' : Set (CoordinateSpace n), IsOpen U' ∧ K ⊆ U' ∧
      (∀ x ∈ U', ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ))) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U', ∀ ξ, ξ ≠ 0 → ∀ v,
        μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ := by
  -- A uniform lower bound `μ ‖ξ‖ ^ d ≤ re σ(a)(x, ξ)` near `K`.
  obtain ⟨U', hU', hKU', μ, hμ, hμU'⟩ := a.principal.exists_isOpen_mul_le_of_pos
    (Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)) hK
    fun x hx ξ hξ ↦ by simpa using (Complex.pos_iff.1 (hpos x (hKU hx) ξ hξ)).1
  have him : ∀ x ∈ U ∩ U', ∀ ξ, ξ ≠ 0 → (a.principal.coefficient (x, ξ) 1).im = 0 :=
    fun x hx ξ hξ ↦ (Complex.pos_iff.1 (hpos x hx.1 ξ hξ)).2.symm
  refine ⟨U ∩ U', hU.inter hU', subset_inter hKU hKU',
    fun x hx ξ hξ ↦ ContinuousLinearMap.isSelfAdjoint_of_im_apply_one_eq_zero (him x hx ξ hξ), μ,
    hμ, fun x hx ξ hξ v ↦ ?_⟩
  rw [ContinuousLinearMap.re_inner_apply_self_eq_re_apply_one_mul]
  have h := hμU' x hx.2 ξ hξ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, Complex.reCLM_apply] at h
  gcongr

/-- *The positive model of a scalar classical symbol with positive principal symbol.* Let {lean}`a`
be a scalar classical symbol of order {lean}`d` whose principal symbol is a positive real number at
every nonzero frequency over an open set {lean}`U`, and $`K \subseteq U` compact. Then there is a
symbol $`p` of order {lean}`d`, homogeneous of degree {lean}`d` above the radius $`2`,
parameter-elliptic on every set of reciprocal parameters in a sector
$`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and equal to $`\sigma(a)` near {lean}`K` at the
frequencies of norm at least $`2`. Near {lean}`K`, {lean}`a` is then $`p` plus the cut-off
lower-order terms of {lean}`a` up to any order
({name}`TauCeti.ClassicalSymbol.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add`). -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_principal_of_pos
    (a : ClassicalSymbol n ℂ ℂ d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  obtain ⟨p, hph, hp, hpa, -⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add hK hU' hKU' hsa hμ hμU'
  exact ⟨p, hph, hp, hpa⟩

/-- *A scalar classical symbol with positive principal symbol agrees near {lean}`K` with a symbol
that is parameter-elliptic for large spectral parameters.* Let {lean}`a` be a scalar classical
symbol of order {lean}`d` whose principal symbol is a positive real number at every nonzero
frequency over an open set {lean}`U`, and $`K \subseteq U` compact. For every set {lean}`R` of
reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1` there are
$`r_0 > 0` and a symbol $`a'` of order {lean}`d`, equal to {lean}`a` near {lean}`K`, which is
parameter-elliptic on the parameters $`r \in R` with $`\|r\| < r_0`. -/
theorem exists_isParameterElliptic_inter_ball_eq_of_pos (a : ClassicalSymbol n ℂ ℂ d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n ℂ ℂ d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  exact a.exists_isParameterElliptic_inter_ball_eq hK hU' hKU' hsa hμ hμU' hc hR

/-- *A scalar classical symbol with positive principal symbol as an expansion around a positive
model.* Let {lean}`a` be a scalar classical symbol of order {lean}`d` whose principal symbol is a
positive real number at every nonzero frequency over an open set {lean}`U`, and $`K \subseteq U`
compact. Then there are a symbol $`p` of order {lean}`d`, homogeneous of degree {lean}`d` above the
radius $`2`, parameter-elliptic on every set of reciprocal parameters in a sector
$`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and equal to $`\sigma(a)` near {lean}`K` at the
frequencies of norm at least $`2`, and symbols $`b_l` of orders $`d - (l + 1)`, homogeneous of these
degrees above the radius $`2`, where they are the homogeneous terms $`a_{d - (l + 1)}` of {lean}`a`,
such that for every $`k \ge 1`, $`a = p + b_0 + \cdots + b_{k-2} + e` near {lean}`K` for a symbol
$`e` of order $`d - k` with compact spatial support. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos
    (a : ClassicalSymbol n ℂ ℂ d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n ℂ ℂ (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  exact a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add hK hU' hKU' hsa hμ hμU'

end Scalar

end ClassicalSymbol

end TauCeti
