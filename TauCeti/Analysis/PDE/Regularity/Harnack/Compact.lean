/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Measure.Restrict.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Moser's Harnack inequality on compact subsets of a connected domain

Moser's Harnack inequality for nonnegative weak solutions of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`
({name}`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`) compares the values of $`u` on a
ball $`B(x_0, r)` with $`B(x_0, 4r) \subseteq \Omega`. This file proves the other usual form of the
Harnack inequality: on a compact subset $`K` of a connected open set $`\Omega`,

$`u(y) \le C u(x)` for almost every $`x, y \in K`,

that is, $`\operatorname{ess\,sup}_K u \le C \operatorname{ess\,inf}_K u`, with $`C` independent of
$`u`. The coefficients are measurable, $`a` is uniformly elliptic and not necessarily symmetric, and
no sign condition is imposed on $`c`. For harmonic functions this is
{name (scope := "TauCeti.Analysis.PDE.Harnack.Basic")}`IsCompact.harnack_inequality`.

* For the pointwise operator-bound predicate {name}`TauCeti.PDE.UniformlyEllipticOn` with constants
  $`\lambda, \Lambda`, and lower-order coefficients with $`\|b\| \le \beta` and $`|c| \le \gamma` on
  $`\Omega`, the constant depends only on $`K`, $`\Omega`, $`\lambda`, $`\Lambda`, $`\beta`,
  $`\gamma`, the dimension and the normalization of the Haar measure
  ({forward}`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact`).
* For the inverse-coercive predicate {name}`TauCeti.PDE.IsUniformlyEllipticAE`, the constant depends
  on the coefficients only through a bound for the ellipticity ratio $`\Lambda / \lambda` and a
  bound for $`\beta / \lambda` and $`\gamma / \lambda` (in the namespace
  {name}`TauCeti.PDE.IsUniformlyEllipticAE`,
  {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact`),
  and for the principal part $`-\partial_i(a^{ij} \partial_j u)` only through a bound for
  $`\Lambda / \lambda`
  ({forward}`TauCeti.PDE.exists_ae_ae_value_le_mul_value_of_isCompact_of_isUniformlyEllipticAE`).

Connectedness of $`\Omega` is needed: on the union of two disjoint balls, a function equal to $`1`
on one ball and to $`0` on the other is a nonnegative weak solution of $`-\Delta u = 0`, and no
constant compares its values on a compact set meeting both balls.

The proof is the classical covering argument, as in the proof of Gilbarg–Trudinger's Theorem 2.5 for
harmonic functions. Every point $`z \in \Omega` is the centre of a ball $`B(z, r)` with
$`B(z, 4r) \subseteq \Omega` and $`r \le 1`, on which the ball inequality holds with one constant
for all admissible data. Comparisons on overlapping balls compose, connectedness propagates them
across $`\Omega`, and compactness of $`K` makes finitely many balls suffice
({name}`IsPreconnected.exists_ae_ae_le_mul_of_locally`).

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 2.5 and 8.20.
-/

public section

open MeasureTheory Metric Set TopologicalSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- *Moser's Harnack inequality on compact sets, with lower-order terms.* Let
$`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a connected open set, let $`K \subseteq \Omega` be
compact, and fix $`\lambda, \Lambda, \beta, \gamma`. There is $`C > 0` such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` with constants
$`\lambda, \Lambda`, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma`
on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`, that is $`a(u, v) = 0` for every
$`v \in H^1_0(\Omega)`, with $`u \ge 0` almost everywhere. Then

$`u(y) \le C u(x)` for almost every $`x, y \in K`,

that is, $`\operatorname{ess\,sup}_K u \le C \operatorname{ess\,inf}_K u`. The constant depends only
on {lean}`K`, $`\Omega`, $`\lambda`, $`\Lambda`, $`\beta`, $`\gamma`, the dimension and the
normalization of the additive Haar measure {lean}`mu`; it does not depend on $`u` or on the sign of
$`c`. -/
theorem exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact [Nonempty ι] {lam Lam : ℝ}
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) (beta gamma : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  rcases le_or_gt lam 0 with hlam | hlam
  · -- Uniform ellipticity forces `λ > 0`, so there is nothing to prove.
    exact ⟨1, one_pos, fun h => absurd h.pos hlam.not_gt⟩
  -- On balls of radius `r ≤ 1`, `βr ≤ σλ` and `γr² ≤ σλ` for `σ = (|β| + |γ|) / λ`.
  obtain ⟨C₀, hC₀, hH⟩ := exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := lam)
    (Lam := Lam) ((|beta| + |gamma|) / lam)
  have hσ : (|beta| + |gamma|) / lam * lam = |beta| + |gamma| := div_mul_cancel₀ _ hlam.ne'
  -- The admissible solutions, which the chaining lemma treats as one family.
  let S : Set (W1p mu Omega 2) := {u | ∃ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ),
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam ∧
    AEStronglyMeasurable a (mu.restrict Omega) ∧ AEStronglyMeasurable b (mu.restrict Omega) ∧
    AEStronglyMeasurable c (mu.restrict Omega) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) ∧
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) ∧
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x}
  -- The ball inequality on `B(z, r)`, with `B(z, 4r) ⊆ Ω` and `r ≤ 1`.
  have hloc : ∀ z ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ V ∈ nhds z, ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ u : S, ∀ᵐ x ∂mu.restrict V, ∀ᵐ y ∂mu.restrict V,
        W1p.value (u : W1p mu Omega 2) y ≤ C' * W1p.value (u : W1p mu Omega 2) x := by
    intro z hz
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen z hz
    have hr : 0 < min (ε / 4) 1 := lt_min (by positivity) one_pos
    have hr1 : min (ε / 4) 1 ≤ 1 := min_le_right _ _
    refine ⟨ball z (min (ε / 4) 1), ball_mem_nhds z hr, C₀, hC₀.le, ?_⟩
    rintro ⟨u, a, b, c, h, ha, hb, hc, hbb, hcb, hu, hu0⟩
    refine hH h ha hb hc hbb hcb hu hu0 ((ball_subset_ball ?_).trans hεΩ) ?_ ?_
    · linarith [min_le_left (ε / 4) 1]
    · rw [hσ]
      nlinarith [le_abs_self beta, abs_nonneg beta, abs_nonneg gamma]
    · rw [hσ]
      have hr2 : min (ε / 4) 1 ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith [le_abs_self gamma, abs_nonneg beta, abs_nonneg gamma, sq_nonneg (min (ε / 4) 1)]
  obtain ⟨C, hC, hKC⟩ := hΩ.exists_ae_ae_le_mul_of_locally (μ := mu)
    (g := fun u : S => W1p.value (u : W1p mu Omega 2)) hK hKΩ
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, hu0⟩ => ae_restrict_of_ae_restrict_of_subset hKΩ hu0)
    hloc
  exact ⟨C, hC, fun h ha hb hc hbb hcb hu hu0 =>
    hKC ⟨_, _, _, _, h, ha, hb, hc, hbb, hcb, hu, hu0⟩⟩

/-- *Moser's Harnack inequality on compact sets, with lower-order terms, under inverse-coercive
ellipticity.* Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a connected open set, let
$`K \subseteq \Omega` be compact, and fix a bound {lean}`ratio` for the ellipticity ratio and a
bound {lean}`κ` for $`\beta / \lambda` and $`\gamma / \lambda`. There is $`C > 0`, depending only on
{lean}`K`, $`\Omega`, {lean}`ratio`, {lean}`κ`, the dimension and the normalization of the additive
Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly
elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, where
$`\beta \le \kappa \lambda` and $`\gamma \le \kappa \lambda`, and let $`u \in H^1(\Omega)` be a weak
solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` with $`u \ge 0` almost
everywhere. Then

$`u(y) \le C u(x)` for almost every $`x, y \in K`,

that is, $`\operatorname{ess\,sup}_K u \le C \operatorname{ess\,inf}_K u`. The constant does not
depend on the sign of $`c`. -/
theorem IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact
    [Nonempty ι] (ratio κ : ℝ) {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι))) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {beta gamma : ℝ} {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  -- Dividing the coefficients by `λ` reduces to the operator bound with constants `(1, ratio)`.
  obtain ⟨C, hC, hH⟩ := PDE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact (mu := mu)
    (lam := 1) (Lam := ratio) hΩ hK hKΩ κ κ
  refine ⟨C, hC, fun {lam Lam a b c beta gamma u} h hratio ha hb hc hbb hcb hβ hγ hu hu0 => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (fun x hx => (norm_inv_smul_le_iff h.pos).2 ((hbb x hx).trans (hβ.trans_eq (mul_comm _ _))))
    (fun x hx => (norm_inv_smul_le_iff h.pos).2 ((hcb x hx).trans (hγ.trans_eq (mul_comm _ _))))
    hu' hu0

/-- *Moser's Harnack inequality on compact sets under inverse-coercive ellipticity.* Let
$`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a connected open set, let $`K \subseteq \Omega` be
compact, and fix a bound {lean}`ratio` for the ellipticity ratio. There is $`C > 0`, depending only
on {lean}`K`, $`\Omega`, {lean}`ratio`, the dimension and the normalization of the additive Haar
measure {lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, and let $`u \in H^1(\Omega)`
be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = 0` with $`u \ge 0` almost everywhere.
Then

$`u(y) \le C u(x)` for almost every $`x, y \in K`,

that is, $`\operatorname{ess\,sup}_K u \le C \operatorname{ess\,inf}_K u`. -/
theorem exists_ae_ae_value_le_mul_value_of_isCompact_of_isUniformlyEllipticAE [Nonempty ι]
    (ratio : ℝ) {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι))) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hH⟩ :=
    IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact (mu := mu) ratio 0
      hΩ hK hKΩ
  exact ⟨C, hC, fun h hratio ha hu hu0 =>
    hH (b := 0) (c := 0) (beta := 0) (gamma := 0) h hratio ha aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (by simp) (by simp) hu
      hu0⟩

end TauCeti.PDE
