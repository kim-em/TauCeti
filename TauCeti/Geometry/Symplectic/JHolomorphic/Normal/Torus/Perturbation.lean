/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted determinant signs of a torus are locally constant in the coefficients

Let $`\Lambda` be a full lattice in $`\mathbb{C}` and
$`D = \bar\partial + \nu + \mu \operatorname{conj}` a normal Cauchy–Riemann operator on the trivial
line over the torus $`\mathbb{C} / \Lambda`, with smooth coefficients
$`\nu \mu : \mathbb{C} / \Lambda \to \mathbb{C}`. In Taubes's count of pseudoholomorphic curves an
embedded square-zero torus is weighted through the label $`(\sigma, i)` read off the determinant
signs of $`D` twisted by the four real flat sign lines of the torus
({name}`TauCeti.torusTwistSign`). This file shows that a nonzero twisted sign does not change under
sufficiently small changes of the coefficients, measured in the supremum norm: so at regular data,
where all four twisted operators are nondegenerate, the label of a torus is locally constant.

*The operators depend continuously on the coefficients.* The realization $`W^{1,p} \to L^p` of a
smooth real Cauchy–Riemann operator depends Lipschitz continuously on its zeroth-order terms in the
charts of the atlas
({name}`TauCeti.IsRealCauchyRiemannOperator.exists_forall_norm_sobolevL_sub_le`). The zeroth-order
terms of $`D` and of $`D' = \bar\partial + \nu' + \mu' \operatorname{conj}` differ by
$`\xi \mapsto ((\nu' - \nu) \xi + (\mu' - \mu) \operatorname{conj}(\xi)) \, d\bar z`, and in the
charts of the flat torus, whose transition maps are translations, this is read without change, so it
is bounded by $`|\nu' - \nu| + |\mu' - \mu|`. Hence $`\|D' - D\|` is at most a constant multiple of
the supremum of $`|\nu' - \nu| + |\mu' - \mu|`, the constant depending only on the atlas and on $`p`
({forward}`TauCeti.exists_forall_norm_torusCauchyRiemannSobolevL_sub_le`).

*Local constancy.* If the realization of $`D` is bijective, so is every operator close enough to it
in norm, since the invertible operators between Banach spaces form an open set
({name}`ContinuousLinearMap.IsInvertible.eventually_nhds`). For coefficients $`\nu'`, $`\mu'`
uniformly close to $`\nu`, $`\mu` the whole segment from $`D` to $`D'` then consists of bijective
operators, along which the determinant sign is constant
({name}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`). This gives
the statement for the untwisted operator
({forward}`TauCeti.exists_pos_forall_detLineSign_torusCanonicalDetLineOrientation_eq`). In the phase
frame of a lift of a sign character, the coefficients of the twisted operators change by the same
$`\nu' - \nu` and by $`\mu' - \mu` times a phase of modulus one, so the same holds for each twisted
sign ({forward}`TauCeti.exists_pos_forall_torusTwistSign_eq`), and, the sign characters being
finitely many, for all four at once
({forward}`TauCeti.exists_pos_forall_torusTwistSign_eq_of_forall_ne_zero`). Consequently the
untwisted sign $`\sigma`, the twist index $`i` ({name}`TauCeti.twistIndex`) and the local series of
the torus ({name}`TauCeti.torusWeightSeries`), which are functions of the four signs, do not change
either.

## Main results

* {forward}`TauCeti.exists_forall_norm_torusCauchyRiemannSobolevL_sub_le`: the realizations of two
  normal operators differ in norm by at most a constant multiple of the supremum of the changes of
  the coefficients.
* {forward}`TauCeti.exists_pos_forall_detLineSign_torusCanonicalDetLineOrientation_eq`: a nonzero
  determinant sign of a normal operator does not change under small changes of the coefficients.
* {forward}`TauCeti.exists_pos_forall_torusTwistSign_eq`: the same for a twisted sign.
* {forward}`TauCeti.exists_pos_forall_torusTwistSign_eq_of_forall_ne_zero`: at regular data, all the
  twisted signs, hence the label $`(\sigma, i)`, do not change under small changes of the
  coefficients.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
* D. McDuff, _Lectures on Gromov invariants for symplectic 4-manifolds_, arXiv:dg-ga/9606005,
  Section 5.2 (the labels of tori and their series).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal NNReal Real

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

open SmoothAlmostComplexStructure

/-! ### The difference of two normal operators -/

section Difference

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))

/-- On the flat torus the chart reading of a one-form with values in the trivial line is its value
at the point: the tangent trivializations are the identity. -/
private theorem coord_tangentHom_eq {i : Fin A.n} {y : ℂ} (hy : y ∈ A.image i)
    (θ : ∀ x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) :
    A.tangentHom.coord i θ y = θ ((A.chart i).symm y) := by
  have hx : (A.chart i).symm y ∈ (chartAt ℂ (A.center i)).source :=
    A.dom_subset_chart_source i (A.symm_mem_dom hy)
  rw [A.coord_tangentHom, AddSubgroup.inCoordinates_oneForm_quotient hx]

/-- The zeroth-order terms of two normal operators of the torus differ by
$`((\nu' - \nu) \xi + (\mu' - \mu) \operatorname{conj}(\xi)) \, d\bar z`, which in each chart is
bounded by the changes $`|\nu' - \nu| + |\mu' - \mu|` of the coefficients at the point. -/
private theorem norm_chartZeroOrder_sub_le {ν μ ν' μ' : ℂ ⧸ Λ → ℂ} {i : Fin A.n} {y : ℂ}
    (hy : y ∈ A.image i) :
    ‖A.chartZeroOrder (torusCauchyRiemannOperator Λ ν' μ') i y -
        A.chartZeroOrder (torusCauchyRiemannOperator Λ ν μ) i y‖ ≤
      ‖ν' ((A.chart i).symm y) - ν ((A.chart i).symm y)‖ +
        ‖μ' ((A.chart i).symm y) - μ ((A.chart i).symm y)‖ := by
  set x := (A.chart i).symm y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply,
    A.chartZeroOrder_apply_eq_coord_tangentHom
      (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν' μ') hy,
    A.chartZeroOrder_apply_eq_coord_tangentHom
      (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ) hy,
    coord_tangentHom_eq A hy, coord_tangentHom_eq A hy]
  -- The section reading as `v` in the trivial line is the constant `v`.
  have hc : (fun x : ℂ ⧸ Λ ↦ (A.triv i).symm x v) = fun _ ↦ v := by
    funext x
    simp [FiniteBundleAtlas.triv, Trivial.fiberBundle_trivializationAt']
  rw [hc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  -- The `∂bar` terms cancel, leaving `((ν' - ν) v + (μ' - μ) conj v) conj w`.
  have key : torusCauchyRiemannOperator Λ ν' μ' (fun _ ↦ v) x w -
      torusCauchyRiemannOperator Λ ν μ (fun _ ↦ v) x w =
      ((ν' x - ν x) * v + (μ' x - μ x) * conj v) * conj w := by
    rw [torusCauchyRiemannOperator_apply, torusCauchyRiemannOperator_apply]
    ring
  refine (congrArg (‖·‖) key).trans_le ?_
  rw [norm_mul, Complex.norm_conj]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, add_mul]

end Difference

/-- *The normal operators of a torus depend continuously on the coefficients.* For a finite exponent
$`p \ge 1` there is a constant $`C`, depending only on the atlas and on {lean}`p`, such that the
realizations $`W^{1,p} \to L^p` of $`\bar\partial + \nu + \mu \operatorname{conj}` and
$`\bar\partial + \nu' + \mu' \operatorname{conj}` differ in norm by at most $`C \delta` whenever
$`|\nu' - \nu| + |\mu' - \mu| \le \delta` everywhere on $`\mathbb{C} / \Lambda`. -/
theorem exists_forall_norm_torusCauchyRiemannSobolevL_sub_le
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν μ ν' μ' : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
      (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
      (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') {δ : ℝ},
      (∀ x, ‖ν' x - ν x‖ + ‖μ' x - μ x‖ ≤ δ) →
        ‖torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p‖ ≤
          C * δ := by
  obtain ⟨C, hC, h⟩ := IsRealCauchyRiemannOperator.exists_forall_norm_sobolevL_sub_le A volume
    hp_top
  refine ⟨C, hC, fun {ν μ ν' μ'} hν hμ hν' hμ' {δ} hδ ↦ ?_⟩
  rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
  exact h _ _ _ _ ((by positivity : (0 : ℝ) ≤ _).trans (hδ 0)) fun i y hy ↦
    (norm_chartZeroOrder_sub_le A hy).trans (hδ _)

/-! ### Local constancy of the determinant signs -/

section Sign

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {ν μ : ℂ ⧸ Λ → ℂ}
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *A nonzero determinant sign is locally constant in the coefficients.* If the realization of the
normal operator $`\bar\partial + \nu + \mu \operatorname{conj}` of a torus is bijective, there is
$`\varepsilon > 0` such that every normal operator $`\bar\partial + \nu' + \mu' \operatorname{conj}`
with $`|\nu' - \nu| < \varepsilon` and $`|\mu' - \mu| < \varepsilon` everywhere has the same
determinant sign, $`1 < p < \infty`. -/
theorem exists_pos_forall_detLineSign_torusCanonicalDetLineOrientation_eq (hp : 1 < p)
    (hp_top : p ≠ ⊤) (h : (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign ≠ 0) :
    ∃ ε > 0, ∀ {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
      (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'), (∀ x, ‖ν' x - ν x‖ < ε) → (∀ x, ‖μ' x - μ x‖ < ε) →
        (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign =
          (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  -- The realization is bijective, hence invertible, and so is every operator near it.
  have hb : Function.Bijective (torusCauchyRiemannSobolevL A hν hμ p) := by
    by_contra hb
    exact h ((Module.Ray.detLineSign_eq_zero_iff _).2 hb)
  have hD := ContinuousLinearMap.isInvertible_iff_bijective.2 hb
  obtain ⟨η, hη, hηD⟩ := Metric.eventually_nhds_iff.1 hD.eventually_nhds
  obtain ⟨C, hC, hCD⟩ := exists_forall_norm_torusCauchyRiemannSobolevL_sub_le A hp_top
  refine ⟨η / (2 * (C + 1)), by positivity, fun {ν' μ'} hν' hμ' hν'ν hμ'μ ↦ ?_⟩
  refine (detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective (A := A) (hν := hν)
    (hμ := hμ) hν' hμ' hp hp_top fun t ht ↦ ?_).symm
  -- The operator at `t` of the segment has coefficients within `ε` of `ν` and `μ`, so it is
  -- within `2 C ε < η` of the realization of `∂bar + ν + μ conj`, hence bijective.
  have hνt := hν.add_mul_sub hν' (t : ℂ)
  have hμt := hμ.add_mul_sub hμ' (t : ℂ)
  rw [← torusCauchyRiemannSobolevL_add_smul_sub A hν hμ p hν' hμ' t hνt hμt]
  refine (hηD ?_).bijective
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2
  rw [dist_eq_norm]
  refine (hCD (δ := η / (2 * (C + 1)) + η / (2 * (C + 1))) hν hμ hνt hμt fun x ↦ ?_).trans_lt ?_
  · rw [add_sub_cancel_left, add_sub_cancel_left, norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ht').trans (hν'ν x).le)
      ((mul_le_of_le_one_left (norm_nonneg _) ht').trans (hμ'μ x).le)
  · rw [← add_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

variable [IsZLattice ℝ Λ.toIntSubmodule]

/-- *A nonzero twisted sign is locally constant in the coefficients.* If the operator
$`\bar\partial + \nu + \mu \operatorname{conj}` twisted by the sign character {lean}`χ` is
nondegenerate, there is $`\varepsilon > 0` such that every normal operator
$`\bar\partial + \nu' + \mu' \operatorname{conj}` with $`|\nu' - \nu| < \varepsilon` and
$`|\mu' - \mu| < \varepsilon` everywhere has the same twisted sign at {lean}`χ`, $`1 < p < \infty`.
-/
theorem exists_pos_forall_torusTwistSign_eq (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2)
    (h : torusTwistSign A hν hμ hp hp_top χ ≠ 0) :
    ∃ ε > 0, ∀ {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
      (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'), (∀ x, ‖ν' x - ν x‖ < ε) → (∀ x, ‖μ' x - μ x‖ < ε) →
        torusTwistSign A hν' hμ' hp hp_top χ = torusTwistSign A hν hμ hp hp_top χ := by
  rw [torusTwistSign_def] at h
  obtain ⟨ε, hε, hεD⟩ := exists_pos_forall_detLineSign_torusCanonicalDetLineOrientation_eq A _ _
    hp hp_top h
  refine ⟨ε, hε, fun hν' hμ' hν'ν hμ'μ ↦ ?_⟩
  rw [torusTwistSign_def, torusTwistSign_def]
  -- In the phase frame of the lift of `χ`, the coefficients change by `ν' - ν` and by `μ' - μ`
  -- times a phase of modulus one.
  refine hεD _ _ (fun x ↦ by simpa using hν'ν x) fun x ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← sub_mul, norm_mul, torusLinearPhase_mk, norm_linearPhase, mul_one]
  exact hμ'μ z

/-- *At regular data the twisted signs, and the label, are locally constant.* If there are finitely
many sign characters and all the twisted operators of
$`\bar\partial + \nu + \mu \operatorname{conj}` are nondegenerate, there is $`\varepsilon > 0` such
that every normal operator $`\bar\partial + \nu' + \mu' \operatorname{conj}` with
$`|\nu' - \nu| < \varepsilon` and $`|\mu' - \mu| < \varepsilon` everywhere has the same twisted
signs at every sign character, $`1 < p < \infty`. In particular it has the same label $`(\sigma, i)`
and the same local series. -/
theorem exists_pos_forall_torusTwistSign_eq_of_forall_ne_zero [Finite (Λ →+ ZMod 2)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (h : ∀ χ, torusTwistSign A hν hμ hp hp_top χ ≠ 0) :
    ∃ ε > 0, ∀ {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
      (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'), (∀ x, ‖ν' x - ν x‖ < ε) → (∀ x, ‖μ' x - μ x‖ < ε) →
        torusTwistSign A hν' hμ' hp hp_top = torusTwistSign A hν hμ hp hp_top := by
  have := Fintype.ofFinite (Λ →+ ZMod 2)
  choose ε hε hεχ using fun χ ↦ exists_pos_forall_torusTwistSign_eq A hν hμ hp hp_top χ (h χ)
  -- The least of the finitely many radii works for every sign character.
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun χ _ ↦ hε χ,
    fun hν' hμ' hν'ν hμ'μ ↦ funext fun χ ↦ hεχ χ hν' hμ' (fun x ↦ ?_) fun x ↦ ?_⟩
  · exact (hν'ν x).trans_le (Finset.inf'_le _ (Finset.mem_univ χ))
  · exact (hμ'μ x).trans_le (Finset.inf'_le _ (Finset.mem_univ χ))

end Sign

end TauCeti
