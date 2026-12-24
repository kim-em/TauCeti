/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.AdaptedChart
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Complex.CauchyRiemann.NearlyHolomorphic
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.LinearAlgebra.Complex.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of intersections with an immersed pseudoholomorphic disc

Let $`J`, sending each point of $`V` to a continuous $`\mathbb{R}`-linear map from $`V` to $`V`, be
an almost complex structure on a real normed space $`V` of dimension four, written in coordinates,
and let $`u_0 : \mathbb{C} \to V` be a $`J`-holomorphic disc,
$`\partial_s u_0 + J(u_0) \partial_t u_0 = 0`, immersed at a point $`a_0`. The structure $`J` need
not be integrable. This file proves that $`J`-holomorphic discs meet $`u_0` near $`u_0 a_0`
positively: for a $`C^1` $`J`-holomorphic disc with values in the target of a chart $`e` adapted to
$`u_0`, write $`u_0(\{a \mid (a, 0) \in \operatorname{source}(e)\})` for the piece of $`u_0`
flattened by $`e`. If the preimage of this piece under the disc is compact, the zero charge
({name}`ContinuousMap.zeroCharge`) of the disc, counting its intersections with this piece with
their topological multiplicities, is positive as soon as the disc meets this piece.

* *Adapted coordinates with a complex normal coordinate.* In dimension four the normal space of
  $`u_0` is a complex line, so the coordinates adapted to $`u_0` of
  {name}`TauCeti.exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le` can be taken with values in
  $`\mathbb{C} \times \mathbb{C}`, and shrunk so that the structure read in them differs from $`i`
  by at most a constant times the normal coordinate on their whole source
  ({forward}`TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`). In such a
  chart $`e`, the disc $`u_0` is the zero section: a point $`x` of the target of $`e` lies on the
  piece $`u_0(\{a \mid (a, 0) \in \operatorname{source}(e)\})` of $`u_0` flattened by $`e` exactly
  when its normal coordinate $`(e^{-1}(x))_2` vanishes
  ({name}`OpenPartialHomeomorph.isImage_of_coe_eq_normalExtension`). Other parts of $`u_0` passing
  through the target of $`e` need not have vanishing normal coordinate.
* *Positivity.* For a $`C^1` $`J`-holomorphic disc $`u` in the target of such a chart, the normal
  coordinate $`b = (e^{-1} \circ u)_2` satisfies the Cauchy–Riemann inequality
  $`\|\partial_s b + i \partial_t b\| \le C \|\partial_t(e^{-1} \circ u)\| \|b\|`
  ({name}`TauCeti.norm_fderiv_snd_add_I_smul_le`). By the similarity principle $`b` is, near each of
  its zeros, a nonvanishing continuous function times a holomorphic function, so each zero of $`b`
  that is isolated has positive local index, and the zeros of $`b` are isolated when they form a
  compact set. So the zero charge of such a disc for the normal coordinate is positive when the
  normal coordinate vanishes somewhere ({forward}`TauCeti.zeroCharge_pos_of_cauchyRiemann`, from
  {name}`ContinuousMap.zeroCharge_pos_of_norm_le`).
* *Local intersection numbers in any oriented normal coordinate.* Intersections are usually counted
  through a normal coordinate that is not the one of an adapted chart, such as the coordinate of a
  tube around $`u_0` in a frame of its normal bundle. Let $`\nu : V \to \mathbb{C}` vanish on $`u_0`
  near $`a_0` and be strictly differentiable at $`u_0 a_0` with derivative $`L` orienting the normal
  directions like $`J`: $`\operatorname{Im}(\operatorname{conj}(L(n), L, J(n))) > 0` for some $`n`
  (necessarily off the tangent line of $`u_0`). In an adapted chart $`e`, $`\nu \circ e` vanishes on
  the zero section, so $`\nu \circ u = L W b + o(\|b\|)` for the normal frame $`W` of the chart
  ({name}`HasStrictFDerivAt.isLittleO_sub_apply_inr`), and $`L W` is a real-linear map of
  $`\mathbb{C}` of positive determinant ({name}`TauCeti.det_comp_pos_of_im_conj_mul_pos`, from the
  oriented-area identity {name}`LinearMap.im_conj_apply_mul_apply_I_mul`). So $`\nu \circ u` has, at
  an intersection point, the local index of $`b`
  ({name}`TauCeti.HomologicalOrientation.localIndex_eq_sign_det_mul_of_isLittleO`), which is
  positive unless $`\nu \circ u` vanishes identically there
  ({name}`TauCeti.HomologicalOrientation.localIndex_pos_of_isLittleO_of_norm_le`,
  {forward}`TauCeti.localIndex_pos_of_cauchyRiemann`). In particular the intersection point is
  isolated.

The disc $`u` may be tangent to $`u_0` or singular at an intersection: such intersections are not
excluded. The second disc is only required to be of class $`C^1`.

## Main results

* {forward}`TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`: in dimension
  four, coordinates adapted to an immersed $`J`-holomorphic disc with a complex normal coordinate
  and the normal control on their whole source.
* {forward}`TauCeti.exists_norm_fderiv_snd_symm_comp_add_I_smul_le`: in such a chart, the normal
  coordinate of a $`J`-holomorphic map satisfies a Cauchy–Riemann inequality.
* {forward}`TauCeti.zeroCharge_pos_of_cauchyRiemann`: positivity of the zero charge, for the normal
  coordinate of such a chart, of a $`J`-holomorphic disc meeting the zero section.
* {forward}`TauCeti.localIndex_pos_of_cauchyRiemann`: the local intersection number of two
  $`J`-holomorphic discs, measured by any oriented normal coordinate of the first, is positive
  unless $`\nu \circ u` vanishes identically near the intersection point.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.4 (adapted coordinates and the similarity
  principle) and Appendix E.2 (positivity of intersections).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6 (charges of discs).
-/

public noncomputable section

open Set Filter Complex Metric Module TopologicalSpace Topology
open scoped Topology ContDiff Complex.UnitDisc ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

/-! ### Adapted coordinates with a complex normal coordinate -/

/-- *Adapted coordinates in dimension four* (McDuff–Salamon, Lemma 2.4.2). Let {lean}`V` have real
dimension four, let {lean}`u₀` be a {lean}`J`-holomorphic disc of class $`C^{\mathcal{l}}`,
$`2 \le \mathcal{l}`, on an open $`U \ni a_0`, immersed at {lean}`a₀`, and let {lean}`J` be an
almost complex structure of class $`C^{\mathcal{l}}` on an open $`\Omega \supseteq u_0 (U)`. Then
there are coordinates $`e : \mathbb{C} \times \mathbb{C} \to V` adapted to {lean}`u₀`, the adapted
extension $`(a, w) \mapsto u_0 a + \Theta_a w` of some continuous real-linear map
$`W : \mathbb{C} \to V`, complex-linear at {lean}`a₀` and spanning with $`du_0(a_0)` all of
{lean}`V`, defined near $`(a_0, 0)`, of class $`C^{\mathcal{l}}` with $`C^{\mathcal{l}}` inverse,
in which the structure read in the chart differs from multiplication by $`i` by at most a constant
times the normal coordinate on the whole source. -/
theorem exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le (hV : finrank ℝ V = 4)
    {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) :
    ∃ (W : ℂ →L[ℝ] V) (e : OpenPartialHomeomorph (ℂ × ℂ) V),
      (∀ w, J (u₀ a₀) (W w) = W (I • w)) ∧ Function.Bijective ((fderiv ℝ u₀ a₀).coprod W) ∧
      ⇑e = holomorphicNormalExtension J u₀ W ∧ (a₀, 0) ∈ e.source ∧ e.source ⊆ U ×ˢ univ ∧
      e.target ⊆ Ω ∧ ContDiffOn ℝ ℓ e e.source ∧ ContDiffOn ℝ ℓ e.symm e.target ∧
      ∃ C : ℝ, ∀ p ∈ e.source,
        ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖ := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have := FiniteDimensional.completeSpace ℝ V
  -- A complex normal frame `ℂⁿ → V`; in dimension four, `n = 1`.
  obtain ⟨n, W, hW, hbij⟩ := exists_euclideanSpace_bijective_coprod
    (ContinuousLinearMap.ext fun v ↦ by simpa using hsq a₀ ha₀ v) (hCR a₀ ha₀) hdu₀
  have hn : n = 1 := by
    have h := (LinearEquiv.ofBijective
      ((fderiv ℝ u₀ a₀).coprod W : ℂ × EuclideanSpace ℂ (Fin n) →ₗ[ℝ] V) hbij).finrank_eq
    rw [finrank_prod, Complex.finrank_real_complex, finrank_real_of_complex,
      finrank_euclideanSpace_fin, hV] at h
    omega
  subst hn
  -- Read the frame on `ℂ` through the unitary identification of `ℂ` with `ℂ¹`.
  set T := (OrthonormalBasis.singleton (Fin 1) ℂ).repr.toContinuousLinearEquiv
  set W' : ℂ →L[ℝ] V := W.comp ((T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1)).restrictScalars ℝ)
  have hW' (w : ℂ) : J (u₀ a₀) (W' w) = W' (I • w) := by
    simp only [W', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', hW]
    exact congrArg W (map_smul (T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1)) I w).symm
  have hbij' : Function.Bijective ((fderiv ℝ u₀ a₀).coprod W') :=
    hbij.comp (Function.bijective_id.prodMap T.bijective)
  obtain ⟨e, he, h₀, hsU, htΩ, hc, hcs, -, C, hC⟩ :=
    exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq hCR hW'
      hbij'
  -- Shrink the chart to an open set on which the normal control holds.
  obtain ⟨t, htC, ht, h₀t⟩ := _root_.eventually_nhds_iff.1 hC
  have hst : (e.restrOpen t ht).source = e.source ∩ t := e.restrOpen_source t ht
  have htt : (e.restrOpen t ht).target ⊆ e.target := by
    rw [e.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    exact inter_subset_left
  refine ⟨W', e.restrOpen t ht, hW', hbij', by rw [e.coe_restrOpen ht, he], hst ▸ ⟨h₀, h₀t⟩,
    hst ▸ inter_subset_left.trans hsU, htt.trans htΩ, ?_, ?_, C, fun p hp ↦ ?_⟩
  · rw [e.coe_restrOpen ht, hst]
    exact hc.mono inter_subset_left
  · rw [e.coe_restrOpen_symm ht]
    exact hcs.mono htt
  · rw [hst] at hp
    rw [OpenPartialHomeomorph.pullbackEnd_def, e.coe_restrOpen ht, e.coe_restrOpen_symm ht,
      ← OpenPartialHomeomorph.pullbackEnd_def]
    exact htC p hp.2

/-! ### The normal coordinate of a pseudoholomorphic map -/

/-- *The normal coordinate of a pseudoholomorphic map satisfies a Cauchy–Riemann inequality.* Let
{lean}`e` be a chart $`\mathbb{C} \times \mathbb{C} \to V`, of class $`C^1` with $`C^1` inverse, in
which the structure {lean}`J` read in the chart differs from multiplication by $`i` by at most
{lean}`C` times the normal coordinate, such as the adapted coordinates of
{name}`TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`. For a
{lean}`J`-holomorphic map {lean}`u` of class $`C^1` on an open set {lean}`Ω`, with values in the
target of {lean}`e`, the normal coordinate $`b = (e^{-1} \circ u)_2` satisfies
$`\|\partial_s b + i \partial_t b\| \le M \|b\|` on {lean}`Ω` for a function $`M` bounded above near
every point of {lean}`Ω`. -/
theorem exists_norm_fderiv_snd_symm_comp_add_I_smul_le {e : OpenPartialHomeomorph (ℂ × ℂ) V}
    {C : ℝ} (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    (hC : ∀ p ∈ e.source,
      ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → V} (hu : ContDiffOn ℝ 1 u Ω) (hut : MapsTo u Ω e.target)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ∃ M : ℂ → ℝ, (∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K) ∧
      ∀ z ∈ Ω, ‖fderiv ℝ (fun w ↦ (e.symm (u w)).2) z 1 +
        I • fderiv ℝ (fun w ↦ (e.symm (u w)).2) z I‖ ≤ M z * ‖(e.symm (u z)).2‖ := by
  -- The map read in the chart, and the Cauchy–Riemann equation it solves there.
  set v : ℂ → ℂ × ℂ := fun w ↦ e.symm (u w)
  have hvC : ContDiffOn ℝ 1 v Ω := hes.comp hu hut
  have hCRv (w) (hw : w ∈ Ω) : fderiv ℝ v w 1 + e.pullbackEnd J (v w) (fderiv ℝ v w I) = 0 :=
    e.fderiv_symm_comp_add_pullbackEnd_eq_zero (hut hw)
      ((hu.differentiableOn one_ne_zero w hw).differentiableAt (hΩ.mem_nhds hw))
      ((he.differentiableOn one_ne_zero).differentiableAt
        (e.open_source.mem_nhds (e.map_target (hut hw))))
      ((hes.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds (hut hw)))
      (hCR w hw)
  -- Its normal component satisfies a Cauchy–Riemann inequality, with a continuous coefficient.
  obtain ⟨hM, hle⟩ := norm_fderiv_snd_add_I_smul_le_of_contDiffOn hΩ
    (A := fun w ↦ e.pullbackEnd J (v w)) hvC hCRv fun w hw ↦ hC _ (e.map_target (hut hw))
  exact ⟨_, hM, hle⟩

/-! ### Positivity of the zero charge -/

/-- *Positivity of intersections with an immersed pseudoholomorphic disc.* Let {lean}`e` be a chart
$`\mathbb{C} \times \mathbb{C} \to V`, of class $`C^1` with $`C^1` inverse, in which the structure
{lean}`J` read in the chart differs from multiplication by $`i` by at most {lean}`C` times the
normal coordinate, such as the adapted coordinates of
{name}`TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`. Let {lean}`u` be a
{lean}`J`-holomorphic map of class $`C^1` on the unit disc with values in the target of {lean}`e`,
and let {lean}`σ` be a continuous disc in a space {lean}`Y` and $`f : Y \to \mathbb{C}` continuous
with $`f \circ \sigma` the normal coordinate {lean}`fun z => (e.symm (u z)).2` of {lean}`u`. If
$`\sigma^{-1}(f^{-1}(0))` is compact and nonempty, the zero charge of {lean}`σ` is positive. When
{lean}`e` is adapted to a disc $`u_0`, the zeros of $`f \circ \sigma` are the intersections of
{lean}`u` with the piece $`u_0(\{a \mid (a, 0) \in \operatorname{source}(e)\})` of $`u_0` flattened
by {lean}`e`, and the charge counts them with multiplicity. -/
theorem zeroCharge_pos_of_cauchyRiemann {e : OpenPartialHomeomorph (ℂ × ℂ) V} {C : ℝ}
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    (hC : ∀ p ∈ e.source,
      ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖)
    {u : ℂ → V} (hu : ContDiffOn ℝ 1 u (ball 0 1)) (hut : MapsTo u (ball 0 1) e.target)
    (hCR : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    {Y : Type*} [TopologicalSpace Y] {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (hf : ∀ z : 𝔻, f (σ z) = (e.symm (u z)).2) (h : IsCompact (σ ⁻¹' (f ⁻¹' {0})))
    (hZ : ∃ z, f (σ z) = 0) : 0 < f.zeroCharge σ := by
  obtain ⟨M, hM, hle⟩ :=
    exists_norm_fderiv_snd_symm_comp_add_I_smul_le he hes hC isOpen_ball hu hut hCR
  exact ContinuousMap.zeroCharge_pos_of_norm_le h (b := fun w ↦ (e.symm (u w)).2)
    (fun z ↦ (hf z).symm) (hes.comp hu hut).snd hM hle hZ

/-! ### Positivity of local intersection numbers -/

/-- *Positivity of the local intersection number of two pseudoholomorphic discs.* Let {lean}`V` have
real dimension four, let {lean}`u₀` be a {lean}`J`-holomorphic disc of class $`C^{\mathcal{l}}`,
$`2 \le \mathcal{l}`, on an open $`U \ni a_0`, immersed at {lean}`a₀`, with {lean}`J` of class
$`C^{\mathcal{l}}` on an open $`\Omega \supseteq u_0 (U)`, and let {lean}`u` be a
{lean}`J`-holomorphic map of class $`C^1` on an open $`D \ni z_0` with {lean}`u z₀ = u₀ a₀`. Let
$`\nu : V \to \mathbb{C}` be an oriented normal coordinate of {lean}`u₀` at {lean}`u₀ a₀`: it
vanishes on {lean}`u₀` near {lean}`a₀`, it is strictly differentiable at {lean}`u₀ a₀` with
derivative {lean}`L`, and {lean}`L` carries {lean}`n` and {lean}`J n` to a positive basis of
$`\mathbb{C}`, $`\operatorname{Im}(\operatorname{conj}(L(n), L, J(n))) > 0`, for some vector
{lean}`n` (necessarily not tangent to {lean}`u₀` at {lean}`a₀`, since {lean}`L` vanishes on that
tangent line). If {lean}`f` agrees with $`\nu \circ u` near {lean}`z₀` and does not vanish
identically near {lean}`z₀`, the local index of {lean}`f` at {lean}`z₀` is positive, for the same
orientation {lean}`o` of $`\mathbb{C}` on source and target. In particular {lean}`z₀` is an isolated
zero of {lean}`f`. -/
theorem localIndex_pos_of_cauchyRiemann (hV : finrank ℝ V = 4)
    (o : HomologicalOrientation ℂ ℂ 2) {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) {D : Set ℂ} {u : ℂ → V} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hu : ContDiffOn ℝ 1 u D) (hCR : ∀ z ∈ D, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (huz₀ : u z₀ = u₀ a₀) {ν : V → ℂ} {L : V →L[ℝ] ℂ} (hν : HasStrictFDerivAt ν L (u₀ a₀))
    (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0) {n : V}
    (hLn : 0 < (conj (L n) * L (J (u₀ a₀) n)).im) {f : C(ℂ, ℂ)}
    (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    0 < o.localIndex o f z₀ := by
  obtain ⟨W, e, hWJ, hbij, he, h₀, -, -, hc, hcs, C, hC⟩ :=
    exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le hV hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq
      hCR₀ hdu₀
  have hℓ₁ : (1 : ℕ∞ω) ≤ ℓ := le_trans (by norm_num) hℓ
  have hℓ₀ : ℓ ≠ 0 := by rintro rfl; simp at hℓ₁
  have hΘ := holomorphicNormalFrame_eq_self (hsq a₀ ha₀) hWJ
  have he₀ : e (a₀, 0) = u₀ a₀ := by rw [he, holomorphicNormalExtension_zero]
  -- The chart has strict derivative `Du.coprod W` at `(a₀, 0)`, with `Du = du₀(a₀)`.
  have hDu : HasFDerivAt u₀ (fderiv ℝ u₀ a₀) a₀ :=
    ((hu₀.differentiableOn hℓ₀ a₀ ha₀).differentiableAt
      (hU.mem_nhds ha₀)).hasFDerivAt
  have heS : HasStrictFDerivAt e ((fderiv ℝ u₀ a₀).coprod W) (a₀, 0) := by
    have hd := hasFDerivAt_holomorphicNormalExtension_zero hDu
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hu₀Ω ha₀))) W
    rw [hΘ, ← he] at hd
    exact (hc.contDiffAt (e.open_source.mem_nhds h₀)).hasStrictFDerivAt hd hℓ₀
  -- Read in the chart, `ν` vanishes on the zero section, so `ν ∘ u = L W b + o(b)` for the normal
  -- coordinate `b = (e.symm ∘ u).2` of `u`.
  have hg₀ : ∀ᶠ a in 𝓝 a₀, (ν ∘ e) (a, 0) = 0 := hν₀.mono fun a ha ↦ by
    rwa [Function.comp_apply, he, holomorphicNormalExtension_zero]
  have hut : u z₀ ∈ e.target := huz₀ ▸ he₀ ▸ e.map_source h₀
  have hucont : ContinuousAt u z₀ := hu.continuousOn.continuousAt (hD.mem_nhds hz₀)
  have hev : ∀ᶠ z in 𝓝 z₀, u z ∈ e.target := hucont.preimage_mem_nhds (e.open_target.mem_nhds hut)
  have hb₀ : e.symm (u z₀) = (a₀, 0) := by rw [huz₀, ← he₀, e.left_inv h₀]
  have hfo : (fun z ↦ f z - (L.comp W) (e.symm (u z)).2) =o[𝓝 z₀] fun z ↦ (e.symm (u z)).2 := by
    refine ((((he₀ ▸ hν).comp (a₀, 0) heS).isLittleO_sub_apply_inr hg₀).comp_tendsto
      (hb₀ ▸ (e.continuousAt_symm hut).tendsto.comp hucont)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hf, hev] with z hfz hz
    simp [hfz, e.right_inv hz]
  -- The normal coordinate solves a Cauchy–Riemann inequality on a disc about `z₀`.
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.1 (inter_mem (hD.mem_nhds hz₀) hev)
  have hmaps : MapsTo u (ball z₀ r) e.target := fun z hz ↦ (hrD hz).2
  have hur : ContDiffOn ℝ 1 u (ball z₀ r) := hu.mono fun z hz ↦ (hrD hz).1
  obtain ⟨M, hM, hle⟩ := exists_norm_fderiv_snd_symm_comp_add_I_smul_le (hc.of_le hℓ₁)
    (hcs.of_le hℓ₁) hC isOpen_ball hur hmaps fun z hz ↦ hCR z (hrD hz).1
  -- `L ∘ W` preserves orientation: `L` vanishes on the tangent line of `u₀`.
  have hL : L.comp (fderiv ℝ u₀ a₀) = 0 :=
    (hν.hasFDerivAt.comp a₀ hDu).unique
      ((hasFDerivAt_const (0 : ℂ) a₀).congr_of_eventuallyEq
        (hν₀.mono fun a ha ↦ by rwa [Function.comp_apply]))
  have hJW := coprod_holomorphicNormalFrame_apply_I_smul (W := W) (hsq a₀ ha₀) (hCR₀ a₀ ha₀)
  have hA : 0 < (L.comp W).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
    exact det_comp_pos_of_im_conj_mul_pos (Du := (fderiv ℝ u₀ a₀ : ℂ →ₗ[ℝ] V))
      (fun v ↦ by simpa using hbij.2 v) (fun p ↦ by simpa [hΘ] using hJW p)
      (by simpa using congr_arg ContinuousLinearMap.toLinearMap hL) hLn
  exact o.localIndex_pos_of_isLittleO_of_norm_le (b := fun z ↦ (e.symm (u z)).2)
    isOpen_ball ((hcs.of_le hℓ₁).comp hur hmaps).snd hM hle (mem_ball_self hr) (by rw [hb₀]) hA hfo
    hne

end TauCeti
