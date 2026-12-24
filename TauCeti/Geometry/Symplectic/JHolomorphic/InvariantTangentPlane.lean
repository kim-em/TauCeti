/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.Splitting.RangeComplement
import scripts.DocRoles

set_option doc.verso true

/-!
# Surfaces with $`J`-invariant tangent planes are images of $`J`-holomorphic curves

Let $`J` be a field of endomorphisms of a real normed space $`E` with $`J^2 = -1`, for instance an
almost complex structure read in a chart, and let $`\varphi : \mathbb{C} \to E` be an immersion near
$`c` whose tangent planes are $`J`-invariant: $`J(\varphi(z))` maps the range of $`d\varphi_z` into
itself. This file shows that, near $`c`, the surface $`\varphi` is the image of a $`J`-holomorphic
curve: there is a chart $`e` of $`\mathbb{C}` at $`c` such that $`u = \varphi \circ e^{-1}` is an
immersion solving the Cauchy–Riemann equation

$`du_w(i v) = J(u(w))(du_w(v))`

({forward}`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`). For a natural number $`k`,
it needs $`\varphi` of class $`C^{k+2}` at $`c` and $`J` of class $`C^{k+1}` at $`\varphi c`, and
then $`e`, $`e^{-1}` and $`u` are $`C^{k+1}`. If $`\varphi` and $`J` are smooth near $`c` and
$`\varphi c`, then $`e`, $`e^{-1}` and $`u` are smooth
({forward}`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`).

This is the step of the local regularity of pseudoholomorphic curves that turns a surface with
$`J`-complex tangent planes into a $`J`-holomorphic parametrization, as in the reconstruction of a
pseudoholomorphic curve from its tangent data in Taubes's analysis of the large-parameter limits of
the Seiberg–Witten equations.

*The induced structure.* Since the tangent planes are $`J`-invariant and $`d\varphi_z` is injective,
there is a unique endomorphism $`j(z)` of the parameter space with
$`d\varphi_z \circ j(z) = J(\varphi(z)) \circ d\varphi_z`, and $`j z \circ j z = -1`. With a
continuous left inverse $`P` of $`d\varphi_c`, it is
$`j(z) = (P \circ d\varphi_z)^{-1} \circ P \circ J(\varphi(z)) \circ d\varphi_z` near $`c`, built
from the left inverse {name}`ContinuousLinearMap.leftInverseAlong` of $`d\varphi_z` along $`\ker P`.
So it is as regular as $`d\varphi` and $`J \circ \varphi`
({forward}`TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`).

*The isothermal chart.* The planar field $`j` has an isothermal chart $`e` at $`c`, in which it is
multiplication by $`i`, of class $`C^{k+1}` with $`C^{k+1}` inverse when $`j` is
({name}`TauCeti.Beltrami.exists_isothermal_chart_finite_order`), and smooth with smooth inverse when
$`j` is smooth ({name}`TauCeti.Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field`). Writing
$`v = de_z v'`, the chain rule $`d\varphi_z = du_{e(z)} \circ de_z` gives
$`du(i v) = du(de_z(j(z)(v'))) = d\varphi_z(j(z)(v')) = J(\varphi(z))(d\varphi_z(v')) = J(u(e(z)))(du(v))`.

## Main results

* {forward}`TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`: the structure induced on the
  parameter space of an immersion with $`J`-invariant tangent planes.
* {forward}`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`: a $`C^{k+2}` immersion
  with $`J`-invariant tangent planes, for $`J` of class $`C^{k+1}`, is, near each point, a
  $`C^{k+1}` reparametrization of a $`C^{k+1}` $`J`-holomorphic immersion.
* {forward}`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`: the
  same with smooth reparametrization and smooth $`J`-holomorphic immersion, when $`\varphi` and $`J`
  are smooth.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E}

/-- *The structure induced on a surface with {lean}`J`-invariant tangent planes.* Let {lean}`φ` be
of class $`C^n` near {lean}`c` with injective derivative at {lean}`c`, and let {lean}`J` be of class
$`C^m` along {lean}`φ`, with $`m + 1 \le n` and $`J (\varphi z)^2 = -1` near {lean}`c`. If
$`J(\varphi(z))` maps the range of $`d\varphi_z` into itself for $`z` near {lean}`c`, then there is
a field $`j` of endomorphisms of the parameter space with
$`d\varphi_z \circ j(z) = J(\varphi(z)) \circ d\varphi_z` and $`j z \circ j z = -1`, of class $`C^m`
near {lean}`c`; near {lean}`c` the derivative of {lean}`φ` stays injective. -/
theorem exists_contDiffAt_fderiv_apply_eq_apply_fderiv {φ : U → E} {c : U} {m n : WithTop ℕ∞}
    (hφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ n φ z) (hJ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m J (φ z))
    (hmn : m + 1 ≤ n) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : U →ₗ[ℝ] E)) :
    ∃ j : U → U →L[ℝ] U, ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m j z ∧
      Function.Injective (fderiv ℝ φ z) ∧
      (∀ v, fderiv ℝ φ z (j z v) = J (φ z) (fderiv ℝ φ z v)) ∧ ∀ v, j z (j z v) = -v := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hinj
  have hdφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m (fderiv ℝ φ) z :=
    hφ.mono fun z hz ↦ hz.fderiv_right hmn
  -- `P ∘ dφ_z` is the identity at `c`, hence invertible near `c`.
  have hPc : (P ∘L fderiv ℝ φ c).IsInvertible := by
    rw [show P ∘L fderiv ℝ φ c = .id ℝ U from ContinuousLinearMap.ext hP]
    exact ⟨ContinuousLinearEquiv.refl ℝ U, rfl⟩
  have hunit : ∀ᶠ z in 𝓝 c, (P ∘L fderiv ℝ φ z).IsInvertible :=
    (continuousAt_const.clm_comp hdφ.self_of_nhds.continuousAt).eventually hPc.eventually_nhds
  refine ⟨fun z ↦ (fderiv ℝ φ z).leftInverseAlong P ∘L J (φ z) ∘L fderiv ℝ φ z, ?_⟩
  filter_upwards [hφ, hJ, hJJ, hinv, hunit, hdφ] with z hφz hJz hJJz hinvz hu hdφz
  -- `(P ∘ dφ_z)⁻¹ ∘ P` is a left inverse of `dφ_z`.
  have hleft : Function.LeftInverse ((fderiv ℝ φ z).leftInverseAlong P) (fderiv ℝ φ z) :=
    ContinuousLinearMap.leftInverseAlong_apply_self hu
  have hj (v : U) :
      fderiv ℝ φ z ((fderiv ℝ φ z).leftInverseAlong P (J (φ z) (fderiv ℝ φ z v))) =
        J (φ z) (fderiv ℝ φ z v) := by
    obtain ⟨w, hw⟩ := hinvz v
    rw [ContinuousLinearMap.coe_coe] at hw
    rw [← hw, hleft w]
  refine ⟨?_, hleft.injective, fun v ↦ hj v, fun v ↦ hleft.injective ?_⟩
  · exact (hdφz.leftInverseAlong contDiffAt_const hu).clm_comp
      ((hJz.comp z (hφz.of_le (le_self_add.trans hmn))).clm_comp hdφz)
  · simp only [ContinuousLinearMap.comp_apply, map_neg]
    rw [hj, hj, hJJz]

/-- If {lean}`e` is an isothermal chart at $`e^{-1} w` for a structure {lean}`j` that $`d\varphi`
carries to {lean}`J`, then $`\varphi \circ e^{-1}` solves the Cauchy–Riemann equation at {lean}`w`,
and it is an immersion there when {lean}`φ` is one at $`e^{-1} w`. -/
private theorem fderiv_comp_symm_I_mul_of_fderiv_apply_eq {e : OpenPartialHomeomorph ℂ ℂ}
    {φ : ℂ → E} {j : ℂ → ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ∈ e.target)
    (hφ : DifferentiableAt ℝ φ (e.symm w)) (he : DifferentiableAt ℝ e (e.symm w))
    (hes : DifferentiableAt ℝ e.symm w) (hinj : Function.Injective (fderiv ℝ φ (e.symm w)))
    (hφj : ∀ v, fderiv ℝ φ (e.symm w) (j (e.symm w) v) =
      J (φ (e.symm w)) (fderiv ℝ φ (e.symm w) v))
    (hej : ∀ v, fderiv ℝ e (e.symm w) (j (e.symm w) v) = I * fderiv ℝ e (e.symm w) v) :
    Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
      ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  have hz : e.symm w ∈ e.source := e.map_target hw
  have hew : e (e.symm w) = w := e.right_inv hw
  have hu : DifferentiableAt ℝ (φ ∘ e.symm) (e (e.symm w)) := by rw [hew]; exact hφ.comp w hes
  -- The chain rule for `φ = (φ ∘ e⁻¹) ∘ e` near `e⁻¹ w`.
  have hchain (v : ℂ) : fderiv ℝ φ (e.symm w) v =
      fderiv ℝ (φ ∘ e.symm) w (fderiv ℝ e (e.symm w) v) := by
    have hloc : φ =ᶠ[𝓝 (e.symm w)] (φ ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hz] with y hy
      simp [e.left_inv hy]
    rw [hloc.fderiv_eq, fderiv_comp _ hu he, hew, ContinuousLinearMap.comp_apply]
  -- `de` is onto, with right inverse `de⁻¹`.
  have hsurj := e.fderiv_apply_fderiv_symm_apply hw he hes
  refine ⟨fun v v' h ↦ ?_, fun v ↦ ?_⟩
  · rw [← hsurj v, ← hsurj v', ← hchain, ← hchain] at h
    rw [← hsurj v, ← hsurj v', hinj h]
  · rw [← hsurj v, ← hej, ← hchain, hφj, hchain]

/-- The assembly of the two main results: a $`C^{k+1}` isothermal chart of the induced structure,
cut down into {lean}`s` and to where the induced structure is defined, reparametrizes {lean}`φ` as
an immersion solving the Cauchy–Riemann equation. -/
private theorem exists_openPartialHomeomorph_of_fderiv_apply_eq (k : ℕ) {φ : ℂ → E} {c : ℂ}
    {j : ℂ → ℂ →L[ℝ] ℂ} (hjc : ContDiffAt ℝ (k + 1 : ℕ) j c)
    (hj : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ (k + 1 : ℕ) φ z ∧ Function.Injective (fderiv ℝ φ z) ∧
      (∀ v, fderiv ℝ φ z (j z v) = J (φ z) (fderiv ℝ φ z v)) ∧ ∀ v, j z (j z v) = -v)
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ (k + 1 : ℕ) e e.source ∧ ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target ∧
      (∀ z ∈ e.source, ∀ v, fderiv ℝ e z (j z v) = I * fderiv ℝ e z v) ∧
      ContDiffOn ℝ (k + 1 : ℕ) (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨e₀, hc, -, he₀, hinv₀, hlin₀⟩ :=
    Beltrami.exists_isothermal_chart_finite_order k hjc (hj.mono fun z hz ↦ hz.2.2.2)
  obtain ⟨t, hts, ht, hct⟩ := mem_nhds_iff.1 (inter_mem hs hj)
  -- The restriction of `e₀` to `t`: the same map, on the smaller source.
  obtain ⟨e, hsrc, hcoe⟩ : ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = e₀.source ∩ t ∧ ⇑e = e₀ :=
    ⟨e₀.restrOpen t ht, e₀.restrOpen_source t ht, e₀.coe_restrOpen ht⟩
  have he : ContDiffOn ℝ (k + 1 : ℕ) e e.source := by
    rw [hcoe, hsrc]
    exact he₀.mono inter_subset_left
  have hinv (z : ℂ) (hz : z ∈ e.source) : (fderiv ℝ e z).IsInvertible := by
    rw [hsrc] at hz
    rw [hcoe]
    exact hinv₀ z hz.1
  have hlin (z : ℂ) (hz : z ∈ e.source) (v : ℂ) : fderiv ℝ e z (j z v) = I * fderiv ℝ e z v := by
    rw [hsrc] at hz
    rw [hcoe]
    exact hlin₀ z hz.1 v
  have hes : ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target :=
    e.contDiffOn_symm_of_isInvertible_fderiv he hinv
  -- Points of the source of `e` lie in `t`, inside `s` and where `φ` is good.
  have ht' (z : ℂ) (hz : z ∈ e.source) : z ∈ t := by
    rw [hsrc] at hz
    exact hz.2
  have hcs : c ∈ e.source := by
    rw [hsrc]
    exact ⟨hc, hct⟩
  refine ⟨e, hcs, fun z hz ↦ (hts (ht' z hz)).1, he, hes, hlin, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨-, hφ, -⟩ := hts (ht' _ (e.map_target hw))
    exact (hφ.comp w (hes.contDiffAt (e.open_target.mem_nhds hw))).contDiffWithinAt
  · obtain ⟨-, hφ, hinj, hφj, -⟩ := hts (ht' _ (e.map_target hw))
    exact fderiv_comp_symm_I_mul_of_fderiv_apply_eq hw (hφ.differentiableAt (by simp))
      ((he.contDiffAt (e.open_source.mem_nhds (e.map_target hw))).differentiableAt (by simp))
      ((hes.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)) hinj hφj
      (hlin _ (e.map_target hw))

/-- *A surface with {lean}`J`-invariant tangent planes is the image of a {lean}`J`-holomorphic
curve.* Let {lean}`k` be a natural number, let $`\varphi : \mathbb{C} \to E` be of class $`C^{k+2}`
at {lean}`c` with injective derivative there, and let {lean}`J` be a field of endomorphisms of
{lean}`E`, of class $`C^{k+1}` at {lean}`φ c`, with $`J (\varphi z)^2 = -1` near {lean}`c`. If, for
$`z` near {lean}`c`, $`J(\varphi(z))` maps the tangent plane $`\operatorname{range} d\varphi_z` into
itself, then for every neighbourhood {lean}`s` of {lean}`c` there is a $`C^{k+1}` chart $`e` of
$`\mathbb{C}` with $`C^{k+1}` inverse, defined at {lean}`c` and on a subset of {lean}`s`, such that
$`u = \varphi \circ e^{-1}` is a $`C^{k+1}` immersion solving the Cauchy–Riemann equation
$`du_w(i v) = J(u(w))(du_w(v))` on the target of $`e`. -/
theorem exists_openPartialHomeomorph_fderiv_comp_symm_I_mul (k : ℕ) {φ : ℂ → E} {c : ℂ}
    (hφ : ContDiffAt ℝ (k + 2 : ℕ) φ c) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJ : ContDiffAt ℝ (k + 1 : ℕ) J (φ c)) (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ (k + 1 : ℕ) e e.source ∧ ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target ∧
      ContDiffOn ℝ (k + 1 : ℕ) (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  have hφ' : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ (k + 2 : ℕ) φ z :=
    hφ.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _))
  obtain ⟨j, hj⟩ := exists_contDiffAt_fderiv_apply_eq_apply_fderiv hφ'
    (hφ.continuousAt.tendsto.eventually (hJ.eventually (by simp)))
    (by exact_mod_cast (show k + 1 + 1 ≤ k + 2 by omega)) hinj hJJ hinv
  obtain ⟨e, hc, hs, he, hes, -, hu, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq k
    hj.self_of_nhds.1
    ((hφ'.and hj).mono fun z hz ↦ ⟨hz.1.of_le (by exact_mod_cast Nat.le_succ _), hz.2.2⟩) hs
  exact ⟨e, hc, hs, he, hes, hu, hCR⟩

/-- *A smooth surface with {lean}`J`-invariant tangent planes is the image of a smooth
{lean}`J`-holomorphic curve.* Let $`\varphi : \mathbb{C} \to E` be smooth near {lean}`c` with
injective derivative at {lean}`c`, and let {lean}`J` be a field of endomorphisms of {lean}`E`,
smooth along {lean}`φ` near {lean}`c`, with $`J (\varphi z)^2 = -1` near {lean}`c`. If, for $`z`
near {lean}`c`, $`J(\varphi(z))` maps the tangent plane $`\operatorname{range} d\varphi_z` into
itself, then for every neighbourhood {lean}`s` of {lean}`c` there is a smooth chart $`e` of
$`\mathbb{C}` with smooth inverse, defined at {lean}`c` and on a subset of {lean}`s`, such that
$`u = \varphi \circ e^{-1}` is a smooth immersion solving the Cauchy–Riemann equation
$`du_w(i v) = J(u(w))(du_w(v))` on the target of $`e`. -/
theorem exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty {φ : ℂ → E}
    {c : ℂ} (hφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ φ z) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ J (φ z)) (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨j, hj⟩ := exists_contDiffAt_fderiv_apply_eq_apply_fderiv hφ hJ (by simp) hinj hJJ hinv
  -- Cut the chart down to where `φ` and `j` are smooth, so that the chart is smooth as well.
  obtain ⟨e, hc, hsrc, he, hes, hlin, -, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq 0
    (hj.self_of_nhds.1.of_le (by simp)) ((hφ.and hj).mono fun z hz ↦ ⟨hz.1.of_le (by simp), hz.2.2⟩)
    (inter_mem hs (hφ.and hj))
  have hjs : ContDiffOn ℝ ∞ j e.source := fun z hz ↦ by
    obtain ⟨-, -, hjz, -⟩ := hsrc hz
    exact hjz.contDiffWithinAt
  have hsq (z : ℂ) (hz : z ∈ e.source) (v : ℂ) : j z (j z v) = -v := by
    obtain ⟨-, -, -, -, -, hsqz⟩ := hsrc hz
    exact hsqz v
  obtain ⟨he', hes'⟩ := Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field hjs hsq
    (he.of_le (by simp)) (hes.of_le (by simp)) hlin
  refine ⟨e, hc, fun z hz ↦ (hsrc hz).1, he', hes', fun w hw ↦ ?_, hCR⟩
  obtain ⟨-, hφw, -⟩ := hsrc (e.map_target hw)
  exact (hφw.comp w (hes'.contDiffAt (e.open_target.mem_nhds hw))).contDiffWithinAt

end TauCeti
