/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.NormalForm
public import TauCeti.Analysis.Calculus.Morse.Cerf.Splitting
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Cerf's normal form chart at a birth–death point

Let $`f t : E \to \mathbb{R}` be a one-parameter family of functions on a finite-dimensional real
normed space, and let $`x` be a birth–death point of $`f(t)`
({name (scope := "TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Point")}`TauCeti.IsBirthDeathPoint`)
through which the family passes transversally
({name (scope := "TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Point")}`TauCeti.IsTransverseBirthDeath`).
For a family as smooth as the chart requires, this says, in the equivalent form the chart uses, that
$`x` is a critical point of $`f(t)` whose Hessian has kernel $`\mathbb{R} v`, with

$`D^3(f(t))_x(v, v, v) \cdot \partial_t (d(f(t))_x)(v) \ne 0`.

Cerf's normal form says that near $`(t, x)`, after a change of coordinates of $`\mathbb{R} \times E`
preserving the parameter and a change of the parameter $`s \mapsto \sigma(s)`, the family is the
birth–death model in one variable plus a nondegenerate quadratic form in the others:

$`f(s, e) = y^3 / 3 - \sigma(s) y + c(s) - \sum_{i < \lambda} z_i^2 + \sum_{i \ge \lambda} z_i^2`,
$`(s, y, z) = \Psi (s, e)`,

where $`\lambda` is the Morse index of $`f(t)` at $`x`
({forward}`TauCeti.exists_birthDeathPotential_chart`). The sign of $`\sigma'(t)` is opposite to that
of the product above. Since the model has the two critical points $`(-\sqrt{\sigma}, 0)` and
$`(\sqrt{\sigma}, 0)`, of indices $`\lambda + 1` and $`\lambda`, for $`\sigma > 0` and none for
$`\sigma < 0`, a pair of critical points is born as $`s` increases through $`t` when the product is
negative and dies when it is positive, as
{module -checked}`TauCeti.Analysis.Calculus.Morse.Cerf.Fold` shows by counting critical points. The
transverse coordinates are not halved: $`z_i = x_i / \sqrt{2}` for the coordinates $`x_i` of the
form $`x_1^3 / 3 - \sigma x_1 \mp \Sigma x_j^2 / 2`.

The chart is assembled from two results. The splitting lemma
{name}`TauCeti.exists_normalized_splitting_chart_of_ker_eq_span_singleton` writes the points near
$`x` as $`x + a v + w`, with $`w` in the kernel of a functional $`\mathcal{l}` with
$`\mathcal{l} v = 1`, and gives a chart in which $`f(s, x + a v + w) = g(s, a) \pm \sum z_i^2` for
the reduced family $`g` of one variable, which keeps the data of the birth–death point. Cerf's
normal form of $`g`
({name}`TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add_of_mul_ne_zero`) gives
$`g(s, \varphi(s, y)) = y^3 / 3 - \sigma(s) y + c(s)`, and the chart replaces $`a` by the inverse
$`y` of the change of variable $`(s, y) \mapsto (s, \varphi s y)`, a local diffeomorphism by the
inverse function theorem ({name}`ContDiffOn.exists_openPartialHomeomorph_prodMk`).

## Main results

* {forward}`TauCeti.exists_birthDeathPotential_chart`: Cerf's normal form chart at a birth–death
  point.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS *39* (1970), 5–173, Chapter III.
-/

public section

open Filter Function Module Set
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine coordinates
$`(s, e) \mapsto ((s, \mathcal{l} (e - x)), (e - x) - \mathcal{l} (e - x) \cdot v)` on
$`\mathbb{R} \times E`, adapted to the splitting $`E = \mathbb{R} v \oplus \ker \mathcal{l}` of
{name}`LinearMap.kerProdEquivOfApplyEqOne` at {lean}`x`, with inverse
$`((s, a), w) \mapsto (s, x + a \cdot v + w)`. -/
private theorem exists_homeomorph_kerCoord [FiniteDimensional ℝ E] (x v : E) {ℓ : StrongDual ℝ E}
    (hℓ : ℓ v = 1) :
    ∃ A : (ℝ × E) ≃ₜ (ℝ × ℝ) × ℓ.ker, (∀ p, (A p).1 = (p.1, ℓ (p.2 - x))) ∧
      (∀ z, A.symm z = (z.1.1, x + z.1.2 • v + z.2)) ∧ ContDiff ℝ ω A ∧ ContDiff ℝ ω A.symm := by
  set e := (LinearMap.kerProdEquivOfApplyEqOne (f := (ℓ : E →ₗ[ℝ] ℝ)) hℓ).toContinuousLinearEquiv
  have he (w : ℓ.ker) (a : ℝ) : e (w, a) = a • v + w := by simp [e, add_comm]
  let A : (ℝ × E) ≃ₜ (ℝ × ℝ) × ℓ.ker :=
    { toFun := fun p ↦ ((p.1, (e.symm (p.2 - x)).2), (e.symm (p.2 - x)).1)
      invFun := fun z ↦ (z.1.1, x + e (z.2, z.1.2))
      left_inv := fun p ↦ by
        simp only [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      right_inv := fun z ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨A, fun p ↦ by simp [A, e], fun z ↦ by simp [A, he, add_assoc], ?_, ?_⟩
  · have h : ContDiff ℝ ω fun p : ℝ × E ↦ e.symm (p.2 - x) :=
      e.symm.contDiff.comp (contDiff_snd.sub contDiff_const)
    exact (contDiff_fst.prodMk h.snd).prodMk h.fst
  · exact contDiff_fst.fst.prodMk (contDiff_const.add
      (e.contDiff.comp (contDiff_snd.prodMk contDiff_fst.snd)))

/-- *The splitting chart on $`\mathbb{R} \times E`.* A chart {lean}`ψ` of
$`(\mathbb{R} \times \mathbb{R}) \times \ker \mathcal{l}` preserving $`(s, a)`, in which
{lean}`∀ (s a : ℝ) (w : ℓ.ker), f s (x + a • v + w) = g s a + Q (ψ ((s, a), w)).2`, read through the
affine coordinates of $`\mathbb{R} \times E` adapted to $`\mathbb{R} v \oplus \ker \mathcal{l}`. -/
private theorem exists_splitting_chart_prod [FiniteDimensional ℝ E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E → ℝ} {g : ℝ → ℝ → ℝ} {Q : G → ℝ} {t : ℝ}
    {x v : E} {ℓ : StrongDual ℝ E} (hℓ : ℓ v = 1) {n : WithTop ℕ∞}
    (ψ : OpenPartialHomeomorph ((ℝ × ℝ) × ℓ.ker) ((ℝ × ℝ) × G))
    (h0 : ((t, 0), 0) ∈ ψ.source) (hψ0 : ψ ((t, 0), 0) = ((t, 0), 0)) (hψ1 : ∀ z, (ψ z).1 = z.1)
    (hψ : ContDiffOn ℝ n ψ ψ.source) (hψinv : ContDiffOn ℝ n ψ.symm ψ.target)
    (hψf : ∀ z ∈ ψ.source, f z.1.1 (x + z.1.2 • v + z.2) = g z.1.1 z.1.2 + Q (ψ z).2) :
    ∃ ψ' : OpenPartialHomeomorph (ℝ × E) ((ℝ × ℝ) × G), (t, x) ∈ ψ'.source ∧
      ψ' (t, x) = ((t, 0), 0) ∧ (∀ p, (ψ' p).1 = (p.1, ℓ (p.2 - x))) ∧
      ContDiffOn ℝ n ψ' ψ'.source ∧ ContDiffOn ℝ n ψ'.symm ψ'.target ∧
      ∀ p ∈ ψ'.source, f p.1 p.2 = g p.1 (ℓ (p.2 - x)) + Q (ψ' p).2 := by
  obtain ⟨A, hA1, hAsymm, hA, hAinv⟩ := exists_homeomorph_kerCoord x v hℓ
  have hAt : A (t, x) = ((t, 0), 0) := by
    rw [← A.apply_symm_apply ((t, 0), 0), hAsymm]
    simp
  refine ⟨A.transOpenPartialHomeomorph ψ, by simpa [hAt] using h0, by simp [hAt, hψ0],
    fun p ↦ by simp [hψ1, hA1], hψ.comp (hA.of_le le_top).contDiffOn fun _ hp ↦ hp,
    (hAinv.of_le le_top).comp_contDiffOn hψinv, fun p hp ↦ ?_⟩
  have hAp : ((A p).1.1, x + (A p).1.2 • v + ((A p).2 : E)) = p := by
    rw [← hAsymm, A.symm_apply_apply]
  have e1 := congrArg (fun q : ℝ × E ↦ f q.1 q.2) hAp
  simp only at e1
  rw [← e1, hψf (A p) hp]
  simp [hA1]

/-- *Assembling the chart.* Compose a chart {lean}`ψ` of $`\mathbb{R} \times E` around $`(t, x)`
whose first component is $`(s, a(s, e))`, in which
{lean}`∀ (s : ℝ) (e : E), f s e = g s (a (s, e)) + Q (ψ (s, e)).2`, with the inverse of the change
of variable $`(s, y) \mapsto (s, \varphi s y)` of the one-variable normal form of {lean}`g`, and
with a linear isometry {lean}`L` of the transverse coordinates. -/
private theorem exists_chart_of_splitting_chart {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {f : ℝ → E → ℝ}
    {g φ : ℝ → ℝ → ℝ} {σ c : ℝ → ℝ} {Q : G → ℝ} {a : ℝ × E → ℝ} {t : ℝ} {x : E}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (ψ : OpenPartialHomeomorph (ℝ × E) ((ℝ × ℝ) × G))
    (h0 : (t, x) ∈ ψ.source) (hψ0 : ψ (t, x) = ((t, 0), 0)) (hψ1 : ∀ p, (ψ p).1 = (p.1, a p))
    (hψ : ContDiffOn ℝ n ψ ψ.source) (hψinv : ContDiffOn ℝ n ψ.symm ψ.target)
    (hψf : ∀ p ∈ ψ.source, f p.1 p.2 = g p.1 (a p) + Q (ψ p).2)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (htS : (t, 0) ∈ S) (hφ : ContDiffOn ℝ n (uncurry φ) S)
    (hφ0 : φ t 0 = 0) (hφd : deriv (φ t) 0 ≠ 0)
    (hφeq : ∀ q ∈ S, g q.1 (φ q.1 q.2) = birthDeathPotential (σ q.1) q.2 + c q.1)
    (L : G ≃ₗᵢ[ℝ] G') :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × E) (ℝ × ℝ × G'), (t, x) ∈ Ψ.source ∧
      Ψ (t, x) = (t, 0, 0) ∧ (∀ p ∈ Ψ.source, (Ψ p).1 = p.1) ∧
      ContDiffOn ℝ n Ψ Ψ.source ∧ ContDiffOn ℝ n Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, f p.1 p.2 =
        birthDeathPotential (σ p.1) (Ψ p).2.1 + c p.1 + Q (L.symm (Ψ p).2.2) := by
  obtain ⟨e, he⟩ : (fderiv ℝ (φ t) 0).IsInvertible := by
    rwa [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
  obtain ⟨Θ, hΘ, htΘ, hΘS, hΘc, hΘinv⟩ := hφ.exists_openPartialHomeomorph_prodMk hS htS hn he
  set Ψ := (ψ.trans (Θ.symm.prod L.toHomeomorph.toOpenPartialHomeomorph)).transHomeomorph
    (Homeomorph.prodAssoc ℝ ℝ G')
  -- `Homeomorph.prodAssoc` is unfolded through its underlying `Equiv.prodAssoc`.
  have hA (z : (ℝ × ℝ) × G') : Homeomorph.prodAssoc ℝ ℝ G' z = (z.1.1, z.1.2, z.2) := by
    rw [← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_apply]
  have hAsymm (y : ℝ × ℝ × G') : (Homeomorph.prodAssoc ℝ ℝ G').symm y = ((y.1, y.2.1), y.2.2) := by
    rw [← Homeomorph.coe_symm_toEquiv, Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_symm_apply]
  have hΨ (p : ℝ × E) : Ψ p = ((Θ.symm (ψ p).1).1, (Θ.symm (ψ p).1).2, L (ψ p).2) := by
    simp [Ψ, hA]
  have hΨsymm (y : ℝ × ℝ × G') : Ψ.symm y = ψ.symm (Θ (y.1, y.2.1), L.symm y.2.2) := by
    simp [Ψ, hAsymm]
  have hsrc (p : ℝ × E) : p ∈ Ψ.source ↔ p ∈ ψ.source ∧ (ψ p).1 ∈ Θ.target := by simp [Ψ]
  have htgt (y : ℝ × ℝ × G') : y ∈ Ψ.target ↔
      (y.1, y.2.1) ∈ Θ.source ∧ (Θ (y.1, y.2.1), L.symm y.2.2) ∈ ψ.target := by
    simp [Ψ, hAsymm]
  have hΘt : Θ (t, 0) = (t, 0) := by rw [hΘ, hφ0]
  -- At a point `p` of the source, `q = Θ⁻¹ (ψ p).1` has `q.1 = p.1` and `φ q.1 q.2 = a p`.
  have hpt (p : ℝ × E) (hp : p ∈ Ψ.source) : (Θ.symm (ψ p).1).1 = p.1 ∧
      Θ.symm (ψ p).1 ∈ S ∧ φ (Θ.symm (ψ p).1).1 (Θ.symm (ψ p).1).2 = a p := by
    have hq := Θ.right_inv ((hsrc p).1 hp).2
    have hmem := hΘS (Θ.map_target ((hsrc p).1 hp).2)
    rw [hΘ, hψ1] at hq
    rw [hψ1] at hmem ⊢
    exact ⟨congrArg Prod.fst hq, hmem, congrArg Prod.snd hq⟩
  have h1 : ContDiffOn ℝ n (fun p ↦ Θ.symm (ψ p).1) Ψ.source :=
    hΘinv.comp (hψ.mono fun p hp ↦ ((hsrc p).1 hp).1).fst fun p hp ↦ ((hsrc p).1 hp).2
  have h2 : ContDiffOn ℝ n (fun y : ℝ × ℝ × G' ↦ Θ (y.1, y.2.1)) Ψ.target :=
    hΘc.comp (by fun_prop : ContDiff ℝ n fun y : ℝ × ℝ × G' ↦ (y.1, y.2.1)).contDiffOn
      fun y hy ↦ ((htgt y).1 hy).1
  refine ⟨Ψ, (hsrc _).2 ⟨h0, by rw [hψ0, ← hΘt]; exact Θ.map_source htΘ⟩, ?_,
    fun p hp ↦ (hpt p hp).1, ?_, ?_, fun p hp ↦ ?_⟩
  · rw [hΨ, hψ0, ← hΘt, Θ.left_inv htΘ, map_zero]
  · exact (h1.fst.prodMk (h1.snd.prodMk (L.contDiff.comp_contDiffOn
      ((hψ.mono fun p hp ↦ ((hsrc p).1 hp).1).snd)))).congr fun p _ ↦ hΨ p
  · exact (hψinv.comp (h2.prodMk (L.symm.contDiff.comp contDiff_snd.snd).contDiffOn)
      fun y hy ↦ ((htgt y).1 hy).2).congr fun y _ ↦ hΨsymm y
  · obtain ⟨hq1, hqS, hqφ⟩ := hpt p hp
    rw [hψf p ((hsrc p).1 hp).1, hΨ, L.symm_apply_apply, ← hqφ, ← hq1, hφeq _ hqS]

variable [FiniteDimensional ℝ E]

/-- *Cerf's normal form of a birth–death point.* Let {lean}`f t : E → ℝ` be a one-parameter family
of functions on a finite-dimensional real normed space, jointly of class $`C^{2k + 15}` near
$`(t, x)`, and let {lean}`x` be a birth–death point of {lean}`f t` through which the family passes
transversally, in the form: a critical point of {lean}`f t` whose Hessian has kernel
$`\mathbb{R} v`, with

$`D^3(f(t))_x(v, v, v) \cdot \partial_t (d(f(t))_x)(v) \ne 0`.

Then there are a chart $`\Psi` of $`\mathbb{R} \times E` around $`(t, x)` preserving the parameter
in both directions, of class $`C^{k + 1}` with $`C^{k + 1}` inverse and sending $`(t, x)` to
$`(t, 0, 0)`, and functions $`\sigma`, $`c` of class $`C^{k + 1}` with $`\sigma(t) = 0`, in which,
writing $`\Psi (s, e) = (s, y, z)` with $`z` in $`\mathbb{R}^{\dim E - 1}`,

$`f(s, e) = y^3 / 3 - \sigma(s) y + c(s) - \sum_{i < \lambda} z_i^2 + \sum_{i \ge \lambda} z_i^2`,

where $`\lambda` is the Morse index of {lean}`f t` at {lean}`x`. The derivative $`\sigma'(t)` is
nonzero, of the sign opposite to that of the product above. In the model, $`f(s)` has the two
critical points $`(y, z) = (-\sqrt{\sigma}(s), 0)` and $`(\sqrt{\sigma}(s), 0)`, of indices
$`\lambda + 1` and $`\lambda`, when $`\sigma(s) > 0` and none when $`\sigma(s) < 0`. -/
theorem exists_birthDeathPotential_chart {f : ℝ → E → ℝ} {t : ℝ} {x v : E} {k : ℕ}
    (hf : ContDiffAt ℝ (2 * k + 15 : ℕ) (uncurry f) (t, x)) (hc : fderiv ℝ (f t) x = 0)
    (hker : (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v)
    (hv : fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v *
      deriv (fun s ↦ fderiv ℝ (f s) x) t v ≠ 0) :
    ∃ (σ c : ℝ → ℝ)
      (Ψ : OpenPartialHomeomorph (ℝ × E) (ℝ × ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))),
      ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧
      deriv σ t * (fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v *
        deriv (fun s ↦ fderiv ℝ (f s) x) t v) < 0 ∧
      (t, x) ∈ Ψ.source ∧ Ψ (t, x) = (t, 0, 0) ∧ (∀ p ∈ Ψ.source, (Ψ p).1 = p.1) ∧
      (∀ q ∈ Ψ.target, (Ψ.symm q).1 = q.1) ∧
      ContDiffOn ℝ (k + 1 : ℕ) Ψ Ψ.source ∧ ContDiffOn ℝ (k + 1 : ℕ) Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, f p.1 p.2 = birthDeathPotential (σ p.1) (Ψ p).2.1 + c p.1 +
        ∑ i, (if i.val < morseIndex (f t) x then -1 else 1) * (Ψ p).2.2 i ^ 2 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0
  -- The splitting chart and the reduced family `g`.
  obtain ⟨W, hW, hfW⟩ := hf.contDiffOn le_rfl
    fun h ↦ (ENat.natCast_ne_top _ (WithTop.coe_injective ((WithTop.coe_natCast _).trans h))).elim
  obtain ⟨g, ψ, h0, hψ0, hψ1, -, hψ, hψinv, hψf, hg, h1, h2, h3, hμ⟩ :=
    exists_normalized_splitting_chart_of_ker_eq_span_singleton (n := (2 * k + 12 : ℕ)) hW
      (by exact_mod_cast hfW) hc hker hℓ (by simp)
  have hg' : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (t, 0) := by exact_mod_cast hg
  -- The one-variable normal form of `g`.
  obtain ⟨σ, c, φ, hσ, hc', hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
    exists_contDiffAt_apply_eq_birthDeathPotential_add_of_mul_ne_zero hg' h1 h2
      (by rwa [h3, hμ])
  rw [h3, hμ] at hσd
  obtain ⟨u, hu, hφu⟩ := hφ.contDiffOn le_rfl
    fun h ↦ (ENat.natCast_ne_top _ (WithTop.coe_injective ((WithTop.coe_natCast _).trans h))).elim
  -- Reindex the transverse coordinates.
  have hdim : finrank ℝ ℓ.ker = finrank ℝ E - 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (ℓ : E →ₗ[ℝ] ℝ))
      fun h0 ↦ by simpa [hℓ] using LinearMap.congr_fun h0 v
    omega
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
  set Q : EuclideanSpace ℝ (Fin (finrank ℝ ℓ.ker)) → ℝ :=
    fun z ↦ ∑ i, (if i.val < morseIndex (f t) x then -1 else 1) * z i ^ 2
  obtain ⟨ψ', h0', hψ0', hψ1', hψ', hψinv', hψf'⟩ :=
    exists_splitting_chart_prod (f := f) (Q := Q) hℓ ψ h0 hψ0 hψ1 hψ hψinv hψf
  -- Replace `a` by the inverse of the change of variable on the open set
  -- `S = interior (u ∩ {q | g q.1 (φ q.1 q.2) = birthDeathPotential (σ q.1) q.2 + c q.1})`.
  obtain ⟨Ψ, htx, hΨt, hΨ1, hΨ, hΨinv, hΨf⟩ := exists_chart_of_splitting_chart (f := f) (Q := Q)
    (by norm_cast; omega) ψ' h0' hψ0' hψ1' (hψ'.of_le (by norm_cast; omega))
    (hψinv'.of_le (by norm_cast; omega)) hψf' isOpen_interior
    (mem_interior_iff_mem_nhds.2 (inter_mem hu hφeq))
    (hφu.mono (interior_subset.trans inter_subset_left)) hφ0 hφd
    (fun q hq ↦ (interior_subset hq).2) L
  refine ⟨σ, c, Ψ, hσ, hc', hσ0, hσd, htx, hΨt, hΨ1, fun q hq ↦ ?_, hΨ, hΨinv, fun p hp ↦ ?_⟩
  · rw [← hΨ1 _ (Ψ.map_target hq), Ψ.right_inv hq]
  rw [hΨf p hp]
  congr 1
  exact Fintype.sum_equiv (finCongr hdim) _ _ fun i ↦ by simp [L]

end TauCeti
