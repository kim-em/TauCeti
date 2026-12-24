/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing
import scripts.DocRoles

set_option doc.verso true

/-!
# The translated theta function of a plane lattice

Translate reduced sigma by a point $`t` outside the lattice and normalize its value at zero. So the
twisted translate of reduced sigma by $`t` is the translated theta function times its value $`c_0`
at zero ({forward}`PeriodPair.twistedTranslate_reducedSigma_eq_smul_translatedTheta`). Its zeros are
simple and lie on the coset $`-t + \Lambda`; hence $`u + t \notin \Lambda` whenever the value
$`\left(T_u(\operatorname{translatedTheta}(L, t))\right)(0)` is nonzero
({forward}`PeriodPair.add_notMem_of_twistedTranslate_translatedTheta_ne_zero`). At a nonzero
half-period this theta function is even, and twice its theta data is twice the sign data of reduced
sigma ({forward}`PeriodPair.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar`). For a dilation
preserving the lattice and the marked class, the quotient of the dilated theta function by its
$`q`-th power has a pole of order exactly $`q - 1` on that coset when $`q \ge 2`. The loss of one
pole order comes from a numerator zero, and is needed when bounding the degree of a polynomial in
the shifted Weierstrass {forward_lean}`℘` function.

The translated theta function depends only on the lattice and on the class of $`t` modulo it
({forward}`PeriodPair.translatedTheta_add_of_mem`,
{forward}`PeriodPair.translatedTheta_eq_of_lattice_eq_of_sub_mem`), and the norms
$`\left\|\left(T_u(\operatorname{translatedTheta}(L, t))\right)(0)\right\|` of its twisted
translates form a compact set
({forward}`PeriodPair.isCompact_range_norm_twistedTranslate_translatedTheta`), computed via the
explicit formula {name}`ZLattice.norm_twistedTranslate_appellHumbertData_apply_zero`. It is also
invariant under lattice homotheties: $`\theta_{c \cdot \Lambda, c t}(c z) = \theta_{\Lambda, t}(z)`
({forward}`PeriodPair.translatedTheta_smul`,
{forward}`PeriodPair.twistedTranslate_translatedTheta_smul`).

The normalization and the pole count are those used in the CM-lattice theta function and the
CM-lattice rescaling lemma (rescaled theta equals a power of theta times a polynomial evaluation) in
[grh-lean][short-proof]. The lattice invariance generalizes the CM-lattice invariance lemma for
theta under equal lattice modules there from CM points to arbitrary base points.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public noncomputable section

open Complex TauCeti

namespace PeriodPair

variable (L : PeriodPair) {t : ℂ}

/-- The twisted translate of reduced sigma by {lean}`t`, divided by its value at zero. It is
normalized to one at zero when {lean}`t` is not a period, and identically zero otherwise. -/
def translatedTheta (t z : ℂ) : ℂ :=
  (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma z /
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0

/-- The translated theta function is the shifted reduced sigma times a linear exponential,
divided by the value of reduced sigma at the translation point. -/
theorem translatedTheta_def (t z : ℂ) :
    L.translatedTheta t z = exp (-((ZLattice.sigmaSignData L.lattice).form t z)) *
      (L.reducedSigma (z + t) / L.reducedSigma t) := by
  simp only [translatedTheta, AppellHumbertData.twistedTranslate_apply, map_zero, zero_add,
    neg_add, exp_add]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (exp_ne_zero _)]

/-- A translation by a period gives the zero function with the totalized normalization. -/
@[simp] theorem translatedTheta_eq_zero_of_mem (ht : t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t z = 0 := by
  simp [L.translatedTheta_def, L.reducedSigma_eq_zero_iff.mpr ht]

/-- Outside the lattice, normalization makes the value at zero one. -/
@[simp] theorem translatedTheta_zero (ht : t ∉ L.lattice) : L.translatedTheta t 0 = 1 := by
  simp [L.translatedTheta_def, mt L.reducedSigma_eq_zero_iff.mp ht]

/-- *$`T_t \sigma = c_0 \theta`.* For $`t \notin \Lambda`, the twisted translate of $`\sigma` by
{lean}`t` is the translated theta function times $`c_0 = (T_t \sigma) (0)`. -/
theorem twistedTranslate_reducedSigma_eq_smul_translatedTheta (ht : t ∉ L.lattice) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 •
        L.translatedTheta t := by
  have h0 : (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ≠ 0 := by
    intro h
    simpa [translatedTheta, h] using L.translatedTheta_zero ht
  ext z
  simp only [Pi.smul_apply, smul_eq_mul, translatedTheta]
  field_simp

/-- For a nonperiod translate, the zero set is the shifted lattice. -/
@[simp] theorem translatedTheta_eq_zero_iff (ht : t ∉ L.lattice) {z : ℂ} :
    L.translatedTheta t z = 0 ↔ z + t ∈ L.lattice := by
  simp [L.translatedTheta_def, exp_ne_zero, mt L.reducedSigma_eq_zero_iff.mp ht,
    L.reducedSigma_eq_zero_iff]

/-- If the theta torsion value $`T_u \theta 0` is nonzero, then $`u + t \notin \Lambda`: otherwise
$`\theta` vanishes at {lean}`u`, since $`\sigma(u + t) = 0`. -/
theorem add_notMem_of_twistedTranslate_translatedTheta_ne_zero {L : PeriodPair} {t u : ℂ}
    (hθ : (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0 ≠ 0) :
    u + t ∉ L.lattice := fun hu ↦ hθ <| by
  simp [AppellHumbertData.twistedTranslate_apply, L.translatedTheta_def,
    L.reducedSigma_eq_zero_iff.mpr hu]

/-- Translation twists the sigma semicharacter by the character defined by {lean}`t`. -/
theorem translatedTheta_mem_thetaSpace (t : ℂ) :
    let D := ZLattice.sigmaSignData L.lattice
    L.translatedTheta t ∈ (D + AppellHumbertData.ofAddChar (D.riemannChar t)).thetaSpace := by
  let D := ZLattice.sigmaSignData L.lattice
  have h := AppellHumbertData.twistedTranslate_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData t
  have heq : L.translatedTheta t = (D.twistedTranslate t L.reducedSigma 0)⁻¹ •
      D.twistedTranslate t L.reducedSigma := by
    ext z
    simp only [translatedTheta, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, D]
  rw [heq]
  exact Submodule.smul_mem _ _ h

/-! ## Invariance under lattice translates and basis changes -/

/-- Translating the base point {lean}`t` by a lattice element leaves {lean}`L.translatedTheta t`
unchanged. -/
@[simp]
theorem translatedTheta_add_of_mem (t : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    L.translatedTheta (t + l) = L.translatedTheta t := by
  obtain ⟨c, hc, h⟩ : ∃ c : ℂ, c ≠ 0 ∧
      (ZLattice.sigmaSignData L.lattice).twistedTranslate (t + l) L.reducedSigma =
        c • (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma :=
    ⟨_, mul_ne_zero (exp_ne_zero _) (Circle.coe_ne_zero _),
      AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace
        L.reducedSigma_mem_thetaSpace_sigmaSignData t ⟨l, hl⟩⟩
  ext z
  simp only [translatedTheta, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

/-- Two base points congruent modulo {lean}`L.lattice` define the same translated theta function. -/
theorem translatedTheta_eq_of_sub_mem {L : PeriodPair} {t t' : ℂ} (h : t - t' ∈ L.lattice) :
    L.translatedTheta t = L.translatedTheta t' := by
  have ht : t = t' + (t - t') := (add_sub_cancel t' t).symm
  rw [ht, L.translatedTheta_add_of_mem t' h]

/-- The translated theta function at a given base point {lean}`t` depends only on the lattice of
{lean}`L`. -/
theorem translatedTheta_eq_of_lattice_eq {L L' : PeriodPair} (hL : L.lattice = L'.lattice)
    (t : ℂ) : L.translatedTheta t = L'.translatedTheta t := by
  ext z
  rw [translatedTheta_def, translatedTheta_def, ZLattice.form_sigmaSignData_apply,
    ZLattice.form_sigmaSignData_apply, hL, reducedSigma_eq_of_lattice_eq hL]

/-- The translated theta function depends only on the underlying lattice and the class of the base
point modulo the lattice. -/
theorem translatedTheta_eq_of_lattice_eq_of_sub_mem {L L' : PeriodPair} {t t' : ℂ}
    (hL : L.lattice = L'.lattice) (ht : t - t' ∈ L.lattice) :
    L.translatedTheta t = L'.translatedTheta t' :=
  (translatedTheta_eq_of_sub_mem ht).trans (translatedTheta_eq_of_lattice_eq hL t')

/-! ### Compactness of twisted translates -/

/-- For any period pair {lean}`L` and base point {lean}`t`, the normalised twisted-translate values
$`u \mapsto \left\|\left(T_u(\operatorname{translatedTheta}(L, t))\right)(0)\right\|` form a compact
subset of $`\mathbb{R}`. -/
theorem isCompact_range_norm_twistedTranslate_translatedTheta (t : ℂ) :
    IsCompact (Set.range fun u : ℂ ↦
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖) := by
  simpa only [AppellHumbertData.twistedTranslate_add_ofAddChar] using
    AppellHumbertData.isCompact_range_norm_twistedTranslate (L.translatedTheta_mem_thetaSpace t)

/-- *Uniform bound over finitely many lattices and their {lean}`N`-torsion points.* For any finite
set {lean}`S` of lattices in $`\mathbb{C}` and any $`N \ne 0`, the values
$`\left\|\left(T_u(\operatorname{translatedTheta}(L, t))\right)(0)\right\|` are bounded uniformly
over all period pairs $`L` with $`\Lambda_L \in S`, all {lean}`N`-torsion points $`t`
($`N t \in \Lambda_L`), and all $`u \in \mathbb{C}`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le_of_finite {S : Set (Submodule ℤ ℂ)}
    (hS : S.Finite) {N : ℕ} (hN : N ≠ 0) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t : ℂ), L.lattice ∈ S → (N : ℂ) * t ∈ L.lattice → ∀ u : ℂ,
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖ ≤ M := by
  let T : Set (Submodule ℤ ℂ) := {Λ ∈ S | ∃ L : PeriodPair, L.lattice = Λ}
  have _ : Finite T := (hS.subset (Set.sep_subset S _)).to_subtype
  choose B hB using fun x : T ↦ x.property.2
  let rep (x : T) (p : Fin N × Fin N) : ℂ :=
    (p.1 : ℕ) * ((B x).ω₁ / N) + (p.2 : ℕ) * ((B x).ω₂ / N)
  obtain ⟨M, hM⟩ :=
    (isCompact_iUnion fun q : T × (Fin N × Fin N) ↦
      (B q.1).isCompact_range_norm_twistedTranslate_translatedTheta (rep q.1 q.2)).bddAbove
  refine ⟨M, fun L t hmem hNt u ↦ ?_⟩
  let x : T := ⟨L.lattice, hmem, L, rfl⟩
  have hBx : (B x).lattice = L.lattice := hB x
  have hNt' : (N : ℂ) * t ∈ (B x).lattice := by rwa [hBx]
  obtain ⟨p, hp⟩ := (B x).exists_fin_sub_mem_of_natCast_mul_mem hN hNt'
  have hθ : L.translatedTheta t = (B x).translatedTheta (rep x p) :=
    translatedTheta_eq_of_lattice_eq_of_sub_mem hBx.symm (hBx ▸ hp)
  have hval :
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖ =
        ‖(ZLattice.sigmaSignData (B x).lattice).twistedTranslate u
          ((B x).translatedTheta (rep x p)) 0‖ := by
    rw [ZLattice.norm_twistedTranslate_sigmaSignData_apply_zero,
      ZLattice.norm_twistedTranslate_sigmaSignData_apply_zero, hBx, hθ]
  rw [hval]
  exact hM (Set.mem_iUnion.mpr ⟨(x, p), ⟨u, rfl⟩⟩)

/-- The translated theta function is entire (also in the totalized case). -/
@[fun_prop] theorem differentiable_translatedTheta (t : ℂ) :
    Differentiable ℂ (L.translatedTheta t) :=
  AppellHumbertData.differentiable_of_mem_thetaSpace (L.translatedTheta_mem_thetaSpace t)

/-- The derivative of the translated theta function at its zero $`-t`: it is
$`\exp(-\operatorname{form}(t, -t)) / \sigma(t)`, nonzero when $`t \notin \Lambda`. -/
theorem hasDerivAt_translatedTheta_neg_self (t : ℂ) :
    HasDerivAt (L.translatedTheta t)
      (exp (-((ZLattice.sigmaSignData L.lattice).form t (-t))) / L.reducedSigma t) (-t) := by
  have hexp : HasDerivAt (fun w ↦ exp (-((ZLattice.sigmaSignData L.lattice).form t w)))
      (exp (-((ZLattice.sigmaSignData L.lattice).form t (-t))) *
        deriv (fun w ↦ -((ZLattice.sigmaSignData L.lattice).form t w)) (-t)) (-t) :=
    ((((ZLattice.sigmaSignData L.lattice).form t).differentiableAt.neg).hasDerivAt).cexp
  have hσd : HasDerivAt (fun w ↦ L.reducedSigma (w + t)) 1 (-t) :=
    (neg_add_cancel t ▸ L.hasDerivAt_reducedSigma_zero).comp_add_const (-t) t
  convert (hexp.mul hσd).div_const (L.reducedSigma t) using 1
  · exact funext fun w ↦ by rw [L.translatedTheta_def, Pi.mul_apply, mul_div_assoc]
  · simp [neg_add_cancel]

/-- Translation by a half-period gives an even theta function. -/
theorem translatedTheta_even (h2t : 2 * t ∈ L.lattice) : (L.translatedTheta t).Even := by
  by_cases ht : t ∈ L.lattice
  · intro z
    simp [L.translatedTheta_eq_zero_of_mem ht]
  let D := ZLattice.sigmaSignData L.lattice
  let l : L.lattice := ⟨2 * t, h2t⟩
  have hl : -t + (l : ℂ) = t := by simp [l, two_mul]
  have hsign : D.semichar l = -1 := by
    rw [ZLattice.semichar_sigmaSignData]
    exact ZLattice.sigmaSign_of_div_two_notMem (by simpa [l] using ht)
  have hE : D.riemannForm (-t) l = 0 := by
    simp [l, two_mul, D.riemannForm_self]
  have h := AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData (-t) l
  rw [hl, hE, hsign] at h
  intro z
  have hz := congrFun h z
  simp only [translatedTheta, hz, Complex.ofReal_zero, mul_zero, exp_zero, Circle.coe_neg,
    Circle.coe_one, one_mul, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  congr 1
  simp only [AppellHumbertData.twistedTranslate_apply, map_neg, _root_.neg_apply, neg_neg]
  have harg : -z + t = -(z + -t) := by abel
  rw [harg, L.reducedSigma_neg, mul_neg]

/-- {lean}`L.translatedTheta t` is even if and only if {lean}`t` is a half-period
({lean}`2 * t ∈ L.lattice`). -/
theorem two_mul_mem_iff_even_translatedTheta :
    2 * t ∈ L.lattice ↔ (L.translatedTheta t).Even := by
  by_cases ht : t ∈ L.lattice
  · have h2t : 2 * t ∈ L.lattice := by simpa [two_mul] using add_mem ht ht
    exact iff_of_true h2t (L.translatedTheta_even h2t)
  · exact ⟨L.translatedTheta_even, fun heven ↦ by
      rw [two_mul, ← L.translatedTheta_eq_zero_iff ht, ← heven t,
        L.translatedTheta_eq_zero_iff ht]
      simp⟩

/-- At a half-period {lean}`2 * t ∈ L.lattice`, the translated-theta semicharacter takes values in
$`\{\pm 1\}`, i.e. its square is $`1`. -/
theorem semichar_translatedTheta_sq_eq_one (h2t : 2 * t ∈ L.lattice) (l : L.lattice) :
    (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)).semichar l ^
        2 =
      1 := by
  have h2t' : 2 • t ∈ L.lattice := by simpa [two_nsmul, two_mul] using h2t
  simp only [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar, Pi.mul_apply,
    mul_pow, ZLattice.semichar_sigmaSignData, ZLattice.sigmaSign_sq,
    AppellHumbertData.riemannChar_apply_pow_eq_one_of_nsmul_mem _ h2t', one_mul]

/-- For $`2 \cdot t \in \Lambda`, twice the theta data
$`D + \operatorname{ofAddChar}(\operatorname{riemannChar}(D, t))` of {lean}`L.translatedTheta t`
equals twice the sign data $`D` of {lean}`L.reducedSigma`, since the Riemann character of {lean}`t`
squares to $`1`. -/
theorem two_nsmul_sigmaSignData_add_ofAddChar_riemannChar (h2t : 2 * t ∈ L.lattice) :
    2 • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)) =
      2 • ZLattice.sigmaSignData L.lattice := by
  apply AppellHumbertData.ext
  · ext u
    simp
  · ext l
    simp only [AppellHumbertData.semichar_nsmul, Pi.pow_apply,
      L.semichar_translatedTheta_sq_eq_one h2t l, ZLattice.semichar_sigmaSignData_sq]

/-- At a half-period {lean}`2 * t ∈ L.lattice`, {lean}`L.reducedSigma ^ 2` lies in the degree-two
theta space for {lean}`L.translatedTheta t`. -/
theorem reducedSigma_sq_mem_thetaSpace (h2t : 2 * t ∈ L.lattice) :
    L.reducedSigma ^ 2 ∈ (2 • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  rw [L.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar h2t]
  exact AppellHumbertData.pow_mem_thetaSpace_nsmul L.reducedSigma_mem_thetaSpace_sigmaSignData 2

/-- Every dilation quotient of translated theta is meromorphic. -/
theorem meromorphic_translatedTheta_comp_mul_div_pow (t a : ℂ) (q : ℕ) :
    Meromorphic (fun w ↦ L.translatedTheta t (a * w) / L.translatedTheta t w ^ q) := by
  have hθ := L.differentiable_translatedTheta t
  have hd : Differentiable ℂ (fun w : ℂ ↦ a * w) := by fun_prop
  intro z
  exact ((hθ.comp hd).analyticAt z).meromorphicAt.div ((hθ.pow q).analyticAt z).meromorphicAt

/-- The dilation quotient is holomorphic off the shifted lattice. -/
theorem analyticAt_translatedTheta_comp_mul_div_pow (a : ℂ) (q : ℕ)
    {z : ℂ} (hz : z + t ∉ L.lattice) :
    AnalyticAt ℂ (fun w ↦ L.translatedTheta t (a * w) / L.translatedTheta t w ^ q) z := by
  by_cases ht : t ∈ L.lattice
  · simp [L.translatedTheta_eq_zero_of_mem ht, analyticAt_const]
  have hθ := L.differentiable_translatedTheta t
  have hd : Differentiable ℂ (fun w : ℂ ↦ a * w) := by fun_prop
  exact ((hθ.comp hd).analyticAt z).div ((hθ.analyticAt z).pow q)
    (pow_ne_zero _ (mt (L.translatedTheta_eq_zero_iff ht).mp hz))

open scoped Classical in
/-- The analytic order at every point: one on the shifted lattice and zero off it. -/
theorem analyticOrderAt_translatedTheta (ht : t ∉ L.lattice) (z : ℂ) :
    analyticOrderAt (L.translatedTheta t) z = if z + t ∈ L.lattice then 1 else 0 := by
  classical
  by_cases hz : z + t ∈ L.lattice
  · rw [ite_eq_left hz]
    have heq : L.translatedTheta t =
        (fun w ↦ exp (-((ZLattice.sigmaSignData L.lattice).form t w))) *
          (fun w ↦ L.reducedSigma (w + t)) * (fun _ ↦ (L.reducedSigma t)⁻¹) := by
      ext w
      simp only [L.translatedTheta_def, Pi.mul_apply, div_eq_mul_inv, mul_assoc]
    rw [heq]
    have he : AnalyticAt ℂ (fun w ↦ exp (-((ZLattice.sigmaSignData L.lattice).form t w))) z :=
      (((ZLattice.sigmaSignData L.lattice).form t).analyticAt z).neg.cexp
    have hσ := L.differentiable_reducedSigma.analyticAt (z + t)
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ w + t) z := by fun_prop
    have hs : AnalyticAt ℂ (fun w ↦ L.reducedSigma (w + t)) z :=
      hσ.comp (g := L.reducedSigma) (f := fun w : ℂ ↦ w + t) hg
    have horder := analyticOrderAt_comp_of_deriv_ne_zero (f := L.reducedSigma) hg
      (by simp : deriv (fun w : ℂ ↦ w + t) z ≠ 0)
    have horder' : analyticOrderAt (fun w ↦ L.reducedSigma (w + t)) z = 1 :=
      horder.trans (L.analyticOrderAt_reducedSigma_coe ⟨z + t, hz⟩)
    have hc : (L.reducedSigma t)⁻¹ ≠ 0 := inv_ne_zero (mt L.reducedSigma_eq_zero_iff.mp ht)
    rw [analyticOrderAt_mul (he.mul hs) analyticAt_const, analyticOrderAt_mul he hs,
      he.analyticOrderAt_eq_zero.mpr (exp_ne_zero _),
      analyticAt_const.analyticOrderAt_eq_zero.mpr hc, zero_add, add_zero, horder']
  · rw [ite_eq_right hz]
    exact ((L.differentiable_translatedTheta t).analyticAt z).analyticOrderAt_eq_zero.mpr
      (mt (L.translatedTheta_eq_zero_iff ht).mp hz)

open scoped Classical in
/-- The meromorphic order of the dilation quotient is the order of its numerator minus
{lean}`q` times the order of the original translated theta function. The formula includes all
points at which only the numerator vanishes. -/
theorem meromorphicOrderAt_translatedTheta_comp_mul_div_pow (ht : t ∉ L.lattice)
    (a : ℂ) (q : ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ L.translatedTheta t (a * w) / L.translatedTheta t w ^ q) z =
      (if a * z + t ∈ L.lattice then 1 else 0) -
        if z + t ∈ L.lattice then (q : WithTop ℤ) else 0 := by
  have hθ := (L.differentiable_translatedTheta t).analyticAt
  have hm : AnalyticAt ℂ (fun w : ℂ ↦ a * w) z := by fun_prop
  have hcomp := (hθ (a * z)).comp hm
  have hdiv : meromorphicOrderAt
      (fun w ↦ L.translatedTheta t (a * w) / L.translatedTheta t w ^ q) z =
        meromorphicOrderAt (L.translatedTheta t ∘ fun w : ℂ ↦ a * w) z -
          meromorphicOrderAt (L.translatedTheta t ^ q) z :=
    fun_meromorphicOrderAt_div hcomp.meromorphicAt ((hθ z).pow q).meromorphicAt
  have horder : analyticOrderAt (L.translatedTheta t ∘ fun w : ℂ ↦ a * w) z =
      analyticOrderAt (L.translatedTheta t) (a * z) := by
    obtain rfl | ha := eq_or_ne a 0
    · have h₀ : analyticOrderAt (L.translatedTheta t) 0 = 0 :=
        (hθ 0).analyticOrderAt_eq_zero.mpr (by simp [ht])
      simp only [Function.comp_def, zero_mul, L.translatedTheta_zero ht, h₀]
      exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    · exact analyticOrderAt_comp_of_deriv_ne_zero hm (by simpa using ha)
  rw [hdiv, meromorphicOrderAt_pow (hθ z).meromorphicAt, hcomp.meromorphicOrderAt_eq,
    (hθ z).meromorphicOrderAt_eq, horder, L.analyticOrderAt_translatedTheta ht,
    L.analyticOrderAt_translatedTheta ht]
  split_ifs <;> simp

/-- When the dilation preserves the lattice and fixes the marked class, its quotient has
meromorphic order $`1 - q` all along the shifted lattice. For $`q \ge 2` the poles have
order $`q - 1`. -/
theorem meromorphicOrderAt_translatedTheta_comp_mul_div_pow_of_add_mem (ht : t ∉ L.lattice)
    {a : ℂ} (hΛ : ∀ l ∈ L.lattice, a * l ∈ L.lattice) (hat : a * t - t ∈ L.lattice)
    (q : ℕ) {z : ℂ} (hz : z + t ∈ L.lattice) :
    meromorphicOrderAt (fun w ↦ L.translatedTheta t (a * w) / L.translatedTheta t w ^ q) z =
      (1 : WithTop ℤ) - q := by
  classical
  have h := sub_mem (hΛ _ hz) hat
  have haz : a * z + t ∈ L.lattice := by
    convert h using 1
    ring
  simp [L.meromorphicOrderAt_translatedTheta_comp_mul_div_pow ht a, haz, hz]

/-! ### Scaling under lattice homotheties -/

/-- *Homothety invariance of {name}`PeriodPair.translatedTheta`*: for every $`c : \mathbb{C}^x` and
$`t, z : \mathbb{C}`, {lean}`(c • L).translatedTheta (c * t) (c * z) = L.translatedTheta t z`. -/
@[simp]
theorem translatedTheta_smul (c : ℂˣ) (t z : ℂ) :
    (c • L).translatedTheta ((c : ℂ) * t) ((c : ℂ) * z) = L.translatedTheta t z := by
  simp only [translatedTheta_def, L.form_sigmaSignData_smul c, ← mul_add, L.reducedSigma_smul c]
  rw [mul_div_mul_left _ _ c.ne_zero]

/-- *Homothety invariance of twisted translates of {name}`PeriodPair.translatedTheta`*: for every
$`c : \mathbb{C}^x` and $`t, u, z : \mathbb{C}`,
$`(T_{c u} \theta_{c \cdot L, c t})(c z) = (T_u \theta_{L, t})(z)`. -/
theorem twistedTranslate_translatedTheta_smul (c : ℂˣ) (t u z : ℂ) :
    (ZLattice.sigmaSignData (c • L).lattice).twistedTranslate ((c : ℂ) * u)
        ((c • L).translatedTheta ((c : ℂ) * t)) ((c : ℂ) * z) =
      (ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) z := by
  simp only [AppellHumbertData.twistedTranslate_apply, L.form_sigmaSignData_smul c, ← mul_add,
    L.translatedTheta_smul c]

end PeriodPair
