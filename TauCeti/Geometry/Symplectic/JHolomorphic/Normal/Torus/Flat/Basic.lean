/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeterminantSign
import Mathlib.Data.Int.Order.Units
import TauCeti.Analysis.Complex.QuasiPeriodic.CauchyRiemann
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal operator of a torus with a flat normal line

Let $`C = \mathbb{C} / \Lambda` be a torus, for a full lattice $`\Lambda \subseteq \mathbb{C}`. When
the normal line of an embedded square-zero torus carries a flat unitary connection, its normal
Cauchy–Riemann operator is, in a periodic unitary frame, the complex-linear operator
$`\bar{\partial} + c` with a constant coefficient $`c \in \mathbb{C}`. Its periodic solutions on the
plane are governed by the holonomy $`\exp(2i \operatorname{Im}(c \overline{\omega}))` of that flat
line around the periods $`\omega \in \Lambda`. This file computes the Fredholm realization
$`W^{1,p}(C, \mathbb{C}) \to L^p(C, \Lambda^{0,1})` of $`\bar{\partial} + c`
({name}`TauCeti.torusCauchyRiemannSobolevL` with constant coefficients), $`1 < p < \infty`, and its
determinant sign.

*Invertibility.* The realization of $`\bar{\partial} + c` is bijective exactly when the holonomy is
nontrivial, that is when $`\operatorname{Im}(c \overline{\omega})` is not an integer multiple of
$`\pi` for some $`\omega \in \Lambda`
({forward}`TauCeti.bijective_torusCauchyRiemannSobolevL_const_iff`). If the holonomy is nontrivial,
every periodic solution vanishes ({name}`TauCeti.eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero`), so
the realization is injective, and it has index $`0`
({name}`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`). If the holonomy is trivial, the twisted
exponential $`\exp(\overline{c} z - c \overline{z})` is a nonzero smooth periodic solution. Since
$`\bar{\partial} + c` is complex linear, an invertible realization has determinant sign $`1` for its
canonical orientation ({forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_const`).

*Irrational holonomy.* Taubes normalizes the flat normal line of a square-zero torus to have
holonomy of infinite order: $`\operatorname{Im}(c \overline{\omega_0}) / \pi` is irrational for some
period $`\omega_0`. Then the holonomy stays nontrivial after each of the operations under which the
four-twist labels of the torus are read
({name}`TauCeti.exists_mem_forall_im_mul_conj_ne_of_irrational`):

* passing to a finite covering torus $`\mathbb{C} / \Lambda'`, $`\Lambda'` of finite index, since a
  positive multiple of $`\omega_0` is a period of the cover;
* passing to a power $`N^j`, $`j \ne 0`, of the normal line, whose coefficient is $`j c`;
* twisting by a real sign line $`\chi`, whose phase frame adds the constant
  $`\pi i (c'(1) + i c'(i))` for a real linear form $`c'` lifting $`\chi`, with
  $`\exp (2\pi i c' \omega) = (-1)^{\chi} \omega`; it shifts
  $`\operatorname{Im}(c \overline{\omega}) / \pi` by the half-integer $`c' \omega`
  ({forward}`TauCeti.exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted`).

So on every finite cover, for every power $`j \ne 0` and every rational shift $`\kappa`, the
realization of the constant-coefficient operator $`\bar{\partial} + j c + \kappa` is invertible with
determinant sign $`1` ({forward}`TauCeti.bijective_torusCauchyRiemannSobolevL_of_irrational`,
{forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_irrational`). In the phase frame
of a sign twist the coefficient of the twisted operator becomes $`j c + \kappa` with such a
$`\kappa` ({name}`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`).
The consequence is that all four twisted determinant signs of such a torus and of each of its finite
covers are positive, Taubes's label $`(+, 0)`
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Label`). On the
divisor bundles $`N \oplus N^2 \oplus \cdots \oplus N^m` of a multiply covered torus, each leading
operator $`\bar{\partial} + j c`, $`1 \le j \le m`, is the case $`\kappa = 0`.

## Main results

* {forward}`TauCeti.bijective_torusCauchyRiemannSobolevL_const_iff`: the realization of
  $`\bar{\partial} + c` is invertible exactly when its holonomy is nontrivial.
* {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_const`: an invertible realization
  of $`\bar{\partial} + c` has determinant sign $`1`.
* {forward}`TauCeti.exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted`: the phase frame of a sign
  twist shifts the holonomy by a rational amount.
* {forward}`TauCeti.bijective_torusCauchyRiemannSobolevL_of_irrational`,
  {forward}`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_irrational`: for irrational
  holonomy, the flat normal operator on a finite cover, on a power and in a sign twist is invertible
  with determinant sign $`1`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893 (square-zero tori, their twisted normal operators and labels).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. *51* (1999), 203–334 (the flat normal model of a square-zero torus).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

/-! ### Holonomy of the flat line -/

/-- *The phase shift of a sign twist is a half-integer.* Let {lean}`c'` be a real linear form
lifting a sign character {lean}`χ` of {lean}`Λ`, $`\exp (2\pi i c' \omega) = (-1)^{\chi} \omega` for
$`\omega \in \Lambda`. The phase frame of {lean}`c'` adds the constant
$`\kappa = \pi i (c'(1) + i c'(i))` to the coefficient of a twisted operator, and
$`\operatorname{Im}(\kappa \overline{\omega}) = \pi c'(\omega)` is a rational multiple of $`\pi` for
every $`\omega \in \Lambda`. -/
theorem exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted {Λ : AddSubgroup ℂ}
    (c' : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ)) {γ : ℂ}
    (hγ : γ ∈ Λ) : ∃ q : ℚ, ((π * I * (c' 1 + I * c' I)) * conj γ).im = q * π := by
  -- `c' ω` is a half-integer, since `exp (2π i (2 c' ω)) = ((-1) ^ χ ω) ^ 2 = 1`.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * c' γ = k := by
    have h1 : cexp ((2 * c' γ : ℝ) * (2 * π * I)) = 1 := by
      have h2 := congrArg (· ^ 2) (hc' ⟨γ, hγ⟩)
      simp only [AddSubgroup.coe_subtype, ← Complex.exp_natCast_mul] at h2
      have hsq : (((-1 : ℤˣ) ^ χ ⟨γ, hγ⟩ : ℤˣ) : ℂ) ^ 2 = 1 := by
        norm_cast
        simp [Int.units_sq]
      rw [hsq] at h2
      rw [← h2]
      push_cast
      ring_nf
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨k, ?_⟩
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact_mod_cast mul_right_cancel₀ h2pi hk
  refine ⟨k / 2, ?_⟩
  -- `Im (π i (c' 1 + i c' i) conj ω) = π (Re ω c' 1 + Im ω c' i) = π c' ω`.
  have hγ' : c' γ = γ.re * c' 1 + γ.im * c' I := by
    conv_lhs => rw [show γ = γ.re • (1 : ℂ) + γ.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have him : ((π * I * (c' 1 + I * c' I)) * conj γ).im = π * c' γ := by
    rw [hγ']
    simp only [mul_im, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, conj_re,
      conj_im]
    ring
  rw [him, show c' γ = k / 2 by linarith]
  push_cast
  ring

/-! ### The realization of $`\bar{\partial} + c` -/

/-- For trivial holonomy, the twisted exponential $`\exp(\overline{c} z - c \overline{z})` is a
smooth {lean}`Λ`-periodic solution of $`\partial\operatorname{bar}(v) + c(v) = 0`. -/
private theorem cexp_mem_signTwisted_inf_contDiffCauchyRiemannKernel {Λ : AddSubgroup ℂ} {c : ℂ}
    (h : ∀ γ ∈ Λ, ∃ n : ℤ, (c * conj γ).im = n * π) :
    (fun z ↦ cexp (conj c * z - conj (conj c) * conj z)) ∈
      signTwisted ℝ Λ.subtype 0 ⊓ contDiffCauchyRiemannKernel (fun _ ↦ c) (fun _ ↦ 0) := by
  refine Submodule.mem_inf.2 ⟨mem_signTwisted_zero.2 fun g z ↦ ?_,
    mem_contDiffCauchyRiemannKernel.2 ⟨mem_cauchyRiemannKernel.2 ⟨?_, fun z ↦ ?_⟩,
      contDiff_cexp_mul_sub_conj_mul_conj _⟩⟩
  · obtain ⟨n, hn⟩ := h g g.property
    -- The holonomy `exp (2i Im (conj c ω)) = exp (-2nπ i)` is trivial.
    have him : (conj c * Λ.subtype g).im = -(n * π) := by
      rw [show conj c * Λ.subtype g = conj (c * conj (g : ℂ)) by simp [mul_comm], conj_im, hn]
    rw [cexp_mul_add_sub_conj_mul_conj_add, him]
    have h1 : cexp (((2 * -(n * π) : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-n, by push_cast; ring⟩
    rw [h1, one_mul]
  · exact (contDiff_cexp_mul_sub_conj_mul_conj (n := 1) _).differentiable one_ne_zero
  · rw [conjWirtingerDeriv_cexp_mul_sub_conj_mul_conj, conj_conj]
    ring

section Realization

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The realization of $`\bar{\partial} + c` is invertible exactly when its holonomy is
nontrivial.* For a full lattice $`\Lambda \subseteq \mathbb{C}`, $`c \in \mathbb{C}` and
$`1 < p < \infty`, the realization
$`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \to L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` of
$`\bar{\partial} + c` is bijective if and only if $`\operatorname{Im}(c \overline{\omega})` is not
an integer multiple of $`\pi` for some $`\omega \in \Lambda`. -/
theorem bijective_torusCauchyRiemannSobolevL_const_iff [IsZLattice ℝ Λ.toIntSubmodule] (c : ℂ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective (torusCauchyRiemannSobolevL A (ν := fun _ ↦ c) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p) ↔ ∃ γ ∈ Λ, ∀ n : ℤ, (c * conj γ).im ≠ n * π := by
  refine ⟨fun hb ↦ ?_, fun ⟨ω₀, hω₀Λ, hω₀⟩ ↦ ?_⟩
  · -- For trivial holonomy the kernel contains the twisted exponential, which is not zero.
    by_contra! h
    set e := kerTorusCauchyRiemannSobolevLEquiv A (ν := fun _ ↦ c) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const hp
    set w := e.symm ⟨_, cexp_mem_signTwisted_inf_contDiffCauchyRiemannKernel h⟩
    have hw : w = 0 := Subtype.ext (hb.1 (by simp))
    have h0 := congrArg (fun u ↦ (e u : ℂ → ℂ) 0) hw
    simp [w] at h0
  · refine bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A _ _ hp hp_top
      (ker_torusCauchyRiemannSobolevL_eq_bot A _ _ hp ((Submodule.eq_bot_iff _).2 fun v hv ↦ ?_))
    obtain ⟨hper, hv⟩ := Submodule.mem_inf.1 hv
    obtain ⟨hv, heq⟩ := mem_cauchyRiemannKernel.1 hv
    exact eq_zero_of_conjWirtingerDeriv_add_mul_eq_zero (L := Λ.toIntSubmodule) hω₀Λ hω₀ hv
      (fun z ↦ by simpa using heq z) fun γ hγ z ↦ mem_signTwisted_zero.1 hper ⟨γ, hγ⟩ z

/-- *An invertible flat normal operator has determinant sign $`1`.* For a full lattice
$`\Lambda \subseteq \mathbb{C}` and $`c \in \mathbb{C}` such that
$`\operatorname{Im}(c \overline{\omega_0})` is not an integer multiple of $`\pi` for some
$`\omega_0 \in \Lambda`, the canonical orientation of the realization of the complex-linear operator
$`\bar{\partial} + c`, $`1 < p < \infty`, has determinant sign $`1`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_const [IsZLattice ℝ Λ.toIntSubmodule]
    {c ω₀ : ℂ} (hω₀Λ : ω₀ ∈ Λ) (hω₀ : ∀ n : ℤ, (c * conj ω₀).im ≠ n * π) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A (ν := fun _ ↦ c) contMDiff_const (μ := fun _ ↦ 0)
      contMDiff_const hp hp_top).detLineSign = 1 :=
  detLineSign_torusCanonicalDetLineOrientation_zero hp hp_top
    ((bijective_torusCauchyRiemannSobolevL_const_iff A c hp hp_top).2 ⟨ω₀, hω₀Λ, hω₀⟩)

/-! ### Irrational holonomy -/

variable [IsZLattice ℝ Λ.toIntSubmodule] {L : AddSubgroup ℂ} {c κ ω₀ : ℂ}

/-- *The flat normal operator of irrational holonomy is invertible on covers, powers and twists.*
Let $`\operatorname{Im}(c \overline{\omega_0}) / \pi` be irrational for a period {lean}`ω₀` of a
subgroup $`L \subseteq \mathbb{C}`, and let the full lattice {lean}`Λ` have finite index in
{lean}`L`. For every integer $`j \ne 0` and every $`\kappa \in \mathbb{C}` with
$`\operatorname{Im}(\kappa \overline{\omega}) / \pi` rational for $`\omega \in \Lambda`, such as the
phase shift of a sign twist ({name}`TauCeti.exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted`),
the realization of $`\bar{\partial} + j c + \kappa` on $`\mathbb{C} / \Lambda`, $`1 < p < \infty`,
is bijective. -/
theorem bijective_torusCauchyRiemannSobolevL_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / π)) (hidx : Λ.relIndex L ≠ 0) {j : ℤ} (hj : j ≠ 0)
    (hκ : ∀ γ ∈ Λ, ∃ q : ℚ, (κ * conj γ).im = q * π) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective (torusCauchyRiemannSobolevL A (ν := fun _ ↦ j * c + κ) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p) :=
  (bijective_torusCauchyRiemannSobolevL_const_iff A _ hp hp_top).2
    (exists_mem_forall_im_mul_conj_ne_of_irrational hω₀L hω₀ hidx hj hκ)

/-- *The flat normal operator of irrational holonomy has determinant sign $`1` on covers, powers and
twists.* Under the hypotheses of {name}`TauCeti.bijective_torusCauchyRiemannSobolevL_of_irrational`,
the canonical orientation of the realization of $`\bar{\partial} + j c + \kappa` on
$`\mathbb{C} / \Lambda` has determinant sign $`1`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / π)) (hidx : Λ.relIndex L ≠ 0) {j : ℤ} (hj : j ≠ 0)
    (hκ : ∀ γ ∈ Λ, ∃ q : ℚ, (κ * conj γ).im = q * π) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A (ν := fun _ ↦ j * c + κ) contMDiff_const
      (μ := fun _ ↦ 0) contMDiff_const hp hp_top).detLineSign = 1 :=
  detLineSign_torusCanonicalDetLineOrientation_zero hp hp_top
    (bijective_torusCauchyRiemannSobolevL_of_irrational A hω₀L hω₀ hidx hj hκ hp hp_top)

end Realization

end TauCeti
