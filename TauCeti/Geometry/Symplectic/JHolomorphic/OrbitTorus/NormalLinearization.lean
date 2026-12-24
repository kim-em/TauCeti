/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization

import TauCeti.Analysis.Calculus.FDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal linearization of an orbit torus in the suspension cover

Let $`\varphi` be a diffeomorphism of a manifold preserving a symplectic form $`\sigma`, for example
a surface with an area form, and $`x` a periodic point of period $`d`. In the covering
$`(\mathbb{R} \times \mathbb{R}) \times V` of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, read
in a chart of the fibre with model space $`V`, the orbit torus of $`x` lifts to the constant section
$`u(s, t) = ((s, t), y_0)`. An $`s`-independent block almost complex structure is

$`J'_{(s, t), y}(a, b, w) = (-b, a, K(t, y) w)`,

and the source $`\mathbb{R} \times \mathbb{R}` carries $`j(a, b) = (-b, a)`. The section $`u` is
$`J'`-holomorphic ({forward}`TauCeti.cauchyRiemannOperator_prodMk_const_eq_zero`), and the range of
its derivative is the horizontal subspace $`\mathbb{R} \times \mathbb{R}`, the kernel of the
projection to $`V`, so the normal fibre of the torus is the vertical space $`V`.

This file computes the normal Cauchy–Riemann linearization of $`u`
({name}`TauCeti.normalCauchyRiemannLinearization`) on an arbitrary ambient lift $`\xi` of a normal
section. The term of the linearization that differentiates $`J'` vanishes, because
$`J'_p(a, b, 0) = (-b, a, 0)` does not depend on the point $`p`, so no differentiability of $`K` in
$`y` is needed. Writing $`v = pr_V \circ \xi` for the vertical part of the lift and
$`D v = \partial s v + K(t, y_0) \partial t v` for the vertical operator of the torus
({name}`TauCeti.orbitTorusVerticalOperator`), when $`K(t, y_0)` is a complex structure the
linearization at $`z = (s, t)` sends a source vector $`(a, b)` to the class of the vertical vector

$`-(a K(t, y_0) (D v)(z) + b (D v)(z))`

({forward}`TauCeti.normalCauchyRiemannLinearization_prodMk_const_apply`). It only depends on the
vertical part of the lift, and it vanishes exactly when $`(D v)(z) = 0`
({forward}`TauCeti.normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff`). The derivative
{name}`TauCeti.hasDerivAt_cauchyRiemannOperator_vertical` differentiates the defect along purely
vertical deformations; here the lift is arbitrary, as in the normal Cauchy–Riemann operator of an
embedded curve, which is built from the normal class of the linearization on a lift.

Consequently the twisted kernels of the normal linearization are those of the vertical operator
({forward (full := TauCeti.exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero)}`exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero`).
For a finite-dimensional fibre, a twisted lift whose vertical part is nonzero and whose normal
linearization vanishes everywhere exists exactly when $`\varepsilon_1 = 1` and
$`\det (\varepsilon_2 - P^n) = 0`, where $`P` is the linearized return map
({forward}`TauCeti.exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff`), and the normal
linearization has no nonzero twisted kernel on a cover of degree $`n` along the orbit, for all four
sign characters, exactly when $`\det (1 - P^{2 n}) \ne 0`
({forward}`TauCeti.forall_eq_zero_of_normalCauchyRiemannLinearization_eq_zero_iff`).

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E. Ionel and T. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158, Section 3.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized Cauchy–Riemann operator).
-/

public section

noncomputable section

open ContinuousLinearMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Linearization

variable {K : ℝ → V → V →L[ℝ] V} {y₀ : V} {ξ : ℝ × ℝ → (ℝ × ℝ) × V} {z : ℝ × ℝ}

/-- *The orbit torus is pseudoholomorphic in the suspension cover.* The constant section
$`z \mapsto (z, y_0)` is holomorphic for the block structure
$`(a, b, w) \mapsto (-b, a, K(t, y) w)`. -/
theorem cauchyRiemannOperator_prodMk_const_eq_zero (z : ℝ × ℝ) :
    cauchyRiemannOperator ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
      (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
      (fun z => (z, y₀)) z = 0 := by
  ext <;> simp [(hasFDerivAt_prodMk_left z y₀).fderiv]

/-- *The linearization of the orbit torus.* On an ambient lift {lean}`ξ`, the Cauchy–Riemann
linearization of the constant section $`z \mapsto (z, y_0)` for the block structure is
$`d\xi \circ j - J'(z, y_0) \circ d\xi`: the term differentiating the block structure vanishes,
because the block structure acts on horizontal vectors independently of the point. -/
theorem cauchyRiemannLinearization_prodMk_const_apply (w : ℝ × ℝ) :
    cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w =
      fderiv ℝ ξ z ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w) -
        ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K z.2 y₀) (fderiv ℝ ξ z w) := by
  set J' : (ℝ × ℝ) × V → (ℝ × ℝ) × V →L[ℝ] (ℝ × ℝ) × V :=
    fun p => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2)
  -- `J' p (w, 0)` does not depend on `p`, so the derivative of `J'` kills `(w, 0)`.
  have hJ : fderiv ℝ J' (z, y₀) (ξ z) (w, 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ J' (z, y₀)
    · have hc : HasFDerivAt (fun p => J' p (w, 0)) (0 : (ℝ × ℝ) × V →L[ℝ] (ℝ × ℝ) × V)
          (z, y₀) := by
        have : (fun p => J' p (w, 0)) = fun _ => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w, 0) := by
          funext p
          simp [J']
        rw [this]
        exact hasFDerivAt_const _ _
      have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((w, 0) : (ℝ × ℝ) × V) (z, y₀))
      simpa using congrArg (· (ξ z)) (h.unique hc)
    · simp [fderiv_zero_of_not_differentiableAt hd]
  rw [cauchyRiemannLinearization_apply, (hasFDerivAt_prodMk_left z y₀).fderiv, inl_apply, hJ,
    sub_zero]

/-- The vertical component of the linearization of the orbit torus on a lift {lean}`ξ`
differentiable at {lean}`z` is $`dv \circ j - K(t, y_0) \circ dv`, for the vertical part $`v` of
{lean}`ξ`. -/
theorem snd_cauchyRiemannLinearization_prodMk_const_apply (hξ : DifferentiableAt ℝ ξ z)
    (w : ℝ × ℝ) :
    (cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w).2 =
      fderiv ℝ (fun z => (ξ z).2) z ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) w) -
        K z.2 y₀ (fderiv ℝ (fun z => (ξ z).2) z w) := by
  rw [cauchyRiemannLinearization_prodMk_const_apply, fderiv.snd hξ]
  simp

/-- *The vertical component of the linearization is the vertical operator.* If $`K(t, y_0)` is a
complex structure, the vertical component of the linearization of the orbit torus on a lift
{lean}`ξ` differentiable at {lean}`z`, applied to a source vector $`(a, b)`, is
$`-(a K(t, y_0) (D v)(z) + b (D v)(z))`, where $`D = \partial s + K(t, y_0) \partial t` is the
vertical operator and $`v` the vertical part of {lean}`ξ`. -/
theorem snd_cauchyRiemannLinearization_prodMk_const_apply_eq_neg (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) (w : ℝ × ℝ) :
    (cauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w).2 =
      -(w.1 • K z.2 y₀ (orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) +
        w.2 • orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) := by
  obtain ⟨a, b⟩ := w
  have hjw : (-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ) (a, b) =
      a • stdComplexLineImag - b • stdComplexLineReal := by
    ext <;> simp [stdComplexLineReal, stdComplexLineImag]
  rw [snd_cauchyRiemannLinearization_prodMk_const_apply hξ, hjw,
    (fderiv ℝ (fun z => (ξ z).2) z).apply_stdComplexLine (a, b),
    orbitTorusVerticalOperator_apply]
  simp only [map_sub, map_add, map_smul, hKsq]
  module

/-- *The normal linearization of the orbit torus.* If $`K(t, y_0)` is a complex structure, the
normal Cauchy–Riemann linearization of the orbit torus $`z \mapsto (z, y_0)` on a lift {lean}`ξ`
differentiable at {lean}`z` sends a source vector $`(a, b)` to the normal class of the vertical
vector $`-(a K(t, y_0) (D v)(z) + b (D v)(z))`, where $`D = \partial s + K(t, y_0) \partial t` is
the vertical operator and $`v` the vertical part of {lean}`ξ`. In particular it only depends on the
vertical part of the lift. -/
theorem normalCauchyRiemannLinearization_prodMk_const_apply (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) (w : ℝ × ℝ) :
    normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z w =
      Submodule.mkQ _ ((0 : ℝ × ℝ),
        -(w.1 • K z.2 y₀ (orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z) +
          w.2 • orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z)) := by
  rw [normalCauchyRiemannLinearization_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, mem_range_fderiv_prodMk_const_iff, Prod.snd_sub,
    snd_cauchyRiemannLinearization_prodMk_const_apply_eq_neg hξ hKsq, sub_self]

/-- *The normal linearization of the orbit torus vanishes exactly where the vertical operator does.*
If $`K(t, y_0)` is a complex structure, the normal Cauchy–Riemann linearization of the orbit torus
$`z \mapsto (z, y_0)` on a lift {lean}`ξ` differentiable at {lean}`z` vanishes exactly when the
vertical operator $`\partial s + K(t, y_0) \partial t` vanishes at {lean}`z` on the vertical part of
{lean}`ξ`. -/
theorem normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff (hξ : DifferentiableAt ℝ ξ z)
    (hKsq : ∀ x, K z.2 y₀ (K z.2 y₀ x) = -x) :
    normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0 ↔
      orbitTorusVerticalOperator (fun t => K t y₀) (fun z => (ξ z).2) z = 0 := by
  constructor
  · intro h
    have h' := LinearMap.congr_fun h stdComplexLineImag
    rw [normalCauchyRiemannLinearization_prodMk_const_apply hξ hKsq, LinearMap.zero_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_range_fderiv_prodMk_const_iff] at h'
    simpa [stdComplexLineImag] using h'
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [normalCauchyRiemannLinearization_prodMk_const_apply hξ hKsq, h]
    simp only [map_zero, smul_zero, add_zero, neg_zero, Prod.mk_zero_zero, LinearMap.zero_apply]

end Linearization

section Kernel

variable {K : ℝ → V → V →L[ℝ] V} {y₀ : V}

/-- *Twisted kernels of the normal linearization.* Let $`K(t, y_0)` be a complex structure for every
$`t`. For any condition {lean}`Q` on vertical sections, such as a twisting condition, there is a
$`C^2` lift $`\xi` whose vertical part satisfies {lean}`Q` and on which the normal linearization of
the orbit torus $`z \mapsto (z, y_0)` vanishes everywhere exactly when there is a $`C^2` map $`v`
satisfying {lean}`Q` in the kernel of the vertical operator $`\partial s + K(t, y_0) \partial t`. -/
theorem
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (Q : (ℝ × ℝ → V) → Prop) :
    (∃ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ ∧ Q (fun z => (ξ z).2) ∧
      ∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) ↔
      ∃ v : ℝ × ℝ → V, ContDiff ℝ 2 v ∧ Q v ∧
        ∀ z, orbitTorusVerticalOperator (fun t => K t y₀) v z = 0 := by
  constructor
  · rintro ⟨ξ, hξ, hQ, hN⟩
    exact ⟨fun z => (ξ z).2, contDiff_snd.comp hξ, hQ, fun z =>
      (normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff
        ((hξ.differentiable (by norm_num)) z) (hKsq z.2)).1 (hN z)⟩
  · rintro ⟨v, hv, hQ, hD⟩
    refine ⟨fun z => (0, v z), contDiff_const.prodMk hv, hQ, fun z => ?_⟩
    exact (normalCauchyRiemannLinearization_prodMk_const_eq_zero_iff
      (differentiableAt_const _ |>.prodMk ((hv.differentiable (by norm_num)) z))
      (hKsq z.2)).2 (hD z)

variable [FiniteDimensional ℝ V] {σ : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V} {ℓ d ε₁ ε₂ : ℝ}

/-- *Twisted kernels of the normal linearization of an orbit torus.* Let {lean}`V` be a
finite-dimensional real vector space, and let the structures $`K(t) = K(t, y_0)` along the orbit
form a $`C^2` path of complex structures preserving an antisymmetric form {lean}`σ` which tames
$`K(0)`, and let the return map {lean}`P` preserve {lean}`σ` and satisfy the seam identity
$`P K(t + d) = K(t) P`, with $`d > 0`. On the cover with deck group spanned by $`(k \mathcal{l}, 0)`
and $`(a \mathcal{l}, n d)`, $`k, n \ge 1`, there is a $`C^2` lift whose vertical part is nonzero,
twisted by {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by {lean}`ε₂` along $`(a \mathcal{l}, n d)`
through {lean}`P`, and on which the normal linearization of the orbit torus vanishes everywhere,
exactly when $`\varepsilon_1 = 1` and $`\det (\varepsilon_2 - P^n) = 0`. -/
theorem exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff
    (hK2 : ContDiff ℝ 2 fun t => K t y₀)
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (hσK : ∀ t x y, σ (K t y₀ x) (K t y₀ y) = σ x y)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K 0 y₀ x)) (hPσ : ∀ x y, σ (P x) (P y) = σ x y)
    (hPK : ∀ t, P ∘L K (t + d) y₀ = K t y₀ ∘L P) (hℓ : 0 < ℓ) (hd : 0 < d) (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∃ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ ∧ (fun z => (ξ z).2) ≠ 0 ∧
      (∀ s t, (ξ (s + k * ℓ, t)).2 = ε₁ • (ξ (s, t)).2) ∧
      (∀ s t, (P ^ n) (ξ (s + a * ℓ, t + n * d)).2 = ε₂ • (ξ (s, t)).2) ∧
      ∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) ↔
      ε₁ = 1 ∧ LinearMap.det ((ε₂ • 1 - P ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0 := by
  rw [← exists_ne_zero_orbitTorusVerticalOperator_eq_zero_iff hK2 hKsq hσ hσK htame hPσ hPK hℓ hd
    hε₁ hε₂ hk hn a]
  have h :=
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
      hKsq fun v => v ≠ 0 ∧ (∀ s t, v (s + k * ℓ, t) = ε₁ • v (s, t)) ∧
        ∀ s t, (P ^ n) (v (s + a * ℓ, t + n * d)) = ε₂ • v (s, t)
  simpa only [and_assoc] using h

/-- *Nondegeneracy of the normal linearization of an orbit torus through twice the period.* Under
the hypotheses of {name}`TauCeti.exists_ne_zero_normalCauchyRiemannLinearization_eq_zero_iff`, every
$`C^2` lift whose vertical part is twisted by one of the four real sign characters of the cover with
deck group spanned by $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)`, and on which the normal
linearization of the orbit torus vanishes everywhere, has zero vertical part, exactly when
$`\det (1 - P^{2 n}) \ne 0`. -/
theorem forall_eq_zero_of_normalCauchyRiemannLinearization_eq_zero_iff
    (hK2 : ContDiff ℝ 2 fun t => K t y₀)
    (hKsq : ∀ t x, K t y₀ (K t y₀ x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (hσK : ∀ t x y, σ (K t y₀ x) (K t y₀ y) = σ x y)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K 0 y₀ x)) (hPσ : ∀ x y, σ (P x) (P y) = σ x y)
    (hPK : ∀ t, P ∘L K (t + d) y₀ = K t y₀ ∘L P) (hℓ : 0 < ℓ) (hd : 0 < d) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∀ ε₁ ε₂ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ∀ ξ : ℝ × ℝ → (ℝ × ℝ) × V, ContDiff ℝ 2 ξ →
      (∀ s t, (ξ (s + k * ℓ, t)).2 = ε₁ • (ξ (s, t)).2) →
      (∀ s t, (P ^ n) (ξ (s + a * ℓ, t + n * d)).2 = ε₂ • (ξ (s, t)).2) →
      (∀ z, normalCauchyRiemannLinearization ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))
        (fun p : (ℝ × ℝ) × V => ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ)).prodMap (K p.1.2 p.2))
        (fun z => (z, y₀)) ξ z = 0) → (fun z => (ξ z).2) = 0) ↔
      LinearMap.det ((1 - P ^ (2 * n) : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := by
  rw [← forall_eq_zero_of_orbitTorusVerticalOperator_eq_zero_iff hK2 hKsq hσ hσK htame hPσ hPK hℓ
    hd hk hn a]
  refine forall₂_congr fun ε₁ ε₂ => forall₂_congr fun _ _ => ?_
  have h :=
    exists_normalCauchyRiemannLinearization_eq_zero_iff_exists_orbitTorusVerticalOperator_eq_zero
      hKsq fun v => v ≠ 0 ∧ (∀ s t, v (s + k * ℓ, t) = ε₁ • v (s, t)) ∧
        ∀ s t, (P ^ n) (v (s + a * ℓ, t + n * d)) = ε₂ • v (s, t)
  -- Both sides say that the corresponding existential statement fails.
  constructor
  · intro hξ v hv hs ht hD
    by_contra hne
    obtain ⟨ξ, hξ2, ⟨hξne, hξs, hξt⟩, hN⟩ := h.2 ⟨v, hv, ⟨hne, hs, ht⟩, hD⟩
    exact hξne (hξ ξ hξ2 hξs hξt hN)
  · intro hv ξ hξ hs ht hN
    by_contra hne
    obtain ⟨v, hv2, ⟨hvne, hvs, hvt⟩, hD⟩ := h.1 ⟨ξ, hξ, ⟨hne, hs, ht⟩, hN⟩
    exact hvne (hv v hv2 hvs hvt hD)

end Kernel

end TauCeti
