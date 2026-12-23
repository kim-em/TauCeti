/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.SquarePartition
public import TauCeti.Analysis.Calculus.WittenLaplacian.Energy
public import TauCeti.Analysis.Calculus.WittenLaplacian.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The gap of the Witten Laplacian away from the ground states

Let $`f` be a function on $`\mathbb{R}^{\iota}` whose critical points $`p \in P` are nondegenerate
and, as for a metric that is Euclidean in Morse charts, have exact quadratic models: near $`p`,
$`f = f(p) + \sum_i a_i (x_i - p_i)^2 / 2` with every $`|a_i| \ge c > 0`. The number of negative
$`a_i` is the Morse index of $`p`
({name (scope := "TauCeti.Analysis.Calculus.Morse.Pi")}`TauCeti.morseIndex_diagonalQuadratic`).
Suppose also that away from these points $`|df|^2` is bounded below by $`c_0 > 0` and the Hessian is
bounded. This file proves Witten's localization estimate: for every degree $`m` that is not the
Morse index of a critical point, the quadratic form of the Witten Laplacian $`\Delta_t`
({name}`TauCeti.euclideanWittenLaplacian`) on compactly supported $`C^2` forms of degree $`m` is at
least $`(2 t c - K) \|\varphi\|^2` for large $`t`, where $`K` depends only on a partition of unity
adapted to $`P`
({forward}`TauCeti.mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`).
This gives the linear-in-$`t` gap estimate of Witten's proof of the weak Morse inequalities: in such
a degree no form has energy below a multiple of $`t`
({name (scope := "TauCeti.Analysis.Calculus.WittenLaplacian.Taylor")}`TauCeti.exists_forall_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul`,
in {module -checked}`TauCeti.Analysis.Calculus.WittenLaplacian.Taylor`). In every degree $`m` the
same bound $`(2 t c - K) \|\varphi\|^2` holds for the forms $`\varphi` whose localized pieces
$`J p \varphi` at the points $`p` of Morse index $`m` are orthogonal to the translated Gaussian
ground states of the quadratic models
({forward}`TauCeti.mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_orthogonal`). This
is the gap above the ground states, from which
{module -checked}`TauCeti.Analysis.Calculus.WittenLaplacian.LowEnergy` bounds the dimension of the
low-energy forms of degree $`m` by the number of critical points of index $`m`.

The proof splits the quadratic form along a partition of unity by squares
$`J_0^2 + \sum_p (J p)^2 = 1` ({name}`TauCeti.exists_sq_add_sum_sq_eq_one`), with $`J p` supported
where $`f` is the quadratic model at $`p` and $`J_0` supported where $`|df|^2 \ge c_0`, by the IMS
localization formula {name}`TauCeti.integral_sum_euclideanWittenLaplacian_mul_eq`, in the form of
the lower bound {name}`TauCeti.sum_sub_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul`.
The commutator terms cost a constant $`K` independent of $`t`.

* *Near a critical point* the Witten Laplacian of $`f` agrees with that of the translated quadratic
  model, since it is a local operator ({name}`Filter.EventuallyEq.euclideanWittenLaplacian`)
  commuting with translations ({name}`TauCeti.euclideanWittenLaplacian_comp_add_right`). The
  harmonic-oscillator gap
  {name}`TauCeti.two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_diagonalQuadratic_mul`
  then bounds the part of $`J p \varphi` other than its component at the multi-index
  $`s_0(p) = \{i \mid a(p, i) < 0\}`, whose cardinality is the Morse index of $`p`, by $`2 t c`
  ({forward}`TauCeti.two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq`).
  If $`J p \varphi` is orthogonal to the translated ground state, the gap of the model above its
  ground state bounds all of $`J p \varphi` by $`2 t c`
  ({forward (full := TauCeti.two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal)}`two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal`).
* *Away from the critical points* the quadratic form of $`J_0 \varphi` is at least $`t^2 c_0 - t h`
  times its squared norm, by
  {name}`TauCeti.mul_integral_sum_sq_le_integral_sum_euclideanWittenLaplacian_mul`.

Together these give, for every compactly supported $`C^2` form $`\varphi` and $`t \ge 0`, a lower
bound for $`\int \langle \Delta_t \varphi, \varphi \rangle` by
$`2 t c \sum_p \|(J p \varphi)_{\ne s_0(p)}\|^2 + (t^2 c_0 - t h) \|J_0 \varphi\|^2 - K \|\varphi\|^2`
({forward}`TauCeti.le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`), where
$`(J p \varphi)_{\ne s_0(p)}` omits the single component indexed by the multi-index $`s_0(p)`. For a
form of degree $`m` that is no Morse index this component vanishes, and once $`t c_0 \ge 2 c + h`
the bound becomes $`(2 t c - K) \|\varphi\|^2`
({forward}`TauCeti.mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`).

The exact quadratic models are the Euclidean form of the standard metrics near critical points. For
a general function, the Taylor remainder of the Hessian approximation has to be estimated instead;
{module -checked}`TauCeti.Analysis.Calculus.WittenLaplacian.Taylor` does this in the degrees that
are no Morse index, and recovers the gap for exact quadratic models as a special case. The
statements concern the quadratic form on compactly supported forms, not the spectrum of a
self-adjoint realization of $`\Delta_t`.

## Main results

* {forward}`TauCeti.two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq`:
  the harmonic-oscillator gap for forms supported where $`f` is a translated quadratic model.
* {forward (full := TauCeti.two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal)}`two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal`:
  the gap above the ground state for forms supported where $`f` is a translated quadratic model.
* {forward}`TauCeti.le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`: the
  localized lower bound for the quadratic form of $`\Delta_t`.
* {forward}`TauCeti.mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_orthogonal`: the
  lower bound $`(2 t c - K) \|\varphi\|^2` for forms whose pieces at the critical points of their
  degree are orthogonal to the ground states.
* {forward}`TauCeti.mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`:
  the lower bound $`(2 t c - K) \|\varphi\|^2` in a degree that is no Morse index.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Texts and
  Monographs in Physics, Springer (1987), Chapter 11 (Witten's proof of the Morse inequalities,
  by IMS localization around the critical points).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The quadratic model near one point -/

/-- Let {lean}`f` be the translated quadratic model $`y \mapsto b + \sum_i a_i (y_i - p_i)^2 / 2`
near every point where the form {lean}`φ` does not vanish. Then the quadratic form of the Witten
Laplacian of {lean}`f` at {lean}`φ` is that of the model $`\sum_i a_i x_i^2 / 2` at the translated
form $`\varphi (\cdot + p)`. -/
private theorem integral_sum_euclideanWittenLaplacian_mul_eq_diagonalQuadratic
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {a p : ι → ℝ} {b : ℝ} (t : ℝ)
    (hf : ∀ x, φ x ≠ 0 → f =ᶠ[𝓝 x] fun y ↦ b + diagonalQuadratic a (y - p)) :
    ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s =
      ∫ x, ∑ s, euclideanWittenLaplacian (diagonalQuadratic a) t (fun y ↦ φ (y + p)) x s *
        φ (x + p) s := by
  set g : (ι → ℝ) → ℝ := fun y ↦ b + diagonalQuadratic a (y - p)
  -- Near every point where `φ` does not vanish, `f` is the translated quadratic model `g`.
  have hfg : ∀ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s =
      ∑ s, euclideanWittenLaplacian g t φ x s * φ x s := by
    intro x
    by_cases hx : φ x = 0
    · simp [hx]
    rw [((hf x hx).euclideanWittenLaplacian (EventuallyEq.refl _ φ) t).eq_of_nhds]
  -- Translating by `p` turns `g` into the model `b + ∑ᵢ aᵢ xᵢ² / 2`.
  have hg : euclideanWittenLaplacian (fun x ↦ g (x + p)) t (fun y ↦ φ (y + p)) =
      euclideanWittenLaplacian (diagonalQuadratic a) t (fun y ↦ φ (y + p)) := by
    simp only [g, add_sub_cancel_right]
    exact congrFun (euclideanWittenLaplacian_const_add b (diagonalQuadratic a) t) _
  rw [integral_congr_ae (Eventually.of_forall hfg), ← hg, euclideanWittenLaplacian_comp_add_right,
    ← integral_add_right_eq_self (fun x ↦ ∑ s, euclideanWittenLaplacian g t φ x s * φ x s) p]

/-- *The harmonic-oscillator gap near a critical point.* Let {lean}`φ` be a compactly supported
$`C^2` form such that, near every point where {lean}`φ` does not vanish, {lean}`f` is the translated
quadratic model $`y \mapsto b + \sum_i a_i (y_i - p_i)^2 / 2`. If $`c \le |a_i|` for every $`i` and
$`t \ge 0`, the part of {lean}`φ` other than its component at the multi-index
{forward_lean}`s₀ = {i | aᵢ < 0}`, whose cardinality is the Morse index, contributes at least
$`2 t c` times its squared norm to the quadratic form of the Witten Laplacian of {lean}`f`. -/
theorem two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {a p : ι → ℝ} {b t c : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i, c ≤ |a i|) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hf : ∀ x, φ x ≠ 0 → f =ᶠ[𝓝 x] fun y ↦ b + diagonalQuadratic a (y - p)) :
    2 * t * c *
        ∫ x, ∑ s ∈ Finset.univ.erase (Finset.univ.filter fun i ↦ a i < 0), φ x s ^ 2 ≤
      ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s := by
  rw [integral_sum_euclideanWittenLaplacian_mul_eq_diagonalQuadratic t hf,
    ← integral_add_right_eq_self
      (fun x ↦ ∑ s ∈ Finset.univ.erase (Finset.univ.filter fun i ↦ a i < 0), φ x s ^ 2) p]
  exact two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_diagonalQuadratic_mul
    (μ := volume) ht hc (hφ.comp (contDiff_id.add contDiff_const))
    (hφc.comp_homeomorph (Homeomorph.addRight p))

/-- *The gap above the ground state near a critical point.* Let {lean}`φ` be a compactly supported
$`C^2` form such that, near every point where {lean}`φ` does not vanish, {lean}`f` is the translated
quadratic model $`y \mapsto b + \sum_i a_i (y_i - p_i)^2 / 2`. If $`c \le |a_i|` for every $`i`,
$`t \ge 0`, and {lean}`φ` is orthogonal to the translated Gaussian ground state
$`\Psi_{0,s_0}(\cdot - p)` in the degree {forward_lean}`s₀ = {i | aᵢ < 0}` of the Morse index, then
the quadratic form of the Witten Laplacian of {lean}`f` at {lean}`φ` is at least
$`2 t c \int |\varphi|^2`. -/
theorem
    two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {a p : ι → ℝ} {b t c : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i, c ≤ |a i|) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hf : ∀ x, φ x ≠ 0 → f =ᶠ[𝓝 x] fun y ↦ b + diagonalQuadratic a (y - p))
    (horth : ∫ x, ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (x - p) s * φ x s = 0) :
    2 * t * c * ∫ x, ∑ s, φ x s ^ 2 ≤ ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s := by
  rw [← integral_add_right_eq_self _ p] at horth
  simp only [add_sub_cancel_right] at horth
  rw [integral_sum_euclideanWittenLaplacian_mul_eq_diagonalQuadratic t hf,
    ← integral_add_right_eq_self (fun x ↦ ∑ s, φ x s ^ 2) p]
  exact
    two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_diagonalQuadratic_of_orthogonal
    (μ := volume) ht hc (hφ.comp (contDiff_id.add contDiff_const))
    (hφc.comp_homeomorph (Homeomorph.addRight p)) horth

/-! ### Localization -/

/-- Away from the critical points, where $`|df|^2 \ge c_0` and
$`\sum_{i,j} |\partial_i \partial_j f| \le h`, the potential
$`t^2 |df|^2 - t |\operatorname{Hess} f|` bounds the quadratic form at the piece $`J_0 \varphi`
below by $`t \kappa \|J_0 \varphi\|^2` for $`t \ge 0` and $`\kappa + h \le t c_0`. -/
private theorem mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_smul_mul
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {J₀ : (ι → ℝ) → ℝ} {t c₀ h κ : ℝ}
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hJ₀ : ContDiff ℝ 2 J₀)
    (hc₀ : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 → c₀ ≤ ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2)
    (hh : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 →
      ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)| ≤ h)
    (ht : 0 ≤ t) (htc : κ + h ≤ t * c₀) :
    t * κ * ∫ x, ∑ s, (J₀ • φ) x s ^ 2 ≤
      ∫ x, ∑ s, euclideanWittenLaplacian f t (J₀ • φ) x s * (J₀ • φ) x s :=
  mul_mul_integral_sum_sq_le_integral_sum_euclideanWittenLaplacian_mul_of_add_le_mul
    (φ := J₀ • φ) (fun x hx ↦ hf x (tsupport_smul_subset_right J₀ φ hx)) (hJ₀.smul hφ)
    hφc.smul_left
    (fun x hx ↦ hc₀ x (Function.support_smul_subset_left J₀ φ hx)
      (Function.support_smul_subset_right J₀ φ hx))
    (fun x hx ↦ hh x (Function.support_smul_subset_left J₀ φ hx)
      (Function.support_smul_subset_right J₀ φ hx)) ht htc

/-- *Witten's localization estimate.* Let {lean}`φ` be a compactly supported $`C^2` form, {lean}`f`
a function that is $`C^2` on the support of {lean}`φ`, and {lean}`J₀`, $`J p` ($`p \in P`) $`C^2`
functions with $`J_0^2 + \sum_p (J p)^2 = 1` and
$`\sum_i (\partial_i J_0)^2 + \sum_p \sum_i (\partial_i J p)^2 \le K` wherever {lean}`φ` does not
vanish. Suppose that near every point where $`J p` does not vanish, {lean}`f` is the translated
quadratic model $`y \mapsto b(p) + \sum_i a(p, i) (y_i - p_i)^2 / 2` with every $`|a p i| \ge c`,
and that $`|df|^2 \ge c_0` and $`\sum_{i,j} |\partial_i \partial_j f| \le h` wherever $`J_0 \varphi`
does not vanish. Then for $`t \ge 0`

$`2 t c \sum_p \|(J p \varphi)_{\ne s_0(p)}\|^2 + (t^2 c_0 - t h) \|J_0 \varphi\|^2 - K \|\varphi\|^2 \le \int \langle \Delta_t \varphi, \varphi \rangle`,

where $`(J p \varphi)_{\ne s_0(p)}` omits the component at the multi-index
$`s_0(p) = \{i \mid a(p, i) < 0\}`, whose cardinality is the Morse index of $`p`, and
$`\|\psi\|^2 = \int \sum_s \psi_s^2`.
-/
theorem le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one {f : (ι → ℝ) → ℝ}
    {φ : (ι → ℝ) → Finset ι → ℝ} {P : Finset (ι → ℝ)} {J₀ : (ι → ℝ) → ℝ} {J : (ι → ℝ) → (ι → ℝ) → ℝ}
    {a : (ι → ℝ) → ι → ℝ} {b : (ι → ℝ) → ℝ} {t c c₀ h K : ℝ}
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hJ₀ : ContDiff ℝ 2 J₀) (hJ : ∀ p ∈ P, ContDiff ℝ 2 (J p))
    (hJ1 : ∀ x, φ x ≠ 0 → J₀ x ^ 2 + ∑ p ∈ P, J p x ^ 2 = 1)
    (hK : ∀ x, φ x ≠ 0 → ∑ i, fderiv ℝ J₀ x (Pi.single i 1) ^ 2 +
      ∑ p ∈ P, ∑ i, fderiv ℝ (J p) x (Pi.single i 1) ^ 2 ≤ K)
    (hmodel : ∀ p ∈ P, ∀ x, J p x ≠ 0 →
      f =ᶠ[𝓝 x] fun y ↦ b p + diagonalQuadratic (a p) (y - p))
    (hc : ∀ p ∈ P, ∀ i, c ≤ |a p i|)
    (hc₀ : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 → c₀ ≤ ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2)
    (hh : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 →
      ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)| ≤ h)
    (ht : 0 ≤ t) :
    2 * t * c * (∑ p ∈ P, ∫ x, ∑ s ∈ Finset.univ.erase (Finset.univ.filter fun i ↦ a p i < 0),
        (J p • φ) x s ^ 2) +
      (t ^ 2 * c₀ - t * h) * (∫ x, ∑ s, (J₀ • φ) x s ^ 2) - K * ∫ x, ∑ s, φ x s ^ 2 ≤
      ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s := by
  -- Away from the critical points, the coefficient `t (t c₀ - h) = t² c₀ - t h`.
  have h₀ := mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_smul_mul (κ := t * c₀ - h)
    hf hφ hφc hJ₀ hc₀ hh ht (sub_add_cancel _ _).le
  have key := add_sum_sub_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul hf
    (fun x _ ↦ hJ₀.contDiffAt) (fun p hp x _ ↦ (hJ p hp).contDiffAt) hφ hφc hJ1 hK h₀ fun p hp ↦
      two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq ht
        (hc p hp) ((hJ p hp).smul hφ) hφc.smul_left fun x hx ↦
        hmodel p hp x (Function.support_smul_subset_left (J p) φ hx)
  rw [← Finset.mul_sum] at key
  linarith

/-! ### The gap above the ground states -/

/-- The harmonic-oscillator gap at one critical point, for a form of degree {lean}`m`: if {lean}`φ`
is supported where {lean}`f` is the translated quadratic model at {lean}`p`, then the quadratic form
of the Witten Laplacian at {lean}`φ` is at least $`2 t c \|\varphi\|^2` when either {lean}`m` is not
the Morse index of {lean}`p`, or {lean}`φ` is orthogonal to the translated ground state. -/
private theorem two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_degree
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {a p : ι → ℝ} {b t c : ℝ} {m : ℕ}
    (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφm : ∀ x s, φ x s ≠ 0 → s.card = m)
    (hf : ∀ x, φ x ≠ 0 → f =ᶠ[𝓝 x] fun y ↦ b + diagonalQuadratic a (y - p))
    (horth : (Finset.univ.filter fun i ↦ a i < 0).card = m →
      ∫ x, ∑ s, diagonalQuadraticWittenEigenform a t 0
        (Finset.univ.filter fun i ↦ a i < 0) (x - p) s * φ x s = 0) :
    2 * t * c * ∫ x, ∑ s, φ x s ^ 2 ≤ ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s := by
  by_cases hm : (Finset.univ.filter fun i ↦ a i < 0).card = m
  · exact
      two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal
      ht hc hφ hφc hf (horth hm)
  -- In a degree other than the Morse index, the component at `{i | a i < 0}` vanishes.
  simpa only [sum_erase_sq_eq_sum_sq_of_card_ne hφm hm] using
    two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq ht hc hφ
      hφc hf

/-- *The gap of the Witten Laplacian above the ground states.* Under the hypotheses of
{name}`TauCeti.le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`, let {lean}`φ`
have degree {lean}`m`, and suppose that for every $`p \in P` of Morse index {lean}`m`, the number of
negative coefficients $`a(p, i)`, the localized piece $`J p \varphi` is orthogonal to the translated
Gaussian ground state $`\Psi_{0,s_0(p)}(\cdot - p)` of the quadratic model at $`p`. If $`t \ge 0`
and $`t c_0 \ge 2 c + h`, then
$`(2 t c - K) \|\varphi\|^2 \le \int \langle \Delta_t \varphi, \varphi \rangle`. -/
theorem mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_orthogonal
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {P : Finset (ι → ℝ)} {J₀ : (ι → ℝ) → ℝ}
    {J : (ι → ℝ) → (ι → ℝ) → ℝ} {a : (ι → ℝ) → ι → ℝ} {b : (ι → ℝ) → ℝ} {t c c₀ h K : ℝ}
    {m : ℕ} (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφm : ∀ x s, φ x s ≠ 0 → s.card = m) (hJ₀ : ContDiff ℝ 2 J₀)
    (hJ : ∀ p ∈ P, ContDiff ℝ 2 (J p))
    (hJ1 : ∀ x, φ x ≠ 0 → J₀ x ^ 2 + ∑ p ∈ P, J p x ^ 2 = 1)
    (hK : ∀ x, φ x ≠ 0 → ∑ i, fderiv ℝ J₀ x (Pi.single i 1) ^ 2 +
      ∑ p ∈ P, ∑ i, fderiv ℝ (J p) x (Pi.single i 1) ^ 2 ≤ K)
    (hmodel : ∀ p ∈ P, ∀ x, J p x ≠ 0 →
      f =ᶠ[𝓝 x] fun y ↦ b p + diagonalQuadratic (a p) (y - p))
    (hc : ∀ p ∈ P, ∀ i, c ≤ |a p i|)
    (horth : ∀ p ∈ P, (Finset.univ.filter fun i ↦ a p i < 0).card = m →
      ∫ x, ∑ s, diagonalQuadraticWittenEigenform (a p) t 0
        (Finset.univ.filter fun i ↦ a p i < 0) (x - p) s * (J p • φ) x s = 0)
    (hc₀ : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 → c₀ ≤ ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2)
    (hh : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 →
      ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)| ≤ h)
    (ht : 0 ≤ t) (htc : 2 * c + h ≤ t * c₀) :
    (2 * t * c - K) * ∫ x, ∑ s, φ x s ^ 2 ≤
      ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s := by
  -- IMS localization: away from the critical points `t² c₀ - t h ≥ 2 t c` bounds `J₀ φ` below,
  -- and at each critical point the harmonic-oscillator gap bounds `J p φ` below.
  refine sub_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one
    (κ := 2 * t * c) hf (fun x _ ↦ hJ₀.contDiffAt) (fun p hp x _ ↦ (hJ p hp).contDiffAt) hφ hφc
    hJ1 hK ?_ fun p hp ↦
      two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_degree ht (hc p hp)
        ((hJ p hp).smul hφ) hφc.smul_left (fun x s hx ↦ hφm x s (right_ne_zero_of_mul hx))
        (fun x hx ↦ hmodel p hp x (Function.support_smul_subset_left (J p) φ hx)) (horth p hp)
  rw [show 2 * t * c = t * (2 * c) by ring]
  exact mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_smul_mul hf hφ hφc hJ₀ hc₀ hh ht
    htc

/-! ### The gap in degrees with no critical point -/

/-- *The Witten Laplacian in a degree that is no Morse index.* Under the hypotheses of
{name}`TauCeti.le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one`, let {lean}`φ`
have degree {lean}`m`, where {lean}`m` is not the number of negative coefficients $`a(p, i)`, the
Morse index, of any $`p \in P`. If $`t \ge 0` and $`t c_0 \ge 2 c + h`, then
$`(2 t c - K) \|\varphi\|^2 \le \int \langle \Delta_t \varphi, \varphi \rangle`. -/
theorem mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_sq_add_sum_sq_eq_one
    {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ} {P : Finset (ι → ℝ)} {J₀ : (ι → ℝ) → ℝ}
    {J : (ι → ℝ) → (ι → ℝ) → ℝ} {a : (ι → ℝ) → ι → ℝ} {b : (ι → ℝ) → ℝ} {t c c₀ h K : ℝ}
    {m : ℕ} (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφm : ∀ x s, φ x s ≠ 0 → s.card = m) (hJ₀ : ContDiff ℝ 2 J₀)
    (hJ : ∀ p ∈ P, ContDiff ℝ 2 (J p))
    (hJ1 : ∀ x, φ x ≠ 0 → J₀ x ^ 2 + ∑ p ∈ P, J p x ^ 2 = 1)
    (hK : ∀ x, φ x ≠ 0 → ∑ i, fderiv ℝ J₀ x (Pi.single i 1) ^ 2 +
      ∑ p ∈ P, ∑ i, fderiv ℝ (J p) x (Pi.single i 1) ^ 2 ≤ K)
    (hmodel : ∀ p ∈ P, ∀ x, J p x ≠ 0 →
      f =ᶠ[𝓝 x] fun y ↦ b p + diagonalQuadratic (a p) (y - p))
    (hc : ∀ p ∈ P, ∀ i, c ≤ |a p i|)
    (hm : ∀ p ∈ P, (Finset.univ.filter fun i ↦ a p i < 0).card ≠ m)
    (hc₀ : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 → c₀ ≤ ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2)
    (hh : ∀ x, J₀ x ≠ 0 → φ x ≠ 0 →
      ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)| ≤ h)
    (ht : 0 ≤ t) (htc : 2 * c + h ≤ t * c₀) :
    (2 * t * c - K) * ∫ x, ∑ s, φ x s ^ 2 ≤
      ∫ x, ∑ s, euclideanWittenLaplacian f t φ x s * φ x s :=
  mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_orthogonal hf hφ hφc hφm hJ₀ hJ
    hJ1 hK hmodel hc (fun p hp hpm ↦ absurd hpm (hm p hp)) hc₀ hh ht htc

end TauCeti
