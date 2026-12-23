/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-$`k` theta line on a complex torus

Fix $`\tau \in \mathbb{C}`, an integer level $`k` and real characteristics $`\alpha, \beta`. The
group $`\mathbb{Z} \times \mathbb{Z}` acts on $`\mathbb{C} \times \mathbb{C}` by
$`(m, n) \cdot (z, v) = (z + m + n \tau, e_{m,n}(z) v)` through the factor of automorphy
({forward}`TauCeti.thetaFactor`)

$`e_{m,n}(z) = \exp(2\pi i(m\alpha + n\beta) - \pi i k n^2 \tau - 2\pi i k n z)`,

whose generators are $`e_{1,0}(z) = \exp(2\pi i \alpha)` and
$`e_{0,1}(z) = \exp(2\pi i \beta - \pi i k \tau - 2\pi i k z)`. The cocycle law
$`e_{m + m', n + n'}(z) = e_{m,n}(z + m' + n' \tau) e_{m',n'}(z)`
({forward}`TauCeti.thetaFactor_add`) makes this a $`\mathbb{Z}^2`-action for every
$`\tau \in \mathbb{C}`. When $`\operatorname{Im} \tau \ne 0`, $`\mathbb{Z} + \tau\mathbb{Z}` is a
lattice in $`\mathbb{C}` and the quotient of $`\mathbb{C} \times \mathbb{C}` by this action is the
theta line of level $`k` and characteristics $`(\alpha, \beta)` on the complex torus
$`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`. The cocycle law uses that $`k` is an integer: for an
arbitrary real level $`k : \mathbb{R}`, the two ways of composing the $`1`- and $`\tau`-translations
differ by $`\exp(-2\pi i k)` ({forward}`TauCeti.thetaGeneratorFactor_mul_add_one_eq_exp_neg_mul`),
so they commute if and only if $`k` is an integer
({forward}`TauCeti.thetaGeneratorFactor_mul_add_one_eq_mul_iff_exists_intCast_eq`). Shifting
$`(\alpha, \beta)` by integers leaves {forward (full := TauCeti.thetaFactor)}`thetaFactor` invariant
({forward}`TauCeti.thetaFactor_add_intCast`). Functions $`s` on $`\mathbb{C}` satisfying
$`s(z + m + n\tau) = e_{m,n}(z) s(z)` for all $`(m, n) \in \mathbb{Z}^2` are precisely those
satisfying the two generator laws ({forward}`TauCeti.forall_add_eq_thetaFactor_mul_iff`).
Multiplying factors adds levels and characteristics
({forward}`TauCeti.thetaFactor_mul_thetaFactor`), corresponding to the tensor product of theta lines
when $`\operatorname{Im} \tau \ne 0`.

For $`\operatorname{Im} \tau \ne 0` the function
$`h(z) = \exp(-2\pi k (\operatorname{Im} z)^2 / \operatorname{Im} \tau)`
({forward}`TauCeti.thetaMetric`) satisfies $`h(z + \lambda) |e_\lambda(z)|^2 = h(z)`
({forward}`TauCeti.thetaMetric_add_mul_norm_thetaFactor_sq`), so it is a Hermitian metric on the
theta line: for two sections $`s, t` the pairing $`h \, s \, \overline{t}` is invariant under the
lattice, that is, it descends to the torus ({forward}`TauCeti.thetaMetric_add_mul_mul_conj`). For
$`\operatorname{Im} \tau \ne 0` the pointwise norm $`h |s|^2` of a continuous section is therefore
bounded ({forward}`TauCeti.exists_thetaMetric_mul_norm_sq_le`).

The Chern connection of $`h` on holomorphic sections is $`d + A \, dz` with
$`A = \partial \log h = 2\pi i k \operatorname{Im} z / \operatorname{Im} \tau`
({forward}`TauCeti.thetaConnectionForm`,
{forward}`TauCeti.wirtingerDeriv_apply_one_log_thetaMetric`), computed from the Wirtinger
derivatives $`\partial \operatorname{Im} = -i/2` and $`\bar\partial \operatorname{Im} = i/2`
({name}`TauCeti.wirtingerDeriv_apply_one_ofReal_im`,
{name}`TauCeti.conjWirtingerDeriv_apply_one_ofReal_im`). It is compatible with the factor of
automorphy: $`A(z + \lambda) + e_\lambda'(z) / e_\lambda(z) = A(z)`
({forward}`TauCeti.thetaConnectionForm_add_add_logDeriv_thetaFactor`), which is the transformation
law of a connection form under the transition function $`e_\lambda`, so the connection descends to
the theta line. Its curvature is $`\bar\partial A \, d\overline{z} \wedge dz` with
$`\bar\partial A = -\pi k / \operatorname{Im} \tau`
({forward}`TauCeti.conjWirtingerDeriv_apply_one_thetaConnectionForm`). In the real coordinates
$`z = q + \tau p`, $`d\overline{z} \wedge dz = 2i \operatorname{Im} \tau \, dq \wedge dp`, so the
curvature is $`-2\pi i k \, dq \wedge dp`; this is $`-(i/\hbar) \omega` for the symplectic form
$`\omega = 2\pi\hbar k \, dq \wedge dp`, so the theta line of level $`k` is a prequantum line of
$`\omega`.

## Main definitions

* {forward_lean}`TauCeti.thetaFactor k τ α β m n z`: the factor of automorphy $`e_{m,n}(z)`.
* {forward_lean}`TauCeti.thetaMetric k τ z`: the Hermitian metric
  $`\exp(-2\pi k (\operatorname{Im} z)^2 / \operatorname{Im} \tau)`.
* {forward_lean}`TauCeti.thetaConnectionForm k τ z`: the $`dz`-coefficient
  $`2\pi i k \operatorname{Im} z / \operatorname{Im} \tau` of its Chern connection form.

## Main results

* {forward}`TauCeti.thetaFactor_add`: the cocycle law.
* {forward}`TauCeti.thetaFactor_add_intCast_left`, {forward}`TauCeti.thetaFactor_add_intCast_right`,
  and {forward}`TauCeti.thetaFactor_add_intCast`: shifting characteristics by integers leaves
  {forward (full := TauCeti.thetaFactor)}`thetaFactor` unchanged.
* {forward}`TauCeti.thetaFactor_mul_thetaFactor`: multiplying factors adds levels and
  characteristics.
* {forward}`TauCeti.thetaGeneratorFactor_mul_add_one_eq_exp_neg_mul` and
  {forward}`TauCeti.thetaGeneratorFactor_mul_add_one_eq_mul_iff_exists_intCast_eq`: integrality
  obstruction at real level.
* {forward}`TauCeti.forall_add_eq_thetaFactor_mul_iff`: the $`\mathbb{Z}^2`-automorphy law is
  equivalent to the two generator laws.
* {forward}`TauCeti.thetaMetric_add_mul_norm_thetaFactor_sq`,
  {forward}`TauCeti.thetaMetric_add_mul_mul_conj`, {forward}`TauCeti.thetaMetric_add_mul_norm_sq`:
  the metric descends to the torus.
* {forward}`TauCeti.exists_thetaMetric_mul_norm_sq_le`: continuous sections have bounded pointwise
  norm.
* {forward}`TauCeti.wirtingerDeriv_apply_one_log_thetaMetric`,
  {forward}`TauCeti.thetaConnectionForm_add_add_logDeriv_thetaFactor`,
  {forward}`TauCeti.conjWirtingerDeriv_apply_one_thetaConnectionForm`: the Chern connection form,
  its gauge law, and its curvature.

## References

* David Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983,
  Chapter I, §§1–3 (theta functions with characteristics and their functional equations).
* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 2 (factors of
  automorphy, the canonical factor and its Hermitian metric).
-/

public section

open Complex ComplexConjugate Real

namespace TauCeti

variable (k : ℤ) (τ : ℂ) (α β : ℝ)

/-- The *factor of automorphy*
$`e_{m,n}(z) = \exp(2\pi i(m\alpha + n\beta) - \pi i k n^2 \tau - 2\pi i k n z)` for the
$`\mathbb{Z}^2`-action $`(m, n) \cdot z = z + m + n\tau` of level {lean}`k` and characteristics
$`(\alpha, \beta)`. When $`\operatorname{Im} \tau \ne 0`, $`\mathbb{Z} + \tau\mathbb{Z}` is a
lattice and this is the transition multiplier defining the level-{lean}`k` theta line on the complex
torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`.
-/
noncomputable def thetaFactor (m n : ℤ) (z : ℂ) : ℂ :=
  cexp (2 * π * I * (m * α + n * β) - π * I * k * n ^ 2 * τ - 2 * π * I * k * n * z)

theorem thetaFactor_def (m n : ℤ) (z : ℂ) :
    thetaFactor k τ α β m n z =
      cexp (2 * π * I * (m * α + n * β) - π * I * k * n ^ 2 * τ - 2 * π * I * k * n * z) :=
  (rfl)

variable {k τ α β}

@[simp]
theorem thetaFactor_ne_zero (m n : ℤ) (z : ℂ) : thetaFactor k τ α β m n z ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem thetaFactor_zero_zero (z : ℂ) : thetaFactor k τ α β 0 0 z = 1 := by
  simp [thetaFactor_def]

/-- The factor of the first generator $`(1, 0)` (translation by $`1`). -/
@[simp]
theorem thetaFactor_one_zero (z : ℂ) : thetaFactor k τ α β 1 0 z = cexp (2 * π * I * α) := by
  simp [thetaFactor_def]

/-- The factor of the second generator $`(0, 1)` (translation by {lean}`τ`). -/
@[simp]
theorem thetaFactor_zero_one (z : ℂ) :
    thetaFactor k τ α β 0 1 z = cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) := by
  simp [thetaFactor_def]

/-- Shifting the first characteristic {lean}`α` by an integer leaves {name}`thetaFactor` unchanged.
-/
@[simp]
theorem thetaFactor_add_intCast_left (k : ℤ) (τ : ℂ) (α β : ℝ) (a m n : ℤ) (z : ℂ) :
    thetaFactor k τ (α + a) β m n z = thetaFactor k τ α β m n z := by
  simp only [thetaFactor_def]
  have h1 : cexp (((m * a : ℤ) : ℂ) * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (m * a)
  conv_rhs => rw [← mul_one (cexp _), ← h1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Shifting the second characteristic {lean}`β` by an integer leaves {name}`thetaFactor` unchanged.
-/
@[simp]
theorem thetaFactor_add_intCast_right (k : ℤ) (τ : ℂ) (α β : ℝ) (b m n : ℤ) (z : ℂ) :
    thetaFactor k τ α (β + b) m n z = thetaFactor k τ α β m n z := by
  simp only [thetaFactor_def]
  have h1 : cexp (((n * b : ℤ) : ℂ) * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (n * b)
  conv_rhs => rw [← mul_one (cexp _), ← h1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Shifting the characteristics $`(\alpha, \beta)` by integers leaves {name}`thetaFactor`
unchanged. -/
theorem thetaFactor_add_intCast (k : ℤ) (τ : ℂ) (α β : ℝ) (a b m n : ℤ) (z : ℂ) :
    thetaFactor k τ (α + a) (β + b) m n z = thetaFactor k τ α β m n z := by
  rw [thetaFactor_add_intCast_left, thetaFactor_add_intCast_right]

/-- *The cocycle law* $`e_{m + m', n + n'}(z) = e_{m,n}(z + m' + n'\tau) e_{m',n'}(z)` for
$`(m, n), (m', n') \in \mathbb{Z}^2`. It holds because the level {lean}`k` is an integer. -/
theorem thetaFactor_add (m n m' n' : ℤ) (z : ℂ) :
    thetaFactor k τ α β (m + m') (n + n') z =
      thetaFactor k τ α β m n (z + m' + n' * τ) * thetaFactor k τ α β m' n' z := by
  rw [thetaFactor_def, thetaFactor_def, thetaFactor_def, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k * n * m', by push_cast; ring⟩

/-- Multiplying factors of automorphy adds levels and characteristics (corresponding to tensor
product of theta lines when $`\operatorname{Im} \tau \ne 0`). -/
theorem thetaFactor_mul_thetaFactor (k' : ℤ) (α' β' : ℝ) (m n : ℤ) (z : ℂ) :
    thetaFactor k τ α β m n z * thetaFactor k' τ α' β' m n z =
      thetaFactor (k + k') τ (α + α') (β + β') m n z := by
  simp only [thetaFactor_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The modulus of the factor of automorphy:
$`|e_{m,n}(z)| = \exp(\pi k n (n \operatorname{Im} \tau + 2 \operatorname{Im} z))`. -/
theorem norm_thetaFactor (m n : ℤ) (z : ℂ) :
    ‖thetaFactor k τ α β m n z‖ = Real.exp (π * k * n * (n * τ.im + 2 * z.im)) := by
  rw [thetaFactor_def, Complex.norm_exp]
  congr 1
  simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im,
    intCast_re, intCast_im, re_ofNat, im_ofNat, sq]
  ring

/-- The factor of automorphy is holomorphic in {lean}`z`, with derivative
$`-2\pi i k n \, e_{m,n}(z)`. -/
theorem hasDerivAt_thetaFactor (m n : ℤ) (z : ℂ) :
    HasDerivAt (thetaFactor k τ α β m n)
      (-(2 * π * I * k * n) * thetaFactor k τ α β m n z) z := by
  have h : HasDerivAt (fun w : ℂ ↦
      2 * π * I * (m * α + n * β) - π * I * k * n ^ 2 * τ - 2 * π * I * k * n * w)
      (-(2 * π * I * k * n)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * π * I * k * n)).const_sub
      (2 * π * I * (m * α + n * β) - π * I * k * n ^ 2 * τ)
  rw [mul_comm]
  exact h.cexp

/-- The logarithmic derivative of the factor of automorphy is the constant $`-2\pi i k n`. -/
@[simp]
theorem logDeriv_thetaFactor (m n : ℤ) (z : ℂ) :
    logDeriv (thetaFactor k τ α β m n) z = -(2 * π * I * k * n) := by
  rw [logDeriv_apply, (hasDerivAt_thetaFactor m n z).deriv,
    mul_div_cancel_right₀ _ (thetaFactor_ne_zero m n z)]

/-- For an arbitrary real level $`k : \mathbb{R}`, composing the $`z \mapsto z + 1` and
$`z \mapsto z + \tau` automorphy factors in the two orders differs by the constant phase
$`\exp(-2\pi i k)`. -/
theorem thetaGeneratorFactor_mul_add_one_eq_exp_neg_mul (k : ℝ) (τ : ℂ) (α β : ℝ) (z : ℂ) :
    cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * (z + 1)) * cexp (2 * π * I * α) =
      cexp (-2 * π * I * k) *
        (cexp (2 * π * I * α) * cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z)) := by
  simp only [← Complex.exp_add]
  congr 1
  ring

/-- *Integrality obstruction for the torus automorphy factor.* The $`z \mapsto z + 1` and
$`z \mapsto z + \tau` generator factors at real level $`k : \mathbb{R}` satisfy the abelian
compatibility relation if and only if {lean}`k` is an integer. -/
theorem thetaGeneratorFactor_mul_add_one_eq_mul_iff_exists_intCast_eq (k : ℝ) (τ : ℂ) (α β : ℝ)
    (z : ℂ) :
    cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * (z + 1)) * cexp (2 * π * I * α) =
        cexp (2 * π * I * α) * cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) ↔
      ∃ n : ℤ, (n : ℝ) = k := by
  rw [thetaGeneratorFactor_mul_add_one_eq_exp_neg_mul]
  have hne :
      cexp (2 * π * I * α) * cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [mul_eq_right₀ hne, neg_mul, neg_mul, neg_mul, Complex.exp_neg, inv_eq_one,
    Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff]
  exact exists_congr fun _ => eq_comm

/-- The automorphy law propagates along the cocycle law: if it holds at $`(m, n)` and $`(m', n')`
it holds at $`(m + m', n + n')`. -/
private theorem add_eq_thetaFactor_mul_of_add {s : ℂ → ℂ} {m n m' n' : ℤ}
    (h : ∀ z, s (z + m + n * τ) = thetaFactor k τ α β m n z * s z)
    (h' : ∀ z, s (z + m' + n' * τ) = thetaFactor k τ α β m' n' z * s z) (z : ℂ) :
    s (z + ↑(m + m') + ↑(n + n') * τ) = thetaFactor k τ α β (m + m') (n + n') z * s z := by
  have hz := h (z + m' + n' * τ)
  have harg : z + m' + n' * τ + m + n * τ = z + ↑(m + m') + ↑(n + n') * τ := by
    push_cast
    ring
  rw [harg, h' z] at hz
  rw [hz, thetaFactor_add, mul_assoc]

/-- The pairs $`(m, n) \in \mathbb{Z}^2` at which a function satisfies the automorphy law form a
subgroup. -/
private noncomputable def automorphySubgroup (s : ℂ → ℂ) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | ∀ z, s (z + p.1 + p.2 * τ) = thetaFactor k τ α β p.1 p.2 z * s z}
  zero_mem' := fun z ↦ by simp
  add_mem' {p q} hp hq := add_eq_thetaFactor_mul_of_add hp hq
  neg_mem' {p} hp z := by
    have h0 := thetaFactor_add (k := k) (τ := τ) (α := α) (β := β) p.1 p.2 (-p.1) (-p.2) z
    have hs := hp (z + ↑(-p.1) + ↑(-p.2) * τ)
    simp only [add_neg_cancel, thetaFactor_zero_zero] at h0
    have harg : z + ↑(-p.1) + ↑(-p.2) * τ + p.1 + p.2 * τ = z := by
      push_cast
      ring
    rw [harg] at hs
    have hne := thetaFactor_ne_zero (k := k) (τ := τ) (α := α) (β := β) p.1 p.2
      (z + ↑(-p.1) + ↑(-p.2) * τ)
    simp only [Prod.fst_neg, Prod.snd_neg]
    apply mul_left_cancel₀ hne
    rw [← hs, ← mul_assoc, ← h0, one_mul]

private theorem mem_automorphySubgroup {s : ℂ → ℂ} {p : ℤ × ℤ} :
    p ∈ automorphySubgroup (k := k) (τ := τ) (α := α) (β := β) s ↔
      ∀ z, s (z + p.1 + p.2 * τ) = thetaFactor k τ α β p.1 p.2 z * s z :=
  Iff.rfl

/-- *Generator criterion for $`\mathbb{Z}^2`-automorphy.* For any $`\tau : \mathbb{C}`, a function
satisfies the $`\mathbb{Z}^2`-automorphy law $`s(z + m + n\tau) = e_{m,n}(z) s(z)` for every
$`(m, n) \in \mathbb{Z}^2` exactly when it satisfies it for the generators:
$`s(z + 1) = \exp(2\pi i \alpha) s(z)` and
$`s(z + \tau) = \exp(2\pi i \beta - \pi i k \tau - 2\pi i k z) s(z)` (defining a section of the
theta line when $`\operatorname{Im} \tau \ne 0`). -/
theorem forall_add_eq_thetaFactor_mul_iff {s : ℂ → ℂ} :
    (∀ (m n : ℤ) z, s (z + m + n * τ) = thetaFactor k τ α β m n z * s z) ↔
      (∀ z, s (z + 1) = cexp (2 * π * I * α) * s z) ∧
        ∀ z, s (z + τ) = cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) * s z := by
  refine ⟨fun h ↦ ⟨fun z ↦ by simpa using h 1 0 z, fun z ↦ by simpa using h 0 1 z⟩, ?_⟩
  rintro ⟨h1, hτ⟩ m n
  have h10 : ((1, 0) : ℤ × ℤ) ∈ automorphySubgroup (k := k) (τ := τ) (α := α) (β := β) s :=
    mem_automorphySubgroup.mpr fun z ↦ by simpa using h1 z
  have h01 : ((0, 1) : ℤ × ℤ) ∈ automorphySubgroup (k := k) (τ := τ) (α := α) (β := β) s :=
    mem_automorphySubgroup.mpr fun z ↦ by simpa using hτ z
  have hmn : ((m, n) : ℤ × ℤ) = m • ((1, 0) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ) := by simp
  have h := add_mem (zsmul_mem h10 m) (zsmul_mem h01 n)
  rw [← hmn] at h
  exact mem_automorphySubgroup.mp h

/-- The *Hermitian metric* $`h(z) = \exp(-2\pi k (\operatorname{Im} z)^2 / \operatorname{Im} \tau)`
of the level-{lean}`k` theta line on $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})`, in the
trivialization of its pull-back to $`\mathbb{C}`. -/
noncomputable def thetaMetric (k : ℤ) (τ z : ℂ) : ℝ :=
  Real.exp (-2 * π * k * z.im ^ 2 / τ.im)

theorem thetaMetric_def (z : ℂ) :
    thetaMetric k τ z = Real.exp (-2 * π * k * z.im ^ 2 / τ.im) :=
  (rfl)

theorem thetaMetric_pos (z : ℂ) : 0 < thetaMetric k τ z :=
  Real.exp_pos _

theorem continuous_thetaMetric : Continuous (thetaMetric k τ) := by
  simp only [funext thetaMetric_def]
  fun_prop

/-- *The metric descends*: $`h(z + \lambda) |e_\lambda(z)|^2 = h(z)` for every lattice vector
$`\lambda = m + n\tau`. -/
theorem thetaMetric_add_mul_norm_thetaFactor_sq (hτ : τ.im ≠ 0) (m n : ℤ) (z : ℂ) :
    thetaMetric k τ (z + m + n * τ) * ‖thetaFactor k τ α β m n z‖ ^ 2 = thetaMetric k τ z := by
  rw [thetaMetric_def, thetaMetric_def, norm_thetaFactor, sq (Real.exp _), ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  simp only [add_im, intCast_im, mul_im, intCast_re]
  field_simp
  ring

/-- *The Hermitian pairing of two sections descends to the torus*: if {lean}`s` and {lean}`t`
satisfy the automorphy law at the lattice vector $`\lambda = m + n\tau`, then
$`h(z + \lambda) s(z + \lambda) \overline{t(z + \lambda)} = h(z) s(z) \overline{t(z)}`. -/
theorem thetaMetric_add_mul_mul_conj (hτ : τ.im ≠ 0) {s t : ℂ → ℂ} {m n : ℤ} {z : ℂ}
    (hs : s (z + m + n * τ) = thetaFactor k τ α β m n z * s z)
    (ht : t (z + m + n * τ) = thetaFactor k τ α β m n z * t z) :
    (thetaMetric k τ (z + m + n * τ) : ℂ) * (s (z + m + n * τ) * conj (t (z + m + n * τ))) =
      thetaMetric k τ z * (s z * conj (t z)) := by
  rw [hs, ht, map_mul, ← thetaMetric_add_mul_norm_thetaFactor_sq (α := α) (β := β) hτ m n z,
    ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  ring

/-- *The pointwise norm of a section descends to the torus*: if {lean}`s` satisfies the automorphy
law at the lattice vector $`\lambda = m + n\tau`, then
$`h(z + \lambda) |s(z + \lambda)|^2 = h(z) |s(z)|^2`. -/
theorem thetaMetric_add_mul_norm_sq (hτ : τ.im ≠ 0) {s : ℂ → ℂ} {m n : ℤ} {z : ℂ}
    (hs : s (z + m + n * τ) = thetaFactor k τ α β m n z * s z) :
    thetaMetric k τ (z + m + n * τ) * ‖s (z + m + n * τ)‖ ^ 2 =
      thetaMetric k τ z * ‖s z‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj'] using thetaMetric_add_mul_mul_conj hτ hs hs

/-- *Sections have bounded pointwise norm.* For $`\operatorname{Im} \tau \ne 0`, a continuous
function satisfying the two automorphy laws of the theta line has bounded pointwise norm
$`h(z) |s(z)|^2`, since that norm is a continuous function on the compact torus. -/
theorem exists_thetaMetric_mul_norm_sq_le (hτ : τ.im ≠ 0) {s : ℂ → ℂ} (hc : Continuous s)
    (h1 : ∀ z, s (z + 1) = cexp (2 * π * I * α) * s z)
    (h2 : ∀ z, s (z + τ) = cexp (2 * π * I * β - π * I * k * τ - 2 * π * I * k * z) * s z) :
    ∃ C, ∀ z, thetaMetric k τ z * ‖s z‖ ^ 2 ≤ C := by
  have hs := forall_add_eq_thetaFactor_mul_iff.mpr ⟨h1, h2⟩
  -- The lattice `ℤ + τℤ` is that of the point `σ = ±τ` of the upper half-plane.
  obtain ⟨σ, ε, hε, rfl⟩ : ∃ (σ : UpperHalfPlane) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ τ = ε * σ := by
    rcases hτ.lt_or_gt with h | h
    · exact ⟨⟨-τ, by simpa using h⟩, -1, Or.inr rfl, by simp⟩
    · exact ⟨⟨τ, h⟩, 1, Or.inl rfl, by simp⟩
  have hper : ∀ z, ∀ w ∈ σ.periodPair.lattice, thetaMetric k (ε * σ) (z + w) * ‖s (z + w)‖ ^ 2 =
      thetaMetric k (ε * σ) z * ‖s z‖ ^ 2 := by
    intro z w hw
    obtain ⟨n, m, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hεε : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hnorm := thetaMetric_add_mul_norm_sq hτ (hs m (ε * n) z)
    have harg : z + m + ↑(ε * n) * (ε * σ) =
        z + (n * σ.periodPair.ω₁ + m * σ.periodPair.ω₂) := by
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
      push_cast
      linear_combination (n * σ : ℂ) * hεε
    rwa [harg] at hnorm
  obtain ⟨C, hC⟩ := (IsZLattice.isCompact_range_of_periodic σ.periodPair.lattice _
    (continuous_thetaMetric.mul (hc.norm.pow 2)) hper).isBounded.bddAbove
  exact ⟨C, fun z ↦ hC ⟨z, rfl⟩⟩

/-- The $`dz`-coefficient $`A(z) = 2\pi i k \operatorname{Im} z / \operatorname{Im} \tau` of the
Chern connection form of the metric {name}`TauCeti.thetaMetric` on the theta line: on holomorphic
sections the Chern connection is $`d + A \, dz`, with $`A = \partial \log h`
({forward}`TauCeti.wirtingerDeriv_apply_one_log_thetaMetric`). -/
noncomputable def thetaConnectionForm (k : ℤ) (τ z : ℂ) : ℂ :=
  2 * π * I * k * z.im / τ.im

theorem thetaConnectionForm_def (z : ℂ) :
    thetaConnectionForm k τ z = 2 * π * I * k * z.im / τ.im :=
  (rfl)

/-- *The Chern connection form*: $`\partial \log h = A`, where $`h` is the theta metric. -/
theorem wirtingerDeriv_apply_one_log_thetaMetric (z : ℂ) :
    wirtingerDeriv (fun w ↦ (Real.log (thetaMetric k τ w) : ℂ)) z 1 =
      thetaConnectionForm k τ z := by
  have hfun : (fun w ↦ (Real.log (thetaMetric k τ w) : ℂ)) =
      (-2 * π * k / τ.im : ℂ) • fun w : ℂ ↦ (w.im : ℂ) • (w.im : ℂ) := by
    funext w
    simp only [thetaMetric_def, Real.log_exp, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hd : DifferentiableAt ℝ (fun w : ℂ ↦ (w.im : ℂ)) z := by fun_prop
  rw [hfun, wirtingerDeriv_const_smul, smul_apply,
    wirtingerDeriv_smul_apply hd hd, wirtingerDeriv_apply_one_ofReal_im,
    thetaConnectionForm_def]
  simp only [smul_eq_mul]
  ring

/-- *The Chern connection descends to the theta line*:
$`A(z + \lambda) + e_\lambda'(z) / e_\lambda(z) = A(z)` for every lattice vector
$`\lambda = m + n\tau`, the transformation law of a connection form under the transition function
$`e_\lambda`. -/
theorem thetaConnectionForm_add_add_logDeriv_thetaFactor (hτ : τ.im ≠ 0) (m n : ℤ) (z : ℂ) :
    thetaConnectionForm k τ (z + m + n * τ) + logDeriv (thetaFactor k τ α β m n) z =
      thetaConnectionForm k τ z := by
  rw [logDeriv_thetaFactor, thetaConnectionForm_def, thetaConnectionForm_def]
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero]
  have : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  field_simp
  push_cast
  ring

/-- *The curvature of the theta line*: $`\bar\partial A = -\pi k / \operatorname{Im} \tau`. The
curvature form is $`\bar\partial A \, d\overline{z} \wedge dz`, which in the coordinates
$`z = q + \tau p` is $`-2\pi i k \, dq \wedge dp`. -/
theorem conjWirtingerDeriv_apply_one_thetaConnectionForm (z : ℂ) :
    conjWirtingerDeriv (thetaConnectionForm k τ) z 1 = -(π * k / τ.im) := by
  have hfun : thetaConnectionForm k τ = (2 * π * I * k / τ.im : ℂ) • fun w : ℂ ↦ (w.im : ℂ) := by
    funext w
    simp only [thetaConnectionForm_def, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, conjWirtingerDeriv_const_smul, smul_apply,
    conjWirtingerDeriv_apply_one_ofReal_im, smul_eq_mul]
  linear_combination (π * k / τ.im : ℂ) * I_sq

end TauCeti
