/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Expansion
public import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet form of a step measure on a group

A real function $`\mu` on a group $`G` (a step measure, with arbitrary support) makes $`G` a
network: the edge $`\{x, sx\}` carries the conductance $`\mu(s)`. The Dirichlet form of a real
function $`f` on $`G` is the energy $`E(f) = \frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) - f(x))^2`, a
{name}`tsum` over the steps $`s` of $`\mu(s)` times the squared $`\mathcal{l}^2` distance between
$`f` and its translate $`x \mapsto f(sx)`.

It links the walk operator $`f \mapsto \mu \star_r f` to the edge boundary of finite sets:

* for summable $`\mu` with sum $`m` and square-summable $`f`,
  $`E(f) = m \|f\|_2^2 - \langle \mu \star_r f, f \rangle`, so that for a probability $`\mu` the
  form measures how far the Rayleigh quotient $`\langle \mu \star_r f, f \rangle / \|f\|_2^2` falls
  short of $`1`; the companion identity
  $`\frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) + f(x))^2 = m \|f\|_2^2 + \langle \mu \star_r f, f \rangle`
  holds under the same hypotheses;
* the indicator of a finite set $`K` has energy $`E(1_K) = \sum_s \mu(s) |sK \setminus K|`, the edge
  boundary of $`K`, for every $`\mu`.

Through them the expansion constant $`\Phi(\mu)` is compared with the spectral radius of the walk:
for a probability $`\mu` they give
$`\operatorname{edgeBoundary}(\mu, K) / |K| = 1 - \langle \mu \star_r 1_K, 1_K \rangle / |K|`, and
for a general $`f` the two quadratic forms $`\frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) \mp f(x))^2`
are the factors of the Cauchy–Schwarz step that bounds the Rayleigh quotient of $`f` through the
edge boundaries of the superlevel sets of $`f^2`.

None of these identities needs $`\mu` to be symmetric, nonnegative or of mass one: for each step
$`s`, $`x \mapsto sx` is a bijection of $`G`, so
$`\sum_x (f(sx) - f(x))^2 = \sum_x (f(s^{-1}x) - f(x))^2`, and the latter sum pairs with the
convolution $`(\mu \star_r f)(x) = \sum_s \mu(s) f(s^{-1}x)`.

## Main definitions

* {forward}`TauCeti.dirichletForm` of $`\mu` and $`f`: the Dirichlet form
  $`\frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) - f(x))^2`.

## Main results

* {forward}`TauCeti.dirichletForm_nonneg`: for nonnegative $`\mu`, $`0 \le E(f)`.
* {forward}`TauCeti.dirichletForm_eq_mul_sq_l2Norm_sub_tsum`:
  $`E(f) = m \|f\|_2^2 - \langle \mu \star_r f, f \rangle`.
* {forward}`TauCeti.tsum_mul_tsum_add_sq_div_two_eq_mul_sq_l2Norm_add_tsum`:
  $`\frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) + f(x))^2 = m \|f\|_2^2 + \langle \mu \star_r f, f \rangle`.
* {forward}`TauCeti.dirichletForm_indicator_one`: $`E(1_K) = \operatorname{edgeBoundary}(\mu, K)`.

## References

* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §6.1 and §6.2 (the Dirichlet form of a network and the proof of Theorem 6.7).
-/

public section

open Finset DiscreteConvolution
open scoped Pointwise symmDiff

namespace TauCeti

variable {G : Type*} [Group G]

/-- The Dirichlet form $`E(f) = \frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) - f(x))^2` of a real
function {lean}`f` on a group, for the network whose edge $`\{x, sx\}` carries the conductance
$`\mu(s)`. Both sums are {name}`tsum`s, with the junk value $`0` for a family that is not summable.
-/
noncomputable def dirichletForm (μ f : G → ℝ) : ℝ :=
  (∑' s, μ s * ∑' x, (f (s * x) - f x) ^ 2) / 2

/-- The defining sum of {name}`dirichletForm`. -/
theorem dirichletForm_def (μ f : G → ℝ) :
    dirichletForm μ f = (∑' s, μ s * ∑' x, (f (s * x) - f x) ^ 2) / 2 :=
  (rfl)

/-- The Dirichlet form of a nonnegative {lean}`μ` is nonnegative. -/
theorem dirichletForm_nonneg {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (f : G → ℝ) :
    0 ≤ dirichletForm μ f :=
  div_nonneg (tsum_nonneg fun s ↦ mul_nonneg (h0 s) (tsum_nonneg fun _ ↦ sq_nonneg _))
    zero_le_two

/-- For a step {lean}`s`, the sum $`\sum_x F(sx, x)` over the edges $`\{x, sx\}` is also
$`\sum_x F(x, s^{-1}x)`, by the substitution $`x \mapsto sx`. -/
private theorem tsum_mul_left_eq_tsum_inv_mul (F : G → G → ℝ) (s : G) :
    ∑' x, F (s * x) x = ∑' x, F x (s⁻¹ * x) := by
  have h := (Equiv.mulLeft s).tsum_eq fun x ↦ F x (s⁻¹ * x)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left] at h
  exact h

/-- For a square-summable {lean}`f`, a step {lean}`s` and a real {lean}`c`,
$`\sum_x (f(s^{-1}x) + c f(x))^2 = (1 + c^2) \|f\|_2^2 + 2c \sum_x f(s^{-1}x) f(x)`. -/
private theorem tsum_inv_mul_add_mul_sq {f : G → ℝ} (hf : Summable fun x ↦ f x ^ 2) (c : ℝ)
    (s : G) :
    ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2 =
      (1 + c ^ 2) * l2Norm f ^ 2 + 2 * c * ∑' x, f (s⁻¹ * x) * f x := by
  have hs : Summable fun x ↦ f (s⁻¹ * x) ^ 2 := hf.comp_injective (mul_right_injective s⁻¹)
  have hm : Summable fun x ↦ f (s⁻¹ * x) * f x := summable_mul_of_summable_sq hs hf
  have he : ∑' x, f (s⁻¹ * x) ^ 2 = ∑' x, f x ^ 2 :=
    (Equiv.mulLeft s⁻¹).tsum_eq fun x ↦ f x ^ 2
  calc ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2
      = ∑' x, (f (s⁻¹ * x) ^ 2 + (c ^ 2 * f x ^ 2 + 2 * c * (f (s⁻¹ * x) * f x))) :=
        tsum_congr fun x ↦ by ring
    _ = (1 + c ^ 2) * l2Norm f ^ 2 + 2 * c * ∑' x, f (s⁻¹ * x) * f x := by
        rw [hs.tsum_add ((hf.mul_left _).add (hm.mul_left _)),
          (hf.mul_left _).tsum_add (hm.mul_left _), tsum_mul_left, tsum_mul_left, he, sq_l2Norm]
        ring

/-- For summable {lean}`μ` with sum {lean}`m`, square-summable {lean}`f` and a real {lean}`c`,
$`\sum_s \mu(s) \sum_x (f(s^{-1}x) + c f(x))^2 = (1 + c^2) m \|f\|_2^2 + 2c \langle \mu \star_r f, f \rangle`.
-/
private theorem tsum_mul_tsum_inv_mul_add_mul_sq {μ f : G → ℝ} {m : ℝ} (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) (c : ℝ) :
    ∑' s, μ s * ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2 =
      (1 + c ^ 2) * m * l2Norm f ^ 2 + 2 * c * ∑' x, (μ ⋆ᵣ f) x * f x := by
  -- The pairing `s ↦ μ(s) ∑ₓ f(s⁻¹x) f(x)` is summable over the steps.
  have hB : Summable fun s ↦ μ s * ∑' x, f (s⁻¹ * x) * f x :=
    (summable_mul_inv_mul_mul hμ.summable hf hf).prod_symm.prod.congr fun s ↦ by
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ mul_assoc _ _ _
  calc ∑' s, μ s * ∑' x, (f (s⁻¹ * x) + c * f x) ^ 2
      = ∑' s, ((1 + c ^ 2) * l2Norm f ^ 2 * μ s +
          2 * c * (μ s * ∑' x, f (s⁻¹ * x) * f x)) :=
        tsum_congr fun s ↦ by rw [tsum_inv_mul_add_mul_sq hf c]; ring
    _ = (1 + c ^ 2) * m * l2Norm f ^ 2 + 2 * c * ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [(hμ.summable.mul_left _).tsum_add (hB.mul_left _), tsum_mul_left, tsum_mul_left,
          hμ.tsum_eq, tsum_ringConvolution_mul_eq_tsum_mul_tsum hμ.summable hf hf]
        ring

/-- *The Dirichlet form and the walk operator.* For summable {lean}`μ` with sum {lean}`m` on a group
and square-summable {lean}`f`, $`E(f) = m \|f\|_2^2 - \langle \mu \star_r f, f \rangle`. For a
probability {lean}`μ` this is $`E(f) = \|f\|_2^2 - \langle \mu \star_r f, f \rangle`. -/
theorem dirichletForm_eq_mul_sq_l2Norm_sub_tsum {μ f : G → ℝ} {m : ℝ} (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) :
    dirichletForm μ f = m * l2Norm f ^ 2 - ∑' x, (μ ⋆ᵣ f) x * f x := by
  have h := tsum_mul_tsum_inv_mul_add_mul_sq hμ hf (-1)
  rw [dirichletForm_def]
  simp_rw [tsum_mul_left_eq_tsum_inv_mul (fun a b ↦ (f a - f b) ^ 2)]
  calc (∑' s, μ s * ∑' x, (f x - f (s⁻¹ * x)) ^ 2) / 2
      = (∑' s, μ s * ∑' x, (f (s⁻¹ * x) + -1 * f x) ^ 2) / 2 := by
        congr 1
        exact tsum_congr fun s ↦ congrArg (μ s * ·) (tsum_congr fun x ↦ by ring)
    _ = m * l2Norm f ^ 2 - ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [h]
        ring

/-- The companion of {name}`TauCeti.dirichletForm_eq_mul_sq_l2Norm_sub_tsum`: for summable {lean}`μ`
with sum {lean}`m` on a group and square-summable {lean}`f`,
$`\frac{1}{2} \sum_s \mu(s) \sum_x (f(sx) + f(x))^2 = m \|f\|_2^2 + \langle \mu \star_r f, f \rangle`.
-/
theorem tsum_mul_tsum_add_sq_div_two_eq_mul_sq_l2Norm_add_tsum {μ f : G → ℝ} {m : ℝ}
    (hμ : HasSum μ m) (hf : Summable fun x ↦ f x ^ 2) :
    (∑' s, μ s * ∑' x, (f (s * x) + f x) ^ 2) / 2 =
      m * l2Norm f ^ 2 + ∑' x, (μ ⋆ᵣ f) x * f x := by
  have h := tsum_mul_tsum_inv_mul_add_mul_sq hμ hf 1
  simp_rw [tsum_mul_left_eq_tsum_inv_mul (fun a b ↦ (f a + f b) ^ 2)]
  calc (∑' s, μ s * ∑' x, (f x + f (s⁻¹ * x)) ^ 2) / 2
      = (∑' s, μ s * ∑' x, (f (s⁻¹ * x) + 1 * f x) ^ 2) / 2 := by
        congr 1
        exact tsum_congr fun s ↦ congrArg (μ s * ·) (tsum_congr fun x ↦ by ring)
    _ = m * l2Norm f ^ 2 + ∑' x, (μ ⋆ᵣ f) x * f x := by
        rw [h]
        ring

/-- For a step {lean}`s` and a finite set {lean}`K`, the translate $`x \mapsto 1_K(sx)` of the
indicator of {lean}`K` differs from it on $`(s^{-1}K) \mathbin{\Delta} K`, a set of
$`2 |sK \setminus K|` points: $`\sum_x (1_K(sx) - 1_K(x))^2 = 2 |sK \setminus K|`. -/
private theorem tsum_indicator_mul_left_sub_sq [DecidableEq G] (K : Finset G) (s : G) :
    ∑' x, ((K : Set G).indicator (1 : G → ℝ) (s * x) - (K : Set G).indicator 1 x) ^ 2 =
      2 * (#((s • K) \ K) : ℝ) := by
  have hpt (x : G) :
      ((K : Set G).indicator (1 : G → ℝ) (s * x) - (K : Set G).indicator 1 x) ^ 2 =
        if x ∈ (s⁻¹ • K) ∆ K then 1 else 0 := by
    have hmem : s * x ∈ K ↔ x ∈ s⁻¹ • K := by
      rw [← Finset.inv_smul_mem_iff, inv_inv, smul_eq_mul]
    by_cases h1 : x ∈ s⁻¹ • K <;> by_cases h2 : x ∈ K <;>
      simp [Finset.mem_symmDiff, hmem, h1, h2]
  simp_rw [hpt]
  rw [tsum_eq_sum fun x hx ↦ ite_eq_right hx, Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx,
    Finset.sum_const, nsmul_one, card_inv_smul_finset_symmDiff, card_smul_finset_symmDiff]
  push_cast
  ring

/-- *The energy of an indicator is the edge boundary.* For every real {lean}`μ` on a group and every
finite {lean}`K`, $`E(1_K) = \operatorname{edgeBoundary}(\mu, K) = \sum_s \mu(s) |sK \setminus K|`.
-/
theorem dirichletForm_indicator_one (μ : G → ℝ) (K : Finset G) :
    dirichletForm μ ((K : Set G).indicator 1) = edgeBoundary μ K := by
  classical
  rw [dirichletForm_def, edgeBoundary_def]
  simp_rw [tsum_indicator_mul_left_sub_sq K, mul_left_comm _ (2 : ℝ), tsum_mul_left]
  ring

end TauCeti
