/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.IntervalBound
public import TauCeti.Analysis.NeuralNetwork.Robustness.ReluEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear bound propagation through one hidden ReLU layer

The CROWN method certifies a one-hidden-layer network
$`f(x) = W_2 \operatorname{relu}(W_1 x + b_1) + b_2` by bounding a linear specification
$`c \cdot f(x)` of its output below by an affine function $`\Lambda \cdot x + \kappa` of its input.
Given bounds $`l \le W_1 x + b_1 \le u` on the pre-activations over a set $`S` of inputs (for
instance the interval bounds {name}`TauCeti.ibpAffine` on a box), each hidden neuron $`p` is
replaced by the affine function $`\operatorname{crownRelax}(a(p), l(p), u(p), \alpha(p))` of
{name}`TauCeti.crownRelax`, chosen according to the sign of its output coefficient $`a = c W_2`.
Pulling the resulting affine function of the hidden layer back through the first layer gives
$`\Lambda = (a * \lambda) W_1` and $`\kappa = (a * \lambda) \cdot b_1 + a \cdot \mu + c \cdot b_2`,
where $`(\lambda(p), \mu(p))` is the relaxation of the neuron $`p`.

On the box $`[x_0 - \varepsilon, x_0 + \varepsilon]`, the closed $`\ell^\infty` ball of radius
$`\varepsilon \ge 0` about $`x_0`, the affine function $`x \mapsto \Lambda \cdot x` has the least
value $`\Lambda \cdot x_0 - \varepsilon \sum_q |\Lambda(q)|`
({name}`TauCeti.isLeast_dotProduct_image_Icc`). Taking $`c = e_i - e_j` for each other class $`j`, a
positive least value of every such bound certifies the class $`i` on the box.

## Main declarations

* {forward}`TauCeti.crownBound`: the slope $`\Lambda` and the offset $`\kappa` of the CROWN lower
  bound.
* {forward}`TauCeti.crownBound_fst_dotProduct_add_snd_le`: the soundness of the CROWN lower bound.
* {forward}`TauCeti.crownBound_fst_dotProduct_add_snd_eq`: the bound is exact when every hidden
  neuron is active.
* {forward}`TauCeti.certifiedOn_of_crownBound`, {forward}`TauCeti.certifiedOn_Icc_of_crownBound`:
  the margin certificates on a set and on a box.

## References

* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866,
  Theorem 3.2 and Corollary 3.3, and Tables 2 and 3.
-/

public section

open Set Matrix

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {m n o : Type*} [Fintype m] [Fintype n]
  [Fintype o]

/-! ### The CROWN lower bound -/

omit [Fintype n] in
/-- The CROWN lower bound of the specification $`c \cdot f(x)` of the one-hidden-layer network
$`f(x) = W_2 \operatorname{relu}(W_1 x + b_1) + b_2`, for the pre-activation bounds
$`l \le W_1 x + b_1 \le u` and the lower slopes {lean}`α`. With the output coefficients $`a = c W_2`
of the hidden neurons and the relaxation
$`(\lambda(p), \mu(p)) = \operatorname{crownRelax}(a(p), l(p), u(p), \alpha(p))` of each hidden
neuron $`p`, it is the pair of the slope $`\Lambda = (a * \lambda) W_1` and the offset
$`\kappa = (a * \lambda) \cdot b_1 + a \cdot \mu + c \cdot b_2` of the affine lower bound
$`x \mapsto \Lambda \cdot x + \kappa`. -/
def crownBound (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) : (n → 𝕜) × 𝕜 :=
  ((fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ᵥ* W₁,
    (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ⬝ᵥ b₁ +
      (c ᵥ* W₂) ⬝ᵥ (fun p => (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂)

omit [Fintype n] in
/-- The slope of the CROWN lower bound: the coefficients $`a(p) \lambda(p)` of the relaxed hidden
layer, pulled back through the first layer. -/
theorem crownBound_fst (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 =
      (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ᵥ* W₁ :=
  (rfl)

omit [Fintype n] in
/-- The offset of the CROWN lower bound: the contributions of the first bias, of the intercepts
of the relaxed neurons and of the output bias. -/
theorem crownBound_snd (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ⬝ᵥ b₁ +
        (c ᵥ* W₂) ⬝ᵥ (fun p => (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂ :=
  (rfl)

variable {W₁ : Matrix m n 𝕜} {b₁ : m → 𝕜} {W₂ : Matrix o m 𝕜} {b₂ c : o → 𝕜}
  {l u α : m → 𝕜} {x : n → 𝕜}

/-- The CROWN lower bound at {lean}`x` is the relaxed hidden layer evaluated at the pre-activation
{lean}`W₁ *ᵥ x + b₁`, plus the contribution {lean}`c ⬝ᵥ b₂` of the output bias. -/
private theorem crownBound_fst_dotProduct_add_snd_eq_sum (x : n → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      ∑ p, (c ᵥ* W₂) p * ((crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1 *
        (W₁ *ᵥ x + b₁) p + (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂ := by
  rw [crownBound_fst, crownBound_snd, ← dotProduct_mulVec, ← add_assoc, ← add_assoc,
    ← dotProduct_add]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- *Soundness of the CROWN lower bound.* If the pre-activation {lean}`W₁ *ᵥ x + b₁` lies between
{lean}`l` and {lean}`u`, then the affine function $`x \mapsto \Lambda \cdot x + \kappa` given by
{name}`crownBound` is at most the specification $`c \cdot f(x)` of the network
$`f(x) = W_2 \operatorname{relu}(W_1 x + b_1) + b_2`. The slope $`\alpha p` must lie in $`[0, 1]`
only for an unstable neuron ($`l(p) < 0 < u(p)`) with a positive output coefficient $`(c W_2)(p)`,
the only case where it enters the bound. -/
theorem crownBound_fst_dotProduct_add_snd_le [IsStrictOrderedRing 𝕜]
    (hα : ∀ p, l p < 0 → 0 < u p → 0 < (c ᵥ* W₂) p → α p ∈ Icc 0 1)
    (hx : W₁ *ᵥ x + b₁ ∈ Icc l u) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 ≤
      c ⬝ᵥ (W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) := by
  rw [crownBound_fst_dotProduct_add_snd_eq_sum, dotProduct_add, dotProduct_mulVec]
  exact add_le_add_left
    (Finset.sum_le_sum fun p _ => mul_crownRelax_le (hα p) ⟨hx.1 p, hx.2 p⟩) _

/-- *Exactness of the CROWN lower bound on active neurons.* If every lower pre-activation bound
$`l(p)` is nonnegative, so that every hidden neuron is active on the inputs considered, then the
CROWN lower bound equals the specification $`c \cdot f(x)` wherever {lean}`l ≤ W₁ *ᵥ x + b₁`. -/
theorem crownBound_fst_dotProduct_add_snd_eq (hl : 0 ≤ l)
    (hx : l ≤ W₁ *ᵥ x + b₁) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      c ⬝ᵥ (W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) := by
  rw [crownBound_fst_dotProduct_add_snd_eq_sum, dotProduct_add, dotProduct_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlp : 0 ≤ l p := hl p
  simp only [crownRelax_of_nonneg hlp, max_eq_right (hlp.trans (hx p))]
  ring

/-! ### Margin certificates -/

variable [DecidableEq o] {i : o}

/-- *CROWN certificate.* Suppose that the pre-activations {lean}`W₁ *ᵥ x + b₁` of the inputs
$`x \in S` lie between {lean}`l` and {lean}`u`. If for every other class {lean}`j` the CROWN lower
bound of the gap $`f(x)_i - f(x)_j`, with the specification $`e_i - e_j` and the lower slopes
{lean}`α j`, is positive on {lean}`S`, then the network
$`f(x) = W_2 \operatorname{relu}(W_1 x + b_1) + b_2` is certified on {lean}`S` with class {lean}`i`.
-/
theorem certifiedOn_of_crownBound {W₁ : Matrix m n ℝ} {b₁ : m → ℝ} {W₂ : Matrix o m ℝ}
    {b₂ : o → ℝ} {l u : m → ℝ} {α : o → m → ℝ} {S : Set (n → ℝ)}
    (hα : ∀ j p, l p < 0 → 0 < u p → 0 < ((Pi.single i 1 - Pi.single j 1) ᵥ* W₂) p →
      α j p ∈ Icc 0 1)
    (hS : ∀ x ∈ S, W₁ *ᵥ x + b₁ ∈ Icc l u)
    (h : ∀ j, j ≠ i → ∀ x ∈ S,
      0 < (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 ⬝ᵥ x +
        (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).2) :
    CertifiedOn (fun x => W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) S i := by
  refine certifiedOn_iff.2 fun x hx j hj => sub_pos.1 ?_
  have h' := crownBound_fst_dotProduct_add_snd_le (b₂ := b₂) (hα j) (hS x hx)
  rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct] at h'
  exact (h j hj x hx).trans_le h'

/-- *CROWN certificate on an $`\ell^\infty` ball.* Suppose that the pre-activations
{lean}`W₁ *ᵥ x + b₁` of the inputs {lean}`x` in the box $`[x_0 - \varepsilon, x_0 + \varepsilon]`
lie between {lean}`l` and {lean}`u`. If for every other class {lean}`j` the least value
$`\Lambda \cdot x_0 + \kappa - \varepsilon \sum_q |\Lambda(q)|` on the box of the CROWN lower bound
$`(\Lambda, \kappa)` of the gap $`f(x)_i - f(x)_j` is positive, then the network
$`f(x) = W_2 \operatorname{relu}(W_1 x + b_1) + b_2` is certified on the box with class {lean}`i`.
-/
theorem certifiedOn_Icc_of_crownBound {W₁ : Matrix m n ℝ} {b₁ : m → ℝ} {W₂ : Matrix o m ℝ}
    {b₂ : o → ℝ} {l u : m → ℝ} {α : o → m → ℝ} {x₀ : n → ℝ} {ε : ℝ}
    (hα : ∀ j p, l p < 0 → 0 < u p → 0 < ((Pi.single i 1 - Pi.single j 1) ᵥ* W₂) p →
      α j p ∈ Icc 0 1)
    (hS : ∀ x ∈ Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε), W₁ *ᵥ x + b₁ ∈ Icc l u)
    (h : ∀ j, j ≠ i →
      0 < (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 ⬝ᵥ x₀ +
        (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).2 -
          ε * ∑ q, |(crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 q|) :
    CertifiedOn (fun x => W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂)
      (Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε)) i := by
  refine certifiedOn_of_crownBound hα hS fun j hj x hx => (h j hj).trans_le ?_
  have h' := mem_lowerBounds_dotProduct_image_Icc
    (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 x₀ ε ⟨x, hx, rfl⟩
  linarith

/-! ### Examples -/

/-- The specification `c = 0` gives the zero lower bound. -/
example (W₁ : Matrix (Fin 2) (Fin 2) ℚ) (b₁ l u α : Fin 2 → ℚ) (W₂ : Matrix (Fin 2) (Fin 2) ℚ)
    (b₂ : Fin 2 → ℚ) : crownBound W₁ b₁ W₂ b₂ 0 l u α = (0, 0) := by
  ext p <;> simp [crownBound_fst, crownBound_snd, vecMul, dotProduct]

end TauCeti
