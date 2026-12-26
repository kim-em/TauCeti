/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed tensor products of Novikov modules

Let $`F_1 : S_1 \to \mathbb{R}` and $`F_2 : S_2 \to \mathbb{R}` be potentials. The _completed tensor
product_ of the completed combinations $`\operatorname{NovikovModule}(R, F_1)` and
$`\operatorname{NovikovModule}(R, F_2)` is the module of completed combinations of pairs of
generators, $`\operatorname{NovikovModule}(R, (q_1, q_2) \mapsto F_1(q_1) + F_2(q_2))`, for the sum
of the two potentials. The tensor product of $`a` and $`b` is the combination
$`(p_1, p_2) \mapsto a(p_1) b(p_2)`
({forward (full := TauCeti.NovikovModule.tensor)}`NovikovModule.tensor`). It is finite above every
threshold of the summed potential because the potentials are bounded above on the supports of $`a`
and $`b`.

This is not the algebraic tensor product: an element of the completed tensor product is in general
an infinite sum of tensor products. Its universal property concerns supported kernels. A product
kernel $`n : S_1 \to S_2 \to S_0 \to R` with potential bound $`F_0 p_0 \le F_1 p_1 + F_2 p_2 + C` is
the same datum as a one-input kernel on pairs of generators with potential bound $`C`. The bilinear
product of $`n` is the kernel map of that kernel precomposed with the tensor product
({forward (full := TauCeti.NovikovModule.kernelProduct_eq_kernelMap_tensor)}`NovikovModule.kernelProduct_eq_kernelMap_tensor`),
and a kernel map out of the completed tensor product is determined by its values on tensor products
({forward (full := TauCeti.NovikovModule.kernelMap_tensor_ext)}`NovikovModule.kernelMap_tensor_ext`).
Kernel maps act on both factors by the tensor product of kernels, $`m_1(p_1, q_1) m_2(p_2, q_2)`
({forward (full := TauCeti.NovikovModule.kernelMap_kernelTensor_tensor)}`NovikovModule.kernelMap_kernelTensor_tensor`).

For differentials $`\delta_1`, $`\delta_2` given by kernels and a degree function $`d_1` on the
generators of the first factor, the tensor differential has the Koszul kernel
$`\delta_1 \otimes 1 + (-1)^{d_1} \otimes \delta_2`
({forward (full := TauCeti.NovikovModule.tensorDifferential)}`NovikovModule.tensorDifferential`). On
homogeneous combinations it obeys the Leibniz rule
$`D (a \otimes b) = \delta_1 a \otimes b + (-1)^i a \otimes \delta_2 b`
({forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_tensor)}`NovikovModule.kernelMap_tensorDifferential_tensor`),
and if $`\delta_1` raises degree by one and both differentials square to zero then so does $`D`
({forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero)}`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`).
The sign is needed for this: the unsigned differential $`\delta_1 \otimes 1 + 1 \otimes \delta_2`,
which is the tensor differential of the zero degree function, applied twice to $`a \otimes b` gives
$`\delta_1 \delta_1 a \otimes b + 2 (\delta_1 a \otimes \delta_2 b) + a \otimes \delta_2 \delta_2 b`
({forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor)}`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor`,
in the namespace {name}`TauCeti.NovikovModule`), which is $`2 (\delta_1 a \otimes \delta_2 b) \ne 0`
when $`\delta_1 \delta_1 a = 0`, $`\delta_2 \delta_2 b = 0`, $`\delta_1 a \ne 0`,
$`\delta_2 b \ne 0` and the ground ring has no zero divisors and $`2 \ne 0`
({forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero)}`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero`).

Since a bilinear product is a kernel map out of the completed tensor product, a chain-level identity
such as the Leibniz rule $`\delta_0(a \star b) = \delta_1 a \star b + (-1)^i a \star \delta_2 b` of
a pair-of-pants product, or a chain homotopy $`f \circ g - h = \delta_0 \circ K + K \circ D` for a
degree $`-1` map $`K` out of the tensor product, is an identity between kernel maps on that module,
and so follows from the corresponding identity between kernels
({name (full := TauCeti.NovikovModule.kernelMap_kernelMap)}`NovikovModule.kernelMap_kernelMap`). The
universal property of the completed tensor product for continuous maps with potential shifts, and
its continuity, are in {module -checked}`TauCeti.RingTheory.NovikovModule.Tensor.Topology`.

## Main definitions

* {forward}`TauCeti.NovikovModule.tensor`: the completed tensor product of two completed
  combinations.
* {forward}`TauCeti.NovikovModule.kernelTensor`: the tensor product of two kernels.
* {forward}`TauCeti.NovikovModule.tensorDifferential`: the Koszul kernel of the tensor differential.

## Main results

* {forward}`TauCeti.NovikovModule.kernelProduct_eq_kernelMap_tensor`,
  {forward}`TauCeti.NovikovModule.kernelMap_tensor_ext`: kernel products are the kernel maps out of
  the completed tensor product, composed with the tensor product.
* {forward}`TauCeti.NovikovModule.kernelMap_tensor_single_ext`: a kernel map out of the completed
  tensor product is determined by its values on tensor products of point masses.
* {forward}`TauCeti.NovikovModule.kernelMap_kernelTensor_tensor`: kernel maps act factorwise on
  tensor products.
* {forward}`TauCeti.NovikovModule.kernelComp_tensorDifferential`: composing the tensor differential
  with a kernel out of the tensor product gives the Koszul sum of the two composites.
* {forward}`TauCeti.NovikovModule.tensor_mem_gradeBy`,
  {forward}`TauCeti.NovikovModule.degree_eq_of_tensorDifferential_ne_zero`: the tensor product adds
  degrees, and the tensor differential raises the total degree by one.
* {forward}`TauCeti.NovikovModule.kernelMap_tensorDifferential_eq_add`: the map of the tensor
  differential is the sum of the maps of its two Koszul summands.
* {forward}`TauCeti.NovikovModule.kernelMap_tensorDifferential_tensor`: the Leibniz rule for the
  tensor differential.
* {forward}`TauCeti.NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor`,
  {forward}`TauCeti.NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`:
  on tensor products the cross terms of the twice-applied tensor differential cancel, so it squares
  to zero.
* {forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor)}`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor`
  and
  {forward (full := TauCeti.NovikovModule.kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero)}`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero`,
  in the namespace {name}`TauCeti.NovikovModule`: without the Koszul sign the cross terms add up,
  and the tensor differential does not square to zero.
* {forward}`TauCeti.NovikovModule.tensor_eq_zero_iff`: over a ring without zero divisors, a tensor
  product vanishes exactly when one of its factors does.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product as a chain map out of the tensor product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ T₁ T₂ S₀ : Type*}

section Semiring

variable [Semiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- The coefficientwise product of two completed combinations is a completed combination of
pairs of generators, for the sum of the two potentials. -/
theorem mul_mem_prod (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    (fun q : S₁ × S₂ => a.val q.1 * b.val q.2) ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 :=
  mem_iff_finite_ge.2 fun T => (finite_setOf_le_add a b T).subset fun _ hq =>
    ⟨left_ne_zero_of_mul hq.1, right_ne_zero_of_mul hq.1, hq.2⟩

section KernelTensor

variable {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {C₁ C₂ : ℝ} {m₁ : S₁ → T₁ → R} {m₂ : S₂ → T₂ → R}

/-- The tensor product of a kernel {lean}`m₁` from {lean}`S₁` to {lean}`T₁` and a kernel {lean}`m₂`
from {lean}`S₂` to {lean}`T₂`: the coefficient from $`(p_1, p_2)` to $`(q_1, q_2)` is
$`m_1(p_1, q_1) m_2(p_2, q_2)`. -/
def kernelTensor (m₁ : S₁ → T₁ → R) (m₂ : S₂ → T₂ → R) (p : S₁ × S₂) (q : T₁ × T₂) : R :=
  m₁ p.1 q.1 * m₂ p.2 q.2

/-- A coefficient of a tensor product of kernels is the product of the coefficients. -/
@[simp]
theorem kernelTensor_apply (m₁ : S₁ → T₁ → R) (m₂ : S₂ → T₂ → R) (p : S₁ × S₂) (q : T₁ × T₂) :
    kernelTensor m₁ m₂ p q = m₁ p.1 q.1 * m₂ p.2 q.2 :=
  (rfl)

/-- *Potential bound of a tensor product of kernels.* The constants of the two potential bounds
add. -/
theorem potential_le_of_kernelTensor_ne_zero
    (hm₁ : ∀ p₁ q₁, m₁ p₁ q₁ ≠ 0 → G₁ q₁ ≤ F₁ p₁ + C₁)
    (hm₂ : ∀ p₂ q₂, m₂ p₂ q₂ ≠ 0 → G₂ q₂ ≤ F₂ p₂ + C₂) {p : S₁ × S₂} {q : T₁ × T₂}
    (h : kernelTensor m₁ m₂ p q ≠ 0) : G₁ q.1 + G₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (C₁ + C₂) := by
  have h₁ := hm₁ _ _ (left_ne_zero_of_mul h)
  have h₂ := hm₂ _ _ (right_ne_zero_of_mul h)
  linarith

/-- *Completed outputs of a tensor product of kernels.* The output at $`(p_1, p_2)` is the tensor
product of the outputs at $`p_1` and at $`p_2`. -/
theorem kernelTensor_mem (hmfin₁ : ∀ p₁, m₁ p₁ ∈ NovikovModule R G₁)
    (hmfin₂ : ∀ p₂, m₂ p₂ ∈ NovikovModule R G₂) (p : S₁ × S₂) :
    kernelTensor m₁ m₂ p ∈ NovikovModule R fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2 :=
  mul_mem_prod ⟨m₁ p.1, hmfin₁ p.1⟩ ⟨m₂ p.2, hmfin₂ p.2⟩

end KernelTensor

end Semiring

section CommSemiring

variable [CommSemiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

/-- The completed tensor product of completed combinations: the coefficient of a pair of
generators $`(p_1, p_2)` in the tensor product of $`a` and $`b` is $`a(p_1) b(p_2)`. -/
def tensor : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂ →ₗ[R]
    NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 :=
  LinearMap.mk₂ R (fun a b => ⟨_, mul_mem_prod a b⟩)
    (fun a a' b => Subtype.ext <| funext fun q => add_mul (a.val q.1) (a'.val q.1) (b.val q.2))
    (fun c a b => Subtype.ext <| funext fun q => mul_assoc c (a.val q.1) (b.val q.2))
    (fun a b b' => Subtype.ext <| funext fun q => mul_add (a.val q.1) (b.val q.2) (b'.val q.2))
    (fun c a b => Subtype.ext <| funext fun q => mul_left_comm (a.val q.1) c (b.val q.2))

/-- The coefficient of a pair of generators in a tensor product is the product of the
coefficients. -/
@[simp]
theorem tensor_apply_val (a : NovikovModule R F₁) (b : NovikovModule R F₂) (q : S₁ × S₂) :
    (tensor a b).val q = a.val q.1 * b.val q.2 :=
  (rfl)

/-- The tensor product of two point masses is the point mass at the pair of generators, with the
product coefficient. -/
@[simp]
theorem tensor_single [DecidableEq S₁] [DecidableEq S₂] (p₁ : S₁) (p₂ : S₂) (r₁ r₂ : R) :
    tensor (single p₁ r₁ : NovikovModule R F₁) (single p₂ r₂ : NovikovModule R F₂) =
      single (p₁, p₂) (r₁ * r₂) := by
  ext ⟨q₁, q₂⟩
  by_cases h₁ : q₁ = p₁ <;> by_cases h₂ : q₂ = p₂ <;> simp [h₁, h₂]

/-- Homogeneous tensor factors give a homogeneous tensor product, for the sum of the two degree
functions. -/
theorem tensor_mem_gradeBy {D : Type*} [Add D] {d₁ : S₁ → D} {d₂ : S₂ → D} {i j : D}
    {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j) :
    tensor a b ∈ gradeBy R _ (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) (i + j) := by
  rw [mem_gradeBy_iff] at ha hb ⊢
  intro q hq
  rw [tensor_apply_val] at hq
  rw [ha q.1 (left_ne_zero_of_mul hq), hb q.2 (right_ne_zero_of_mul hq)]

/-- Over a ring without zero divisors, a tensor product vanishes exactly when one of its factors
does. -/
@[simp]
theorem tensor_eq_zero_iff [NoZeroDivisors R] {a : NovikovModule R F₁} {b : NovikovModule R F₂} :
    tensor a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra! hab
  obtain ⟨p₁, hp₁⟩ := ne_zero_iff.1 hab.1
  obtain ⟨p₂, hp₂⟩ := ne_zero_iff.1 hab.2
  have := congrArg (fun x : NovikovModule R _ => x.val (p₁, p₂)) h
  simp only [tensor_apply_val] at this
  exact mul_ne_zero hp₁ hp₂ this

section Universal

variable {C C' : ℝ}

/-- *Kernel products factor through the completed tensor product.* The product of a supported
product kernel {lean}`n` is the kernel map of the same kernel, read as a one-input kernel on pairs
of generators, applied to the tensor product. The two potential bounds may have different constants.
-/
theorem kernelProduct_eq_kernelMap_tensor {n : S₁ → S₂ → S₀ → R}
    (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
    (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
    (hm : ∀ (q : S₁ × S₂) p₀, n q.1 q.2 p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin : ∀ q : S₁ × S₂, n q.1 q.2 ∈ NovikovModule R F₀)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelProduct hn hfin a b = kernelMap hm hmfin (tensor a b) := by
  ext p₀
  rw [kernelProduct_apply_val, kernelMap_apply_val]
  simp only [tensor_apply_val]

/-- *Kernel maps out of the completed tensor product are determined on tensor products of point
masses.* Two kernel maps out of the completed tensor product that agree on the tensor products
$`\operatorname{single}(p_1, 1) \otimes \operatorname{single}(p_2, 1)` coincide. -/
theorem kernelMap_tensor_single_ext [DecidableEq S₁] [DecidableEq S₂] {m m' : S₁ × S₂ → S₀ → R}
    (hm : ∀ (q : S₁ × S₂) p₀, m q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C)
    (hmfin : ∀ q, m q ∈ NovikovModule R F₀)
    (hm' : ∀ (q : S₁ × S₂) p₀, m' q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin' : ∀ q, m' q ∈ NovikovModule R F₀)
    (h : ∀ p₁ p₂, kernelMap hm hmfin (tensor (single p₁ 1) (single p₂ 1)) =
      kernelMap hm' hmfin' (tensor (single p₁ 1) (single p₂ 1))) :
    kernelMap hm hmfin = kernelMap hm' hmfin' := by
  refine (kernelMap_inj hm hmfin hm' hmfin').2
    (funext fun q => funext fun p₀ => ?_)
  have hq := congrArg (fun x => x.val p₀) (h q.1 q.2)
  simpa only [tensor_single, kernelMap_single_apply_val, one_mul] using hq

/-- *Kernel maps out of the completed tensor product are determined on tensor products.* Two
kernel maps out of the completed tensor product that agree on all tensor products of completed
combinations coincide. -/
theorem kernelMap_tensor_ext {m m' : S₁ × S₂ → S₀ → R}
    (hm : ∀ (q : S₁ × S₂) p₀, m q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C)
    (hmfin : ∀ q, m q ∈ NovikovModule R F₀)
    (hm' : ∀ (q : S₁ × S₂) p₀, m' q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin' : ∀ q, m' q ∈ NovikovModule R F₀)
    (h : ∀ a b, kernelMap hm hmfin (tensor a b) = kernelMap hm' hmfin' (tensor a b)) :
    kernelMap hm hmfin = kernelMap hm' hmfin' := by
  classical
  exact kernelMap_tensor_single_ext hm hmfin hm' hmfin' fun _ _ => h _ _

end Universal

section KernelTensor

variable {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {C₁ C₂ : ℝ} {m₁ : S₁ → T₁ → R} {m₂ : S₂ → T₂ → R}

/-- *Kernel maps act factorwise on tensor products.* The map of the tensor product of two kernels
sends the tensor product of {lean}`a` and {lean}`b` to the tensor product of their images. The
potential bound of the tensor product kernel may have any constant. -/
theorem kernelMap_kernelTensor_tensor
    (hm₁ : ∀ p₁ q₁, m₁ p₁ q₁ ≠ 0 → G₁ q₁ ≤ F₁ p₁ + C₁) (hmfin₁ : ∀ p₁, m₁ p₁ ∈ NovikovModule R G₁)
    (hm₂ : ∀ p₂ q₂, m₂ p₂ q₂ ≠ 0 → G₂ q₂ ≤ F₂ p₂ + C₂) (hmfin₂ : ∀ p₂, m₂ p₂ ∈ NovikovModule R G₂)
    {C : ℝ} (hm : ∀ p q, kernelTensor m₁ m₂ p q ≠ 0 → G₁ q.1 + G₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hmfin : ∀ p, kernelTensor m₁ m₂ p ∈ NovikovModule R fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelMap hm hmfin (tensor a b) = tensor (kernelMap hm₁ hmfin₁ a) (kernelMap hm₂ hmfin₂ b) := by
  ext ⟨q₁, q₂⟩
  rw [kernelMap_apply_val, finsum_curry _ (finite_support_mul_kernelMap hm (tensor a b) _),
    tensor_apply_val, kernelMap_apply_val, kernelMap_apply_val,
    finsum_mul' _ _ (finite_support_mul_kernelMap hm₁ a q₁)]
  refine finsum_congr fun p₁ => ?_
  rw [mul_finsum' _ _ (finite_support_mul_kernelMap hm₂ b q₂)]
  refine finsum_congr fun p₂ => ?_
  simp only [tensor_apply_val, kernelTensor_apply]
  ring

end KernelTensor

end CommSemiring

section Differential

variable [CommRing R] [DecidableEq S₁] [DecidableEq S₂] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- The kernel of the tensor differential for differentials with kernels {lean}`δ₁` and {lean}`δ₂`
and the degree function {lean}`d₁` on the generators of the first factor: the Koszul kernel
$`\delta_1 \otimes 1 + (-1)^{d_1} \otimes \delta_2`, whose second term is
$`(-1)^{d_1 p_1} \delta_2(p_2, q_2)` from $`(p_1, p_2)` to $`(p_1, q_2)`. -/
def tensorDifferential (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R) :
    S₁ × S₂ → S₁ × S₂ → R :=
  kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then 1 else 0) +
    kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂

/-- The tensor differential kernel is the sum of its two Koszul summands. -/
theorem tensorDifferential_eq_add (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R) :
    tensorDifferential d₁ δ₁ δ₂ =
      kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then 1 else 0) +
        kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂ :=
  (rfl)

/-- A coefficient of the tensor differential kernel. -/
theorem tensorDifferential_apply (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R)
    (p q : S₁ × S₂) :
    tensorDifferential d₁ δ₁ δ₂ p q =
      δ₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
        (if p.1 = q.1 then ((d₁ p.1).negOnePow : R) else 0) * δ₂ p.2 q.2 :=
  (rfl)

variable {d₁ : S₁ → ℤ} {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {C₁ C₂ : ℝ}

/-- *The tensor differential has degree one.* If {lean}`δ₁` and {lean}`δ₂` raise the degrees
{lean}`d₁` and {lean}`d₂` by one, then the tensor differential raises the total degree $`d_1 + d_2`
by one. -/
theorem degree_eq_of_tensorDifferential_ne_zero {d₂ : S₂ → ℤ}
    (hd₁ : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1) (hd₂ : ∀ p q, δ₂ p q ≠ 0 → d₂ q = d₂ p + 1)
    {p q : S₁ × S₂} (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :
    d₁ q.1 + d₂ q.2 = d₁ p.1 + d₂ p.2 + 1 := by
  rw [tensorDifferential_apply] at h
  by_cases h₁ : δ₁ p.1 q.1 * (if p.2 = q.2 then (1 : R) else 0) = 0
  · rw [h₁, zero_add] at h
    have h₂ : p.1 = q.1 := by
      by_contra hpq
      simp [hpq] at h
    rw [← h₂, hd₂ _ _ (right_ne_zero_of_mul h)]
    ring
  · have h₂ : p.2 = q.2 := by
      by_contra hpq
      simp [hpq] at h₁
    rw [← h₂, hd₁ _ _ (left_ne_zero_of_mul h₁)]
    ring

/-- *Composing with the tensor differential.* If only finitely many intermediate generators
contribute to each sum on the right, then the composite of the tensor differential with a kernel
{lean}`m` out of $`S_1 \times S_2` is the Koszul sum
$`\sum \delta_1(p_1, q_1)\, m((q_1, p_2), p_0) + (-1)^{d_1(p_1)} \sum \delta_2(p_2, q_2)\, m((p_1, q_2), p_0)`.
-/
theorem kernelComp_tensorDifferential (m : S₁ × S₂ → S₀ → R) (p₁ : S₁) (p₂ : S₂) (p₀ : S₀)
    (h₁ : (support fun q₁ => δ₁ p₁ q₁ * m (q₁, p₂) p₀).Finite)
    (h₂ : (support fun q₂ => δ₂ p₂ q₂ * m (p₁, q₂) p₀).Finite) :
    kernelComp (tensorDifferential d₁ δ₁ δ₂) m (p₁, p₂) p₀ =
      kernelComp δ₁ (fun q₁ => m (q₁, p₂)) p₁ p₀ +
        ((d₁ p₁).negOnePow : R) * kernelComp δ₂ (fun q₂ => m (p₁, q₂)) p₂ p₀ := by
  -- Each Koszul summand is supported on a slice through `(p₁, p₂)`.
  set f₁ : S₁ × S₂ → R := fun q => δ₁ p₁ q.1 * (if p₂ = q.2 then 1 else 0) * m q p₀
  set f₂ : S₁ × S₂ → R := fun q =>
    (if p₁ = q.1 then ((d₁ p₁).negOnePow : R) else 0) * δ₂ p₂ q.2 * m q p₀
  have hf₁ : (support f₁).Finite := (h₁.image fun q₁ => (q₁, p₂)).subset fun q hq => by
    obtain ⟨q₁, q₂⟩ := q
    by_cases e : p₂ = q₂
    · subst e
      exact ⟨q₁, by simpa [f₁] using hq, rfl⟩
    · simp [f₁, e] at hq
  have hf₂ : (support f₂).Finite := (h₂.image fun q₂ => (p₁, q₂)).subset fun q hq => by
    obtain ⟨q₁, q₂⟩ := q
    by_cases e : p₁ = q₁
    · subst e
      refine ⟨q₂, ?_, rfl⟩
      simpa [f₂, mul_assoc] using hq
    · simp [f₂, e] at hq
  have e₁ : ∑ᶠ q, f₁ q = kernelComp δ₁ (fun q₁ => m (q₁, p₂)) p₁ p₀ := by
    rw [finsum_curry f₁ hf₁, kernelComp_apply]
    refine finsum_congr fun q₁ => ?_
    rw [finsum_eq_single _ p₂ fun q₂ hq₂ => by simp [f₁, Ne.symm hq₂]]
    simp [f₁]
  have e₂ : ∑ᶠ q, f₂ q =
      ((d₁ p₁).negOnePow : R) * kernelComp δ₂ (fun q₂ => m (p₁, q₂)) p₂ p₀ := by
    rw [finsum_curry f₂ hf₂, finsum_eq_single _ p₁ fun q₁ hq₁ => by simp [f₂, Ne.symm hq₁],
      kernelComp_apply, mul_finsum' _ _ h₂]
    refine finsum_congr fun q₂ => ?_
    simp [f₂, mul_assoc]
  rw [kernelComp_apply, ← e₁, ← e₂, ← finsum_add_distrib hf₁ hf₂]
  refine finsum_congr fun q => ?_
  simp only [tensorDifferential_apply, f₁, f₂]
  ring

omit [DecidableEq S₁] in
/-- The potential bound of the identity kernel on the second factor. -/
private theorem potential_le_of_diagonal_one_ne_zero (p q : S₂)
    (h : (if p = q then (1 : R) else 0) ≠ 0) : F₂ q ≤ F₂ p + 0 :=
  potential_le_of_diagonal_ne_zero (s := fun _ => (1 : R)) h

omit [DecidableEq S₂] in
/-- The potential bound of the sign kernel $`(-1)^{d_1}` on the first factor. -/
private theorem potential_le_of_diagonal_sign_ne_zero (p q : S₁)
    (h : (if p = q then ((d₁ p).negOnePow : R) else 0) ≠ 0) : F₁ q ≤ F₁ p + 0 :=
  potential_le_of_diagonal_ne_zero (s := fun p => ((d₁ p).negOnePow : R)) h

variable (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂) (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)

omit [DecidableEq S₁] in
include hδ₁ in
/-- The potential bound of the summand $`\delta_1 \otimes 1` of the tensor differential. -/
private theorem potential_le_of_kernelTensor_one_ne_zero {p q : S₁ × S₂}
    (h : kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (C₁ + 0) :=
  potential_le_of_kernelTensor_ne_zero hδ₁ potential_le_of_diagonal_one_ne_zero h

omit [DecidableEq S₂] in
include hδ₂ in
/-- The potential bound of the summand $`(-1)^{d_1} \otimes \delta_2` of the tensor differential. -/
private theorem potential_le_of_kernelTensor_sign_ne_zero {p q : S₁ × S₂}
    (h : kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂ p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (0 + C₂) :=
  potential_le_of_kernelTensor_ne_zero potential_le_of_diagonal_sign_ne_zero hδ₂ h

include hδ₁ hδ₂ in
/-- *Potential bound of the tensor differential.* Its constant is the larger of the constants
of the two differentials. -/
theorem potential_le_of_tensorDifferential_ne_zero {p q : S₁ × S₂}
    (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + max C₁ C₂ := by
  rw [tensorDifferential_eq_add, Pi.add_apply, Pi.add_apply] at h
  by_cases h₁ : kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q = 0
  · rw [h₁, zero_add] at h
    linarith [potential_le_of_kernelTensor_sign_ne_zero (F₁ := F₁) hδ₂ h, le_max_right C₁ C₂]
  · linarith [potential_le_of_kernelTensor_one_ne_zero (F₂ := F₂) hδ₁ h₁, le_max_left C₁ C₂]

include hδ₁fin hδ₂fin in
/-- *Completed outputs of the tensor differential.* -/
theorem tensorDifferential_mem (p : S₁ × S₂) :
    tensorDifferential d₁ δ₁ δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 := by
  rw [tensorDifferential_eq_add]
  exact add_mem (kernelTensor_mem hδ₁fin (diagonal_mem _) p)
    (kernelTensor_mem (diagonal_mem _) hδ₂fin p)

variable {C : ℝ}
  (hD : ∀ p q, tensorDifferential d₁ δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
  (hDfin : ∀ p, tensorDifferential d₁ δ₁ δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)

/-- *The map of the tensor differential splits.* It is the sum of the maps of its two Koszul
summands $`\delta_1 \otimes 1` and $`(-1)^{d_1} \otimes \delta_2`, for any potential bounds of the
summands. -/
theorem kernelMap_tensorDifferential_eq_add {C' C'' : ℝ}
    (h₁ : ∀ p q, kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q ≠ 0 →
      F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C')
    (h₁fin : ∀ p, kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (h₂ : ∀ p q, kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0)
      δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C'')
    (h₂fin : ∀ p, kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0)
      δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) :
    kernelMap hD hDfin = kernelMap h₁ h₁fin + kernelMap h₂ h₂fin := by
  rw [← kernelMap_add h₁ h₁fin h₂ h₂fin (tensorDifferential_eq_add d₁ δ₁ δ₂ ▸ hD)
    (tensorDifferential_eq_add d₁ δ₁ δ₂ ▸ hDfin), kernelMap_inj]
  exact tensorDifferential_eq_add d₁ δ₁ δ₂

include hδ₁ hδ₂ in
/-- *The Leibniz rule for the tensor differential.* On the tensor product of a combination {lean}`a`
of degree {lean}`i` with any {lean}`b`, the tensor differential is
$`\delta_1 a \otimes b + (-1)^i a \otimes \delta_2 b`. -/
theorem kernelMap_tensorDifferential_tensor {i : ℤ} {a : NovikovModule R F₁}
    (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelMap hD hDfin (tensor a b) =
      tensor (kernelMap hδ₁ hδ₁fin a) b +
        (i.negOnePow : R) • tensor a (kernelMap hδ₂ hδ₂fin b) := by
  rw [kernelMap_tensorDifferential_eq_add hD hDfin
      (fun _ _ => potential_le_of_kernelTensor_one_ne_zero hδ₁)
      (kernelTensor_mem hδ₁fin (diagonal_mem _))
      (fun _ _ => potential_le_of_kernelTensor_sign_ne_zero hδ₂)
      (kernelTensor_mem (diagonal_mem _) hδ₂fin), LinearMap.add_apply,
    kernelMap_kernelTensor_tensor hδ₁ hδ₁fin potential_le_of_diagonal_one_ne_zero (diagonal_mem _),
    kernelMap_kernelTensor_tensor potential_le_of_diagonal_sign_ne_zero (diagonal_mem _) hδ₂ hδ₂fin,
    kernelMap_eq_id, kernelMap_diagonal_eq_smul_of_mem_gradeBy (s := fun n : ℤ => (n.negOnePow : R))
      _ _ ha, LinearMap.map_smul₂, LinearMap.id_apply]

include hδ₁ hδ₂ in
/-- *The tensor differential applied twice to a tensor product.* If {lean}`δ₁` raises the degree
{lean}`d₁` by one, then on the tensor product of a homogeneous {lean}`a` with any {lean}`b`,
applying the tensor differential twice gives
$`\delta_1 \delta_1 a \otimes b + a \otimes \delta_2 \delta_2 b`: the two cross terms
$`\delta_1 a \otimes \delta_2 b` cancel. -/
theorem kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor
    (hd : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1) {i : ℤ} {a : NovikovModule R F₁}
    (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelMap hD hDfin (kernelMap hD hDfin (tensor a b)) =
      tensor (kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a)) b +
        tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b)) := by
  rw [kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin ha, map_add, map_smul,
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin
      (kernelMap_mem_gradeBy hδ₁ hδ₁fin hd ha),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin ha]
  -- The cross terms cancel because `(-1)^(i+1) = -(-1)^i`, and `(-1)^i (-1)^i = 1`.
  have hsq : ((i.negOnePow : ℤ) : R) * (i.negOnePow : R) = 1 := by
    norm_cast
    simp
  rw [Int.negOnePow_succ]
  push_cast
  linear_combination (norm := module) hsq • tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b))

include hδ₁ hδ₂ in
/-- *The tensor differential squares to zero.* If {lean}`δ₁` raises the degree {lean}`d₁` by one and
both differentials square to zero, then so does the tensor differential. -/
theorem kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero
    (hd : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1)
    (hδ₁δ₁ : ∀ a, kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a) = 0)
    (hδ₂δ₂ : ∀ b, kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b) = 0)
    (x : NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) :
    kernelMap hD hDfin (kernelMap hD hDfin x) = 0 := by
  -- The composite is the kernel map of the composite kernel, which vanishes on tensor products
  -- of point masses, as these are homogeneous.
  have hE (p r : S₁ × S₂) (h : kernelComp (tensorDifferential d₁ δ₁ δ₂)
      (tensorDifferential d₁ δ₁ δ₂) p r ≠ 0) :
      F₁ r.1 + F₂ r.2 ≤ F₁ p.1 + F₂ p.2 + (C + C) := by
    linarith [potential_le_of_kernelComp_ne_zero (F₀ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
      (F₂ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) (hD p) (hD · r) h]
  have hEfin (p : S₁ × S₂) := kernelComp_mem hD hDfin (hDfin p)
  suffices hz : kernelMap hE hEfin = 0 by
    rw [kernelMap_kernelMap hD hDfin hD hDfin hE hEfin, hz, LinearMap.zero_apply]
  rw [← kernelMap_zero (C := 0) (fun _ _ h => absurd rfl h) fun _ => zero_mem _]
  refine kernelMap_tensor_single_ext _ _ _ _ fun p₁ p₂ => ?_
  rw [kernelMap_zero, LinearMap.zero_apply, ← kernelMap_kernelMap hD hDfin hD hDfin hE hEfin,
    kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD
      hDfin hd (single_mem_gradeBy d₁ p₁ 1), hδ₁δ₁, hδ₂δ₂, map_zero, LinearMap.zero_apply,
    map_zero, add_zero]

/-! ### The tensor differential without the Koszul sign -/

/-- *The unsigned tensor differential applied twice to a tensor product.* For the zero degree
function the tensor differential is $`\delta_1 \otimes 1 + 1 \otimes \delta_2`, with the sign $`+`
whatever the degrees of the generators. Applied twice to $`a \otimes b` it gives
$`\delta_1 \delta_1 a \otimes b + 2 (\delta_1 a \otimes \delta_2 b) + a \otimes \delta_2 \delta_2 b`:
the two cross terms $`\delta_1 a \otimes \delta_2 b` add up instead of cancelling as in
{name}`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor`. -/
theorem kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor
    (hD₀ : ∀ p q, tensorDifferential 0 δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hD₀fin : ∀ p, tensorDifferential 0 δ₁ δ₂ p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelMap hD₀ hD₀fin (kernelMap hD₀ hD₀fin (tensor a b)) =
      tensor (kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a)) b +
        (2 : R) • tensor (kernelMap hδ₁ hδ₁fin a) (kernelMap hδ₂ hδ₂fin b) +
        tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b)) := by
  -- For the zero degree function every combination is homogeneous of degree `0`.
  have h₀ (x : NovikovModule R F₁) : x ∈ gradeBy R F₁ (0 : S₁ → ℤ) 0 :=
    mem_gradeBy_iff.2 fun _ _ => rfl
  rw [kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ a), map_add,
    map_smul, kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ _),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ a)]
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, two_smul]
  abel

/-- *The unsigned tensor differential does not square to zero.* Work over a ring without zero
divisors in which $`2 \ne 0`. If $`\delta_1 \delta_1 a = 0`, $`\delta_2 \delta_2 b = 0`,
$`\delta_1 a \ne 0` and $`\delta_2 b \ne 0`, then the tensor differential
$`\delta_1 \otimes 1 + 1 \otimes \delta_2` of the zero degree function, applied twice to
$`a \otimes b`, gives $`2 (\delta_1 a \otimes \delta_2 b) \ne 0`. With the Koszul sign the tensor
differential squares to zero
({name}`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`). -/
theorem kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero
    [NoZeroDivisors R] (h₂ : (2 : R) ≠ 0)
    (hD₀ : ∀ p q, tensorDifferential 0 δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hD₀fin : ∀ p, tensorDifferential 0 δ₁ δ₂ p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (hδ₁δ₁ : kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a) = 0)
    (hδ₂δ₂ : kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b) = 0) (ha : kernelMap hδ₁ hδ₁fin a ≠ 0)
    (hb : kernelMap hδ₂ hδ₂fin b ≠ 0) :
    kernelMap hD₀ hD₀fin (kernelMap hD₀ hD₀fin (tensor a b)) ≠ 0 := by
  rw [kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor hδ₁ hδ₁fin hδ₂
      hδ₂fin hD₀ hD₀fin, hδ₁δ₁, hδ₂δ₂, map_zero, LinearMap.zero_apply, map_zero, zero_add,
    add_zero, ← map_smul]
  simp [h₂, ha, hb]

end Differential

end NovikovModule

end TauCeti
