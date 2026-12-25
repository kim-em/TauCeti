/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated Serre derivatives with changing weights

The Serre derivative $`\partial_k = D - (k / 12) E_2` of {name}`Derivative.serreDerivative` raises
the weight of a holomorphic function by two: it intertwines the weight-$`k` and weight-$`(k + 2)`
slash actions of $`\operatorname{SL}(2, \mathbb{Z})`. Iterating it therefore requires the weight to
change at every step:

$`\partial_k^{[0]} f = f`, $`\partial_k^{[j + 1]} f = \partial_{k + 2j}(\partial_k^{[j]} f)`,

so that $`\partial_k^{[j]} f` has weight $`k + 2j`. Applying $`\partial_k` twice at the same weight
does not give a covariant operator; $`\partial_{k + 2} \circ \partial_k` does.

These iterates are the columns of the modular Wronskian of a vector-valued modular form and the
terms of its modular linear differential equation. This file develops their basic API: the recursion
in both directions, composition of iterates, holomorphy, linearity, and their equivariance for the
slash action of $`\operatorname{SL}(2, \mathbb{Z})`. The last includes the componentwise form for a
family of functions whose weight-$`k` slashes are constant linear combinations of the family, which
is the transformation law of a vector-valued modular form
$`F(\gamma\tau) = (c\tau + d)^k \rho(\gamma) F(\tau)`.

## Main definitions

* {forward_lean}`TauCeti.serreIter k j f`: the $`j`-th iterated Serre derivative
  $`\partial_k^{[j]} f`, starting in weight $`k`.

## Main results

* {forward}`TauCeti.serreIter_serreIter`:
  $`\partial_{k + 2a}^{[b]}(\partial_k^{[a]} f) = \partial_k^{[a + b]} f`.
* {forward}`TauCeti.mdifferentiable_serreIter`: iterates of holomorphic functions are holomorphic.
* {forward}`TauCeti.serreIter_add`, {forward}`TauCeti.serreIter_smul`,
  {forward}`TauCeti.serreIter_sum`: linearity on holomorphic functions; scalar multiplication needs
  no holomorphy ({forward}`TauCeti.serreDerivative_smul'`).
* {forward}`TauCeti.serreIter_slash`:
  $`(\partial_k^{[j]} f) \mid_{k + 2j} \gamma = \partial_k^{[j]}(f \mid_k \gamma)` for
  $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.serreIter_slash_eq_sum`: if $`F(i) \mid_k \gamma = \sum_l A(i, l) \cdot F(l)`,
  then $`\partial_k^{[j]}(F(i)) \mid_{k + 2j} \gamma = \sum_l A(i, l) \cdot \partial_k^{[j]}(F(l))`.

## References

* T. Gannon, _The theory of vector-valued modular forms for the modular group_,
  arXiv:1310.4458, §2.4, equation (15).
-/

public noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti

/-- The iterated Serre derivative $`\partial_k^{[j]} f` with changing weights:
$`\partial_k^{[0]} f = f` and $`\partial_k^{[j + 1]} f = \partial_{k + 2j}(\partial_k^{[j]} f)`,
where $`\partial_w` is {name}`Derivative.serreDerivative` applied to $`w`. If $`f` is holomorphic
and transforms with weight {lean}`k`, then {forward_lean}`serreIter k j f` transforms with weight
$`k + 2j` ({forward}`TauCeti.serreIter_slash`). -/
def serreIter (k : ℤ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | j + 1, f => Derivative.serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j f)

variable {k : ℤ} {f g : ℍ → ℂ}

@[simp]
theorem serreIter_zero (k : ℤ) (f : ℍ → ℂ) : serreIter k 0 f = f :=
  (rfl)

theorem serreIter_succ (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f =
      Derivative.serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j f) :=
  (rfl)

@[simp]
theorem serreIter_one (k : ℤ) (f : ℍ → ℂ) :
    serreIter k 1 f = Derivative.serreDerivative (k : ℂ) f := by
  simp [serreIter_succ]

/-- Composition of iterates: running {lean}`b` steps from weight $`k + 2a` after {lean}`a` steps
from weight {lean}`k` is running $`a + b` steps from weight {lean}`k`. -/
theorem serreIter_serreIter (k : ℤ) (a b : ℕ) (f : ℍ → ℂ) :
    serreIter (k + 2 * a) b (serreIter k a f) = serreIter k (a + b) f := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, serreIter_succ, serreIter_succ, ih]
    congr 2
    push_cast
    ring

/-- The recursion of {name}`serreIter` peeled from the inside: the first Serre derivative is taken
at weight {lean}`k`, and the remaining {lean}`j` steps start at weight $`k + 2`. -/
theorem serreIter_succ' (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f = serreIter (k + 2) j (Derivative.serreDerivative (k : ℂ) f) := by
  simpa [add_comm 1 j] using (serreIter_serreIter k 1 j f).symm

/-- Iterated Serre derivatives of a holomorphic function are holomorphic. -/
theorem mdifferentiable_serreIter (hf : MDiff f) (k : ℤ) (j : ℕ) : MDiff (serreIter k j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => exact Derivative.serreDerivative_mdifferentiable _ ih

/-- Iterated Serre derivatives are additive on holomorphic functions. -/
theorem serreIter_add (hf : MDiff f) (hg : MDiff g) (k : ℤ) (j : ℕ) :
    serreIter k j (f + g) = serreIter k j f + serreIter k j g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [serreIter_succ, serreIter_succ, serreIter_succ, ih,
      Derivative.serreDerivative_add _ (mdifferentiable_serreIter hf k j)
        (mdifferentiable_serreIter hg k j)]

/-- The normalized derivative $`D` commutes with scalar multiplication. Unlike
{name}`Derivative.normalizedDerivOfComplex_smul`, no holomorphy is needed, since the derivative of
$`c \cdot F` is {lean}`c` times the derivative of {lean}`F` even where {lean}`F` is not
differentiable. -/
@[simp]
theorem normalizedDerivOfComplex_smul' (c : ℂ) (F : ℍ → ℂ) :
    Derivative.normalizedDerivOfComplex (c • F) = c • Derivative.normalizedDerivOfComplex F := by
  ext τ
  have h : (c • F) ∘ ofComplex = fun z ↦ c * (F ∘ ofComplex) z := rfl
  simp only [Derivative.normalizedDerivOfComplex, h, deriv_const_mul_field, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The Serre derivative commutes with scalar multiplication. Unlike
{name}`Derivative.serreDerivative_smul`, no holomorphy is needed. -/
theorem serreDerivative_smul' (k c : ℂ) (F : ℍ → ℂ) :
    Derivative.serreDerivative k (c • F) = c • Derivative.serreDerivative k F := by
  ext τ
  simp only [Derivative.serreDerivative_apply, normalizedDerivOfComplex_smul', Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Iterated Serre derivatives commute with scalar multiplication. No holomorphy is needed, by
{name}`TauCeti.serreDerivative_smul'`. -/
@[simp]
theorem serreIter_smul (c : ℂ) (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k j (c • f) = c • serreIter k j f := by
  induction j with
  | zero => simp
  | succ j ih => rw [serreIter_succ, serreIter_succ, ih, serreDerivative_smul']

@[simp]
theorem serreIter_zero_fun (k : ℤ) (j : ℕ) : serreIter k j (0 : ℍ → ℂ) = 0 := by
  simpa using serreIter_smul 0 k j 0

/-- Iterated Serre derivatives commute with finite sums of holomorphic functions. -/
theorem serreIter_sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (k : ℤ) (j : ℕ) :
    serreIter k j (∑ i ∈ s, F i) = ∑ i ∈ s, serreIter k j (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      serreIter_add hF.1 (MDifferentiable.sum hF.2), ih hF.2]

/-- Iterated Serre derivatives commute with constant linear combinations of holomorphic
functions. In particular, applying them coordinatewise to a vector-valued function commutes with
any constant linear map, such as a change of basis or an intertwiner of representations. -/
theorem serreIter_sum_smul {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (a : ι → ℂ) (k : ℤ) (j : ℕ) :
    serreIter k j (∑ i ∈ s, a i • F i) = ∑ i ∈ s, a i • serreIter k j (F i) := by
  rw [serreIter_sum (fun i hi ↦ (hF i hi).const_smul (a i))]
  exact Finset.sum_congr rfl fun i _ ↦ serreIter_smul _ k j _

/-- The iterated Serre derivative is equivariant for the slash action of
$`\operatorname{SL}(2, \mathbb{Z})`, the weight changing from {lean}`k` to $`k + 2j`. -/
theorem serreIter_slash (hf : MDiff f) (k : ℤ) (j : ℕ) (γ : SL(2, ℤ)) :
    serreIter k j f ∣[k + 2 * j] γ = serreIter k j (f ∣[k] γ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [serreIter_succ, serreIter_succ, ← ih,
      show k + 2 * ((j + 1 : ℕ) : ℤ) = (k + 2 * j) + 2 by push_cast; ring]
    exact Derivative.serreDerivative_slash_equivariant (mdifferentiable_serreIter hf k j)

/-- Componentwise slash covariance of iterated Serre derivatives. If the weight-{lean}`k` slashes of
a family of holomorphic functions by {lean}`γ` are the constant linear combinations given by the
rows of {lean}`A`, then so are the weight-$`(k + 2j)` slashes of their {lean}`j`-th iterates. For a
vector-valued modular form {lean}`F` with representation {name}`ρ`, take $`A = \rho \gamma`. -/
theorem serreIter_slash_eq_sum {ι : Type*} [Fintype ι] {F : ι → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (j : ℕ) (i : ι) :
    serreIter k j (F i) ∣[k + 2 * j] γ = ∑ l, A i l • serreIter k j (F l) := by
  rw [serreIter_slash (hF i), hA, serreIter_sum_smul (fun l _ ↦ hF l)]

end TauCeti
