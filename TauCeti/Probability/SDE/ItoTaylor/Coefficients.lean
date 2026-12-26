/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient functions, hierarchical and remainder sets of the Itô–Taylor expansion

Consider a scalar Itô equation $`dX = a(t, X)\,dt + \sum_j b_j(t, X)\,dW^j` driven by $`m` Brownian
motions. Multi-indices are lists {forward_lean}`α : List (Fin (m + 1))`, where the component $`0`
stands for integration in time and {name}`Fin.succ` of $`j` for integration against $`W^j`. The
Itô–Taylor expansion of a function $`f(t, X_t)` is built from two operators,

* $`L^0 g = \partial_t g + a\,\partial_x g + \tfrac{1}{2}\left(\sum_j b_j^2\right)\partial_x^2 g`,
  the generator, and
* $`L^j g = b_j\,\partial_x g`,

through the coefficient functions $`f_v = f` and $`f_{k :: \alpha} = L^k f_{\alpha}`, and it is
truncated along a hierarchical set of multi-indices, with the remainder indexed by the remainder
set.

All derivatives are Mathlib's {name}`deriv` and {name}`iteratedDeriv`, which take the junk value
$`0` where the function is not differentiable; the operators are meant for smooth coefficients.

## Main definitions

* {forward_lean}`TauCeti.generatorOp a b g`: the operator $`L^0`.
* {forward}`TauCeti.diffusionOp` applied to $`\mathrm{bj}` and $`g`: the operator $`L^j` for the
  diffusion coefficient $`\mathrm{bj}`.
* {forward_lean}`TauCeti.itoOperator a b k g`: $`L^k` for a component
  {forward_lean}`k : Fin (m + 1)`.
* {forward_lean}`TauCeti.itoCoefficient a b f α`: the coefficient function $`f_{\alpha}`.
* {forward_lean}`TauCeti.IsHierarchicalSet A`: a finite set of multi-indices (over any alphabet) is
  nonempty and closed under deleting the first component.
* {forward}`TauCeti.remainderSet` of $`A`: the multi-indices outside $`A` whose tail lies in $`A`.
* {forward_lean}`TauCeti.milsteinSet m`: the set
  $`\{v\} \cup \{(k)\} \cup \{(j_1, j_2) \mid j_1, j_2 \ge 1\}` of the Milstein scheme.

## Main results

* {forward}`TauCeti.itoCoefficient_id_singleton_zero`,
  {forward}`TauCeti.itoCoefficient_id_singleton_succ`,
  {forward}`TauCeti.itoCoefficient_id_pair_succ`: for $`f(t, x) = x`, $`f_{(0)} = a`,
  $`f_{(j)} = b_j` and $`f_{(j_1, j_2)} = b_{j_1}\,\partial_x b_{j_2}`.
* {forward}`TauCeti.generatorOp_sq`: $`L^0 x^2 = 2 a x + \sum_j b_j^2`.
* {forward}`TauCeti.IsHierarchicalSet.nil_mem`: a hierarchical set contains the empty multi-index.
* {forward}`TauCeti.mem_remainderSet`: $`\beta \in B(A)` iff $`\beta` is nonempty, $`\beta \notin A`
  and the tail of $`\beta` lies in $`A`.
* {forward}`TauCeti.isHierarchicalSet_milsteinSet`: the Milstein set is hierarchical.
* {forward}`TauCeti.remainderSet_euler_one`, {forward}`TauCeti.remainderSet_milsteinSet_one`: for
  one Brownian motion, the remainder set of $`\{v, (0), (1)\}` is $`\{(0,0), (0,1), (1,0), (1,1)\}`,
  and the remainder set of the Milstein set $`\{v, (0), (1), (1,1)\}` is
  $`\{(0,0), (1,0), (0,1), (0,1,1), (1,1,1)\}`.

## References

* P. E. Kloeden, E. Platen, _Numerical Solution of Stochastic Differential Equations_,
  Springer, 1992, §5.3, (3.1)–(3.3), p. 177, and §5.4, (4.1)–(4.4), pp. 180–181.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The operators $`L^0`, $`L^j` and the coefficient functions -/

section Operators

variable {m : ℕ}

/-- The generator
$`L^0 g = \partial_t g + a\,\partial_x g + \tfrac{1}{2}\left(\sum_j b_j^2\right)\partial_x^2 g` of
the scalar equation $`dX = a(t, X)\,dt + \sum_j b_j(t, X)\,dW^j` driven by {lean}`m` Brownian
motions, applied to $`g(t, x)`. -/
def generatorOp (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => deriv (fun s => g s x) t + a t x * deriv (g t) x +
    2⁻¹ * (∑ j, b j t x ^ 2) * iteratedDeriv 2 (g t) x

/-- The defining formula of {name}`TauCeti.generatorOp`. -/
theorem generatorOp_apply (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    generatorOp a b g t x = deriv (fun s => g s x) t + a t x * deriv (g t) x +
      2⁻¹ * (∑ j, b j t x ^ 2) * iteratedDeriv 2 (g t) x :=
  (rfl)

/-- The operator $`L^j g = b_j\,\partial_x g` for the diffusion coefficient {lean}`bj`. -/
def diffusionOp (bj : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => bj t x * deriv (g t) x

/-- The defining formula of {name}`TauCeti.diffusionOp`. -/
theorem diffusionOp_apply (bj g : ℝ → ℝ → ℝ) (t x : ℝ) :
    diffusionOp bj g t x = bj t x * deriv (g t) x :=
  (rfl)

/-- The operator $`L^k` for a multi-index component {lean}`k : Fin (m + 1)`: $`L^0` for $`k = 0` and
$`L^j` for $`k` equal to {name}`Fin.succ` of $`j`. -/
def itoOperator (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (k : Fin (m + 1))
    (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  Fin.cases (generatorOp a b g) (fun j => diffusionOp (b j) g) k

/-- The operator of the time component is the generator: $`L^0 = \operatorname{generatorOp}(a, b)`.
-/
@[simp]
theorem itoOperator_zero (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    itoOperator a b 0 g = generatorOp a b g :=
  (rfl)

/-- The operator of the noise component {lean}`j.succ` is $`L^j = \operatorname{diffusionOp}(b(j))`.
-/
@[simp]
theorem itoOperator_succ (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (j : Fin m)
    (g : ℝ → ℝ → ℝ) : itoOperator a b j.succ g = diffusionOp (b j) g :=
  (rfl)

/-- The Itô coefficient functions of {lean}`f` along a multi-index: $`f_v = f` and
$`f_{k :: \alpha} = L^k f_{\alpha}`, so that the first component of the multi-index is the operator
applied last. -/
def itoCoefficient (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    List (Fin (m + 1)) → ℝ → ℝ → ℝ
  | [] => f
  | k :: α => itoOperator a b k (itoCoefficient a b f α)

/-- The coefficient function of the empty multi-index is the function itself. -/
@[simp]
theorem itoCoefficient_nil (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    itoCoefficient a b f [] = f :=
  (rfl)

/-- The coefficient function of $`k :: \alpha` is $`L^k` applied to that of {lean}`α`. -/
@[simp]
theorem itoCoefficient_cons (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (k : Fin (m + 1)) (α : List (Fin (m + 1))) :
    itoCoefficient a b f (k :: α) = itoOperator a b k (itoCoefficient a b f α) :=
  (rfl)

variable (a : ℝ → ℝ → ℝ) (b : Fin m → ℝ → ℝ → ℝ)

/-- For $`f(t, x) = x`, the coefficient function of the time index is the drift: $`f_{(0)} = a`. -/
theorem itoCoefficient_id_singleton_zero :
    itoCoefficient a b (fun _ x => x) [0] = a := by
  ext t x
  simp [generatorOp_apply, iteratedDeriv_succ]

/-- For $`f(t, x) = x`, the coefficient function of the noise index {lean}`j.succ` is the diffusion
coefficient: $`f_{(j)} = b_j`. -/
theorem itoCoefficient_id_singleton_succ (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [j.succ] = b j := by
  ext t x
  simp [diffusionOp_apply]

/-- For $`f(t, x) = x`, the coefficient function of two noise indices is
$`f_{(j_1, j_2)} = b_{j_1}\,\partial_x b_{j_2}`. -/
theorem itoCoefficient_id_pair_succ (j₁ j₂ : Fin m) :
    itoCoefficient a b (fun _ x => x) [j₁.succ, j₂.succ] =
      fun t x => b j₁ t x * deriv (b j₂ t) x := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_succ, itoOperator_succ]
  ext t x
  exact diffusionOp_apply _ _ t x

/- For `f(t, x) = x`, the coefficient function of the multi-index `(0, j)` is `L⁰ bⱼ`: the
generator is applied last. -/
example (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [0, j.succ] = generatorOp a b (b j) := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_succ, itoOperator_zero]

/- For `f(t, x) = x`, the coefficient function of the multi-index `(j, 0)` is `Lʲ a`. -/
example (j : Fin m) :
    itoCoefficient a b (fun _ x => x) [j.succ, 0] = diffusionOp (b j) a := by
  rw [itoCoefficient_cons, itoCoefficient_id_singleton_zero, itoOperator_succ]

/-- The generator applied to $`f(t, x) = x^2` is $`L^0 x^2 = 2 a x + \sum_j b_j^2`. -/
theorem generatorOp_sq (t x : ℝ) :
    generatorOp a b (fun _ y => y ^ 2) t x = 2 * a t x * x + ∑ j, b j t x ^ 2 := by
  rw [generatorOp_apply, deriv_const, deriv_pow_field, iteratedDeriv_pow,
    Nat.descFactorial_self, Nat.factorial_two]
  push_cast
  ring

end Operators

/-! ### Hierarchical and remainder sets -/

section Sets

variable {ι : Type*}

/-- A set of multi-indices over the alphabet {lean}`ι` is hierarchical if it is nonempty and closed
under deleting the first component. Being finite, it has bounded length. -/
def IsHierarchicalSet (A : Finset (List ι)) : Prop :=
  A.Nonempty ∧ ∀ α ∈ A, α ≠ [] → α.tail ∈ A

/-- The defining property of {name}`TauCeti.IsHierarchicalSet`. -/
theorem isHierarchicalSet_iff {A : Finset (List ι)} :
    IsHierarchicalSet A ↔ A.Nonempty ∧ ∀ α ∈ A, α ≠ [] → α.tail ∈ A :=
  Iff.rfl

/-- A hierarchical set contains the empty multi-index $`v`. -/
theorem IsHierarchicalSet.nil_mem {A : Finset (List ι)} (hA : IsHierarchicalSet A) : [] ∈ A := by
  obtain ⟨⟨α, hα⟩, h⟩ := hA
  induction α with
  | nil => exact hα
  | cons k α ih => exact ih (h _ hα (List.cons_ne_nil k α))

variable [Fintype ι] [DecidableEq ι]

/-- The remainder set $`B(A) = \{\alpha \notin A \mid -\alpha \in A\}` of a set of multi-indices,
where $`-\alpha` deletes the first component: the multi-indices $`k :: \alpha` with $`\alpha \in A`
and $`k :: \alpha \notin A`. -/
def remainderSet (A : Finset (List ι)) : Finset (List ι) :=
  ((A ×ˢ (Finset.univ : Finset ι)).image fun p => p.2 :: p.1).filter (· ∉ A)

/-- A multi-index lies in the remainder set of {lean}`A` if and only if it is nonempty, lies outside
{lean}`A`, and its tail lies in {lean}`A`. -/
@[simp]
theorem mem_remainderSet {A : Finset (List ι)} {β : List ι} :
    β ∈ remainderSet A ↔ β ≠ [] ∧ β ∉ A ∧ β.tail ∈ A := by
  cases β with
  | nil => simp [remainderSet]
  | cons k β => simp [remainderSet, and_comm]

/-- A nonempty multi-index $`k :: \alpha` lies in the remainder set of {lean}`A` if and only if it
lies outside {lean}`A` and {lean}`α` lies in {lean}`A`. -/
theorem cons_mem_remainderSet {A : Finset (List ι)} {k : ι} {α : List ι} :
    k :: α ∈ remainderSet A ↔ k :: α ∉ A ∧ α ∈ A := by
  simp

/-- A set of multi-indices and its remainder set are disjoint. -/
theorem disjoint_remainderSet (A : Finset (List ι)) : Disjoint A (remainderSet A) :=
  Finset.disjoint_right.2 fun _ h => (mem_remainderSet.1 h).2.1

end Sets

/-! ### The Milstein set -/

section Milstein

/-- The hierarchical set $`\{v\} \cup \{(k)\} \cup \{(j_1, j_2) \mid j_1, j_2 \ge 1\}` of the
Milstein scheme for {lean}`m` Brownian motions. -/
def milsteinSet (m : ℕ) : Finset (List (Fin (m + 1))) :=
  {[]} ∪ (Finset.univ.image fun k : Fin (m + 1) => [k]) ∪
    (Finset.univ.image fun p : Fin m × Fin m => [p.1.succ, p.2.succ])

/-- The members of the Milstein set: the empty multi-index, the multi-indices of length one, and
the pairs of noise components. -/
@[simp]
theorem mem_milsteinSet {m : ℕ} {α : List (Fin (m + 1))} :
    α ∈ milsteinSet m ↔
      α = [] ∨ (∃ k, α = [k]) ∨ ∃ j₁ j₂ : Fin m, α = [j₁.succ, j₂.succ] := by
  simp [milsteinSet, eq_comm (b := α)]

/-- The Milstein set is hierarchical. -/
theorem isHierarchicalSet_milsteinSet (m : ℕ) : IsHierarchicalSet (milsteinSet m) := by
  refine ⟨⟨[], mem_milsteinSet.2 (Or.inl rfl)⟩, fun α hα hne => ?_⟩
  rcases mem_milsteinSet.1 hα with rfl | ⟨k, rfl⟩ | ⟨j₁, j₂, rfl⟩
  · exact absurd rfl hne
  · exact mem_milsteinSet.2 (Or.inl rfl)
  · exact mem_milsteinSet.2 (Or.inr (Or.inl ⟨j₂.succ, rfl⟩))

/-- For one Brownian motion, the remainder set of the Euler–Maruyama set $`\{v, (0), (1)\}` is
$`\{(0,0), (0,1), (1,0), (1,1)\}`. -/
theorem remainderSet_euler_one :
    remainderSet ({[], [0], [1]} : Finset (List (Fin 2))) =
      {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  decide

/-- For one Brownian motion, the Milstein set is $`\{v, (0), (1), (1,1)\}`. -/
theorem milsteinSet_one : milsteinSet 1 = {[], [0], [1], [1, 1]} := by
  decide

/-- For one Brownian motion, the remainder set of the Milstein set is
$`\{(0,0), (1,0), (0,1), (0,1,1), (1,1,1)\}`. -/
theorem remainderSet_milsteinSet_one :
    remainderSet (milsteinSet 1) = {[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} := by
  decide

end Milstein

end TauCeti
