/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.TFAE
public import TauCeti.RingTheory.TraceFunctional.Expectation
import scripts.DocRoles

set_option doc.verso true

/-!
# Commuting squares

Let $`\tau` be a tracial linear functional on an algebra $`A` over a field, and consider a square of
subalgebras
```
A₀ ⊆ A₁
 ∩     ∩
B₀ ⊆ A
```
in which $`A_0`, $`A_1` and $`B_0` are finite-dimensional with nondegenerate trace pairing
$`(x, y) \mapsto \tau(x y)`. Write $`E_C` (that is, {name}`Subalgebra.traceExpectation` applied to
$`C` and $`\tau`) for the $`\tau`-preserving conditional expectation onto such a subalgebra $`C`.
The square _commutes_ when $`E_{A_1} \circ E_{B_0} = E_{A_0}`.

Symmetric commuting squares of finite-dimensional algebras with a Markov trace are the input of
Ocneanu's compactness theorem, which computes the relative commutants of the resulting hyperfinite
subfactor from the finite-dimensional tower of basic constructions. This file provides the general
commuting-square calculus used there: the standard equivalent forms of the commuting condition and
their invariance under trace-preserving isomorphisms.

Only the algebraic structure is used: no positivity, normalization or Markov condition. For a
faithful positive trace on a finite-dimensional C⋆-algebra the nondegeneracy hypotheses hold for
every star-subalgebra, and each $`E_C` is then the orthogonal projection of $`L^2(A, \tau)` onto
$`C`.

## Main definitions

* {forward}`Subalgebra.IsCommutingSquare` A₀ A₁ B₀ τ: the square commutes,
  $`E_{A_1} \circ E_{B_0} = E_{A_0}`.

## Main results

* {forward}`Subalgebra.isCommutingSquare_tfae`: for $`A_0 \le A_1` and $`A_0 \le B_0`, the following
  are equivalent: the square commutes; $`E_{B_0} \circ E_{A_1} = E_{A_0}`; $`E_{B_0}` agrees with
  $`E_{A_0}` on $`A_1`; and $`E_{A_1}` commutes with $`E_{B_0}` while $`A_1 \sqcap B_0 = A_0`.
* {forward}`Subalgebra.isCommutingSquare_comm`: the commuting condition is symmetric in $`A_1` and
  $`B_0`.
* {forward}`Subalgebra.isCommutingSquare_map_iff`: commuting squares are carried to commuting
  squares by trace-preserving algebra isomorphisms.

## References

* V. F. R. Jones and V. S. Sunder, _Introduction to subfactors_, LMS Lecture Note Series 234,
  Cambridge University Press, 1997, §5.1.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, _Coxeter graphs and towers of algebras_,
  MSRI Publications 14, Springer, 1989, §4.2.
-/

public section

namespace Subalgebra

variable {K A A' : Type*} [Field K] [Ring A] [Algebra K A] [Ring A'] [Algebra K A']

/-- The square of subalgebras $`A_0 \subseteq A_1`, $`A_0 \subseteq B_0` of {lean}`A` _commutes_ for
the trace {lean}`τ` when expecting onto {lean}`B₀` and then onto {lean}`A₁` is the expectation onto
{lean}`A₀`. -/
def IsCommutingSquare (A₀ A₁ B₀ : Subalgebra K A) (τ : A →ₗ[K] K) : Prop :=
  A₁.traceExpectation τ ∘ₗ B₀.traceExpectation τ = A₀.traceExpectation τ

variable {A₀ A₁ B₀ : Subalgebra K A} {τ : A →ₗ[K] K}

/-- Unfolding the commuting condition as an identity of linear maps. -/
theorem isCommutingSquare_def : IsCommutingSquare A₀ A₁ B₀ τ ↔
    A₁.traceExpectation τ ∘ₗ B₀.traceExpectation τ = A₀.traceExpectation τ :=
  Iff.rfl

/-- The commuting condition, tested on each element. -/
theorem isCommutingSquare_iff :
    IsCommutingSquare A₀ A₁ B₀ τ ↔ ∀ a, A₁.traceExpectation τ (B₀.traceExpectation τ a) =
      A₀.traceExpectation τ a :=
  LinearMap.ext_iff

/-- In a commuting square, expecting onto {lean}`B₀` and then onto {lean}`A₁` is expecting onto
{lean}`A₀`. -/
theorem IsCommutingSquare.traceExpectation_traceExpectation (h : IsCommutingSquare A₀ A₁ B₀ τ)
    (a : A) :
    A₁.traceExpectation τ (B₀.traceExpectation τ a) = A₀.traceExpectation τ a :=
  isCommutingSquare_iff.mp h a

/-- A trace-preserving algebra isomorphism carries a square to a commuting square exactly when the
original square commutes. -/
theorem isCommutingSquare_map_iff (e : A ≃ₐ[K] A') {τ' : A' →ₗ[K] K} (he : ∀ a, τ' (e a) = τ a) :
    IsCommutingSquare (A₀.map (e : A →ₐ[K] A')) (A₁.map (e : A →ₐ[K] A'))
      (B₀.map (e : A →ₐ[K] A')) τ' ↔ IsCommutingSquare A₀ A₁ B₀ τ := by
  simp only [isCommutingSquare_iff, e.surjective.forall, traceExpectation_map e he,
    e.injective.eq_iff]

variable [FiniteDimensional K A₀] [FiniteDimensional K A₁] [FiniteDimensional K B₀]
  (h₀ : ∀ x ∈ A₀, (∀ y ∈ A₀, τ (x * y) = 0) → x = 0)
  (h₁ : ∀ x ∈ A₁, (∀ y ∈ A₁, τ (x * y) = 0) → x = 0)
  (hB : ∀ x ∈ B₀, (∀ y ∈ B₀, τ (x * y) = 0) → x = 0)

omit [FiniteDimensional K A₁] in
include h₀ hB in
/-- A square with $`A_0 \le B_0` commutes exactly when the expectations onto {lean}`A₁` and onto
{lean}`A₀` agree on {lean}`B₀`. -/
theorem isCommutingSquare_iff_forall_mem (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔
      ∀ b ∈ B₀, A₁.traceExpectation τ b = A₀.traceExpectation τ b := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ isCommutingSquare_iff.mpr fun a ↦ ?_⟩
  · simpa [traceExpectation_of_mem hB hb] using h.traceExpectation_traceExpectation b
  · rw [h _ (traceExpectation_mem a), traceExpectation_traceExpectation_of_le h₀ hB hAB]

include h₀ h₁ hB in
/-- For a tracial functional, a commuting square stays commuting when {lean}`A₁` and {lean}`B₀` are
exchanged. -/
theorem IsCommutingSquare.symm (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) : IsCommutingSquare A₀ B₀ A₁ τ := by
  refine isCommutingSquare_iff.mpr fun a ↦ (traceExpectation_eq_iff hB
    (hAB (traceExpectation_mem a))).mpr fun y hy ↦ ?_
  rw [← apply_mul_traceExpectation h₀ hτ, ← h.traceExpectation_traceExpectation,
    traceExpectation_of_mem hB hy, apply_mul_traceExpectation h₁ hτ]

include h₀ h₁ hB in
/-- For a tracial functional, the commuting condition is symmetric in {lean}`A₁` and {lean}`B₀`. -/
theorem isCommutingSquare_comm (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hA : A₀ ≤ A₁)
    (hAB : A₀ ≤ B₀) : IsCommutingSquare A₀ A₁ B₀ τ ↔ IsCommutingSquare A₀ B₀ A₁ τ :=
  ⟨IsCommutingSquare.symm h₀ h₁ hB hτ hAB, IsCommutingSquare.symm h₀ hB h₁ hτ hA⟩

include h₀ h₁ hB in
/-- A square commutes exactly when the expectations onto its two sides commute and the two sides
intersect in the corner {lean}`A₀`. -/
theorem isCommutingSquare_iff_commute_and_inf_eq (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hA : A₀ ≤ A₁) (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔
      Commute (A₁.traceExpectation τ) (B₀.traceExpectation τ) ∧ A₁ ⊓ B₀ = A₀ := by
  refine ⟨fun h ↦ ⟨?_, le_antisymm (fun x hx ↦ ?_) (le_inf hA hAB)⟩, fun ⟨hc, hinf⟩ ↦ ?_⟩
  · rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      isCommutingSquare_def.mp h, isCommutingSquare_def.mp (h.symm h₀ h₁ hB hτ hAB)]
  · obtain ⟨hx₁, hx₂⟩ := Algebra.mem_inf.mp hx
    rw [← traceExpectation_of_mem h₁ hx₁, ← traceExpectation_of_mem hB hx₂,
      h.traceExpectation_traceExpectation]
    exact traceExpectation_mem x
  · refine isCommutingSquare_iff.mpr fun a ↦ ((traceExpectation_eq_iff h₀ ?_).mpr ?_).symm
    · have hcomm := LinearMap.congr_fun hc.eq a
      simp only [mul_apply_eq_comp] at hcomm
      exact hinf.le (Algebra.mem_inf.mpr ⟨traceExpectation_mem _, hcomm ▸ traceExpectation_mem _⟩)
    · intro y hy
      obtain ⟨hy₁, hy₂⟩ := Algebra.mem_inf.mp (hinf.ge hy)
      rw [apply_traceExpectation_mul h₁ _ hy₁, apply_traceExpectation_mul hB _ hy₂]

include h₀ h₁ hB in
/-- *Commuting squares.* For a tracial functional and a square $`A_0 \le A_1`, $`A_0 \le B_0` of
finite-dimensional subalgebras with nondegenerate trace pairings, the following are equivalent: the
square commutes, $`E_{A_1} \circ E_{B_0} = E_{A_0}`; the reversed composite is $`E_{A_0}`,
$`E_{B_0} \circ E_{A_1} = E_{A_0}`; $`E_{B_0}` agrees with $`E_{A_0}` on {lean}`A₁`; and $`E_{A_1}`
commutes with $`E_{B_0}` while $`A_1 \sqcap B_0 = A_0`. -/
theorem isCommutingSquare_tfae (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hA : A₀ ≤ A₁)
    (hAB : A₀ ≤ B₀) :
    List.TFAE [IsCommutingSquare A₀ A₁ B₀ τ, IsCommutingSquare A₀ B₀ A₁ τ,
      ∀ a ∈ A₁, B₀.traceExpectation τ a = A₀.traceExpectation τ a,
      Commute (A₁.traceExpectation τ) (B₀.traceExpectation τ) ∧ A₁ ⊓ B₀ = A₀] := by
  tfae_have 1 ↔ 2 := isCommutingSquare_comm h₀ h₁ hB hτ hA hAB
  tfae_have 2 ↔ 3 := isCommutingSquare_iff_forall_mem h₀ h₁ hA
  tfae_have 1 ↔ 4 := isCommutingSquare_iff_commute_and_inf_eq h₀ h₁ hB hτ hA hAB
  tfae_finish

end Subalgebra
