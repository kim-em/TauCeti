/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Correcting a vector by invariant submodules of two idempotents

Let $`e` and $`f` be idempotent endomorphisms, $`P` a submodule stable under $`f` and $`Q` one
stable under $`e`. If $`e \xi` and $`f \xi` lie in $`P \sqcup Q`, then $`\xi` can be corrected by an
element $`\iota \in P \sqcup Q` so that $`e (\xi - \iota) \in Q` and $`f (\xi - \iota) \in P`. This
is the existence half of Lemma 3 of Popa and Zagier. There $`\mathcal{R}` is the space spanned by
integral matrices of positive determinant, on which $`\operatorname{PSL}(2, \mathbb{Z})` acts on
both sides, and $`\pi_S = (1 + S) / 2` and $`\pi_U = (1 + U + U^2) / 3` are idempotents. The maps
are right multiplications, $`e \xi = \xi \pi_S` and $`f \xi = \xi \pi_U`, while
$`P = \pi_S \mathcal{R}` and $`Q = \pi_U \mathcal{R}` are the images of left multiplication by
$`\pi_S` and $`\pi_U`; they are stable under $`f` and $`e` because left and right multiplication
commute. The hypotheses say that $`\xi` lies in their set $`\mathcal{A}`, and
$`\xi - \iota = \xi - \xi_S - \xi_U` is the image of $`\xi` under their projection onto
$`\mathcal{B}`.

## Main results

* {forward}`TauCeti.End.exists_mem_sup_apply_sub_mem_of_isIdempotentElem`: the correction
  $`\iota \in P \sqcup Q` above exists.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. 762 (2020), 105–122, arXiv:1711.00327, Section 3, Lemma 3.
-/

public section

namespace TauCeti.End

open Module LinearMap

/-- *Popa–Zagier's projection, existence half* (Lemma 3): let {lean}`e` and {lean}`f` be idempotent,
{lean}`P` a submodule stable under {lean}`f` and {lean}`Q` one stable under {lean}`e`. If
{lean}`e ξ` and {lean}`f ξ` lie in $`P \sqcup Q`, then there is $`\iota \in P \sqcup Q` with
$`e (\xi - \iota) \in Q` and $`f (\xi - \iota) \in P`.

The scalars form a ring rather than a semiring: over a semiring a submodule need not be closed
under negation, and the statement then fails. -/
theorem exists_mem_sup_apply_sub_mem_of_isIdempotentElem {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {e f : End R M} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {P Q : Submodule R M} (hP : P ∈ f.invtSubmodule) (hQ : Q ∈ e.invtSubmodule) {ξ : M}
    (heξ : e ξ ∈ P ⊔ Q) (hfξ : f ξ ∈ P ⊔ Q) :
    ∃ ι ∈ P ⊔ Q, e (ξ - ι) ∈ Q ∧ f (ξ - ι) ∈ P := by
  obtain ⟨p₁, hp₁, q₁, hq₁, h₁⟩ := Submodule.mem_sup.1 heξ
  obtain ⟨p₂, hp₂, q₂, hq₂, h₂⟩ := Submodule.mem_sup.1 hfξ
  -- the correction is `ι = p₁ + q₂`: as `e ξ = e (e ξ)` and `f ξ = f (f ξ)`, we get
  -- `e (ξ - ι) = e (q₁ - q₂)` and `f (ξ - ι) = f (p₂ - p₁)`
  have he' : e (p₁ + q₁) = e ξ := by rw [h₁, ← _root_.mul_apply_eq_comp, he.eq]
  have hf' : f (p₂ + q₂) = f ξ := by rw [h₂, ← _root_.mul_apply_eq_comp, hf.eq]
  refine ⟨p₁ + q₂, Submodule.add_mem_sup hp₁ hq₂, ?_, ?_⟩
  · simpa [← he'] using hQ (sub_mem hq₁ hq₂)
  · simpa [← hf'] using hP (sub_mem hp₂ hp₁)

end TauCeti.End
