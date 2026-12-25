/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Brace
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-braces of Taylor maps

Let $`M` carry an internal $`\mathbb{Z}`-grading $`G`. Following Getzler and Jones, the
*multi-brace* $`F\{g_1, \ldots, g_r\}` of Taylor maps $`F, g_1, \ldots, g_r : T^c(M) \to M` of the
reduced tensor coalgebra (suspended Hochschild cochains, when $`M` is a suspension $`sA`) is the sum
over all ways of inserting $`g_1, \ldots, g_r`, in this order, into disjoint blocks of consecutive
inputs of $`F`, each $`g_i` carrying the Koszul sign of passing the inputs before its block. For one
operation it is the brace $`F\{g\} = F \circ D(g)` of {name}`TauCeti.ReducedTensorWords.brace`, and
for none it is $`F`.

The insertions themselves are the endomorphism of words {name}`TauCeti.TensorWords.braceInsertion`
applied to $`G` and $`L` of
{module}`TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion`; inserting one operation
is its graded Taylor expansion, which identifies the one-operation multi-brace with the brace.

## Main definitions

* {forward}`TauCeti.ReducedTensorWords.multiBrace`: the multi-brace $`F\{g_1, \ldots, g_r\}`.

## Main results

* {forward}`TauCeti.ReducedTensorWords.multiBrace_nil` and
  {forward}`TauCeti.ReducedTensorWords.multiBrace_singleton`: $`F\{\} = F` and $`F\{g\}` is the
  brace.

## References

* E. Getzler and J. D. S. Jones, _A-infinity algebras and the cyclic bar complex_, Illinois
  Journal of Mathematics 34 (1990), 256--283, Section 1.
* M. Gerstenhaber and A. A. Voronov, _Homotopy G-algebras and moduli space operad_,
  International Mathematics Research Notices 1995, no. 3, 141--153.
-/

public section

universe uR uM

namespace TauCeti

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The *multi-brace* $`F\{g_1, \ldots, g_r\}` of Taylor maps of the reduced tensor coalgebra, for
the list $`L = [(g_1, q_1), \ldots, (g_r, q_r)]` of operations $`g_i` with twist parameters $`q_i`:
on a word, the sum over all ways of inserting $`g_1, \ldots, g_r` in this order into disjoint blocks
of consecutive letters, each $`g_i` with the Koszul sign of passing the letters before its block,
followed by {lean}`F`. For the empty list it is {lean}`F`, and for a single operation it is the
brace $`F\{g\}`. -/
noncomputable def multiBrace (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) : ReducedTensorWords R M →ₗ[R] M :=
  F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L)

theorem multiBrace_def (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G F L = F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L) :=
  (rfl)

/-- The multi-brace with no operations is the Taylor map itself: $`F\{\} = F`. -/
@[simp]
theorem multiBrace_nil (F : ReducedTensorWords R M →ₗ[R] M) : multiBrace G F [] = F :=
  LinearMap.ext fun w ↦ by simp [multiBrace_def]

/-- The multi-brace with one operation is the brace: $`F\{g\}` =
{name}`TauCeti.ReducedTensorWords.brace`. -/
@[simp]
theorem multiBrace_singleton (F g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    multiBrace G F [(g, q)] = brace G F g q := by
  rw [multiBrace_def, TensorWords.restrictReduced_braceInsertion_singleton, brace_def]

/-- The multi-brace is additive in the outer Taylor map. -/
@[simp]
theorem multiBrace_add_left (F₁ F₂ : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (F₁ + F₂) L = multiBrace G F₁ L + multiBrace G F₂ L :=
  LinearMap.add_comp _ _ _

/-- The multi-brace is {lean}`R`-linear in the outer Taylor map. -/
@[simp]
theorem multiBrace_smul_left (c : R) (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (c • F) L = c • multiBrace G F L :=
  LinearMap.smul_comp _ _ _

/-- The multi-brace of the zero map vanishes. -/
@[simp]
theorem multiBrace_zero_left (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G 0 L = 0 :=
  LinearMap.zero_comp _

end ReducedTensorWords

end TauCeti
