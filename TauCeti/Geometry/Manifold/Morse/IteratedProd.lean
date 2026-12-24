/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.IteratedProd
public import TauCeti.Geometry.Manifold.Morse.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The iterated separated sum of a Morse function

Let $`f` be a function on a manifold $`M`. On the product
{forward_lean (ns := TauCeti.IsMorse)}`IteratedProd M n` of $`n + 1` copies of $`M`
({name}`TauCeti.IteratedProd`), the iterated separated sum

$`\operatorname{iteratedProdSum}(f, n)(x_0, \ldots, x_n) = f(x_0) + \cdots + f(x_n)`

({forward}`TauCeti.iteratedProdSum`) is a Morse function when $`f` is
({forward}`TauCeti.IsMorse.iteratedProdSum`), and its critical counts are the iterated convolutions
of those of $`f` ({forward}`TauCeti.criticalCount_iteratedProdSum_succ`), so that its Morse
polynomial is the $`(n + 1)`-th power of that of $`f`. Each step of the iteration is a separated sum
on a binary product, read in the product charts, so the results on separated sums of
{module}`TauCeti.Geometry.Manifold.Morse.Prod` apply to it.

## Main definitions

* {forward}`TauCeti.iteratedProdSum`: the iterated separated sum of $`f` on
  {forward_lean (ns := TauCeti.IsMorse)}`IteratedProd M n`.

## Main results

* {forward}`TauCeti.IsMorse.iteratedProdSum`: the iterated separated sum of a Morse function is
  Morse.
* {forward}`ContMDiff.iteratedProdSum`: the iterated separated sum of a $`C^k` function is $`C^k`.
* {forward}`TauCeti.criticalCount_iteratedProdSum_zero` and
  {forward}`TauCeti.criticalCount_iteratedProdSum_succ`: the critical counts of the iterated
  separated sum are iterated convolutions of those of $`f`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the integral Morse complex, and its computation for the torus).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

section Definitions

variable {M : Type*}

/-- The *iterated separated sum* of a function {lean}`f` on {lean}`M`: the function
$`(x_0, \ldots, x_n) \mapsto f x_0 + \cdots + f x_n` on the product {lean}`IteratedProd M n` of
$`n + 1` copies of {lean}`M`. -/
@[expose]
def iteratedProdSum (f : M → ℝ) : (n : ℕ) → IteratedProd M n → ℝ
  | 0 => f
  | n + 1 => iteratedProdSum f n ∘ Prod.fst + f ∘ Prod.snd

/-- On one copy of {lean}`M`, the iterated separated sum of {lean}`f` is {lean}`f`. -/
@[simp]
theorem iteratedProdSum_zero (f : M → ℝ) : iteratedProdSum f 0 = f :=
  (rfl)

/-- On $`n + 2` copies of {lean}`M`, the iterated separated sum of {lean}`f` is the separated sum of
the one on $`n + 1` copies and of {lean}`f`. -/
@[simp]
theorem iteratedProdSum_succ (f : M → ℝ) (n : ℕ) :
    iteratedProdSum f (n + 1) = iteratedProdSum f n ∘ Prod.fst + f ∘ Prod.snd :=
  (rfl)

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ}

/-- *The iterated separated sum of a Morse function is a Morse function.* -/
theorem IsMorse.iteratedProdSum (hf : IsMorse 𝓘(ℝ, E) f) :
    ∀ n, IsMorse 𝓘(ℝ, IteratedProdModel E n) (iteratedProdSum f n)
  | 0 => hf
  | n + 1 => (IsMorse.iteratedProdSum hf n).comp_fst_add_comp_snd_chartedSpaceProd hf

/-- *The iterated separated sum of a $`C^k` function is $`C^k`.* -/
theorem _root_.ContMDiff.iteratedProdSum {k : WithTop ℕ∞} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k f) :
    ∀ n, ContMDiff 𝓘(ℝ, IteratedProdModel E n) 𝓘(ℝ) k (iteratedProdSum f n)
  | 0 => hf
  | n + 1 => ((ContMDiff.iteratedProdSum hf n).comp contMDiff_fst).add (hf.comp contMDiff_snd)

/-- On one copy of {lean}`M`, the critical counts of the iterated separated sum of {lean}`f` are
those of {lean}`f`, for the model $`\mathcal{I}(\mathbb{R}, E)`. Not a {tactic}`simp` lemma:
{tactic}`simp` first rewrites {lean}`iteratedProdSum f 0` to {lean}`f` by
{name}`TauCeti.iteratedProdSum_zero`, keeping the model {lean}`𝓘(ℝ, IteratedProdModel E 0)`. -/
theorem criticalCount_iteratedProdSum_zero (k : ℕ) :
    criticalCount 𝓘(ℝ, IteratedProdModel E 0) (iteratedProdSum f 0) k =
      criticalCount 𝓘(ℝ, E) f k :=
  (rfl)

/-- *The critical counts of the iterated separated sum are iterated convolutions.* For a $`C^2`
function {lean}`f`, the critical points of index {lean}`k` of the iterated separated sum on $`n + 2`
copies of {lean}`M` are the pairs of a critical point of index $`i` of the one on $`n + 1` copies
and a critical point of index $`j` of {lean}`f`, for $`i + j = k`. -/
theorem criticalCount_iteratedProdSum_succ [FiniteDimensional ℝ E]
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (n k : ℕ) :
    criticalCount 𝓘(ℝ, IteratedProdModel E (n + 1)) (iteratedProdSum f (n + 1)) k =
      ∑ ij ∈ Finset.antidiagonal k,
        criticalCount 𝓘(ℝ, IteratedProdModel E n) (iteratedProdSum f n) ij.1 *
          criticalCount 𝓘(ℝ, E) f ij.2 :=
  criticalCount_comp_fst_add_comp_snd_chartedSpaceProd (hf.iteratedProdSum n) hf k

end TauCeti
