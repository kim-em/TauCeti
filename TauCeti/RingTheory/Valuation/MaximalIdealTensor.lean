/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing

import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion-freeness of $`\mathfrak{m} \otimes S` for valuation domains

Let $`V` be a valuation domain with maximal ideal $`\mathfrak{m}`. Since $`V` is a Bézout domain and
$`\mathfrak{m}` is torsion-free, $`\mathfrak{m}` is a flat $`V`-module
({name}`Module.Flat.of_isBezout`).

When $`\mathfrak{m}` is not finitely generated (such as the tilt $`O^\flat` of the ring of integers
of $`\mathbb{C}_p`), every element of $`\mathfrak{m}` factors as a single product of two elements of
$`\mathfrak{m}` ({name}`TauCeti.ValuationRing.exists_mul_eq_of_mem_maximalIdeal`). Combining this
with flatness of $`\mathfrak{m}` and {name}`Ideal.isSMulRegular_tensorProduct_of_isReduced`, if
$`\mathfrak{m} \le \sqrt{t}` then multiplication by $`t` is injective on
$`\mathfrak{m} \otimes_{V} S` for every reduced $`V`-algebra $`S`
({forward}`TauCeti.ValuationRing.isSMulRegular_maximalIdeal_tensorProduct_of_isReduced`). In
particular, when $`\mathfrak{m} \le \sqrt{t}` for every nonzero $`t : V`, the tensor product
$`\mathfrak{m} \otimes_{V} S` is torsion-free over $`V`
({forward}`TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`).
Torsion-freeness of $`\mathfrak{m} \otimes_{O^\flat} S` is the input needed to treat it as an exact
coefficient module in almost descent for perfect $`O^\flat`-algebras.

## Main results

* {forward}`TauCeti.ValuationRing.isSMulRegular_maximalIdeal_tensorProduct_of_isReduced` and
  {forward}`TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`: regularity
  of $`t` and torsion-freeness of $`\mathfrak{m} \otimes_{V} S` for a valuation domain $`V` with
  non-finitely-generated maximal ideal $`\mathfrak{m}` contained in $`\sqrt{t}` (for every nonzero
  $`t`, in the torsion-free case), and a reduced $`V`-algebra $`S`.

## References

* P. Scholze, _Étale cohomology of diamonds_, arXiv:1709.07343 (2017), §8.
* grh-lean, https://github.com/lsernau/grh-lean (at commit 647eeedb4f0a, Apache 2.0, Copyright 2026
  Anthropic, PBC), file
  [src/Lib/PadicComparison/Descent/AlmostDescent.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0a/src/Lib/PadicComparison/Descent/AlmostDescent.lean)
  (the source's lemma that the tensor product of the maximal ideal with a reduced algebra is
  torsion-free).
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.ValuationRing

section Reduced

variable {V S : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [CommRing S] [Algebra V S] [IsReduced S]

/-- For a valuation domain {lean}`V` whose maximal ideal $`\mathfrak{m}` is not finitely generated
and lies in the radical of $`(t)`, and any reduced {lean}`V`-algebra {lean}`S`, multiplication by
{lean}`t` is injective on $`\mathfrak{m} \otimes_{V} S`. -/
theorem isSMulRegular_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG) {t : V} (ht : maximalIdeal V ≤ (Ideal.span {t}).radical) :
    IsSMulRegular (maximalIdeal V ⊗[V] S) t := by
  refine (maximalIdeal V).isSMulRegular_tensorProduct_of_isReduced fun m hm ↦ ?_
  obtain ⟨s, hs, k, hk, hsk⟩ := exists_mul_eq_of_mem_maximalIdeal hfg hm
  exact ⟨s, ht hs, k, hk, hsk⟩

/-- For a valuation domain {lean}`V` whose maximal ideal $`\mathfrak{m}` is not finitely generated
and lies in the radical of $`(t)` for every nonzero $`t : V` (for instance, a rank-one valuation
domain with non-finitely-generated maximal ideal), $`\mathfrak{m} \otimes_{V} S` is torsion-free
over {lean}`V` for every reduced {lean}`V`-algebra {lean}`S`. -/
theorem isTorsionFree_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG)
    (hV : ∀ t : V, t ≠ 0 → maximalIdeal V ≤ (Ideal.span {t}).radical) :
    Module.IsTorsionFree V (maximalIdeal V ⊗[V] S) :=
  ⟨fun t ht ↦ isSMulRegular_maximalIdeal_tensorProduct_of_isReduced hfg (hV t ht.ne_zero)⟩

end Reduced

end TauCeti.ValuationRing
