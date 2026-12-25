/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.Triple.Alexander
public import TauCeti.LowDimTopology.Heegaard.Triple.KnotMinus
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.SmallTriangle
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.TriangleMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Alexander filtration of the push-off triangle map

Let $`H = (\Sigma, \alpha, \beta)` be a Heegaard diagram carrying the basepoints of a knot or link,
the $`w`'s picked out by $`\iota` and the $`z`'s, and let $`(\Sigma, \alpha, \beta, \gamma)` be its
push-off triple {name}`TauCeti.HeegaardRegionSystem.pushOffTriple`, in which every $`\gamma_j` is a
small push-off of $`\beta_j`. Ozsváth and Szabó prove the invariance of knot Floer homology under
isotopies away from the basepoints with the triangle map $`x \mapsto F(x \otimes \Theta)` of such a
triple, which respects the Alexander filtrations. This file shows this for the combinatorial counts
of domains.

* *Alexander functions.* If $`A` is an Alexander function on the generators of $`H`
  ({name}`TauCeti.HeegaardRegionSystem.IsAlexanderFunction`), then $`A` on the generators of
  $`(\alpha, \beta)`, $`0` on those of $`(\beta, \gamma)` and $`A` on the copies $`w'` of the
  generators $`w` of $`H` in $`(\alpha, \gamma)` are Alexander functions of the push-off triple
  ({forward}`TauCeti.HeegaardRegionSystem.IsAlexanderFunction.pushOffTriple`): a triangle domain
  with corners $`x`, $`y`, $`w'` restricts to a domain of $`H` from $`x` to $`w` with the same
  multiplicities at the basepoints
  ({name}`TauCeti.HeegaardRegionSystem.isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple`).
* *The filtered map.* So, by the general results of
  {module}`TauCeti.LowDimTopology.Heegaard.Triple.Alexander`, the hat triangle map of the push-off
  triple pointed at the $`w`'s maps the chains of $`(\alpha, \beta)` in Alexander filtration level
  $`k` to chains of $`(\alpha, \gamma)` in level $`k`, against any chain of $`(\beta, \gamma)`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_mem_supported_setOf_le)}`IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_mem_supported_setOf_le`,
  in the namespace {name}`TauCeti.HeegaardRegionSystem`), and the map it induces on the associated
  graded objects is the hat triangle map of the push-off triple pointed at all the basepoints
  ({forward (full := TauCeti.HeegaardRegionSystem.IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_sub_mem_supported)}`IsAlexanderFunction.hatTriangleMap_pushOffTriple_withBasepoints_sub_mem_supported`).
* *The diagonal.* At the top generator $`\Theta`, the coefficient of the copy $`x'` of $`x` in the
  image of $`x \otimes \Theta` under the map pointed at the $`w`'s is $`1`, counting the small
  triangle, when $`H` is weakly admissible and the pieces of the thin regions are disks
  ({forward (full := TauCeti.HeegaardRegionSystem.IsAlexanderFunction.hatTriangleCoefficient_pushOffTriple_withBasepoints_pushOffTheta_zero)}`IsAlexanderFunction.hatTriangleCoefficient_pushOffTriple_withBasepoints_pushOffTheta_zero`):
  $`x'` has the Alexander grading of $`x`, so this coefficient is that of the map pointed at all the
  basepoints
  ({name (full := TauCeti.HeegaardRegionSystem.hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero)}`hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`).

* *The minus map.* For a doubly pointed diagram with basepoints $`w` and $`z` and an Alexander
  grading $`A` with $`A(x) - A(y) = n_z(D) - n_w(D)` for every domain $`D` from $`x` to $`y`, the
  same functions $`A`, $`0` and $`A` are Alexander functions of the knot for the push-off triple
  ({forward}`TauCeti.HeegaardRegionSystem.isKnotAlexanderFunction_pushOffTriple`). So, by
  {module}`TauCeti.LowDimTopology.Heegaard.Triple.KnotMinus`, the minus triangle map of the push-off
  triple pointed at $`w` maps the chains of $`(\alpha, \beta)` in Alexander level at most $`a`, in
  which $`U^k x` has level $`A(x) - k`, to chains of $`(\alpha, \gamma)` in level at most $`a`,
  against any chain of $`(\beta, \gamma)`
  ({forward (full := TauCeti.HeegaardRegionSystem.sub_le_of_coeff_minusTriangleMap_pushOffTriple_withBasepoints_ne_zero)}`sub_le_of_coeff_minusTriangleMap_pushOffTriple_withBasepoints_ne_zero`),
  and the map it induces on the associated graded objects is the minus knot triangle map
  ({forward (full := TauCeti.HeegaardRegionSystem.sub_lt_of_coeff_minusTriangleMap_pushOffTriple_sub_knotMinusTriangleMap_ne_zero)}`sub_lt_of_coeff_minusTriangleMap_pushOffTriple_sub_knotMinusTriangleMap_ne_zero`).

As elsewhere for {name}`TauCeti.HeegaardTripleRegionSystem`, these are counts of domains, not of
holomorphic triangles.

## References

* P. Ozsváth and Z. Szabó, _Holomorphic disks and knot invariants_, Adv. Math. *186* (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (invariance of the knot filtration
  under isotopies and handleslides away from the basepoints).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the push-off triple and its
  triangle map at $`\Theta`).
-/

public section

open Finsupp Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint W : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}
  {hp : ∀ j, H.beta (p j) = j} {ι : W → Basepoint} {A : H.Generator → ℤ}

namespace IsAlexanderFunction

variable [Fintype Basepoint]

/-- *Alexander functions of the push-off triple.* An Alexander function {lean}`A` on the generators
of {lean}`H`, for the basepoints picked out by {lean}`ι`, gives the Alexander functions {lean}`A` on
the generators of $`(\alpha, \beta)`, $`0` on those of $`(\beta, \gamma)` and {lean}`A` on the
copies in $`(\alpha, \gamma)` of the generators of {lean}`H`: a triangle domain with corners
{lean}`x`, {lean}`y`, $`w'` restricts to a domain of {lean}`H` from {lean}`x` to {lean}`w` with the
same multiplicities at the basepoints. -/
theorem pushOffTriple (hA : H.IsAlexanderFunction ι A) :
    (H.pushOffTriple p hp).IsAlexanderFunction ι (A ∘ pushOffAlphaBetaGeneratorEquiv) 0
      (A ∘ pushOffAlphaGammaGeneratorEquiv) := by
  rw [HeegaardTripleRegionSystem.isAlexanderFunction_iff]
  intro x y w D hD hw
  simpa using (isAlexanderFunction_iff.mp hA) _ _ _
    (isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple hD) fun i => by simpa using hw i

variable [Fintype Point] [Fintype Region] {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- *The push-off triangle map is filtered by the Alexander grading.* The hat triangle map of the
push-off triple pointed at the $`w`'s maps the chains of $`(\alpha, \beta)` supported in Alexander
gradings at most {lean}`k`, paired with any chain of $`(\beta, \gamma)`, to chains of
$`(\alpha, \gamma)` supported in Alexander gradings at most {lean}`k`. -/
theorem hatTriangleMap_pushOffTriple_withBasepoints_mem_supported_setOf_le
    (hA : H.IsAlexanderFunction ι A) {k : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A (pushOffAlphaBetaGeneratorEquiv x) ≤ k})
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ ZMod 2) :
    ((H.pushOffTriple p hp).withBasepoints ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleMap
        χ c d ∈ supported (ZMod 2) (ZMod 2) {w | A (pushOffAlphaGammaGeneratorEquiv w) ≤ k} := by
  simpa using hA.pushOffTriple.hatTriangleMap_withBasepoints_mem_supported_setOf_le (l := 0) hc
    (d := d) (by simp)

/-- *The associated graded of the push-off triangle map.* On chains of $`(\alpha, \beta)` supported
in Alexander gradings at most {lean}`k`, paired with any chain of $`(\beta, \gamma)`, the hat
triangle maps of the push-off triple pointed at the $`w`'s and at all the basepoints agree up to a
chain supported in Alexander gradings below {lean}`k`. -/
theorem hatTriangleMap_pushOffTriple_withBasepoints_sub_mem_supported
    (hA : H.IsAlexanderFunction ι A) {k : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ ZMod 2}
    (hc : c ∈ supported (ZMod 2) (ZMod 2) {x | A (pushOffAlphaBetaGeneratorEquiv x) ≤ k})
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ ZMod 2) :
    ((H.pushOffTriple p hp).withBasepoints ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleMap
        χ c d - (H.pushOffTriple p hp).hatTriangleMap χ c d ∈
      supported (ZMod 2) (ZMod 2) {w | A (pushOffAlphaGammaGeneratorEquiv w) < k} := by
  simpa using
    hA.pushOffTriple.hatTriangleMap_withBasepoints_sub_hatTriangleMap_mem_supported (l := 0) hc
      (d := d) (by simp)

/-- *The diagonal coefficient of the filtered push-off map at $`\Theta`.* When {lean}`H` is weakly
admissible and the pieces of the thin regions are disks, the hat triangle map of the push-off triple
pointed at the $`w`'s sends $`x \otimes \Theta` to the copy $`x'` of {lean}`x` with coefficient
$`1`: $`x'` has the Alexander grading of {lean}`x`, so this coefficient is that of the map pointed
at all the basepoints, which counts the small triangle. -/
theorem hatTriangleCoefficient_pushOffTriple_withBasepoints_pushOffTheta_zero
    (hA : H.IsAlexanderFunction ι A) (hH : H.WeaklyAdmissible) (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (x : (H.pushOffTriple p hp).alphaBeta.Generator) :
    ((H.pushOffTriple p hp).withBasepoints
        ((H.pushOffTriple p hp).basepoint ∘ ι)).hatTriangleCoefficient χ x (H.pushOffTheta p hp 0)
      (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) = 1 := by
  rw [hA.pushOffTriple.hatTriangleCoefficient_withBasepoints_of_le (by simp)]
  exact hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero hH hχ (funext fun i => by
    rw [point_pushOffAlphaGammaGeneratorEquiv_symm, point_pushOffAlphaBetaGeneratorEquiv])

end IsAlexanderFunction

section KnotMinus

variable {w z : Basepoint}

/-- *Alexander functions of the knot for the push-off triple.* An Alexander grading {lean}`A` of the
doubly pointed diagram {lean}`H`, with $`A(x) - A(y) = n_z(D) - n_w(D)` for every domain {lean}`D`
from {lean}`x` to {lean}`y`, gives the Alexander functions {lean}`A` on the generators of
$`(\alpha, \beta)`, $`0` on those of $`(\beta, \gamma)` and {lean}`A` on the copies in
$`(\alpha, \gamma)` of the generators of {lean}`H`: a triangle domain with corners {lean}`x`,
{lean}`y`, $`v'` restricts to a domain of {lean}`H` from {lean}`x` to {lean}`v` with the same
multiplicities at the basepoints. -/
theorem isKnotAlexanderFunction_pushOffTriple
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) :
    (H.pushOffTriple p hp).IsKnotAlexanderFunction w z (A ∘ pushOffAlphaBetaGeneratorEquiv) 0
      (A ∘ pushOffAlphaGammaGeneratorEquiv) := by
  rw [HeegaardTripleRegionSystem.isKnotAlexanderFunction_iff]
  intro x y v D hD
  simpa using hA (isDomainBetween_comp_inl_of_isTriangleDomain_pushOffTriple hD)

variable [Fintype Point] [Fintype Region] {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- *The minus push-off triangle map is filtered by the Alexander grading.* The minus triangle map
of the push-off triple pointed at {lean}`w` maps the chains of $`(\alpha, \beta)` in Alexander level
at most {lean}`a`, all of whose terms $`U^i x` have $`A(x) - i \le a`, paired with any chain of
$`(\beta, \gamma)`, to chains of $`(\alpha, \gamma)` in level at most {lean}`a`. -/
theorem sub_le_of_coeff_minusTriangleMap_pushOffTriple_withBasepoints_ne_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) {a : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ (ZMod 2)[X]}
    (hc : ∀ x (i : ℕ), (c x).coeff i ≠ 0 → A (pushOffAlphaBetaGeneratorEquiv x) - i ≤ a)
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ (ZMod 2)[X])
    {v : (H.pushOffTriple p hp).alphaGamma.Generator} {k : ℕ}
    (h : (((H.pushOffTriple p hp).withBasepoints fun _ : Unit =>
      (H.pushOffTriple p hp).basepoint w).minusTriangleMap χ c d v).coeff k ≠ 0) :
    A (pushOffAlphaGammaGeneratorEquiv v) - k ≤ a := by
  have hA' := isKnotAlexanderFunction_pushOffTriple (p := p) (hp := hp) hA
  simpa using hA'.sub_le_add_of_coeff_minusTriangleMap_withBasepoints_ne_zero (b := 0) hc (d := d)
    (fun _ j _ => by simp) h

/-- *The associated graded of the minus push-off triangle map.* On chains of $`(\alpha, \beta)` in
Alexander level at most {lean}`a`, paired with any chain of $`(\beta, \gamma)`, the minus triangle
map of the push-off triple pointed at {lean}`w` and its minus knot triangle map agree up to a chain
in levels below {lean}`a`. -/
theorem sub_lt_of_coeff_minusTriangleMap_pushOffTriple_sub_knotMinusTriangleMap_ne_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) {a : ℤ}
    {c : (H.pushOffTriple p hp).alphaBeta.Generator →₀ (ZMod 2)[X]}
    (hc : ∀ x (i : ℕ), (c x).coeff i ≠ 0 → A (pushOffAlphaBetaGeneratorEquiv x) - i ≤ a)
    (d : (H.pushOffTriple p hp).betaGamma.Generator →₀ (ZMod 2)[X])
    {v : (H.pushOffTriple p hp).alphaGamma.Generator} {k : ℕ}
    (h : (((H.pushOffTriple p hp).withBasepoints fun _ : Unit =>
      (H.pushOffTriple p hp).basepoint w).minusTriangleMap χ c d v -
        (H.pushOffTriple p hp).knotMinusTriangleMap χ w z c d v).coeff k ≠ 0) :
    A (pushOffAlphaGammaGeneratorEquiv v) - k < a := by
  have hA' := isKnotAlexanderFunction_pushOffTriple (p := p) (hp := hp) hA
  simpa using
    hA'.sub_lt_add_of_coeff_minusTriangleMap_withBasepoints_sub_knotMinusTriangleMap_ne_zero
      (b := 0) hc (d := d) (fun _ j _ => by simp) h

end KnotMinus

end HeegaardRegionSystem

end TauCeti
