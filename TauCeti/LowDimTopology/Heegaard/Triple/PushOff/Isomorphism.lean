/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.Grading
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.SmallTriangle
public import TauCeti.LowDimTopology.Heegaard.Triple.PushOff.TriangleMap
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The triangle map of the push-off triple at $`\Theta` is a graded isomorphism

Let $`(\Sigma, \alpha, \beta, \gamma, z)` be the push-off triple
{name}`TauCeti.HeegaardRegionSystem.pushOffTriple` of a pointed Heegaard diagram
$`H = (\Sigma, \alpha, \beta, z)`: every $`\gamma_j` is a small push-off of $`\beta_j` with a finger
back across $`\beta_j`, so the generators of $`(\alpha, \gamma)` are copies $`x'` of the generators
$`x` of $`H`, and $`\Theta` is the top generator of $`(\beta, \gamma)`. Ozsváth and Szabó prove the
isotopy invariance of $`\widehat{HF}` by showing that the triangle map
$`x \mapsto \hat{F}(x \otimes \Theta)` is an isomorphism
$`\widehat{CF}(\alpha, \beta) \to \widehat{CF}(\alpha, \gamma)`. This file proves that statement for
the combinatorial counts of domains of {module}`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`,
together with its compatibility with the Maslov gradings.

* *Isomorphism.* When $`H` is weakly admissible and the pieces of the thin regions between the
  $`\beta`- and the $`\gamma`-curves are disks ($`\chi = 1` on them), the map
  $`c \mapsto \hat{F}(c \otimes \Theta)` is bijective
  ({forward}`TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero`).
  It is triangular for an area filtration
  ({name}`TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_iff`), and its
  diagonal coefficients, those of $`x'` in $`\hat{F}(x \otimes \Theta)`, are $`1`, counting the
  small triangle of $`x`
  ({name}`TauCeti.HeegaardRegionSystem.hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero`).
* *Gradings.* Two triangle domains of the push-off triple with corners $`x`, $`y`, $`w` and $`x`,
  $`y`, $`w'` differ by a domain of $`(\alpha, \gamma)` from $`w'` to $`w` plus a periodic domain of
  $`(\beta, \gamma)`
  ({name (full := TauCeti.HeegaardRegionSystem.exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple)}`exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple`).
  Comparing with the small triangle, of Maslov index zero, this shows that for Maslov gradings $`gr`
  of $`(\beta, \gamma)` and of $`(\alpha, \gamma)` every triangle domain $`E` with corners $`x`,
  $`\Theta`, $`w` has $`\mu(E) - 2 n_z(E) = gr(x') - gr(w)`
  ({forward (full := TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple)}`maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple`).
  So every term $`w` of $`\hat{F}(x \otimes \Theta)` has the grading of $`x'`
  ({forward (full := TauCeti.HeegaardRegionSystem.eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero)}`eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero`):
  the map $`c \mapsto \hat{F}(c \otimes \Theta)` is homogeneous of degree zero for the grading
  $`x \mapsto gr(x')` of the generators of $`(\alpha, \beta)`.

As in {module}`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, these are statements about
counts of domains, not of holomorphic triangles. The chain map property of the triangle map, which
needs the counts of the ends of one-dimensional moduli spaces of holomorphic triangles, is not
treated here.

## Main results

In the namespace {name}`TauCeti.HeegaardRegionSystem`:

* {forward (full := TauCeti.HeegaardRegionSystem.bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero)}`bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero`:
  the hat triangle map of the push-off triple at $`\Theta` is an isomorphism.
* {forward (full := TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple)}`maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple`:
  the quantity $`\mu(E) - 2 n_z(E)` of a triangle domain $`E` at $`\Theta` is fixed by the gradings
  of its corners.
* {forward (full := TauCeti.HeegaardRegionSystem.eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero)}`eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero`:
  the hat triangle map at $`\Theta` sends $`x` to terms of the grading of $`x'`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §9 (the triple in which $`\gamma` is a
  small isotopic translate of $`\beta`, and the proof that its triangle map at $`\Theta` is an
  isomorphism).
-/

public section

open Finsupp

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : Fin n → Point}
  {hp : ∀ j, H.beta (p j) = j}

/-! ### The isomorphism -/

section Isomorphism

variable [Fintype Point] [Fintype Region]

/-- *The hat triangle map of the push-off triple at $`\Theta` is an isomorphism.* For a weakly
admissible {lean}`H` whose thin-region pieces are disks ($`\chi = 1` on them), the map
$`c \mapsto \hat{F}(c \otimes \Theta)` from the chains of $`(\alpha, \beta)` to those of
$`(\alpha, \gamma)` is bijective: it is triangular for an area filtration of the generators, and its
diagonal coefficients, those of $`x'` in $`\hat{F}(x \otimes \Theta)`, are $`1`. -/
theorem bijective_hatTriangleMap_pushOffTriple_pushOffTheta_zero (hH : H.WeaklyAdmissible)
    {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ} (hχ : ∀ q, χ (.inr (.inl q)) = 1) :
    Function.Bijective fun c =>
      (H.pushOffTriple p hp).hatTriangleMap χ c (single (H.pushOffTheta p hp 0) 1) :=
  (bijective_hatTriangleMap_pushOffTriple_iff hH χ _).2 fun x => by
    rw [hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero hH hχ
      (point_pushOffAlphaGammaGeneratorEquiv_symm_pushOffAlphaBetaGeneratorEquiv x)]
    exact one_ne_zero

end Isomorphism

/-! ### Gradings -/

section Grading

variable [Fintype Point] [Fintype Region] [Fintype Basepoint]
  {χ : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}
  {grBC : (H.pushOffTriple p hp).betaGamma.Generator → ℚ}
  {grAC : (H.pushOffTriple p hp).alphaGamma.Generator → ℚ}
  {x : (H.pushOffTriple p hp).alphaBeta.Generator} {w : (H.pushOffTriple p hp).alphaGamma.Generator}
  {E : Region ⊕ (Point ⊕ Fin n × Fin 2) → ℤ}

/-- *The Maslov index of a triangle domain at $`\Theta`.* For Maslov gradings $`gr` of
$`(\beta, \gamma)` and of $`(\alpha, \gamma)`, when the pieces of the thin regions are disks
($`\chi = 1` on them), every triangle domain {lean}`E` of the push-off triple with corners
{lean}`x`, $`\Theta`, {lean}`w` has $`\mu(E) - 2 n_z(E) = gr(x') - gr(w)`, where $`x'` is the copy
of {lean}`x`. -/
theorem maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple
    (hBC : (H.pushOffTriple p hp).IsBetaGammaMaslovGrading χ grBC)
    (hAC : (H.pushOffTriple p hp).IsAlphaGammaMaslovGrading χ grAC)
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (hE : (H.pushOffTriple p hp).IsTriangleDomain x (H.pushOffTheta p hp 0) w E) :
    (H.pushOffTriple p hp).maslovIndex χ x w E - 2 * ∑ z, (E (.inl (H.basepoint z)) : ℚ) =
      grAC (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) - grAC w := by
  have hx' := point_pushOffAlphaGammaGeneratorEquiv_symm_pushOffAlphaBetaGeneratorEquiv x
  have hS := isTriangleDomain_pushOffSmallTriangle hx'
  obtain ⟨D, hD, hP⟩ := exists_isAlphaGammaDomainBetween_of_isTriangleDomain_pushOffTriple hE hS
  -- `E` is the small triangle `S` of `x`, juxtaposed with the domain `D` of `(α, γ)` at its corner
  -- `x'`, plus a periodic domain `P` of `(β, γ)`; neither changes the grading shift, computed here
  -- with the zero function on the generators of `(α, β)`.
  have hE' : E = H.pushOffSmallTriangle x + D + (0 + (E - (H.pushOffSmallTriangle x + D)) + 0) := by
    abel
  have hshift := congrArg ((H.pushOffTriple p hp).gradingShift χ 0 grBC grAC x
    (H.pushOffTheta p hp 0) w) hE'
  rw [HeegaardTripleRegionSystem.gradingShift_add_of_mem_triplyPeriodicDomains
      (HeegaardTripleRegionSystem.doublyPeriodicDomains_le_triplyPeriodicDomains
        (HeegaardTripleRegionSystem.betaGammaPeriodicDomains_le_doublyPeriodicDomains
          (by simpa using hP))),
    (hS.add_isAlphaGammaDomainBetween hD).periodicMaslovIndex_add_add_eq χ
      (zero_mem _) hP (zero_mem _), hBC.eulerMeasure_add_two_mul_eq_zero hP (H.pushOffTheta p hp 0),
    hS.gradingShift_add hAC hD, HeegaardTripleRegionSystem.gradingShift_def,
    HeegaardTripleRegionSystem.gradingShift_def, maslovIndex_pushOffSmallTriangle hχ hx'] at hshift
  simp only [map_zero, mul_zero, add_zero, pushOffTriple_basepoint,
    pushOffSmallTriangle_inl, Int.cast_zero, Finset.sum_const_zero, Pi.zero_apply] at hshift
  linarith

/-- *The hat triangle map at $`\Theta` preserves the grading of the copy.* For Maslov gradings $`gr`
of $`(\beta, \gamma)` and of $`(\alpha, \gamma)`, when the pieces of the thin regions are disks
($`\chi = 1` on them), every term {lean}`w` of $`\hat{F}(x \otimes \Theta)` has the grading
$`\operatorname{gr}(w) = \operatorname{gr}(x')` of the copy $`x'` of {lean}`x`. -/
theorem eq_of_hatTriangleCoefficient_pushOffTriple_pushOffTheta_zero_ne_zero
    (hBC : (H.pushOffTriple p hp).IsBetaGammaMaslovGrading χ grBC)
    (hAC : (H.pushOffTriple p hp).IsAlphaGammaMaslovGrading χ grAC)
    (hχ : ∀ q, χ (.inr (.inl q)) = 1)
    (h : (H.pushOffTriple p hp).hatTriangleCoefficient χ x (H.pushOffTheta p hp 0) w ≠ 0) :
    grAC w = grAC (pushOffAlphaGammaGeneratorEquiv.symm (pushOffAlphaBetaGeneratorEquiv x)) := by
  obtain ⟨E, hE⟩ :=
    HeegaardTripleRegionSystem.nonempty_hatTriangleDomains_of_hatTriangleCoefficient_ne_zero h
  obtain ⟨hE, hz, -, hμ⟩ := HeegaardTripleRegionSystem.mem_hatTriangleDomains_iff.1 hE
  have hz' (z : Basepoint) : E (.inl (H.basepoint z)) = 0 := by simpa using hz z
  have := maslovIndex_sub_two_mul_eq_of_isTriangleDomain_pushOffTriple hBC hAC hχ hE
  simp only [hμ, hz', Int.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero] at this
  linarith

end Grading

end HeegaardRegionSystem

end TauCeti
