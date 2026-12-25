/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.PowerSeries
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed triangle maps of a Heegaard triple

The minus triangle map
$`F^- : \operatorname{CF}^-(\alpha, \beta) \times \operatorname{CF}^-(\beta, \gamma) \to \operatorname{CF}^-(\alpha, \gamma)`
of a pointed Heegaard triple ({name}`TauCeti.HeegaardTripleRegionSystem.minusTriangleMap`) is a
bilinear map of free $`\mathbb{F}_2[U]`-modules on generators. Comparisons of Heegaard Floer
homology with other theories, such as Zemke's equivalence with lattice homology, are stated over
$`\mathbb{F}_2[[U]]`, on the completed chains $`\operatorname{Generator} \to \mathbb{F}_2[[U]]`, the
products over the generators of copies of $`\mathbb{F}_2[[U]]`; the completed minus complex of a
diagram is
{name (scope := "TauCeti.LowDimTopology.Heegaard.Flavor.Completed")}`TauCeti.HeegaardRegionSystem.completedMinusDifferential`.
This file extends the triangle map to these carriers.

The *completed triangle map*
{forward (full := TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap)}`completedMinusTriangleMap`
of $`T` and χ is the $`\mathbb{F}_2[[U]]`-bilinear map with the same coefficients: the component at
$`w` of the image of $`(c, d)` is $`\sum_x \sum_y c(x) \cdot d(y) \cdot F^-(x, y)_w`, with the
polynomial coefficients {name}`TauCeti.HeegaardTripleRegionSystem.minusTriangleCoefficient` read as
power series
({forward (full := TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_apply)}`completedMinusTriangleMap_apply`).
Since the triple has finitely many generators these are finite sums.

* It extends the minus triangle map: on polynomial chains read in the completion it is $`F^-`
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_coe)}`completedMinusTriangleMap_coe`),
  and it vanishes exactly when all coefficients of $`F^-` do
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_eq_zero_iff)}`completedMinusTriangleMap_eq_zero_iff`).
* Setting $`U = 0` gives the hat triangle map: when the counts are finite, the constant coefficients
  of the image of $`(c, d)` are the hat triangle map of the constant coefficients of $`c` and $`d`
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.constantCoeff_completedMinusTriangleMap)}`constantCoeff_completedMinusTriangleMap`).
* *Gradings.* Let $`\operatorname{grAB}`, $`\operatorname{grBC}`, $`\operatorname{grAC}` grade the
  generators of the three diagrams, so that $`U^k x` has degree $`\operatorname{gr}(x) - 2k`, and
  suppose every counted triangle domain has the same grading shift $`s`
  ({name}`TauCeti.HeegaardTripleRegionSystem.gradingShift`), as happens for the domains of one
  spin^c structure on a triple with Maslov gradings
  ({name}`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.gradingShift_eq_of_sub_mem`). Then
  each term $`U^j w` of $`F^-(x, y)` has degree $`\operatorname{gr}(x) + \operatorname{gr}(y) + s`
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero)}`sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero`),
  the completed triangle map sends completed chains of degrees $`a` and $`b` to a completed chain of
  degree $`a + b + s`
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_mem_completedMonomialGradedPiece)}`completedMinusTriangleMap_mem_completedMonomialGradedPiece`),
  and, against a homogeneous polynomial chain $`\Theta` of degree $`b` in the second slot, it
  commutes with taking homogeneous components, shifting the degree by $`b + s`
  ({forward (full := TauCeti.HeegaardTripleRegionSystem.completedMonomialComponent_add_completedMinusTriangleMap)}`completedMonomialComponent_add_completedMinusTriangleMap`).
  This last property, with the extension property, is what
  {name (scope := "TauCeti.Algebra.Module.GradedModule.Monomial.CompletedHomology")}`TauCeti.comp_eq_comp_of_completedMonomialComponent`
  and
  {name (scope := "TauCeti.Algebra.Module.GradedModule.Monomial.CompletedHomology")}`TauCeti.completedMonomialHomologyEquivPi_homologyMap`
  ask of a completion of a chain map, such as the map $`x \mapsto F^-(x, \Theta)` for a cycle
  $`\Theta`, before passing to completed homology.

As for $`F^-`, these are counts of domains; that $`F^-` is a chain map is not formalized here.

## Main definitions

* {forward}`TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap`: the triangle map on the
  completed chains over $`\mathbb{F}_2[[U]]`.

## Main results

* {forward}`TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_coe`: it extends the minus
  triangle map.
* {forward}`TauCeti.HeegaardTripleRegionSystem.constantCoeff_completedMinusTriangleMap`: setting
  $`U = 0` gives the hat triangle map.
* {forward}`TauCeti.HeegaardTripleRegionSystem.completedMinusTriangleMap_mem_completedMonomialGradedPiece`:
  it is homogeneous.
* {name}`TauCeti.HeegaardTripleRegionSystem`
  {forward (full := TauCeti.HeegaardTripleRegionSystem.sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero)}`sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero`:
  against a homogeneous polynomial chain $`\Theta`, the coefficients of $`c \mapsto F^-(c, \Theta)`
  are homogeneous.
* {forward}`TauCeti.HeegaardTripleRegionSystem.completedMonomialComponent_add_completedMinusTriangleMap`:
  against a homogeneous polynomial chain, it commutes with homogeneous components.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (the triangle maps).
* I. Zemke, _The equivalence of lattice and Heegaard Floer homology_,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2 (Heegaard Floer complexes and their
  maps over $`\mathbb{F}[[U]]`, completed as direct products over the generators).
-/

public section

open PowerSeries
open scoped Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] [Fintype Basepoint]

/-! ### The completed triangle map -/

open scoped Classical in
variable (T) in
/-- The *completed minus triangle map* of a Heegaard triple with region Euler characteristics
{lean}`χ`: the $`\mathbb{F}_2[[U]]`-bilinear map
$`\operatorname{CF}^-(\alpha, \beta) \times \operatorname{CF}^-(\beta, \gamma) \to \operatorname{CF}^-(\alpha, \gamma)`
on the completed chains $`\operatorname{Generator} \to \mathbb{F}_2[[U]]` given by the matrix
({name}`Matrix.toLinearMap₂'`) whose entry at $`(x, y)` is the completed chain with component
$`\operatorname{minusTriangleCoefficient}(\chi, x, y, w) \in \mathbb{F}_2[U]`
({name}`minusTriangleCoefficient`), read as a power series, at $`w`. Its component at $`w`
on $`(c, d)` is the sum, over the generators $`x` and $`y`, of $`c(x) \cdot d(y)` times that
coefficient ({forward}`completedMinusTriangleMap_apply`). -/
noncomputable def completedMinusTriangleMap (χ : Region → ℤ) :
    (T.alphaBeta.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧]
      (T.betaGamma.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧]
        T.alphaGamma.Generator → (ZMod 2)⟦X⟧ :=
  Matrix.toLinearMap₂' (ZMod 2)⟦X⟧
    (Matrix.of fun x y w => (T.minusTriangleCoefficient χ x y w : (ZMod 2)⟦X⟧))

variable {χ : Region → ℤ}

/-- *The components of the completed triangle map.* The component at {lean}`w` of the image of
$`(c, d)` is the sum, over the generators $`x` and $`y`, of $`c(x) \cdot d(y)` times the coefficient
of the minus triangle map from $`x \otimes y` to {lean}`w`. -/
@[simp]
theorem completedMinusTriangleMap_apply (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧)
    (d : T.betaGamma.Generator → (ZMod 2)⟦X⟧) (w : T.alphaGamma.Generator) :
    T.completedMinusTriangleMap χ c d w =
      ∑ x, ∑ y, c x * d y * (T.minusTriangleCoefficient χ x y w : (ZMod 2)⟦X⟧) := by
  classical
  rw [completedMinusTriangleMap, Matrix.toLinearMap₂'_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]

/-- *The completed triangle map extends the minus triangle map.* On a pair of chains of
$`\operatorname{CF}^-`, read in the completion, the completed triangle map is the minus triangle
map. -/
@[simp]
theorem completedMinusTriangleMap_coe (p : T.alphaBeta.Generator →₀ (ZMod 2)[X])
    (q : T.betaGamma.Generator →₀ (ZMod 2)[X]) :
    T.completedMinusTriangleMap χ (fun x => (p x : (ZMod 2)⟦X⟧)) (fun y => (q y : (ZMod 2)⟦X⟧)) =
      fun w => (T.minusTriangleMap χ p q w : (ZMod 2)⟦X⟧) := by
  funext w
  rw [completedMinusTriangleMap_apply, minusTriangleMap_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp, Polynomial.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => by simp, Polynomial.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Polynomial.coe_mul, Polynomial.coe_mul]

/-- *The completed triangle map vanishes exactly when all coefficients of the minus triangle map
vanish*, that is, exactly when the minus triangle map does
({name}`TauCeti.HeegaardTripleRegionSystem.minusTriangleMap_eq_zero_iff`). -/
theorem completedMinusTriangleMap_eq_zero_iff :
    T.completedMinusTriangleMap χ = 0 ↔ ∀ x y w, T.minusTriangleCoefficient χ x y w = 0 := by
  rw [completedMinusTriangleMap, LinearEquiv.map_eq_zero_iff]
  simp only [← Matrix.ext_iff, funext_iff, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply,
    Polynomial.coe_eq_zero_iff]

/-- *Setting $`U = 0` gives the hat triangle map.* When the counts are finite, the constant
coefficient of the component at {lean}`w` of the image of $`(c, d)` under the completed triangle map
is the coefficient of {lean}`w` in the image, under the hat triangle map, of the chains of constant
coefficients of {lean}`c` and {lean}`d`. -/
theorem constantCoeff_completedMinusTriangleMap
    (hfin : ∀ x y w, (T.minusTriangleDomains χ x y w).Finite)
    (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧) (d : T.betaGamma.Generator → (ZMod 2)⟦X⟧)
    (w : T.alphaGamma.Generator) :
    constantCoeff (T.completedMinusTriangleMap χ c d w) =
      T.hatTriangleMap χ (Finsupp.equivFunOnFinite.symm fun x => constantCoeff (c x))
        (Finsupp.equivFunOnFinite.symm fun y => constantCoeff (d y)) w := by
  rw [completedMinusTriangleMap_apply, hatTriangleMap_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => by simp, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_mul, Polynomial.constantCoeff_coe,
    coeff_zero_minusTriangleCoefficient (hfin _ _ _), Finsupp.coe_equivFunOnFinite_symm,
    Finsupp.coe_equivFunOnFinite_symm]

/-! ### Gradings -/

variable {grAB : T.alphaBeta.Generator → ℚ} {grBC : T.betaGamma.Generator → ℚ}
  {grAC : T.alphaGamma.Generator → ℚ} {s : ℚ}

/-- *The terms of the minus triangle map are homogeneous.* If every counted triangle domain has
grading shift {lean}`s`, a term $`U^j w` of the coefficient of the minus triangle map from
$`x \otimes y` to {lean}`w` has degree
$`\operatorname{gr}(w) - 2j = \operatorname{gr}(x) + \operatorname{gr}(y) + s`. -/
theorem sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator} {j : ℕ}
    (h : (T.minusTriangleCoefficient χ x y w).coeff j ≠ 0) :
    grAC w - 2 * j = grAB x + grBC y + s := by
  obtain ⟨E, hE, hj⟩ := exists_mem_minusTriangleDomains_of_coeff_minusTriangleCoefficient_ne_zero h
  have hs := hΔ x y w E hE
  rw [gradingShift_of_maslovIndex_eq_zero (mem_minusTriangleDomains_iff.mp hE).2.2] at hs
  have hjq : ∑ z, (E (T.basepoint z) : ℚ) = j := by exact_mod_cast hj
  linarith

/-- *The completed triangle map is homogeneous.* If every counted triangle domain has grading shift
{lean}`s`, the completed triangle map sends a completed chain {lean}`c` of degree {lean}`a` and a
completed chain {lean}`d` of degree {lean}`b` to a completed chain of degree $`a + b + s`, where
$`U^k x` has degree $`\operatorname{gr}(x) - 2k` on each of the three diagrams. -/
theorem completedMinusTriangleMap_mem_completedMonomialGradedPiece
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {a b : ℚ} {c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) (fun x k => grAB x - 2 * k) a)
    {d : T.betaGamma.Generator → (ZMod 2)⟦X⟧}
    (hd : d ∈ completedMonomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b) :
    T.completedMinusTriangleMap χ c d ∈
      completedMonomialGradedPiece (ZMod 2) (fun w k => grAC w - 2 * k) (a + b + s) := by
  rw [mem_completedMonomialGradedPiece_iff] at hc hd ⊢
  intro w n hn
  -- A nonzero coefficient of `U ^ n w` comes from terms `U ^ i` of `c x`, `U ^ l` of `d y` and
  -- `U ^ j` of the coefficient from `x ⊗ y` to `w`, with `n = i + l + j`.
  rw [completedMinusTriangleMap_apply, map_sum] at hn
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [map_sum] at hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_mul] at hy
  obtain ⟨⟨m, j⟩, hmj, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [coeff_mul, Finset.sum_mul] at hm
  obtain ⟨⟨i, l⟩, hil, hil'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hmj hil
  rw [Polynomial.coeff_coe] at hil'
  have hci := hc x i (left_ne_zero_of_mul (left_ne_zero_of_mul hil'))
  have hdl := hd y l (right_ne_zero_of_mul (left_ne_zero_of_mul hil'))
  have hj := sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero hΔ
    (right_ne_zero_of_mul hil')
  rw [← hmj, ← hil]
  push_cast at hci hdl ⊢
  linarith

/-- The coefficients of the map $`c \mapsto F^-(c, \Theta)` against a polynomial chain {lean}`Θ` of
$`\operatorname{CF}^-(\beta, \gamma)`, in the form of the hypothesis of
{name}`TauCeti.completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent`. -/
private theorem completedMinusTriangleMap_coe_apply_eq_finsum
    (Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]) (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧)
    (w : T.alphaGamma.Generator) :
    T.completedMinusTriangleMap χ c (fun y => (Θ y : (ZMod 2)⟦X⟧)) w =
      ∑ᶠ x, ((∑ y, Θ y * T.minusTriangleCoefficient χ x y w : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) *
        c x := by
  rw [completedMinusTriangleMap_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Polynomial.coe_mul]
  ring

/-- *The coefficients of $`c \mapsto F^-(c, \Theta)` are homogeneous.* If every counted triangle
domain has grading shift {lean}`s` and {lean}`Θ` is a polynomial chain of
$`\operatorname{CF}^-(\beta, \gamma)` of degree {lean}`b`, a term $`U^j` of the coefficient
$`\sum_y \Theta(y) \cdot F^-(x, y)_w` of {lean}`w` in $`F^-(x, \Theta)` satisfies
$`\operatorname{gr}(w) - 2j = \operatorname{gr}(x) + (b + s)`. -/
theorem sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {b : ℚ} {Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hΘ : Θ ∈ monomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b)
    {x : T.alphaBeta.Generator} {w : T.alphaGamma.Generator} {j : ℕ}
    (hj : (∑ y, Θ y * T.minusTriangleCoefficient χ x y w).coeff j ≠ 0) :
    grAC w - 2 * j = grAB x + (b + s) := by
  rw [mem_monomialGradedPiece_iff] at hΘ
  -- A term `U ^ j` of the coefficient comes from a term `U ^ i` of `Θ y` and a term `U ^ l` of the
  -- coefficient of the minus triangle map from `x ⊗ y` to `w`, with `j = i + l`.
  rw [Polynomial.finsetSum_coeff] at hj
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_mul] at hy
  obtain ⟨⟨i, l⟩, hil, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [Finset.mem_antidiagonal] at hil
  have hΘi := hΘ y i (left_ne_zero_of_mul h)
  have hl := sub_two_mul_eq_add_add_of_coeff_minusTriangleCoefficient_ne_zero hΔ
    (right_ne_zero_of_mul h)
  rw [← hil]
  push_cast at hΘi ⊢
  linarith

/-- *Against a homogeneous chain, the completed triangle map commutes with components.* If every
counted triangle domain has grading shift {lean}`s` and {lean}`Θ` is a polynomial chain of
$`\operatorname{CF}^-(\beta, \gamma)` of degree {lean}`b`, the degree-$`(q + (b + s))` component of
the image of $`(c, \Theta)` is the image of the degree-{lean}`q` component of {lean}`c`, where
$`U^k x` has degree $`\operatorname{gr}(x) - 2k` on each of the three diagrams. -/
theorem completedMonomialComponent_add_completedMinusTriangleMap
    (hΔ : ∀ x y w, ∀ E ∈ T.minusTriangleDomains χ x y w,
      T.gradingShift χ grAB grBC grAC x y w E = s)
    {b : ℚ} {Θ : T.betaGamma.Generator →₀ (ZMod 2)[X]}
    (hΘ : Θ ∈ monomialGradedPiece (ZMod 2) (fun y k => grBC y - 2 * k) b) (q : ℚ)
    (c : T.alphaBeta.Generator → (ZMod 2)⟦X⟧) :
    completedMonomialComponent (ZMod 2) (fun w k => grAC w - 2 * k) (q + (b + s))
        (T.completedMinusTriangleMap χ c fun y => (Θ y : (ZMod 2)⟦X⟧)) =
      T.completedMinusTriangleMap χ
        (completedMonomialComponent (ZMod 2) (fun x k => grAB x - 2 * k) q c)
        fun y => (Θ y : (ZMod 2)⟦X⟧) := by
  refine completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent
    (fun c => T.completedMinusTriangleMap χ c fun y => (Θ y : (ZMod 2)⟦X⟧))
    (fun x w => ∑ y, Θ y * T.minusTriangleCoefficient χ x y w) (fun _ => Set.toFinite _)
    (completedMinusTriangleMap_coe_apply_eq_finsum Θ) (fun x w k j hj => ?_) q c
  have h := sub_two_mul_eq_add_of_coeff_sum_mul_minusTriangleCoefficient_ne_zero hΔ hΘ hj
  push_cast
  linarith

end HeegaardTripleRegionSystem

end TauCeti
