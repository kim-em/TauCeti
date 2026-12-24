/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate norm on Banach-valued Sobolev spaces and the Hilbert space $`W^{k,2}`

Let $`\Omega` be an open set in a finite-dimensional real normed space $`E`, let $`b` be a basis of
$`E` indexed by a finite linearly ordered type, and let $`X` be a real Banach space. The graph the
carrier of {name}`TauCeti.sobolevGraph` for $`\mu`, $`\Omega`, $`p`, $`X` and $`k` realizes
$`W^{k,p}(\Omega; X)`, and its weak partial derivatives $`\partial^\alpha u`, $`|\alpha| \le k`, in
the coordinates of $`b` form the map {name}`TauCeti.sobolevGraphCoordinatesL` applied to $`b` and
$`k`, each multi-index listed once as a nondecreasing word.

This file equips $`W^{k,p}(\Omega; X)` with the usual coordinate norm

$`\|u\| = \left(\sum_{|\alpha| \le k} \|\partial^\alpha u\|_p^p\right)^{1/p}`

(the maximum of the $`\|\partial^\alpha u\|_p` for $`p = \infty`), the $`\mathcal{l}^p` norm of the
tuple of weak partial derivatives. The space with this norm is the type synonym
{forward}`TauCeti.SobolevCoordinateSpace` of the graph, applied to $`\mu`, $`\Omega`, $`p`, $`X`,
$`b` and $`k`: the coordinates
{forward}`TauCeti.SobolevCoordinateSpace.toPiLp` form a linear isometry into the finite
$`\mathcal{l}^p` product {forward_lean}`PiLp p` of copies of $`L^p(\Omega; X)`, whose range is
closed. So the coordinate norm is complete, and the identity
{forward}`TauCeti.SobolevCoordinateSpace.ofGraph` from the graph is a continuous linear equivalence:
the coordinate norm is equivalent to the graph norm. The $`\mathcal{l}^p` sum of the coordinate
norms is also equivalent to their plain sum
({forward}`TauCeti.SobolevCoordinateSpace.norm_ofGraph_le_sum`,
{forward}`TauCeti.SobolevCoordinateSpace.sum_norm_le_card_mul_norm_ofGraph`).

For $`p = 2` and a real Hilbert space $`X`, pulling back the inner product of {lean}`PiLp 2` gives
the inner product
$`\langle u, v\rangle = \sum_{|\alpha| \le k} \langle \partial^\alpha u, \partial^\alpha v\rangle_{L^2}`.
Its norm is the square sum $`\|u\|^2 = \sum_{|\alpha| \le k} \|\partial^\alpha u\|_2^2`
({forward}`TauCeti.SobolevCoordinateSpace.norm_ofGraph_sq`), so $`W^{k,2}(\Omega; X)` is a Hilbert
space for an inner product inducing its topology. This applies to real-valued functions
($`X = \mathbb{R}`), and to complex Hilbert spaces $`X` with their underlying real structure, whose
real inner product has the same norm. The graph norm itself measures the highest derivative by
operator norms of multilinear maps, so for $`k \ge 2` it is in general not induced by an inner
product, even for $`X = \mathbb{R}`.

## Main declarations

* {forward}`TauCeti.SobolevCoordinateSpace`: the Sobolev space $`W^{k,p}(\Omega; X)` with the
  coordinate norm in the basis $`b`.
* {forward}`TauCeti.SobolevCoordinateSpace.toPiLp`: the weak partial derivatives, a linear isometry
  into {forward_lean}`PiLp p`, with closed range
  ({forward}`TauCeti.SobolevCoordinateSpace.isClosed_range_toPiLp`).
* {forward}`TauCeti.SobolevCoordinateSpace.ofGraph`: the continuous linear equivalence with the
  graph.
* {forward}`TauCeti.SobolevCoordinateSpace.norm_ofGraph`,
  {forward}`TauCeti.SobolevCoordinateSpace.norm_ofGraph_top`: the coordinate norm.
* {forward}`TauCeti.SobolevCoordinateSpace.inner_ofGraph`,
  {forward}`TauCeti.SobolevCoordinateSpace.norm_ofGraph_sq`: the inner product and the square-sum
  norm for $`p = 2`.

## Implementation notes

The norm depends on the basis $`b`, so $`b` is a parameter of the type synonym. The norm and the
inner product are induced from {forward_lean}`PiLp p` through the coordinate map, by
{name}`NormedAddCommGroup.induced` and {name}`InnerProductSpace.induced`; its injectivity is the
bound of the graph norm by the coordinates
({name}`TauCeti.norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply`).

## References

* L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Section 2.5.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {ι : Type*}

variable [OpensMeasurableSpace E] (μ Ω p X) in
/-- The Sobolev space $`W^{k,p}(\Omega; X)` with the coordinate norm in the basis $`b`: the
$`\mathcal{l}^p` norm of the $`L^p` norms of its weak partial derivatives $`\partial^\alpha u`,
$`|\alpha| \le k`, in the coordinates of $`b`. As a type it is the iterated weak-derivative graph
{lean}`(TauCeti.sobolevGraph μ Ω p X k).Carrier`; the two norms are equivalent
({forward}`TauCeti.SobolevCoordinateSpace.ofGraph`). -/
def SobolevCoordinateSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (_b : Module.Basis ι ℝ E) (k : ℕ) : Type (max u v) :=
  (sobolevGraph μ Ω p X k).Carrier

namespace SobolevCoordinateSpace

variable [LinearOrder ι]

section Coordinates

variable [OpensMeasurableSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type v} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

instance : AddCommGroup (SobolevCoordinateSpace μ Ω p X b k) :=
  inferInstanceAs (AddCommGroup (sobolevGraph μ Ω p X k).Carrier)

instance : Module ℝ (SobolevCoordinateSpace μ Ω p X b k) :=
  inferInstanceAs (Module ℝ (sobolevGraph μ Ω p X k).Carrier)

/-- The identity from the graph, as a linear equivalence. -/
private def ofGraphₗ :
    (sobolevGraph μ Ω p X k).Carrier ≃ₗ[ℝ] SobolevCoordinateSpace μ Ω p X b k :=
  LinearEquiv.refl ℝ _

/-- The weak partial derivatives of an element of the graph, as a continuous linear map into
{lean}`PiLp p`. -/
private def graphToPiLp : (sobolevGraph μ Ω p X k).Carrier →L[ℝ]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) :=
  (PiLp.continuousLinearEquiv p ℝ (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
    Lp X p (μ.restrict Ω))).symm.toContinuousLinearMap.comp (sobolevGraphCoordinatesL b k)

/-- Each coordinate of {name}`graphToPiLp` is a weak partial derivative. -/
private theorem graphToPiLp_apply (u : (sobolevGraph μ Ω p X k).Carrier) :
    graphToPiLp b k u = WithLp.toLp p (sobolevGraphCoordinatesL b k u) := by
  rw [graphToPiLp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv]

/-- The weak partial derivatives $`\partial^\alpha u`, $`|\alpha| \le k`, in the coordinates of
{lean}`b`, as a tuple in the finite $`\mathcal{l}^p` product of copies of $`L^p(\Omega; X)`. It
induces the norm of the space. -/
def toPiLpₗ : SobolevCoordinateSpace μ Ω p X b k →ₗ[ℝ]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) :=
  (graphToPiLp b k).toLinearMap ∘ₗ (ofGraphₗ b k).symm.toLinearMap

/-- On the graph, {name}`TauCeti.SobolevCoordinateSpace.toPiLpₗ` is {name}`graphToPiLp`. -/
private theorem toPiLpₗ_ofGraphₗ (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLpₗ b k (ofGraphₗ b k u) = graphToPiLp b k u := by
  rw [toPiLpₗ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    ContinuousLinearMap.coe_coe]

end Coordinates

section Banach

variable [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type v} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- The weak partial derivatives determine an element of the graph. -/
theorem toPiLpₗ_injective [Finite ι] :
    Function.Injective (toPiLpₗ (μ := μ) (Ω := Ω) (p := p) (X := X) b k) := by
  have := Fintype.ofFinite ι
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨u, rfl⟩ := (ofGraphₗ b k).surjective u
  rw [toPiLpₗ_ofGraphₗ, graphToPiLp_apply, WithLp.toLp_eq_zero] at hu
  have h := norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply b u
  simp only [hu, Pi.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero] at h
  rw [norm_le_zero_iff.1 h, map_zero]

variable [Fintype ι]

instance : NormedAddCommGroup (SobolevCoordinateSpace μ Ω p X b k) :=
  NormedAddCommGroup.induced _ _ (toPiLpₗ b k) (toPiLpₗ_injective b k)

instance : NormedSpace ℝ (SobolevCoordinateSpace μ Ω p X b k) :=
  NormedSpace.induced ℝ _ _ (toPiLpₗ b k)

/-- *The coordinate map.* The weak partial derivatives $`\partial^\alpha u`, $`|\alpha| \le k`, in
the coordinates of {lean}`b`, as a linear isometry into the finite $`\mathcal{l}^p` product of
copies of $`L^p(\Omega; X)`.
-/
def toPiLp : SobolevCoordinateSpace μ Ω p X b k →ₗᵢ[ℝ]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) where
  toLinearMap := toPiLpₗ b k
  norm_map' _ := (rfl)

/-- On the graph, {name}`TauCeti.SobolevCoordinateSpace.toPiLp` is {name}`graphToPiLp`. -/
private theorem toPiLp_ofGraphₗ (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLp b k (ofGraphₗ b k u) = graphToPiLp b k u :=
  toPiLpₗ_ofGraphₗ b k u

/-- *The coordinate map has closed range.* -/
theorem isClosed_range_toPiLp : IsClosed (Set.range (toPiLp (μ := μ) (Ω := Ω) (p := p)
    (X := X) b k)) := by
  have h : Set.range (toPiLp (μ := μ) (Ω := Ω) (p := p) (X := X) b k) =
      (PiLp.continuousLinearEquiv p ℝ (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
        Lp X p (μ.restrict Ω))).symm '' Set.range (sobolevGraphCoordinatesL b k) := by
    rw [← Set.range_comp, ← (ofGraphₗ b k).surjective.range_comp]
    refine congrArg Set.range (funext fun u => ?_)
    rw [Function.comp_apply, toPiLp_ofGraphₗ, graphToPiLp_apply, Function.comp_apply,
      PiLp.coe_symm_continuousLinearEquiv]
  rw [h, ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (isClosed_range_sobolevGraphCoordinatesL b k).preimage (ContinuousLinearEquiv.continuous _)

/-- The Sobolev space with the coordinate norm is complete. -/
instance : CompleteSpace (SobolevCoordinateSpace μ Ω p X b k) := by
  rw [completeSpace_iff_isComplete_range
    (toPiLp (μ := μ) (Ω := Ω) (p := p) (X := X) b k).isometry.isUniformInducing]
  exact (isClosed_range_toPiLp b k).isComplete

/-- *Equivalence of the coordinate norm with the graph norm.* The identity of $`W^{k,p}(\Omega; X)`,
from the graph norm to the coordinate norm in the basis {lean}`b`, is a continuous linear
equivalence. -/
def ofGraph : (sobolevGraph μ Ω p X k).Carrier ≃L[ℝ] SobolevCoordinateSpace μ Ω p X b k :=
  (ofGraphₗ b k).toContinuousLinearEquivOfBounds ‖graphToPiLp (μ := μ) (Ω := Ω) (p := p)
      (X := X) b k‖
    ((∑ n : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (n : ℕ)) *
      Fintype.card (Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}))
    (fun u => by
      rw [← (toPiLp b k).norm_map (ofGraphₗ b k u), toPiLp_ofGraphₗ]
      exact (graphToPiLp b k).le_opNorm u)
    (fun u => by
      obtain ⟨u, rfl⟩ := (ofGraphₗ b k).surjective u
      rw [LinearEquiv.symm_apply_apply, mul_assoc]
      refine (norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply b u).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h := PiLp.sum_norm_le_card_mul_norm (toPiLp b k (ofGraphₗ b k u))
      rwa [(toPiLp b k).norm_map (ofGraphₗ b k u), toPiLp_ofGraphₗ, graphToPiLp_apply] at h)

/-- {name}`ofGraph` is {name}`ofGraphₗ` as a map. -/
private theorem ofGraph_apply (u : (sobolevGraph μ Ω p X k).Carrier) :
    ofGraph b k u = ofGraphₗ b k u :=
  rfl

/-- The coordinates of {lean}`ofGraph b k u` are the weak partial derivatives of {lean}`u`. -/
@[simp]
theorem toPiLp_ofGraph (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLp b k (ofGraph b k u) = WithLp.toLp p (sobolevGraphCoordinatesL b k u) := by
  rw [ofGraph_apply, toPiLp_ofGraphₗ, graphToPiLp_apply]

/-- The coordinates of an element are the weak partial derivatives of the corresponding element of
the graph. -/
theorem toPiLp_apply (u : SobolevCoordinateSpace μ Ω p X b k)
    (a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) :
    toPiLp b k u a = sobolevGraphCoordinatesL b k ((ofGraph b k).symm u) a := by
  obtain ⟨u, rfl⟩ := (ofGraph b k).surjective u
  rw [toPiLp_ofGraph, ContinuousLinearEquiv.symm_apply_apply, PiLp.toLp_apply]

/-- *The coordinate norm.* For $`p < \infty`, the norm of {lean}`ofGraph b k u` is
$`\left(\sum_{|\alpha| \le k} \|\partial^\alpha u\|_p^p\right)^{1/p}`. -/
theorem norm_ofGraph (hp : p ≠ ⊤) (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖ofGraph b k u‖ =
      (∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [← (toPiLp b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_eq_sum (ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp)]

/-- The $`\mathcal{l}^p` sum of the coordinate norms is at most their plain sum. -/
theorem norm_ofGraph_le_sum (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖ofGraph b k u‖ ≤ ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ := by
  rw [← (toPiLp b k).norm_map (ofGraph b k u), toPiLp_ofGraph]
  exact PiLp.norm_le_sum_norm _

/-- The plain sum of the coordinate norms is at most the number of coordinates times their
$`\mathcal{l}^p` sum. -/
theorem sum_norm_le_card_mul_norm_ofGraph (u : (sobolevGraph μ Ω p X k).Carrier) :
    ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ≤
      Fintype.card (Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) * ‖ofGraph b k u‖ := by
  rw [← (toPiLp b k).norm_map (ofGraph b k u), toPiLp_ofGraph]
  exact PiLp.sum_norm_le_card_mul_norm (WithLp.toLp p (sobolevGraphCoordinatesL b k u))

end Banach

section Top

variable [BorelSpace E] [Fintype ι] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- *The coordinate norm for $`p = \infty`.* The norm of {lean}`ofGraph b k u` is the largest of the
$`L^{\infty}` norms of the weak partial derivatives $`\partial^\alpha u`, $`|\alpha| \le k`. -/
theorem norm_ofGraph_top (u : (sobolevGraph μ Ω ∞ X k).Carrier) :
    ‖ofGraph b k u‖ = ⨆ a, ‖sobolevGraphCoordinatesL b k u a‖ := by
  rw [← (toPiLp b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_eq_ciSup]

end Top

section Hilbert

variable [BorelSpace E] [Fintype ι] {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- *$`W^{k,2}(\Omega; X)` is a Hilbert space.* For a real Hilbert space {lean}`X`, the inner
product of {lean}`PiLp 2` pulled back along the weak partial derivatives,
$`\langle u, v\rangle = \sum_{|\alpha| \le k} \langle \partial^\alpha u, \partial^\alpha v\rangle_{L^2}`,
induces the coordinate norm. -/
instance : InnerProductSpace ℝ (SobolevCoordinateSpace μ Ω 2 X b k) :=
  InnerProductSpace.induced (toPiLpₗ b k)

/-- *The inner product of $`W^{k,2}(\Omega; X)`* is the sum of the $`L^2` inner products of the weak
partial derivatives. -/
theorem inner_ofGraph (u v : (sobolevGraph μ Ω 2 X k).Carrier) :
    inner ℝ (ofGraph b k u) (ofGraph b k v) =
      ∑ a, inner ℝ (sobolevGraphCoordinatesL b k u a) (sobolevGraphCoordinatesL b k v a) := by
  rw [← (toPiLp b k).inner_map_map, toPiLp_ofGraph, toPiLp_ofGraph, PiLp.inner_apply]

/-- *The square-sum norm.* The squared norm of {lean}`ofGraph b k u` in $`W^{k,2}(\Omega; X)` is the
sum of the squared $`L^2` norms of the weak partial derivatives $`\partial^\alpha u`,
$`|\alpha| \le k`. -/
theorem norm_ofGraph_sq (u : (sobolevGraph μ Ω 2 X k).Carrier) :
    ‖ofGraph b k u‖ ^ 2 = ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ^ 2 := by
  rw [← (toPiLp b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_sq_eq_of_L2]

end Hilbert

end SobolevCoordinateSpace

end TauCeti
