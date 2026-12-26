/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Power-bounded elements of $`A\langle X_1, \ldots, X_k\rangle_T`

The variables $`X_i` and the power-bounded constants of a weighted restricted power-series ring are
power-bounded in it. Together they exhibit the image of $`A^\circ[X_1, \ldots, X_k]` inside
$`A\langle X_1, \ldots, X_k\rangle^\circ`, the plus ring
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic")}`TauCeti.ValuationSpectrum.closedPolydisc`
designates for the closed polydisc; they exhibit elements of that plus ring rather than determining
it.

Neither result needs the trivial weight family. The constant result holds for every weight family;
the variable result is the case $`a = 1` of the power-boundedness of $`a X_i` for $`a \in T i`, so
it needs only $`1 \in T i`, which the trivial family satisfies.

More generally the weighted monomials $`t X^{\nu}` with $`t \in T_{\nu}`, over all $`\nu` at once,
form a bounded set, so that the variables satisfy the hypothesis of Wedhorn's universal property
relative to the weights, and each of them is power-bounded. This is what puts the subring whose
integral closure is the plus ring of the Huber pair $`A\langle X\rangle_T`
({name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Basic")}`TauCeti.Huber.Pair.weighted`)
inside $`A\langle X\rangle_T^\circ`.

## Main results

* {forward}`TauCeti.Huber.isWeightBounded_weightedX`: the weighted monomials of
  $`A\langle X\rangle_T` form a bounded set, which is the hypothesis
  {name}`TauCeti.Huber.IsWeightBounded` of the universal property.
* {forward}`TauCeti.Huber.isPowerBounded_weightedPolynomialHom_monomial`: the weighted monomial
  $`t X^{\nu}` is power-bounded whenever $`t \in T_{\nu}`.
* {forward}`TauCeti.Huber.isPowerBounded_weightedC_mul_weightedX`: in particular the weighted
  variable $`a X_i` is power-bounded whenever $`a \in T i`.
* {forward}`TauCeti.Huber.isPowerBounded_weightedX`: the variable $`X_i` is power-bounded whenever
  $`1 \in T i`, with {forward}`TauCeti.Huber.isPowerBounded_weightedX_one_weight` the trivial-weight
  case the closed polydisc uses.
* {forward}`TauCeti.Huber.IsBounded.image_weightedC`: the constant series carry bounded subsets of
  $`A` to bounded subsets of $`A\langle X\rangle_T`, for every weight family, and
  {forward}`TauCeti.Huber.isPowerBounded_weightedC`: in particular a constant power-bounded in $`A`
  is power-bounded in $`A\langle X\rangle_T`.
* {forward}`TauCeti.Huber.closure_weightedC_weightedX_le_powerBoundedSubring`: the inclusion itself,
  as a containment of subrings.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 5.50,
  Definition 7.56 and Example 7.57.

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], the file Wedhorn828.lean in the
directory projects/AdicSpaces/Adic spaces, has the power-boundedness of $`X_i` under stronger
hypotheses: there it follows from membership in a ring of definition, which needs $`A` to be Huber.
For that route in this repository, see {name}`TauCeti.Huber.IsBounded.isPowerBounded_of_mem`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/
public section

open Pointwise

namespace TauCeti.Huber

variable {k : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- *The variables of $`A\langle X\rangle_T` satisfy the hypothesis of Wedhorn's universal
property*: the weighted monomials $`t X^v` with $`t \in T^v`, over all multi-indices $`\nu` at once,
form a bounded subset of $`A\langle X\rangle_T`. The weight $`T^v` is exactly what multiplies $`X^v`
back into the unit ball, and one neighbourhood of zero absorbs all of them. -/
theorem isWeightBounded_weightedX {T : Fin k → Set A} (hT : IsWeightFamily T) :
    IsWeightBounded (algebraMap A (weightedRestrictedSubring T hT)) T (weightedX T hT) := by
  classical
  -- multiplying by `t Xᵛ` moves the coefficient at `μ` to `μ + ν` and multiplies it by `t ∈ Tᵛ`,
  -- so it lands in the weight subgroup at the shifted index
  refine (isWeightBounded_iff _ _ _).mpr <| isBounded_iff.mpr fun U hU ↦ ?_
  have hbasis := hasBasis_nhds_zero_weightedTopology hT
  obtain ⟨W, -, hWU⟩ := hbasis.mem_iff.mp hU
  refine ⟨_, hbasis.mem_of_mem (i := W) trivial, ?_⟩
  rintro _ ⟨g, hg, _, hs, rfl⟩
  obtain ⟨ν, t, ht, rfl⟩ := Set.mem_iUnion.mp hs
  refine hWU ?_
  have hm : algebraMap A (weightedRestrictedSubring T hT) t * ∏ i, weightedX T hT i ^ ν i =
      weightedPolynomialHom T hT (MvPolynomial.monomial ν t) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp
  simp only [SetLike.mem_coe, mem_weightedNhd] at hg ⊢
  intro μ
  rw [hm, Subring.coe_mul, coe_weightedPolynomialHom, MvPolynomial.coe_monomial,
    MvPowerSeries.coeff_mul_monomial]
  split
  · -- the coefficient moves from `μ - ν` to `μ`, picking up the weight `t ∈ Tᵛ`
    rename_i hle
    have h2 := mul_mem_weightMul_add_of_mem_weightPow ht (hg (μ - ν))
    rwa [tsub_add_cancel_of_le hle, mul_comm] at h2
  · exact (weightMul T μ W.toAddSubgroup).zero_mem

/-- *A weighted monomial $`t X^v` is power-bounded* whenever $`t \in T^v`: its powers $`t^n X^{nv}`
are weighted monomials again, since $`t^n \in T^{nv}`, so they lie in the bounded set of
{name}`TauCeti.Huber.isWeightBounded_weightedX`. -/
theorem isPowerBounded_weightedPolynomialHom_monomial {T : Fin k → Set A} (hT : IsWeightFamily T)
    {ν : Fin k →₀ ℕ} {t : A} (ht : t ∈ weightPow T ν) :
    IsPowerBounded (weightedPolynomialHom T hT (MvPolynomial.monomial ν t)) := by
  classical
  refine isPowerBounded_iff.mpr <| ((isWeightBounded_iff _ _ _).mp
    (isWeightBounded_weightedX hT)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine Set.mem_iUnion.mpr ⟨n • ν, t ^ n, weightPow_nsmul T n ν ▸ Set.pow_mem_pow ht, ?_⟩
  dsimp only
  rw [← map_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp

/-- *A weighted variable $`a \cdot X_i` is power-bounded* whenever {lean}`a ∈ T i`. This is
{name}`TauCeti.Huber.isPowerBounded_weightedPolynomialHom_monomial` at $`\nu = e_i`.

Over a Tate ring the images of these elements present the completion of $`A\langle X\rangle_T` as a
quotient of an unweighted restricted power-series algebra, one variable for each element of each
finite $`T_i`
({name (scope := "TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic")}`TauCeti.Huber.isStrictlyTopologicallyFiniteType_algebraMap_completion_weightedRestrictedSubring`).
-/
theorem isPowerBounded_weightedC_mul_weightedX {T : Fin k → Set A} (hT : IsWeightFamily T)
    {i : Fin k} {a : A} (ha : a ∈ T i) :
    IsPowerBounded (weightedC T hT a * weightedX T hT i) := by
  rw [← weightedPolynomialHom_C, ← weightedPolynomialHom_X, ← map_mul,
    MvPolynomial.C_mul_X_eq_monomial]
  exact isPowerBounded_weightedPolynomialHom_monomial hT (by rwa [weightPow_single, pow_one])

/-- *The variable $`X_i` is power-bounded* whenever {lean}`1 ∈ T i`. This is
{name}`TauCeti.Huber.isPowerBounded_weightedC_mul_weightedX` at $`a = 1`.

Its use is to put the coordinates of the closed polydisc inside the plus ring
$`A\langle T\rangle^\circ` that
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic")}`TauCeti.ValuationSpectrum.closedPolydisc`
designates; there the weights are trivial, which is
{forward}`TauCeti.Huber.isPowerBounded_weightedX_one_weight`. -/
theorem isPowerBounded_weightedX {T : Fin k → Set A} (hT : IsWeightFamily T) {i : Fin k}
    (hi : (1 : A) ∈ T i) : IsPowerBounded (weightedX T hT i) := by
  simpa using isPowerBounded_weightedC_mul_weightedX hT hi

/-- *The variable $`X_i` is power-bounded at the trivial weight family*, the case
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic")}`TauCeti.ValuationSpectrum.closedPolydisc`
uses.

{attr}`@[simp]` because it is unconditional: {tactic}`simp` closes the goal outright rather than
rewriting it. -/
@[simp]
theorem isPowerBounded_weightedX_one_weight (i : Fin k) :
    IsPowerBounded (weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight i) :=
  isPowerBounded_weightedX _ rfl

/-- *The constant series carry bounded sets to bounded sets*, at any weight family. Continuity
of {name}`weightedC` would not settle this, since a continuous ring homomorphism need not preserve
boundedness; but multiplying a series by a constant $`a` multiplies every coefficient by $`a` and
moves none of them, so the weight at each $`\nu` is unchanged. -/
theorem IsBounded.image_weightedC {T : Fin k → Set A} (hT : IsWeightFamily T) {S : Set A}
    (hS : IsBounded S) : IsBounded (weightedC T hT '' S) := by
  refine isBounded_iff.mpr fun U hU ↦ ?_
  have hbasis := hasBasis_nhds_zero_weightedTopology hT
  obtain ⟨W, -, hWU⟩ := hbasis.mem_iff.mp hU
  obtain ⟨V, hV, hVW⟩ := isBounded_iff.mp hS (W : Set A) (W.isOpen.mem_nhds W.zero_mem)
  obtain ⟨V', hV'⟩ := NonarchimedeanRing.is_nonarchimedean V hV
  refine ⟨_, hbasis.mem_of_mem (i := V') trivial, ?_⟩
  rintro _ ⟨g, hg, _, ⟨a, ha, rfl⟩, rfl⟩
  refine hWU ?_
  simp only [SetLike.mem_coe, mem_weightedNhd] at hg ⊢
  intro ν
  have hcoe : MvPowerSeries.coeff ν
      ((g * weightedC T hT a : weightedRestrictedSubring T hT) : MvPowerSeries (Fin k) A)
      = MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) A) * a := by
    push_cast [coe_weightedC, MvPowerSeries.coeff_mul_C]
    rfl
  rw [hcoe, mul_comm]
  refine mul_mem_of_mem_weightMul (fun t ht u hu ↦ ?_) (hg ν)
  have huW : u * a ∈ W.toAddSubgroup := hVW ⟨u, hV' hu, a, ha, rfl⟩
  have hassoc : a * (t * u) = t * (u * a) := by ring
  rw [hassoc]
  exact mul_mem_weightMul T ν _ ht huW

/-- *A power-bounded constant stays power-bounded*, at any weight family — no hypothesis on
{lean}`T` beyond {name}`TauCeti.Huber.IsWeightFamily`. Contrast
{name}`TauCeti.Huber.isPowerBounded_weightedX`, which needs $`1 \in T i`.

With the variable case it places $`A^\circ[X_1, \ldots, X_k]` inside
$`A\langle X_1, \ldots, X_k\rangle_T^\circ`. -/
theorem isPowerBounded_weightedC {T : Fin k → Set A} (hT : IsWeightFamily T) {a : A}
    (ha : IsPowerBounded a) : IsPowerBounded (weightedC T hT a) := by
  have h := (isPowerBounded_iff.mp ha).image_weightedC hT
  rw [← Set.range_comp] at h
  simpa only [isPowerBounded_iff, Function.comp_def, map_pow] using h

/-- *$`A^\circ[X_1, \ldots, X_k]` lands inside $`A\langle X_1, \ldots, X_k\rangle_T^\circ`.* The
subring generated by the power-bounded constants and the variables consists of power-bounded
elements.

This is the inclusion the two results above are for, stated as a subring containment so that a
consumer discharges membership for a whole polynomial expression at once rather than by induction
on its shape. -/
theorem closure_weightedC_weightedX_le_powerBoundedSubring {T : Fin k → Set A}
    (hT : IsWeightFamily T) (hi : ∀ i, (1 : A) ∈ T i) :
    Subring.closure (weightedC T hT '' (powerBoundedSubring A : Set A) ∪
        Set.range (weightedX T hT))
      ≤ powerBoundedSubring (weightedRestrictedSubring T hT) := by
  rw [Subring.closure_le]
  rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · exact mem_powerBoundedSubring.mpr
      (isPowerBounded_weightedC hT (mem_powerBoundedSubring.mp ha))
  · exact mem_powerBoundedSubring.mpr (isPowerBounded_weightedX hT (hi i))

end TauCeti.Huber

end
