/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
public import TauCeti.RingTheory.MvPowerSeries.LinearMap
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.MvPowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed generalized Floer complexes $`\mathfrak{A}^-(H, s)` over $`\mathbb{F}_2[\![U_q]\!]`

Let $`H` be a multi-pointed Heegaard diagram of a link whose components are indexed by a finite type
$`K`, with an Alexander multigrading $`A`. The generalized Floer complexes $`A^-(H, s)` of
{module}`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery` are free over the polynomial ring
$`\mathbb{F}_2[U_q | q \in K]`. The link surgery formula of Manolescu and Ozsváth is stated for
their completions $`\mathfrak{A}^-(H, s)` over the power series ring
$`\mathbb{F}_2[\![U_q | q \in K]\!]`, and so are the maps of the surgery hypercube built from them.
This file constructs these completed complexes and their vertical and inclusion maps.

A completed chain is a function $`c : \operatorname{Generator}(H) \to \mathbb{F}_2[\![U_q]\!]`, an
arbitrary power series at each generator. Every map is the polynomial map read over power series
({name}`LinearMap.toMvPowerSeries`): the same matrix, with its polynomial entries read as power
series.

* *The differential.* The completed differential $`\hat{\partial}_s` of $`\mathfrak{A}^-(H, s)` is
  $`(\hat{\partial}_s c)(y) = \sum_x c_s(x, y)\, c(x)`, with the polynomial coefficients
  {name}`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient`
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_apply`). It
  squares to zero exactly when the completed minus differential of the diagram pointed at the $`w`'s
  does
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff`),
  in particular when the full differential squares to zero
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero`).
* *The vertical map.* The completed vertical map multiplies the coordinate at $`x` by
  $`U^{a(x)} = \prod_q U_q^{\max(A_q(x) - s_q, 0)}`
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_apply`). It is an
  injective chain map into the completed minus complex
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_injective`,
  {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap`),
  onto exactly when $`s` is at least every Alexander grading
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff`):
  over power series as over polynomials, a monomial $`U^{a(x)}` is invertible only when it is $`1`.
* *Inclusions.* For $`s \le s'`, the completed inclusion
  $`\mathfrak{A}^-(H, s) \to \mathfrak{A}^-(H, s')` multiplies the coordinate at $`x` by
  $`U^{a_s(x) - a_{s'}(x)}`
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_apply`). It is an
  injective chain map
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_injective`,
  {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion`),
  the vertical map of $`s` factors through it
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_comp_linkSurgeryInclusion`),
  and these inclusions compose
  ({forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_comp`), so they form
  a commuting diagram of completed complexes.

All these maps are continuous for the product topology on $`\mathbb{F}_2[\![U_q]\!]`
({name}`LinearMap.continuous_toMvPowerSeries`), and each is the unique continuous map extending the
polynomial one ({name}`LinearMap.eq_toMvPowerSeries_of_continuous`). They are also the adic
completions of the polynomial maps along the ideal $`(U_q | q \in K)`
({name (scope := "TauCeti.RingTheory.MvPowerSeries.LinearMap.AdicCompletion")}`MvPolynomial.adicCompletionFinsuppEquiv_map`).
The polynomial identities transfer because reading over power series is functorial and injective
({name}`LinearMap.toMvPowerSeries_comp`, {name}`LinearMap.toMvPowerSeries_inj`); injectivity and
surjectivity are proved separately, since a power series need not be a polynomial.

*Homology.* When $`\partial_s \circ \partial_s = 0`, the homology of $`\mathfrak{A}^-(H, s)` is the
$`(U_q)`-adic completion of the homology of $`A^-(H, s)`, by
{name (scope := "TauCeti.Algebra.Homology.SquareZero.MvPowerSeries")}`LinearMap.toMvPowerSeriesHomologyEquiv`
applied to the differential of $`A^-(H, s)`: the complex $`A^-(H, s)` has finitely many generators
over the Noetherian ring $`\mathbb{F}_2[U_q | q \in K]`. This is the passage from the polynomial
complexes to the completed ones on which the link surgery formula is stated.

As in {module}`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`, the coefficients count nonnegative
domains rather than holomorphic disks, and $`\partial \circ \partial = 0` is a hypothesis.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff`:
  the completed differential squares to zero exactly when the completed minus differential does.
* {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap`
  and {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_injective`: the
  completed vertical map is an injective chain map.
* {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff`: it
  is onto exactly for large $`s`.
* {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion`
  and {forward}`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_comp`: the
  completed inclusions are chain maps and compose.

## References

* C. Manolescu and P. Ozsváth, _Heegaard Floer homology and integer surgeries on links_,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §4 (the completed generalized Floer
  complexes $`\mathfrak{A}^-(H, s)` over power series and their inclusion maps).
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {K : Type*} [Fintype K]

/-! ### The completed vertical map -/

section VerticalMap

variable {A : K → H.Generator → ℤ} {s : K → ℤ}

/-- *The completed vertical map* multiplies the coordinate at each generator $`x` by the monomial
$`U^{a(x)} = \prod_q U_q^{\max(A_q(x) - s_q, 0)}`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_apply (c : H.Generator → MvPowerSeries K (ZMod 2)) :
    (H.linkSurgeryVerticalMap A s).toMvPowerSeries c =
      fun x => (H.linkSurgeryShift A s x : MvPowerSeries K (ZMod 2)) * c x :=
  LinearMap.toMvPowerSeries_apply_of_map_single
    (fun x => by rw [linkSurgeryVerticalMap_single, one_mul]) c

/-- The completed vertical map is injective: the monomials $`U^{a(x)}` are not zero divisors in
$`\mathbb{F}_2[\![U_q]\!]`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_injective :
    Function.Injective (H.linkSurgeryVerticalMap A s).toMvPowerSeries :=
  LinearMap.toMvPowerSeries_injective_of_map_single
    (fun x => by rw [linkSurgeryVerticalMap_single, one_mul]) fun _ => linkSurgeryShift_ne_zero _

/-- The monomial $`U^{a(x)}` is a unit in $`\mathbb{F}_2[\![U_q]\!]` exactly when {lean}`s` is at
least every Alexander grading of {lean}`x`. -/
theorem isUnit_coe_linkSurgeryShift_iff {x : H.Generator} :
    IsUnit (H.linkSurgeryShift A s x : MvPowerSeries K (ZMod 2)) ↔ ∀ q, A q x ≤ s q := by
  rw [linkSurgeryShift_def, isUnit_coe_prod_X_pow_iff]
  exact forall_congr' fun q => Int.toNat_eq_zero.trans sub_nonpos

/-- *Large {lean}`s`.* The completed vertical map is onto exactly when {lean}`s` is at least every
Alexander grading. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff :
    Function.Surjective (H.linkSurgeryVerticalMap A s).toMvPowerSeries ↔
      ∀ q x, A q x ≤ s q := by
  classical
  refine ⟨fun h q x => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := h (Pi.single x 1)
    have hx := congr_fun hc x
    rw [toMvPowerSeries_linkSurgeryVerticalMap_apply, Pi.single_eq_same] at hx
    exact isUnit_coe_linkSurgeryShift_iff.mp (IsUnit.of_mul_eq_one _ hx) q
  · rw [linkSurgeryVerticalMap_eq_id h, LinearMap.toMvPowerSeries_id]
    exact Function.surjective_id

end VerticalMap

/-! ### The completed inclusions -/

section Inclusion

variable {A : K → H.Generator → ℤ} {s s' s'' : K → ℤ}

/-- *The completed inclusion* $`\mathfrak{A}^-(H, s) \to \mathfrak{A}^-(H, s')` multiplies the
coordinate at each generator $`x` by the monomial $`U^{a_s(x) - a_{s'}(x)}`. -/
theorem toMvPowerSeries_linkSurgeryInclusion_apply (c : H.Generator → MvPowerSeries K (ZMod 2)) :
    (H.linkSurgeryInclusion A s s').toMvPowerSeries c =
      fun x => (H.linkSurgeryInclusionShift A s s' x : MvPowerSeries K (ZMod 2)) * c x :=
  LinearMap.toMvPowerSeries_apply_of_map_single
    (fun x => by rw [linkSurgeryInclusion_single, one_mul]) c

/-- The completed inclusion is injective. -/
theorem toMvPowerSeries_linkSurgeryInclusion_injective :
    Function.Injective (H.linkSurgeryInclusion A s s').toMvPowerSeries :=
  LinearMap.toMvPowerSeries_injective_of_map_single
    (fun x => by rw [linkSurgeryInclusion_single, one_mul])
    fun _ => linkSurgeryInclusionShift_ne_zero _

/-- *The completed vertical map factors through the completed inclusions.* For $`s \le s'`, the
completed vertical map of $`\mathfrak{A}^-(H, s)` is the completed inclusion into
$`\mathfrak{A}^-(H, s')` followed by the completed vertical map of $`\mathfrak{A}^-(H, s')`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_comp_linkSurgeryInclusion (h : s ≤ s') :
    (H.linkSurgeryVerticalMap A s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryVerticalMap A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, linkSurgeryVerticalMap_comp_linkSurgeryInclusion h]

/-- *The completed inclusions compose.* For $`s \le s' \le s''`, the completed inclusion of
$`\mathfrak{A}^-(H, s)` into $`\mathfrak{A}^-(H, s'')` is the composite of the completed inclusions
through $`\mathfrak{A}^-(H, s')`. -/
theorem toMvPowerSeries_linkSurgeryInclusion_comp (h : s ≤ s') (h' : s' ≤ s'') :
    (H.linkSurgeryInclusion A s' s'').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryInclusion A s s'').toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, linkSurgeryInclusion_comp h h']

end Inclusion

/-! ### The completed differential -/

variable [Fintype Point] [DecidableEq Region] [Fintype Region]
  {χ : Region → ℤ} {ws zs : K → Finset Basepoint} {A : K → H.Generator → ℤ} {s s' : K → ℤ}

/-- *The completed differential of $`\mathfrak{A}^-(H, s)`.* The coordinate at {lean}`y` of the
completed differential of {lean}`c` is the sum over the generators $`x` of the coefficient
{name}`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient` from $`x` to {lean}`y`, read as a power
series, times the coordinate of {lean}`c` at $`x`. -/
theorem toMvPowerSeries_linkSurgeryDifferential_apply (c : H.Generator → MvPowerSeries K (ZMod 2))
    (y : H.Generator) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries c y =
      ∑ x, (H.linkSurgeryCoefficient χ ws A s x y : MvPowerSeries K (ZMod 2)) * c x := by
  simp only [LinearMap.toMvPowerSeries_apply, linkSurgeryDifferential_single_apply, one_mul]

section ChainMap

variable [Fintype Basepoint] [DecidableEq Basepoint]

/-- The completed minus differential of the diagram pointed at the basepoints
$`\operatorname{vs}(q)` of each component $`q`, the variables of these basepoints identified with
$`U_q`: the coordinate at {lean}`y` is the sum over $`x` of the full coefficient evaluated at the
component variables, read as a power series, times the coordinate at $`x`. -/
theorem toMvPowerSeries_aevalFullDifferential_componentVariable_apply
    (vs : K → Finset Basepoint) (c : H.Generator → MvPowerSeries K (ZMod 2)) (y : H.Generator) :
    (H.aevalFullDifferential χ (componentVariable vs)).toMvPowerSeries c y =
      ∑ x, (aeval (componentVariable vs) (H.fullCoefficient χ x y) : MvPowerSeries K (ZMod 2)) *
        c x := by
  simp only [LinearMap.toMvPowerSeries_apply, aevalFullDifferential_single_apply, one_mul]

/-- *The completed vertical map is a chain map.* For an Alexander multigrading {lean}`A`, the
completed vertical map intertwines the completed differential of $`\mathfrak{A}^-(H, s)` with the
completed minus differential of the diagram pointed at the $`w`'s, the variables of the $`w`'s of
each component $`q` identified with $`U_q`. -/
theorem toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
        (H.linkSurgeryVerticalMap A s).toMvPowerSeries =
      (H.linkSurgeryVerticalMap A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    aevalFullDifferential_comp_linkSurgeryVerticalMap hA]

/-- *The completed differential squares to zero exactly when the completed minus differential does.*
For an Alexander multigrading {lean}`A`, the completed differential of $`\mathfrak{A}^-(H, s)`
squares to zero exactly when the completed minus differential of the diagram pointed at the $`w`'s
does. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries = 0 ↔
      (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
        (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries = 0 := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    LinearMap.toMvPowerSeries_eq_zero_iff, LinearMap.toMvPowerSeries_eq_zero_iff]
  exact linkSurgeryDifferential_comp_self_eq_zero_iff hA

omit [DecidableEq Basepoint] in
/-- *The completed differential squares to zero* whenever the full differential does. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries = 0 :=
  LinearMap.toMvPowerSeries_comp_self_eq_zero (linkSurgeryDifferential_comp_self_eq_zero hA h)

omit [Fintype Basepoint] [DecidableEq Basepoint] in
/-- *The completed inclusions are chain maps.* For an Alexander multigrading {lean}`A` and
$`s \le s'`, the completed inclusion $`\mathfrak{A}^-(H, s) \to \mathfrak{A}^-(H, s')` intertwines
the completed differentials. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) (h : s ≤ s') :
    (H.linkSurgeryDifferential χ ws A s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryInclusion A s s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    linkSurgeryDifferential_comp_linkSurgeryInclusion hA h]

end ChainMap

end HeegaardRegionSystem

end TauCeti
