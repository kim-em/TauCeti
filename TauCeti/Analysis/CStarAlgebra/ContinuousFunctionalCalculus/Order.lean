/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import scripts.DocRoles

set_option doc.verso true

/-!
# Order properties of star-ordered algebras with a continuous functional calculus

In a star-ordered algebra $`A` carrying a continuous functional calculus over a star-ordered scalar
semiring $`R`, {name}`TauCeti.starModule_of_cfc` gives {name}`StarModule` $`R` $`A`, so $`A` is an
ordered $`R`-module ({forward}`TauCeti.isOrderedModule_of_cfc`) without needing a separate
{name}`StarModule` $`R` $`A` assumption.

Over $`\mathbb{R}`, the square-root congruence argument also generalizes Mathlib's C⋆-algebra
theorems {name}`IsStrictlyPositive.add_nonneg` and {name}`IsStrictlyPositive.nonneg_add` to
arbitrary star-ordered algebras with a real continuous functional calculus
({forward}`IsStrictlyPositive.add_nonneg_of_cfc`, {forward}`IsStrictlyPositive.nonneg_add_of_cfc`):
if $`a` is strictly positive and $`0 \le b`, then
$`a + b = \sqrt{a}\,(1 + \sqrt{a}^{-1} b \sqrt{a}^{-1})\,\sqrt{a}` is strictly positive.
Consequently the cone $`\{p \in A \mid \operatorname{IsStrictlyPositive}(p)\}` of strictly positive
elements is convex over $`\mathbb{R}` ({forward}`TauCeti.convex_setOf_isStrictlyPositive`).

## Main declarations

* {forward}`TauCeti.isOrderedModule_of_cfc`: a star-ordered algebra with a continuous functional
  calculus over a star-ordered scalar semiring $`R` is an ordered $`R`-module.
* {forward}`IsStrictlyPositive.add_nonneg_of_cfc`, {forward}`IsStrictlyPositive.nonneg_add_of_cfc`:
  adding a nonnegative element to a strictly positive element (on either side) yields a strictly
  positive element in any real-CFC star-ordered algebra.
* {forward}`TauCeti.convex_setOf_isStrictlyPositive`:
  $`\{p \in A \mid \operatorname{IsStrictlyPositive}(p)\}` is convex over $`\mathbb{R}`.
* {forward}`IsSelfAdjoint.le_norm_smul_one`: a self-adjoint element of a unital C⋆-algebra is at
  most its norm times $`1`.
-/

public section

namespace TauCeti

section OrderedModule

variable {R A : Type*} [CommSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
  [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra R A]

/-- In a star-ordered algebra carrying a continuous functional calculus over a star-ordered scalar
semiring {lean}`R`, the scalar action makes {lean}`A` an ordered {lean}`R`-module without requiring
an explicit {lean}`StarModule R A` instance. -/
theorem isOrderedModule_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p] :
    IsOrderedModule R A :=
  have : StarModule R A := starModule_of_cfc (p := p)
  inferInstance

end OrderedModule

end TauCeti

section StrictPositivity

variable {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [IsSemitopologicalRing A] [T2Space A]

/-- Adding a nonnegative element {lean}`b` to a strictly positive element {lean}`a` in a real-CFC
star-ordered algebra yields a strictly positive element $`a + b` (generalizing
{name}`IsStrictlyPositive.add_nonneg` from C⋆-algebras to any algebra with a real continuous
functional calculus). -/
theorem IsStrictlyPositive.add_nonneg_of_cfc {a b : A} (ha : IsStrictlyPositive a) (hb : 0 ≤ b) :
    IsStrictlyPositive (a + b) := by
  have hs : IsStrictlyPositive (CFC.sqrt a) := ha.sqrt
  let u : Aˣ := hs.isUnit.unit
  have hu_sa : IsSelfAdjoint (u : A) := hs.isSelfAdjoint
  have hu' : IsSelfAdjoint u := Units.ext hu_sa.star_eq
  have hinv_sa : IsSelfAdjoint (↑u⁻¹ : A) := congrArg Units.val hu'.inv.star_eq
  let q : A := (↑u⁻¹ : A) * b * star (↑u⁻¹ : A)
  have hq0 : 0 ≤ q := star_right_conjugate_nonneg hb (↑u⁻¹ : A)
  have h1q : IsStrictlyPositive (1 + q) := by
    have hcfc : cfc (fun x : ℝ ↦ 1 + x) q = 1 + q := by
      rw [cfc_add .., cfc_const _ _ hq0.isSelfAdjoint, cfc_id' ℝ q, Algebra.algebraMap_eq_smul_one,
        one_smul]
    rw [← hcfc]
    exact (cfc_isStrictlyPositive_iff (fun x : ℝ ↦ 1 + x) q).2 fun x hx ↦
      add_pos_of_pos_of_nonneg one_pos (spectrum_nonneg_of_nonneg hq0 hx)
  have hconj : (u : A) * (1 + q) * (u : A) = a + b := by
    have huu : (u : A) * (u : A) = a := by
      simpa only [u, IsUnit.unit_spec] using CFC.sqrt_mul_sqrt_self a ha.nonneg
    calc (u : A) * (1 + q) * (u : A)
        = (u : A) * (u : A) + ((u : A) * ↑u⁻¹) * b * (↑u⁻¹ * (u : A)) := by
            simp only [q, hinv_sa.star_eq, mul_add, add_mul, mul_one, mul_assoc]
      _ = a + b := by rw [huu, u.mul_inv, u.inv_mul, one_mul, mul_one]
  rw [← hconj]
  exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint (1 + q) (u : A) u.isUnit hu_sa h1q

/-- Adding a strictly positive element {lean}`b` to a nonnegative element {lean}`a` in a real-CFC
star-ordered algebra yields a strictly positive element $`a + b` (generalizing
{name}`IsStrictlyPositive.nonneg_add` from C⋆-algebras to any algebra with a real continuous
functional calculus). -/
theorem IsStrictlyPositive.nonneg_add_of_cfc {a b : A} (ha : 0 ≤ a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (a + b) :=
  add_comm b a ▸ hb.add_nonneg_of_cfc ha

/-- The cone {lean}`{p : A | IsStrictlyPositive p}` of strictly positive elements is convex over
$`\mathbb{R}`. -/
theorem TauCeti.convex_setOf_isStrictlyPositive : Convex ℝ {p : A | IsStrictlyPositive p} := by
  have : IsOrderedModule ℝ A := TauCeti.isOrderedModule_of_cfc
  rw [convex_iff_forall_pos]
  intro p hp q hq u v hu hv _
  exact (hp.smul hu).add_nonneg_of_cfc (smul_nonneg hv.le hq.nonneg)

end StrictPositivity

/-- A self-adjoint element of a unital C⋆-algebra is at most its norm times $`1`: the scalar
multiplication form of {name}`IsSelfAdjoint.le_algebraMap_norm_self`. -/
theorem IsSelfAdjoint.le_norm_smul_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) : a ≤ ‖a‖ • (1 : A) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ha.le_algebraMap_norm_self

/-- A nonnegative scalar in a complex C⋆-algebra is the image of its norm. -/
theorem TauCeti.eq_algebraMap_norm_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) (h : x ∈ Set.range (algebraMap ℂ A)) :
    x = algebraMap ℂ A (‖x‖ : ℂ) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := h
  have hz : (‖algebraMap ℂ A z‖ : ℂ) = z := by
    simpa [spectrum.scalar_eq] using
      spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg _ hx)
  exact congrArg (algebraMap ℂ A) hz.symm
