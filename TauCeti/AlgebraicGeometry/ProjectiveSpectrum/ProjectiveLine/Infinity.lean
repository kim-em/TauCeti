/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal sheaf of the point at infinity

The infinity section $`[0 : 1]` of the projective line $`\mathbb{P}^1_R` is a closed immersion. Its
ideal sheaf $`I_\infty` cuts out the complement of the chart $`D_+(X_0)`, the affine line. It pulls
back to the unit ideal on that chart, and to the ideal $`(X^k)` on the opposite chart $`D_+(X_1)`
for its power $`I_\infty^k`, $`X` being the coordinate $`x_0 / x_1` that vanishes at infinity.
Hence, over a nontrivial ring, the powers of $`I_\infty` strictly decrease:
$`I_\infty^a \le I_\infty^b` exactly when $`b \le a`.

The affine-line chart is dense, so the point at infinity has empty interior. Over a nontrivial ring
the point at infinity is nonempty, hence not open.

The coordinate power $`[x_0 : x_1] \mapsto [x_0^n : x_1^n]` pulls $`I_\infty` back to $`I_\infty^n`:
on $`D_+(X_1)` it is $`X \mapsto X^n`, which sends the ideal $`(X)` to $`(X^n)`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.compl_support_ker_infinitySection`: the
  complement of the point at infinity is the affine line.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.interior_support_ker_infinitySection`: the
  point at infinity has empty interior.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.not_isOpen_support_ker_infinitySection`: over a
  nontrivial ring, the point at infinity is not open.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.ker_infinitySection_pow_le_pow_iff`: the powers
  of $`I_\infty` strictly decrease.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.comap_coordinatePower_ker_infinitySection`: the
  coordinate power of exponent $`n` pulls $`I_\infty` back to $`I_\infty^n`.
-/

public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Scheme.IdealSheafData

universe u

variable (R : Type u) [CommRing R]

/-- The complement of the point at infinity, the support of the ideal sheaf of the infinity
section, is the affine-line chart. -/
theorem compl_support_ker_infinitySection :
    (infinitySection R).ker.support.compl = (polynomialChartι R 0).opensRange := by
  ext1
  -- The infinity section is a closed immersion onto the complement of the chart.
  simpa [Scheme.Hom.support_ker, (infinitySection R).isClosedEmbedding.isClosed_range.closure_eq]
    using congrArg compl (range_infinitySection R)

/-- *The point at infinity has empty interior* in $`\mathbb{P}^1_R`: its complement, the affine-line
chart, is dense. -/
@[simp]
theorem interior_support_ker_infinitySection :
    interior ((infinitySection R).ker.support : Set (projectiveLine R)) = ∅ := by
  rw [interior_eq_empty_iff_dense_compl, ← TopologicalSpace.Closeds.coe_compl,
    compl_support_ker_infinitySection, Scheme.Hom.coe_opensRange]
  -- The chart is dominant, being scheme-theoretically dominant and quasi-compact.
  exact (polynomialChartι R 0).denseRange

/-- *The point at infinity is not open* in $`\mathbb{P}^1_R` over a nontrivial ring: it is nonempty,
with empty interior. -/
theorem not_isOpen_support_ker_infinitySection [Nontrivial R] :
    ¬ IsOpen ((infinitySection R).ker.support : Set (projectiveLine R)) := fun h ↦
  -- Over a nontrivial ring the infinity section has a point.
  ((Set.range_nonempty _).mono (infinitySection R).range_subset_ker_support).ne_empty
    (h.interior_eq.symm.trans (interior_support_ker_infinitySection R))

/-- The ideal sheaf of the point at infinity is the unit ideal on the affine-line chart. -/
@[simp]
theorem comap_polynomialChartι_zero_ker_infinitySection :
    (infinitySection R).ker.comap (polynomialChartι R 0) = ⊤ := by
  rw [comap_eq_top_iff, compl_support_ker_infinitySection, Scheme.Hom.preimage_opensRange]

/-- On the chart $`D_+(X_1)`, the ideal sheaf of the point at infinity is the ideal $`(X)` of the
origin, the coordinate {name}`X` vanishing at infinity. -/
@[simp]
theorem comap_polynomialChartι_one_ker_infinitySection :
    (infinitySection R).ker.comap (polynomialChartι R 1) =
      ofIdealSpec (R := .of R[X]) (Ideal.span {X}) := by
  -- The infinity section is the origin of this chart, followed by the chart inclusion.
  have h : IsPullback (Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))) (𝟙 _)
      (polynomialChartι R 1) (infinitySection R) :=
    (IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans (infinitySection_def R)⟩).flip
  rw [← ker_eq_comap_of_isPullback_of_isOpenImmersion _ h, Scheme.Hom.ker_Spec_map]
  simp [ker_evalRingHom]

/-- On the chart $`D_+(X_1)`, the {lean}`k`-th power of the ideal sheaf of the point at infinity is
the ideal $`(X^k)`. -/
theorem comap_polynomialChartι_one_ker_infinitySection_pow (k : ℕ) :
    ((infinitySection R).ker ^ k).comap (polynomialChartι R 1) =
      ofIdealSpec (R := .of R[X]) (Ideal.span {X ^ k}) := by
  rw [comap_pow, comap_polynomialChartι_one_ker_infinitySection]
  simp only [ofIdealSpec, ← ofIdealTop_pow, ← Ideal.map_pow, Ideal.span_singleton_pow]

/-- *The powers of the ideal sheaf of the point at infinity strictly decrease* over a nontrivial
ring: $`I_\infty^a \le I_\infty^b` exactly when $`b \le a`. -/
theorem ker_infinitySection_pow_le_pow_iff [Nontrivial R] {a b : ℕ} :
    (infinitySection R).ker ^ a ≤ (infinitySection R).ker ^ b ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, Scheme.IdealSheafData.pow_le_pow_right _⟩
  -- On the chart `D₊(X₁)` the inclusion reads `(X ^ a) ≤ (X ^ b)`, so `X ^ b` divides `X ^ a`.
  have hdvd : (X : R[X]) ^ b ∣ X ^ a := by
    simpa only [comap_polynomialChartι_one_ker_infinitySection_pow, ofIdealSpec_le_iff,
      Ideal.span_singleton_le_span_singleton] using comap_mono (polynomialChartι R 1) h
  by_contra hab
  simpa using X_pow_dvd_iff.mp hdvd a (not_le.mp hab)

/-- *The coordinate power of exponent {lean}`n` pulls the point at infinity back to {lean}`n` times
itself*: $`[x_0 : x_1] \mapsto [x_0^n : x_1^n]` pulls the ideal sheaf $`I_\infty` of the infinity
section back to $`I_\infty^n`. -/
@[simp]
theorem comap_coordinatePower_ker_infinitySection (n : ℕ) :
    (infinitySection R).ker.comap (coordinatePower R n) = (infinitySection R).ker ^ n := by
  refine ext_of_comap_iSup_opensRange_eq_top (polynomialChartι R)
    (by simpa only [opensRange_polynomialChartι] using iSup_basicOpen_coord_eq_top R)
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    rw [← comap_comp, polynomialChartι_comp_coordinatePower, comap_comp]
  · rw [comap_pow, comap_polynomialChartι_zero_ker_infinitySection, comap_top, ← one_eq_top,
      one_pow]
  · -- On `D₊(X₁)` the coordinate power is `X ↦ X ^ n`, sending `(X)` to `(X ^ n)`.
    rw [comap_polynomialChartι_one_ker_infinitySection, comap_ofIdealSpec,
      comap_polynomialChartι_one_ker_infinitySection_pow, Ideal.map_span, Set.image_singleton]
    simp

end TauCeti.AlgebraicGeometry.projectiveLine
