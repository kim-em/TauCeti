/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.NewtonPolytope
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Star
import TauCeti.LinearAlgebra.Basis.IntSpan
import TauCeti.NumberTheory.GeometryOfNumbers.ResidueClassCount
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting the monomials of the Newton filtration

Let $`\varphi` be a Laurent polynomial in finitely many variables $`K`, with Newton polytope
$`\Delta = \Delta(\varphi) \subseteq K \to \mathbb{R}` ({name}`TauCeti.LaurentRing.newtonPolytope`).
The step $`F_a` of the Newton filtration ({name}`TauCeti.LaurentRing.newtonFiltration`) is spanned
by the monomials $`x^m` whose exponent lies in the cone over $`\Delta` with Newton height at most
$`a`, that is, for $`a \ge 0`, by the monomials whose exponent lies in the dilate $`a \cdot \Delta`.
This file counts them.

* $`F_a` is a free module on these monomials, of finite rank
  ({forward}`TauCeti.LaurentRing.finrank_newtonFiltration`): its rank is the number of lattice
  points in the cone over $`\Delta` of height at most $`a`, which for $`a \ge 0` is the number of
  lattice points of $`a \cdot \Delta`
  ({forward}`TauCeti.LaurentRing.finrank_newtonFiltration_of_nonneg`).
* The number of lattice points of $`a \cdot \Delta` is asymptotic to
  $`\operatorname{vol}(\Delta) a^n`, with $`n` the number of variables and the volume normalised so
  that $`\mathbb{Z}^n` has covolume one
  ({forward}`TauCeti.LaurentRing.tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow`). Hence
  the Hilbert function of the Newton filtration has leading coefficient
  $`\operatorname{vol}(\Delta)`: $`\operatorname{rank} F_a / a^n \to \operatorname{vol}(\Delta)` as
  $`a \to \infty` ({forward}`TauCeti.LaurentRing.tendsto_finrank_newtonFiltration_div_pow`).
* The leading coefficient is positive exactly when $`\Delta` is full dimensional
  ({forward}`TauCeti.LaurentRing.measureReal_newtonPolytope_pos_iff`).

This is the lattice-point count in Kouchnirenko's computation of the dimension of the twisted de
Rham cohomology of a nondegenerate Laurent polynomial: if the graded ring of the Newton filtration
is free over the polynomial ring on the leading forms of
$`x_1 \partial\varphi/\partial x_1, \ldots, x_n \partial\varphi/\partial x_n`, which have Newton
degree one, then comparing the rank of $`F_k` with this asymptotic gives the dimension
$`n! \operatorname{vol}(\Delta)` of the quotient. For $`\varphi = \sum_i (x_i + x_i^{-1})` the
volume of the cross-polytope is $`2^n / n!`
({forward}`TauCeti.LaurentRing.measureReal_newtonPolytope_sum_X_add_inv`), so
$`n! \operatorname{vol}(\Delta) = 2^n`.

The asymptotic is Mathlib's {name}`tendsto_card_div_pow_atTop_volume'`, applied to the Newton
polytope, which is compact, convex (so its frontier is Lebesgue-null by
{name}`Convex.addHaar_frontier`) and star-convex about the origin, so that its dilates increase
({name}`StarConvex.smul_mono`).

## References

* A. G. Kouchnirenko, _Polyèdres de Newton et nombres de Milnor_, Invent. Math. 32 (1976), §2.
-/

public section

open AddMonoidAlgebra Filter MeasureTheory Module Topology
open scoped Pointwise

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### Lattice points of the dilates of the Newton polytope -/

section Lattice

/-- The lattice points of $`K \to \mathbb{R}` are the $`\mathbb{Z}`-span of the standard basis. -/
theorem range_latticePoint [Finite K] :
    Set.range (latticePoint (K := K)) = Submodule.span ℤ (Set.range (Pi.basisFun ℝ K)) := by
  rw [Pi.coe_span_int_basisFun, ← Finsupp.equivFunOnFinite.surjective.range_comp]
  congr 1
  ext m i
  simp

/-- A bounded set contains only finitely many lattice points. -/
theorem finite_setOf_latticePoint_mem [Finite K] {s : Set (K → ℝ)}
    (hs : Bornology.IsBounded s) : {m : K →₀ ℤ | latticePoint m ∈ s}.Finite :=
  (hs.finite_setOf_intCast_mem.preimage DFunLike.coe_injective.injOn).subset fun m hm => by
    simpa [funext (latticePoint_apply m)] using hm

variable [Semiring R]

/-- Only finitely many exponents lie in the cone over the Newton polytope with Newton height at
most {lean}`a`: they are lattice points of the bounded set $`a \cdot \Delta(\varphi)`. -/
theorem finite_setOf_mem_hull_newtonPolytope_and_gauge_le [Finite K] (φ : LaurentRing R K)
    (a : ℝ) : {m : K →₀ ℤ | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
      gauge (newtonPolytope φ) (latticePoint m) ≤ a}.Finite :=
  have := Fintype.ofFinite K
  (finite_setOf_latticePoint_mem ((isCompact_newtonPolytope φ).smul a).isBounded).subset
    fun _ hm => ((mem_hull_newtonPolytope_and_gauge_le_iff φ).1 hm).2

/-- For $`a \ne 0`, the lattice points of the dilate $`a \cdot s` are in bijection with the points
of {lean}`s` on the refined lattice $`a^{-1} \mathbb{Z}^K`. -/
private theorem card_latticePoint_mem_smul [Finite K] (s : Set (K → ℝ)) {a : ℝ} (ha : a ≠ 0) :
    Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • s} =
      Nat.card ↥(s ∩ a⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ K)) : Set (K → ℝ))) := by
  rw [← Nat.card_image_of_injective (smul_right_injective (K → ℝ) ha), Set.image_smul,
    Set.smul_set_inter₀ ha, smul_inv_smul₀ ha, ← range_latticePoint,
    ← Set.image_preimage_eq_inter_range, Nat.card_image_of_injective latticePoint_injective]
  -- `↥(latticePoint ⁻¹' t)` is by definition the subtype `{m // latticePoint m ∈ t}`
  rfl

end Lattice

/-! ### The volume of the Newton polytope -/

section Volume

variable [Semiring R] [Fintype K]

/-- The volume of the Newton polytope is positive exactly when the polytope is full dimensional. -/
theorem measureReal_newtonPolytope_pos_iff {φ : LaurentRing R K} :
    0 < volume.real (newtonPolytope φ) ↔ affineSpan ℝ (newtonPolytope φ) = ⊤ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff,
    and_iff_left (isCompact_newtonPolytope φ).measure_lt_top]
  exact (convex_newtonPolytope φ).addHaar_pos_iff_affineSpan_eq_top

/-- The number of lattice points of the dilate $`a \cdot \Delta(\varphi)` of the Newton polytope is
asymptotic to $`\operatorname{vol}(\Delta(\varphi)) a^n`, with $`n` the number of variables and the
volume normalised so that $`\mathbb{Z}^n` has covolume one. -/
theorem tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow (φ : LaurentRing R K) :
    Tendsto (fun a : ℝ =>
        (Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • newtonPolytope φ} : ℝ) /
          a ^ Fintype.card K)
      atTop (𝓝 (volume.real (newtonPolytope φ))) := by
  refine (tendsto_card_div_pow_atTop_volume' (newtonPolytope φ)
      (isCompact_newtonPolytope φ).isBounded (isClosed_newtonPolytope φ).measurableSet
      ((convex_newtonPolytope φ).addHaar_frontier volume)
      fun _ _ ha hab => ((convex_newtonPolytope φ).starConvex (zero_mem_newtonPolytope φ)).smul_mono
        ha.le hab).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [card_latticePoint_mem_smul _ ha.ne']

/-- The volume of the cross-polytope $`\Delta(\sum_i (x_i + x_i^{-1}))` is $`2^n / n!`, so
$`n! \operatorname{vol}(\Delta) = 2^n`. -/
theorem measureReal_newtonPolytope_sum_X_add_inv [Nontrivial R] :
    volume.real (newtonPolytope (∑ i, (X i +
      (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) : LaurentRing R K)) =
      2 ^ Fintype.card K / (Fintype.card K).factorial := by
  rw [newtonPolytope_sum_X_add_inv, measureReal_def, volume_l1Ball,
    ENNReal.toReal_ofReal (by positivity)]

end Volume

/-! ### The rank of the Newton filtration -/

section Rank

variable [Semiring R]

/-- $`F_a` is a free module on the monomials it contains. -/
instance newtonFiltration.free (φ : LaurentRing R K) (a : ℝ) :
    Module.Free R (newtonFiltration φ a) :=
  .of_equiv ((LinearEquiv.ofEq _ _ (newtonFiltration_def φ a)).trans
    (supportedEquivFinsupp (R := R) _)).symm

/-- For finitely many variables, $`F_a` is a finitely generated module: it is spanned by the
monomials whose exponents are lattice points of the bounded set $`a \cdot \Delta(\varphi)`. -/
instance newtonFiltration.finite [Finite K] (φ : LaurentRing R K) (a : ℝ) :
    Module.Finite R (newtonFiltration φ a) := by
  have := (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ a).to_subtype
  exact .equiv ((LinearEquiv.ofEq _ _ (newtonFiltration_def φ a)).trans
    (supportedEquivFinsupp (R := R) _)).symm

variable [StrongRankCondition R]

section Finite

variable [Finite K]

/-- The rank of $`F_a` is the number of lattice points in the cone over the Newton polytope of
Newton height at most {lean}`a`. -/
theorem finrank_newtonFiltration (φ : LaurentRing R K) (a : ℝ) :
    finrank R (newtonFiltration φ a) =
      Nat.card {m : K →₀ ℤ // latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) ≤ a} := by
  have := (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ a).fintype
  rw [newtonFiltration_def, (supportedEquivFinsupp (R := R) _).finrank_eq,
    finrank_finsupp_self, Nat.card_eq_fintype_card]
  -- the coercion of the set `{m | p m}` to a type is by definition the subtype `{m // p m}`
  rfl

/-- For $`a \ge 0`, the rank of $`F_a` is the number of lattice points of the dilate
$`a \cdot \Delta(\varphi)`. -/
theorem finrank_newtonFiltration_of_nonneg (φ : LaurentRing R K) {a : ℝ} (ha : 0 ≤ a) :
    finrank R (newtonFiltration φ a) =
      Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • newtonPolytope φ} := by
  rw [finrank_newtonFiltration]
  congr! 3 with m
  rw [mem_hull_newtonPolytope_and_gauge_le_iff, and_iff_right ha]

end Finite

/-- The Hilbert function of the Newton filtration has leading coefficient the volume of the Newton
polytope: $`\operatorname{rank} F_a / a^n \to \operatorname{vol}(\Delta(\varphi))` as
$`a \to \infty`, with $`n` the number of variables and the volume normalised so that $`\mathbb{Z}^n`
has covolume one. -/
theorem tendsto_finrank_newtonFiltration_div_pow [Fintype K] (φ : LaurentRing R K) :
    Tendsto (fun a : ℝ => (finrank R (newtonFiltration φ a) : ℝ) / a ^ Fintype.card K)
      atTop (𝓝 (volume.real (newtonPolytope φ))) := by
  refine (tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow φ).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [finrank_newtonFiltration_of_nonneg φ ha]

end Rank

end TauCeti.LaurentRing
