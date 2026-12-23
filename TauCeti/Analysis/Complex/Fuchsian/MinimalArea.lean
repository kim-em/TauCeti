/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Field.OrbifoldDeficit
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.EulerCharacteristic
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Finite
import TauCeti.Analysis.Complex.Fuchsian.Cusp.VertexCycle
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.Fuchsian.Polygon.Area
import TauCeti.Analysis.Complex.Fuchsian.Polygon.LocallyFinite
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimal areas of cofinite Fuchsian groups

A cofinite Fuchsian group $`\Gamma` of signature $`(g; m_1, \ldots, m_r; c)` has covolume
$`2\pi \delta` for the deficit $`\delta = 2g - 2 + \sum_i (1 - 1 / m_i) + c`. Positivity of the
covolume forces $`\delta > 0`, and the smallest positive values of such deficits are $`1 / 42`,
attained only at $`(0; 2, 3, 7)`, and, when there is a cusp, $`1 / 6`, attained only at
$`(0; 2, 3; 1)`
({name}`TauCeti.one_div_forty_two_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast`,
{name}`TauCeti.one_div_six_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast`). This gives
Siegel's theorem: every cofinite Fuchsian group has covolume at least $`\pi / 21`, with equality
exactly for signature $`(0; 2, 3, 7)`, and every cofinite group with a cusp has covolume at least
$`\pi / 3`, the covolume of $`\operatorname{PSL}(2, \mathbb{Z})`.

The lower bounds need only $`2 - 2g \le 2`. They are read off a Dirichlet polygon of $`\Gamma` with
a side pairing by elements of $`\Gamma`: its area formula
$`\operatorname{covolume}(\Gamma) = 2\pi (-\chi + \sum_e (1 - 1 / m_e) + c)` holds with the cell
count $`\chi` of the polygon in place of $`2 - 2g`
({name}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.covolume_eq_two_pi_mul_neg_cellEulerChar_add`),
the ideal vertex cycles of the polygon are the cusps of $`\Gamma`, and the cell count is at most
$`2` ({name}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.cellEulerChar_le_two`). At equality in
the $`\pi / 21` bound there is no cusp, so $`\Gamma` is cocompact and its covolume is
$`2\pi (2g - 2 + \sum_e (1 - 1 / m_e))` for the topological genus $`g` of $`X(\Gamma)`
({name}`Subgroup.covolume_eq_two_pi_mul_two_mul_genus_sub_two_add`). The equality case of the
$`\pi / 3` bound, signature $`(0; 2, 3; 1)`, is
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature")}`Subgroup.IsCofinite.covolume_eq_pi_div_three_iff`.

Both bounds are attained, so they are the least covolumes: $`\pi / 21` by the $`(2, 3, 7)` triangle
group, whose covolume is $`2\pi (1 - 1 / 2 - 1 / 3 - 1 / 7)`
({name}`TauCeti.UpperHalfPlane.ConvexPolygon.covolume_triangleGroup`), and $`\pi / 3` by the image
of $`\operatorname{PSL}(2, \mathbb{Z})` ({name}`TauCeti.ModularGroup.covolume_psl2zToPSL2RRange`).

## Main results

* {forward}`Subgroup.pi_div_twentyOne_le_covolume`: Siegel's bound
  $`\pi / 21 \le \operatorname{covolume}(\Gamma)`.
* {forward}`Subgroup.IsCofinite.covolume_eq_pi_div_twentyOne_iff`: for a cofinite group whose
  compactified quotient has finite CW type, equality holds exactly for signature $`(0; 2, 3, 7)`:
  topological genus zero, no cusp, and one elliptic orbit of each order $`2`, $`3` and $`7`.
* {forward}`Subgroup.pi_div_three_le_covolume`: a discrete group with a cusp has covolume at least
  $`\pi / 3`.
* {forward}`TauCeti.isLeast_covolume` and {forward}`TauCeti.isLeast_covolume_of_nonempty_cuspOrbit`:
  $`\pi / 21` is the least covolume of a discrete subgroup of $`\operatorname{PSL}(2, \mathbb{R})`,
  and $`\pi / 3` the least covolume of one with a cusp.

## References

* Carl Ludwig Siegel, _Some remarks on discontinuous groups_, Annals of Mathematics 46 (1945),
  708–718.
* Gaven J. Martin, _The geometry and arithmetic of Kleinian groups_, arXiv:1311.2636 (2013),
  Theorems 2.1 and 2.2.
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §4.3.
-/

public section

open MeasureTheory MulAction Set UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
  TauCeti.RiemannSurface
open scoped MatrixGroups Real

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)}

/-- The area formula of a cofinite group read off a Dirichlet polygon: the covolume is
$`2\pi (-\chi + \sum_e (1 - 1 / m_e) + c)` for the cell count $`\chi \le 2` of the polygon and the
number $`c` of cusp orbits. -/
private theorem IsCofinite.exists_le_two_covolume_eq (hΓ : Γ.IsCofinite) :
    ∃ χ : ℤ, χ ≤ 2 ∧ covolume Γ ℍ = ENNReal.ofReal (2 * π * (-(χ : ℝ) +
      ∑ᶠ e ∈ Γ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹) + Nat.card Γ.CuspOrbit)) := by
  have := hΓ.discreteTopology
  obtain ⟨p, hp⟩ := freeLocus_nonempty Γ
  obtain ⟨n, _, P, σ, hmap, hP, hcusp⟩ := hΓ.exists_sidePairing_of_mem_freeLocus hp
  have hlf := P.locallyFinite_smul_carrier_of_isCuspPoint hcusp
  have hdisj := ConvexPolygon.disjoint_smul_interior_carrier_of_carrier_eq_dirichletDomain hP hp
  refine ⟨σ.cellEulerChar, σ.cellEulerChar_le_two, ?_⟩
  rw [σ.covolume_eq_two_pi_mul_neg_cellEulerChar_add hmap hlf hdisj,
    σ.natCard_cuspOrbit hmap hlf hdisj]

/-- The covolume of a discrete group is positive, so a formula
$`\operatorname{covolume}(\Gamma) = 2\pi \delta` forces $`\delta > 0`. -/
private theorem pos_of_covolume_eq [DiscreteTopology Γ] {δ : ℝ}
    (h : covolume Γ ℍ = ENNReal.ofReal (2 * π * δ)) : 0 < δ := by
  have hpos := Γ.covolume_pos
  rw [h, ENNReal.ofReal_pos] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- {lean}`ENNReal.ofReal (2 * π * δ) = ENNReal.ofReal (2 * π * a)` exactly when $`\delta = a`, for
$`\delta, a \ge 0`. -/
private theorem ofReal_two_pi_mul_eq_ofReal_two_pi_mul_iff {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    ENNReal.ofReal (2 * π * δ) = ENNReal.ofReal (2 * π * a) ↔ δ = a := by
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    mul_right_inj' (by positivity)]

/-- *Siegel's bound.* Every discrete subgroup of $`\operatorname{PSL}(2, \mathbb{R})` has covolume
at least $`\pi / 21`. The content is for cofinite groups; the covolume of any other discrete group
is infinite. -/
theorem pi_div_twentyOne_le_covolume [DiscreteTopology Γ] :
    ENNReal.ofReal (π / 21) ≤ covolume Γ ℍ := by
  by_cases hΓ : Γ.IsCofinite
  · obtain ⟨χ, hχ, h⟩ := hΓ.exists_le_two_covolume_eq
    have hδ := one_div_forty_two_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast hχ
      (pos_of_covolume_eq h)
    rw [h]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  · rw [isCofinite_iff_covolume_ne_top, not_not] at hΓ
    exact hΓ ▸ le_top

/-- *The minimal area with a cusp.* A discrete subgroup of $`\operatorname{PSL}(2, \mathbb{R})` with
at least one cusp has covolume at least $`\pi / 3`, the covolume of
$`\operatorname{PSL}(2, \mathbb{Z})`. The content is for cofinite groups; the covolume of any other
discrete group is infinite. -/
theorem pi_div_three_le_covolume [DiscreteTopology Γ] [Nonempty Γ.CuspOrbit] :
    ENNReal.ofReal (π / 3) ≤ covolume Γ ℍ := by
  by_cases hΓ : Γ.IsCofinite
  · have := hΓ.finite_cuspOrbit
    obtain ⟨χ, hχ, h⟩ := hΓ.exists_le_two_covolume_eq
    have hδ := one_div_six_le_neg_intCast_add_finsum_mem_one_sub_inv_add_natCast hχ Nat.card_pos
      (pos_of_covolume_eq h)
    rw [h]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  · rw [isCofinite_iff_covolume_ne_top, not_not] at hΓ
    exact hΓ ▸ le_top

/-- *The equality case of Siegel's bound.* A cofinite Fuchsian group whose compactified quotient
has finite CW type has covolume $`\pi / 21` exactly when its signature is $`(0; 2, 3, 7)`: the
compactified quotient has topological genus zero, there is no cusp, and there is one elliptic
orbit of each order $`2`, $`3` and $`7`. -/
theorem IsCofinite.covolume_eq_pi_div_twentyOne_iff [DiscreteTopology Γ] (hΓ : Γ.IsCofinite)
    [FiniteCWType Γ.CompactifiedQuotient] :
    covolume Γ ℍ = ENNReal.ofReal (π / 21) ↔
      genus Γ.CompactifiedQuotient = 0 ∧ IsEmpty Γ.CuspOrbit ∧
        ∀ m : ℕ, Nat.card {e // e ∈ Γ.ellipticOrbits ∧ cardStabilizerOnOrbit e = m} =
          Multiset.count m {2, 3, 7} := by
  have := hΓ.finite_cuspOrbit
  have hE := hΓ.finite_ellipticOrbits
  have hf : ∀ e ∈ Γ.ellipticOrbits, cardStabilizerOnOrbit e ≠ 1 :=
    fun e ↦ (Γ.mem_ellipticOrbits_iff_cardStabilizerOnOrbit_ne_one e).mp
  rw [show π / 21 = 2 * π * (1 / 42) by ring]
  -- without cusps, `Γ` is cocompact and the signature area formula decides the equality
  have hcocompact (hC : IsEmpty Γ.CuspOrbit) : covolume Γ ℍ = ENNReal.ofReal (2 * π * (1 / 42)) ↔
      genus Γ.CompactifiedQuotient = 0 ∧ ∀ m : ℕ,
        Nat.card {e // e ∈ Γ.ellipticOrbits ∧ cardStabilizerOnOrbit e = m} =
          Multiset.count m {2, 3, 7} := by
    have := compactSpace_quotient_iff_isCofinite_and_isEmpty_cuspOrbit.mpr ⟨hΓ, hC⟩
    have h := covolume_eq_two_pi_mul_two_mul_genus_sub_two_add (Γ := Γ)
    rw [h, ofReal_two_pi_mul_eq_ofReal_two_pi_mul_iff (pos_of_covolume_eq h).le (by norm_num)]
    have key := orbifold_deficit_finsum_eq_one_div_forty_two_iff (K := ℝ) hE
      (g := genus Γ.CompactifiedQuotient) (c := 0) hf
    simpa only [Nat.cast_zero, add_zero, true_and] using key
  refine ⟨fun h ↦ ?_, fun ⟨hg, hC, hfib⟩ ↦ (hcocompact hC).mpr ⟨hg, hfib⟩⟩
  -- at equality the polygon form of the area formula leaves no cusp
  obtain ⟨χ, hχ, hcov⟩ := hΓ.exists_le_two_covolume_eq
  have hδ := h
  rw [hcov, ofReal_two_pi_mul_eq_ofReal_two_pi_mul_iff (pos_of_covolume_eq hcov).le
    (by norm_num), neg_intCast_add_finsum_mem_one_sub_inv_add_natCast_eq_one_div_forty_two_iff hE
    hχ hf] at hδ
  have hC : IsEmpty Γ.CuspOrbit := Finite.card_eq_zero_iff.mp hδ.2.1
  exact ⟨((hcocompact hC).mp h).1, hC, hδ.2.2⟩

end Subgroup

namespace TauCeti

/-- *Siegel's minimum.* $`\pi / 21` is the least covolume of a discrete subgroup of
$`\operatorname{PSL}(2, \mathbb{R})`. It is attained by the $`(2, 3, 7)` triangle group, the
triangle group of a hyperbolic triangle with angles $`\pi / 2`, $`\pi / 3` and $`\pi / 7`. -/
theorem isLeast_covolume :
    IsLeast {v | ∃ Γ : Subgroup PSL(2, ℝ), DiscreteTopology Γ ∧ covolume Γ ℍ = v}
      (ENNReal.ofReal (π / 21)) := by
  refine ⟨?_, fun _ ⟨_, _, hv⟩ ↦ hv ▸ Subgroup.pi_div_twentyOne_le_covolume⟩
  have h : TriangleOrder.IsHyperbolic (.elliptic 2 le_rfl) (.elliptic 3 (by norm_num))
      (.elliptic 7 (by norm_num)) := by
    rw [TriangleOrder.isHyperbolic_iff]
    norm_num [TriangleOrder.reciprocal_elliptic]
  obtain ⟨P, hp, hq, hr⟩ := TriangleOrder.isHyperbolic_iff_exists_interiorAngle_eq.1 h
  refine ⟨P.triangleGroup, (ConvexPolygon.isCofinite_triangleGroup hp hq hr).discreteTopology, ?_⟩
  rw [ConvexPolygon.covolume_triangleGroup hp hq hr]
  congr 1
  simp only [TriangleOrder.reciprocal_elliptic]
  ring

/-- *The minimal covolume with a cusp.* $`\pi / 3` is the least covolume of a discrete subgroup of
$`\operatorname{PSL}(2, \mathbb{R})` with a cusp. It is attained by the image of
$`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem isLeast_covolume_of_nonempty_cuspOrbit :
    IsLeast
      {v | ∃ Γ : Subgroup PSL(2, ℝ), DiscreteTopology Γ ∧ Nonempty Γ.CuspOrbit ∧ covolume Γ ℍ = v}
      (ENNReal.ofReal (π / 3)) :=
  ⟨⟨psl2zToPSL2R.range, inferInstance, inferInstance, ModularGroup.covolume_psl2zToPSL2RRange⟩,
    fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ Subgroup.pi_div_three_le_covolume⟩

end TauCeti
