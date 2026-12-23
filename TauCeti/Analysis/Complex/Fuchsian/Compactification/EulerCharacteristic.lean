/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cocompact
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.SidePairing
public import TauCeti.Analysis.Complex.Fuchsian.Polygon.EulerCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic and area of a cocompact Fuchsian group

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be discrete with compact orbit space
$`\Gamma \backslash \mathbb{H}`. Then $`\Gamma` has no cusps, so its compactified quotient
$`X(\Gamma)` is $`\Gamma \backslash \mathbb{H}` itself, with the same complex structure
({name}`Subgroup.CompactifiedQuotient.ofQuotientBiholomorph`). A Dirichlet domain of $`\Gamma`
centred at a point with trivial stabilizer is a compact convex polygon, whose side pairing by
elements of $`\Gamma` has locally finite translates with disjoint interiors. The cell structure that
such a fundamental polygon induces on $`\Gamma \backslash \mathbb{H}` shows that $`X(\Gamma)` has
finite CW type, and the orbifold area formula for that polygon becomes an intrinsic statement about
$`\Gamma`:

$`\operatorname{covolume}(\Gamma) = 2\pi \left(-\chi(X(\Gamma)) + \sum_e \left(1 - 1 / m_e\right)\right)`,

the sum running over the elliptic orbits of $`\Gamma`, with stabilizer orders $`m_e`. The cell count
of a side-paired polygon is at most $`2` and even
({name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.cellEulerChar_le_two)}`SidePairing.cellEulerChar_le_two`,
{name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.even_cellEulerChar)}`SidePairing.even_cellEulerChar`),
so $`\chi(X(\Gamma)) = 2 - 2g` for the topological genus $`g` of the compact Riemann surface
$`X(\Gamma)`, and the area formula takes the signature form
$`2\pi \left(2g - 2 + \sum_e \left(1 - 1 / m_e\right)\right)` of the area of a cocompact group.
Since the covolume is positive, the signature satisfies the hyperbolicity inequality
$`\chi(X(\Gamma)) < \sum_e \left(1 - 1 / m_e\right)`, that is,
$`2g - 2 + \sum_e \left(1 - 1 / m_e\right) > 0`.

For a subgroup $`\Delta \le \Gamma` of finite index, $`\Delta` is again cocompact
({name}`Subgroup.compactSpace_orbitRel_quotient_of_le`), and covolume is multiplicative in the
index. The area formula therefore makes the orbifold Euler characteristic
$`\chi(X(\Gamma)) - \sum_e \left(1 - 1 / m_e\right)` multiplicative in the index. Combined with the
expression of the ramification degree of $`X(\Delta) \to X(\Gamma)` through elliptic orders
({name}`TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub`), this gives a
hyperbolic-area proof of the Riemann--Hurwitz formula
$`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - R` for cocompact groups, independent
of the branched-cover Morse proof in
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz")}`TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree`.

## Main results

* {forward}`Subgroup.finiteCWType_orbitRel_quotient`: a cocompact Fuchsian group has a coarse
  quotient of finite CW type.
* {forward}`Subgroup.finiteCWType_compactifiedQuotient`: the same for its compactified quotient.
* {forward}`Subgroup.eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient`:
  $`\chi(X(\Gamma)) = \chi(\Gamma \backslash \mathbb{H})`.
* {forward}`Subgroup.covolume_eq_two_pi_mul_neg_eulerChar_add`: the orbifold area formula
  $`\operatorname{covolume}(\Gamma) = 2\pi \left(-\chi(X(\Gamma)) + \sum_e \left(1 - 1 / m_e\right)\right)`.
* {forward}`Subgroup.eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus`:
  $`\chi(X(\Gamma)) = 2 - 2g` for the topological genus $`g` of $`X(\Gamma)`.
* {forward}`Subgroup.covolume_eq_two_pi_mul_two_mul_genus_sub_two_add`: the signature area formula
  $`\operatorname{covolume}(\Gamma) = 2\pi \left(2g - 2 + \sum_e \left(1 - 1 / m_e\right)\right)`.
* {forward}`Subgroup.covolume_eq_four_pi_mul_genus_sub_one`: a freely acting cocompact Fuchsian
  group has covolume $`4\pi (g - 1)`.
* {forward}`Subgroup.eulerChar_compactifiedQuotient_lt_finsum_mem_ellipticOrbits`: the hyperbolicity
  inequality $`\chi(X(\Gamma)) < \sum_e \left(1 - 1 / m_e\right)`.
* {forward}`Subgroup.eulerChar_sub_finsum_mem_ellipticOrbits_eq_index_mul`: multiplicativity of the
  orbifold Euler characteristic.
* {forward (full := TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree_of_compactSpace)}`Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree_of_compactSpace`:
  the Riemann–Hurwitz formula for cocompact Fuchsian groups.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §§4.2–4.3 (the signature and the area of a cocompact Fuchsian group).
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, §10.4 (the area of a fundamental polygon and the signature).
-/

public section

noncomputable section

open MeasureTheory MulAction Set UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]

/-- A cocompact Fuchsian group has a compact fundamental polygon: a Dirichlet polygon centred at a
point with trivial stabilizer, with its side pairing by elements of {lean}`Γ`, whose translates are
locally finite and have pairwise disjoint interiors. These are the hypotheses of the cell structure
in {name}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.finiteCWType_orbitRel_quotient`. -/
private theorem exists_compactConvexPolygon_sidePairing :
    ∃ (n : ℕ) (_ : NeZero n) (P : CompactConvexPolygon n) (σ : P.toConvexPolygon.SidePairing),
      (∀ i, σ.map i ∈ Γ) ∧
      (LocallyFinite fun γ : Γ ↦ (γ : PSL(2, ℝ)) • P.toConvexPolygon.carrier) ∧
      ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ : PSL(2, ℝ)) • interior P.toConvexPolygon.carrier)
        (interior P.toConvexPolygon.carrier) := by
  obtain ⟨p, hp⟩ := freeLocus_nonempty Γ
  obtain ⟨n, _, P, σ, hσ, hP⟩ := Γ.exists_sidePairing_of_compactSpace hp
  exact ⟨n, ‹_›, P, σ, hσ, hP ▸ locallyFinite_smul_dirichletDomain p,
    ConvexPolygon.disjoint_smul_interior_carrier_of_carrier_eq_dirichletDomain hP hp⟩

/-- *The quotient of a cocompact Fuchsian group has finite CW type*, through the cell structure
induced by a compact Dirichlet polygon. -/
instance finiteCWType_orbitRel_quotient : FiniteCWType (orbitRel.Quotient Γ ℍ) := by
  obtain ⟨n, _, P, σ, hmap, hlf, hdisj⟩ := exists_compactConvexPolygon_sidePairing (Γ := Γ)
  exact σ.finiteCWType_orbitRel_quotient hmap hlf hdisj

/-- *The compactified quotient of a cocompact Fuchsian group has finite CW type.* It has no
cusps, so it is homeomorphic to the coarse quotient. -/
instance finiteCWType_compactifiedQuotient : FiniteCWType Γ.CompactifiedQuotient :=
  have := CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Γ)
  CompactifiedQuotient.ofQuotientBiholomorph.toHomeomorph.symm.finiteCWType

/-- For a cocompact Fuchsian group, the compactified quotient and the coarse quotient have the
same Euler characteristic: no cusp is adjoined. -/
theorem eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient :
    eulerChar Γ.CompactifiedQuotient = eulerChar (orbitRel.Quotient Γ ℍ) :=
  have := CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Γ)
  CompactifiedQuotient.ofQuotientBiholomorph.toHomeomorph.eulerChar_eq.symm

/-- *The orbifold area formula for a cocompact Fuchsian group.* The covolume of {lean}`Γ` is
$`2\pi \left(-\chi(X(\Gamma)) + \sum_e \left(1 - 1 / m_e\right)\right)`, where $`X(\Gamma)` is the
compactified quotient, of finite CW type, and $`e` runs over the elliptic orbits of {lean}`Γ`, with
stabilizer orders $`m_e`. With $`\chi = 2 - 2g` this is
$`2\pi \left(2g - 2 + \sum_e \left(1 - 1 / m_e\right)\right)`. -/
theorem covolume_eq_two_pi_mul_neg_eulerChar_add :
    covolume Γ ℍ = ENNReal.ofReal (2 * π * (-(eulerChar Γ.CompactifiedQuotient : ℝ) +
      ∑ᶠ e ∈ Γ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹))) := by
  obtain ⟨n, _, P, σ, hmap, hlf, hdisj⟩ := exists_compactConvexPolygon_sidePairing (Γ := Γ)
  rw [σ.covolume_eq_two_pi_mul_neg_eulerChar_add hmap hlf hdisj,
    eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient]

/-- *The hyperbolicity inequality for the signature of a cocompact Fuchsian group.* The Euler
characteristic of the compactified quotient is less than $`\sum_e \left(1 - 1 / m_e\right)`, the sum
running over the elliptic orbits with stabilizer orders $`m_e`. With $`\chi = 2 - 2g` this is
$`2g - 2 + \sum_e \left(1 - 1 / m_e\right) > 0`: the area of a cocompact group is positive. -/
theorem eulerChar_compactifiedQuotient_lt_finsum_mem_ellipticOrbits :
    (eulerChar Γ.CompactifiedQuotient : ℝ) <
      ∑ᶠ e ∈ Γ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹) := by
  have hpos := Γ.covolume_pos
  rw [covolume_eq_two_pi_mul_neg_eulerChar_add, ENNReal.ofReal_pos] at hpos
  nlinarith [Real.pi_pos]

/-- *The Euler number of the compactified quotient of a cocompact Fuchsian group.* For a
cocompact {lean}`Γ`, $`\chi(X(\Gamma)) = 2 - 2g` for the topological genus $`g` of $`X(\Gamma)`. -/
theorem eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus :
    eulerChar Γ.CompactifiedQuotient = 2 - 2 * RiemannSurface.genus Γ.CompactifiedQuotient := by
  obtain ⟨n, _, P, σ, hmap, hlf, hdisj⟩ := exists_compactConvexPolygon_sidePairing (Γ := Γ)
  have hχ : eulerChar Γ.CompactifiedQuotient = σ.cellEulerChar := by
    rw [eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient,
      σ.eulerChar_orbitRel_quotient_eq_cellEulerChar hmap hlf hdisj]
  rw [RiemannSurface.eulerChar_eq_two_sub_two_mul_genus_iff, hχ]
  exact ⟨σ.cellEulerChar_le_two, σ.even_cellEulerChar⟩

/-- *The signature area formula for a cocompact Fuchsian group.* The covolume of {lean}`Γ` is
$`2\pi \left(2g - 2 + \sum_e \left(1 - 1 / m_e\right)\right)`, where $`g` is the topological genus
of the compactified quotient $`X(\Gamma)` and $`e` runs over the elliptic orbits of {lean}`Γ`, with
stabilizer orders $`m_e`. -/
theorem covolume_eq_two_pi_mul_two_mul_genus_sub_two_add :
    covolume Γ ℍ = ENNReal.ofReal (2 * π * (2 * (RiemannSurface.genus Γ.CompactifiedQuotient : ℝ) -
      2 + ∑ᶠ e ∈ Γ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹))) := by
  rw [covolume_eq_two_pi_mul_neg_eulerChar_add,
    eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus]
  congr 1
  push_cast
  ring

variable (Γ) in
/-- A discrete cocompact subgroup acting freely on $`\mathbb{H}` has covolume $`4\pi (g - 1)`, where
$`g` is the topological genus of its compactified quotient. -/
theorem covolume_eq_four_pi_mul_genus_sub_one [IsCancelSMul Γ ℍ] :
    covolume Γ ℍ = ENNReal.ofReal
      (4 * π * ((RiemannSurface.genus Γ.CompactifiedQuotient : ℝ) - 1)) := by
  have hE : Γ.ellipticOrbits = ∅ := by
    ext q
    induction q using Quotient.inductionOn with
    | h z => simp [mem_freeLocus, IsCancelSMul.stabilizer_eq_bot]
  rw [covolume_eq_two_pi_mul_two_mul_genus_sub_two_add, hE]
  simp only [finsum_mem_empty, add_zero]
  congr 1
  ring

/-- *Multiplicativity of the orbifold Euler characteristic for cocompact groups.* Let {lean}`Γ` be a
cocompact Fuchsian group and $`\Delta \le \Gamma` a subgroup of finite index, so that {lean}`Δ` is
cocompact as well. Then
$`\chi(X(\Delta)) - \sum_e \left(1 - 1 / m_e\right) = [\Gamma : \Delta] \cdot \left(\chi(X(\Gamma)) - \sum_e \left(1 - 1 / m_e\right)\right)`,
each sum running over the elliptic orbits of the respective group with stabilizer orders $`m_e`.
Both sides are $`-1 / 2\pi` times a covolume, and covolume is multiplicative in the index. -/
theorem eulerChar_sub_finsum_mem_ellipticOrbits_eq_index_mul {Δ : Subgroup PSL(2, ℝ)}
    (h : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ] :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    haveI := compactSpace_orbitRel_quotient_of_le h
    (eulerChar Δ.CompactifiedQuotient : ℝ) -
        ∑ᶠ e ∈ Δ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹) =
      (Δ.subgroupOf Γ).index * ((eulerChar Γ.CompactifiedQuotient : ℝ) -
        ∑ᶠ e ∈ Γ.ellipticOrbits, (1 - (cardStabilizerOnOrbit e : ℝ)⁻¹)) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  have := compactSpace_orbitRel_quotient_of_le h
  have hcov := covolume_eq_index_mul_covolume (α := ℍ) (μ := volume) h
  rw [covolume_eq_two_pi_mul_neg_eulerChar_add, covolume_eq_two_pi_mul_neg_eulerChar_add,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcov
  have hΔ := eulerChar_compactifiedQuotient_lt_finsum_mem_ellipticOrbits (Γ := Δ)
  have hΓ := eulerChar_compactifiedQuotient_lt_finsum_mem_ellipticOrbits (Γ := Γ)
  have hπ := Real.pi_pos
  rw [ENNReal.ofReal_eq_ofReal_iff (by nlinarith) (mul_nonneg (Nat.cast_nonneg _) (by nlinarith))]
    at hcov
  apply mul_left_cancel₀ (by positivity : (2 * π) ≠ 0)
  linear_combination -hcov

end Subgroup

open Subgroup Subgroup.CompactifiedQuotient TauCeti.RiemannSurface

namespace TauCeti.Fuchsian

variable {Δ Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]

/-- *The Riemann--Hurwitz formula for cocompact Fuchsian groups.* Let $`\Delta \le \Gamma` be
discrete subgroups of $`\operatorname{PSL}(2, \mathbb{R})` of finite index, with
$`\Gamma \backslash \mathbb{H}` compact. Then
$`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - R`, where $`R` is the ramification
degree of $`X(\Delta) \to X(\Gamma)`. Unlike
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz")}`TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree`,
which uses the branched-cover topology on $`X(\Delta) \to X(\Gamma)`, this deduces the formula from
multiplicativity of hyperbolic covolume together with the expression of $`R` through elliptic
orders. -/
theorem eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree_of_compactSpace
    (h : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ] :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    haveI := compactSpace_orbitRel_quotient_of_le h
    eulerChar Δ.CompactifiedQuotient =
      (Δ.subgroupOf Γ).index * eulerChar Γ.CompactifiedQuotient -
        ramificationDegree (compactifiedQuotientMap h) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  have := compactSpace_orbitRel_quotient_of_le h
  have := CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Γ)
  have := CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Δ)
  have hR := ramificationDegree_eq_index_mul_cusps_add_elliptic_sub h isCofinite_of_compactSpace
  have hχ := eulerChar_sub_finsum_mem_ellipticOrbits_eq_index_mul h
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty] at hR
  have : (eulerChar Δ.CompactifiedQuotient : ℝ) =
      (Δ.subgroupOf Γ).index * eulerChar Γ.CompactifiedQuotient -
        ramificationDegree (compactifiedQuotientMap h) := by
    rw [hR]
    linear_combination hχ
  exact_mod_cast this

end TauCeti.Fuchsian
