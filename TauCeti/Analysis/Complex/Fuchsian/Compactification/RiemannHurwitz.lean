/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann--Hurwitz formula for finite-index maps of Fuchsian quotients

For a discrete $`\Delta \le \Gamma` in $`\operatorname{PSL}(2, \mathbb{R})` of finite index with
compactified quotient $`X(\Delta)` compact, $`X(\Gamma)` is also compact and the map
$`X(\Delta) \to X(\Gamma)` is a finite holomorphic map of degree $`[\Gamma : \Delta]` ramified only
over elliptic orbits and cusps of $`\Gamma`. Applying the unconditional topological branched-cover
formula
{name (full := TauCeti.RiemannSurface.FiniteHolomorphicMap.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree)}`FiniteHolomorphicMap.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree`
gives the Riemann--Hurwitz formula for Fuchsian groups in Euler-characteristic form,

$`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - \sum_{\text{interior}} (e - 1) - \sum_{\text{cusps}} (e - 1)`,

where $`e` is the index of the elliptic stabilizer of $`\Delta` in that of $`\Gamma` at an interior
orbit and the index of the boundary stabilizers at a cusp. Euler characteristics are the finite-CW
Euler characteristics {name}`TauCeti.eulerChar`.

## Main results

* {forward}`TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps`: a finite-index map of
  compactified quotients branches only over elliptic orbits and cusps.
* {forward}`TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree`:
  the Riemann--Hurwitz formula $`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - R`,
  with $`R` the ramification degree.
* {forward}`TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_interior_sub_cusps`:
  the same, with $`R` split into elliptic stabilizer indices and cusp stabilizer indices.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §3.1 (the genus of $`X(\Gamma)` from Riemann--Hurwitz).
* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer,
  1981, §17 (the topological Riemann--Hurwitz formula).
-/

public noncomputable section

open MulAction Set UpperHalfPlane
open Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

namespace TauCeti.Fuchsian

variable {Δ Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

variable (h : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ]

/-- *A finite-index map of compactified Fuchsian quotients branches only over elliptic orbits
and cusps.* Over an orbit of points with trivial stabilizer in {lean}`Γ`, every elliptic stabilizer
index is one. -/
theorem branchValues_subset_ellipticOrbits_union_cusps :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    (compactifiedQuotientFiniteHolomorphicMap h).branchValues ⊆
      ofQuotient '' Γ.ellipticOrbits ∪ range ofCusp := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  intro y hy
  obtain ⟨x, rfl, hx⟩ := (FiniteHolomorphicMap.mem_branchValues_iff _ y).mp hy
  rw [coe_compactifiedQuotientFiniteHolomorphicMap] at hx ⊢
  cases x with
  | ofCusp C => exact Or.inr ⟨cuspOrbitMap h C, (compactifiedQuotientMap_ofCusp h C).symm⟩
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex] at hx
      refine Or.inl ⟨Quotient.mk (orbitRel Γ ℍ) z, ?_, ?_⟩
      swap
      · rw [compactifiedQuotientMap_ofQuotient]
        rfl
      rw [quotientMk_mem_ellipticOrbits_iff, mem_freeLocus]
      intro hz
      rw [ellipticRamificationIndex_eq_one_of_stabilizer_eq_bot h z hz] at hx
      exact lt_irrefl 1 hx

variable [hcompact : letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  CompactSpace Δ.CompactifiedQuotient]

include hcompact in
/-- *The Riemann--Hurwitz formula for Fuchsian groups.* Let $`\Delta \le \Gamma` be discrete
subgroups of $`\operatorname{PSL}(2, \mathbb{R})` of finite index, with $`X(\Delta)` compact. Then
$`X(\Gamma)` is compact as well and
$`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - R`, where $`R` is the ramification
degree of $`X(\Delta) \to X(\Gamma)`. -/
theorem eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    haveI := compactSpace_compactifiedQuotient_of_le h
    eulerChar Δ.CompactifiedQuotient =
      (Δ.subgroupOf Γ).index * eulerChar Γ.CompactifiedQuotient -
        ramificationDegree (compactifiedQuotientMap h) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  have := compactSpace_compactifiedQuotient_of_le h
  let f := compactifiedQuotientFiniteHolomorphicMap h
  have hR := f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  rwa [coe_compactifiedQuotientFiniteHolomorphicMap, degree_compactifiedQuotientMap] at hR

include hcompact in
/-- *The Riemann--Hurwitz formula for Fuchsian groups, with explicit ramification.* Under the
hypotheses of
{name}`TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree`,
$`\chi(X(\Delta)) = [\Gamma : \Delta] \cdot \chi(X(\Gamma)) - \sum_q (e_q - 1) - \sum_C (e_C - 1)`.
Here $`q` runs over the orbits of {lean}`Δ` on $`\mathbb{H}`, with $`e_q` the index of the
stabilizer in {lean}`Δ` of a representative in its stabilizer in {lean}`Γ`, and $`C` runs over the
cusp orbits of {lean}`Δ`, with $`e_C` the index of the boundary stabilizers at a representative
cusp. Both sums have finite support, and the formula holds for any choice of representatives. -/
theorem eulerChar_compactifiedQuotient_eq_index_mul_sub_interior_sub_cusps
    (z : orbitRel.Quotient Δ ℍ → ℍ) (hz : ∀ q, Quotient.mk'' (z q) = q)
    (c : Δ.CuspOrbit → Δ.cuspPoints) (hc : ∀ C, Δ.cuspOrbitMk (c C) = C) :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    haveI := compactSpace_compactifiedQuotient_of_le h
    eulerChar Δ.CompactifiedQuotient =
      (Δ.subgroupOf Γ).index * eulerChar Γ.CompactifiedQuotient -
        (∑ᶠ q : orbitRel.Quotient Δ ℍ, (ellipticRamificationIndex h (z q) - 1) : ℕ) -
        (∑ᶠ C : Δ.CuspOrbit,
          ((Δ.subgroupOf Γ).relIndex (stabilizer Γ (c C : OnePoint ℝ)) - 1) : ℕ) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  have := compactSpace_compactifiedQuotient_of_le h
  rw [eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree h,
    ramificationDegree_eq_interior_add_cusps h z hz c hc]
  push_cast
  ring

end TauCeti.Fuchsian

end
