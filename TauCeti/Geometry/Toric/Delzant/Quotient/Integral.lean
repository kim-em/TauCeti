/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.Betti
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.IntegralHomology
import TauCeti.Geometry.Toric.Delzant.Quotient.Topology
import TauCeti.Topology.Connected.TypeTags
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral homology and cohomology of a Delzant toric manifold

Let $`i` an additive group homomorphism from $`N` to $`V` be an integral lattice and $`(u, c)` the
facet presentation of a Delzant polytope $`\Delta \subseteq V^*`, with Delzant quotient
$`M_{\Delta}` ({name}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u` and $`c`). The torus
$`T = (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts on $`M_{\Delta}` by symplectomorphisms with a
moment map ({name}`TauCeti.Toric.IsDelzant.hamiltonianTorusData_delzantQuotientSymplecticForm`), and
its fixed points, one over each vertex of $`\Delta`, are isolated
({name}`TauCeti.Toric.IsDelzant.isMomentMap_and_isolated_fixedPoints_delzantQuotient`). A generic
component of the moment map is therefore a Morse function all of whose critical points have even
index, and the integral homology and cohomology of a compact Hamiltonian torus manifold with
isolated fixed points are those of a complex with only even cells
({name}`TauCeti.SmoothTwoForm.IsMomentMap.free_singularHomology_int`,
{name}`TauCeti.SmoothTwoForm.IsMomentMap.free_singularCohomology_int` and their companions). This
file specializes these results to $`M_{\Delta}`:

* the integral homology $`H_j(M_{\Delta}; \mathbb{Z})` and the cohomology $`H^j(M_{\Delta}; A)` with
  coefficients in a free abelian group $`A`, such as $`\mathbb{Z}`, are free abelian groups in every
  degree, so $`M_{\Delta}` has no torsion
  ({forward}`TauCeti.Toric.IsDelzant.free_singularHomology_int_delzantQuotient`,
  {forward}`TauCeti.Toric.IsDelzant.free_singularCohomology_int_delzantQuotient`);
* the cohomology with coefficients in a finitely generated abelian group is finitely generated
  ({forward}`TauCeti.Toric.IsDelzant.finite_singularCohomology_int_delzantQuotient`);
* they vanish in odd degrees, the cohomology for every abelian group $`A` of coefficients
  ({forward}`TauCeti.Toric.IsDelzant.isZero_singularHomology_int_delzantQuotient_of_odd`,
  {forward}`TauCeti.Toric.IsDelzant.isZero_singularCohomology_int_delzantQuotient_of_odd`);
* for $`x \in V` on which no edge vector at any vertex of $`\Delta` vanishes, their rank in degree
  $`j` is the number of vertices of $`\Delta` at which twice the number of edges along which
  $`\langle\cdot, x\rangle` decreases is $`j`
  ({forward}`TauCeti.Toric.IsDelzant.finrank_singularHomology_int_delzantQuotient_eq_ncard`,
  {forward}`TauCeti.Toric.IsDelzant.finrank_singularCohomology_int_delzantQuotient_eq_ncard`), the
  count of the Betti numbers of $`M_{\Delta}` in
  {name}`TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_eq_ncard`; so the rank of the integral
  cohomology in each degree is the Betti number over every division ring
  ({forward}`TauCeti.Toric.IsDelzant.finrank_singularCohomology_int_delzantQuotient_eq_bettiNumber`).

The integral coefficients are the integers lifted to the universe of $`M_{\Delta}`. Only the
additive structure of the cohomology is computed here, not its ring structure.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.1, Theorem 3.2
  (the universal coefficient theorem).
-/

public section

open CategoryTheory Limits AlgebraicTopology Module Real Topology
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance delzantQuotientIntegralTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe w

variable {ι : Type w} {N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- The integral (co)homology of a generic component of the moment map of a Delzant toric manifold,
done once: in every degree the integral homology is free and the cohomology with coefficients in a
free abelian group $`A` is free, they vanish in odd degrees for every abelian group $`A`, the
integral ranks are the Betti numbers over every division ring, and the cohomology with coefficients
in a finitely generated abelian group is finitely generated. -/
private theorem free_and_isZero_and_finrank_delzantQuotient :
    (∀ n, Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) ∧
      ∀ (A : Type w) [AddCommGroup A] [Module.Free ℤ A],
        Module.Free ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
          (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n)) ∧
    (∀ n, Odd n → IsZero (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) ∧
      ∀ (A : Type w) [AddCommGroup A],
        IsZero ((TopCat.of (DelzantQuotient i u c)).singularCohomology
          (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n)) ∧
    (∀ (k : Type w) [DivisionRing k] (n : ℕ),
      finrank ℤ (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) =
          bettiNumber k (DelzantQuotient i u c) n ∧
        finrank ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
          (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n) =
          bettiNumber k (DelzantQuotient i u c) n) ∧
    ∀ (A : Type w) [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ),
      Module.Finite ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n) := by
  have := hi.finiteDimensional
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffVAdd_delzantQuotient hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  obtain ⟨h, hσ, hσG, hiso⟩ := hΔ.isMomentMap_and_isolated_fixedPoints_delzantQuotient hi hβ
  replace hσG g := (hσG g).apply
  exact ⟨fun n ↦ ⟨h.free_singularHomology_int hσ hσG hiso n,
      fun A _ _ ↦ h.free_singularCohomology_int hσ hσG hiso A n⟩,
    fun _ hn ↦ ⟨h.isZero_singularHomology_of_odd hσ hσG hiso _ hn,
      fun A _ ↦ h.isZero_singularCohomology_int_of_odd hσ hσG hiso A hn⟩,
    fun k _ n ↦ ⟨h.finrank_singularHomology_int_eq_bettiNumber hσ hσG hiso k n,
      h.finrank_singularCohomology_int_eq_bettiNumber hσ hσG hiso k n⟩,
    fun A _ _ n ↦ h.finite_singularCohomology_int hσ hσG hiso A n⟩

/-- *The integral homology of a Delzant toric manifold is free* in every degree. -/
theorem free_singularHomology_int_delzantQuotient (n : ℕ) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) :=
  ((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).1 n).1

/-- *The cohomology of a Delzant toric manifold is free* in every degree, with coefficients in a
free abelian group {lean}`A`; in particular the integral cohomology is free. -/
theorem free_singularCohomology_int_delzantQuotient (A : Type w) [AddCommGroup A]
    [Module.Free ℤ A] (n : ℕ) :
    Module.Free ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n) :=
  ((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).1 n).2 A

/-- *The cohomology of a Delzant toric manifold is finitely generated* in every degree, with
coefficients in a finitely generated abelian group {lean}`A`; in particular the integral cohomology
is finitely generated. -/
theorem finite_singularCohomology_int_delzantQuotient (A : Type w) [AddCommGroup A]
    [Module.Finite ℤ A] (n : ℕ) :
    Module.Finite ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n) :=
  (hΔ.free_and_isZero_and_finrank_delzantQuotient hi).2.2.2 A n

/-- *The odd integral homology of a Delzant toric manifold vanishes.* -/
theorem isZero_singularHomology_int_delzantQuotient_of_odd {n : ℕ} (hn : Odd n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) :=
  ((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).2.1 n hn).1

/-- *The odd cohomology of a Delzant toric manifold vanishes*, with coefficients in every abelian
group {lean}`A`. -/
theorem isZero_singularCohomology_int_delzantQuotient_of_odd (A : Type w) [AddCommGroup A] {n : ℕ}
    (hn : Odd n) :
    IsZero ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ A) n) :=
  ((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).2.1 n hn).2 A

/-- *The ranks of the integral homology of a Delzant toric manifold.* For $`x \in V` on which no
edge vector at any vertex of $`\Delta` vanishes, the rank of $`H_j(M_{\Delta}; \mathbb{Z})` is the
number of vertices of $`\Delta` at which twice the number of edges along which
$`\langle\cdot, x\rangle` decreases is {lean}`j`. -/
theorem finrank_singularHomology_int_delzantQuotient_eq_ncard {x : V}
    (hx : ∀ v (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) e,
      (hΔ.isSmoothVertex v hv).edgeBasis hi e x ≠ 0) (j : ℕ) :
    finrank ℤ (((singularHomologyFunctor (ModuleCat.{w} ℤ) j).obj
        (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) =
      {v | ∃ hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ,
        2 * {e | (hΔ.isSmoothVertex v hv).edgeBasis hi e x < 0}.ncard = j}.ncard := by
  rw [((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).2.2.1 (ULift.{w} ℚ) j).1,
    hΔ.bettiNumber_delzantQuotient_eq_ncard hi _ hx]

/-- *The integral cohomology ranks of a Delzant toric manifold are its Betti numbers.* The rank of
$`H^j(M_{\Delta}; \mathbb{Z})` is the Betti number $`b_j(M_{\Delta})` over every division ring
{lean}`k`. -/
theorem finrank_singularCohomology_int_delzantQuotient_eq_bettiNumber (k : Type w) [DivisionRing k]
    (j : ℕ) :
    finrank ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) j) =
      bettiNumber k (DelzantQuotient i u c) j :=
  ((hΔ.free_and_isZero_and_finrank_delzantQuotient hi).2.2.1 k j).2

/-- *The ranks of the integral cohomology of a Delzant toric manifold.* For $`x \in V` on which no
edge vector at any vertex of $`\Delta` vanishes, the rank of $`H^j(M_{\Delta}; \mathbb{Z})` is the
number of vertices of $`\Delta` at which twice the number of edges along which
$`\langle\cdot, x\rangle` decreases is {lean}`j`. -/
theorem finrank_singularCohomology_int_delzantQuotient_eq_ncard {x : V}
    (hx : ∀ v (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) e,
      (hΔ.isSmoothVertex v hv).edgeBasis hi e x ≠ 0) (j : ℕ) :
    finrank ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) j) =
      {v | ∃ hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ,
        2 * {e | (hΔ.isSmoothVertex v hv).edgeBasis hi e x < 0}.ncard = j}.ncard := by
  rw [hΔ.finrank_singularCohomology_int_delzantQuotient_eq_bettiNumber hi (ULift.{w} ℚ) j,
    hΔ.bettiNumber_delzantQuotient_eq_ncard hi _ hx]

end IsDelzant

end TauCeti.Toric
