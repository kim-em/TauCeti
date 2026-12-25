/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# The curve homology of the diagram of $`S^1 \times S^2` in the first homology of $`S^1 \times S^2`

The incidence data {forward_lean}`TauCeti.HeegaardRegionSystem.circleTimesSphere r` records the
genus-one diagram of $`S^1 \times S^2` drawn on the torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` in
{module}`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic`: the circle $`\alpha` is
$`y = 0`, the circle $`\beta` is the graph of $`y = \varepsilon \sin(2\pi x)`, both oriented by
increasing $`x`, and they meet in the two points $`p_0 = (0, 0)` and $`p_1 = (1/2, 0)`. This file
compares its group {forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` of $`1`-cycles
of $`\alpha \cup \beta` modulo boundaries of domains and whole curves with
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0)\rangle` and with
$`H_1(S^1 \times S^2; \mathbb{Z}) \cong \mathbb{Z}`. Unlike for the lens spaces
({name (scope := "TauCeti.LowDimTopology.Heegaard.LensSpace.FirstHomology")}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`),
the comparison map is injective but not onto.

*Cycles of $`\alpha \cup \beta`.* Each of the four arcs of $`\alpha \cup \beta` runs from one
intersection point to the other and lifts to the displacement $`(1/2, 0)` in $`\mathbb{R}^2`. A
$`1`-chain is a cycle exactly when its coefficients on the two arcs leaving $`p_0` and on the two
arcs leaving $`p_1` have the same sum
({name}`TauCeti.HeegaardRegionSystem.mem_arcCycles_circleTimesSphere_iff`, with the diagram in
{module}`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere`), and then its total displacement is
that sum times $`(1, 0)`, its class in $`H_1(T^2) = \mathbb{Z}^2`
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass`). Every cycle of
$`\alpha \cup \beta` is therefore homologous in the torus to a multiple of $`\alpha`
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass_mem_span`). In fact every cycle is
a boundary of a domain plus whole curves, so
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` is trivial
({name}`TauCeti.HeegaardRegionSystem.subsingleton_curveHomology_circleTimesSphere`).

*The comparison.* The class of a cycle descends to a homomorphism
$`\operatorname{CurveHomology} \to \mathbb{Z}^2 / \langle(1, 0), (1, 0)\rangle`
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom`), and, composed
with the Mayer–Vietoris identification of that quotient drawn on the Heegaard torus of
$`S^1 \times S^2` ({name}`TauCeti.circleTimesSphereDiagramQuotientEquiv`), to a homomorphism
$`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})`
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom`). Since
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` is trivial, both are zero
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom_eq_zero`,
{forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_eq_zero`), hence
injective. Neither is onto: the class of the straight loop of direction $`(0, 1)`, dual to
$`\alpha`, generates $`\mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`
({name}`TauCeti.lensQuotientEquiv` for $`p = 0`, $`q = 1`), and it is not the class of any cycle of
$`\alpha \cup \beta` (
{forward (full := TauCeti.HeegaardRegionSystem.mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom)}`mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom`,
{forward}`TauCeti.HeegaardRegionSystem.not_surjective_circleTimesSphereCurveHomologySingularHom`).
So the image of {forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` in the first
homology of the represented manifold can be a proper subgroup.

*The class $`\varepsilon(p_0, p_1)`.* Under these maps the class $`\varepsilon(p_0, p_1)` of the
region system, built from paths in the arcs of $`\alpha \cup \beta`, is the class of the drawn loop
from $`p_0` to $`p_1` along $`\alpha` and back along $`\beta`
({name}`TauCeti.circleTimesSphereLoop`)
({forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom_epsilon`,
{forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_epsilon`); both
vanish. Since $`\varepsilon(x, y)` is the class of a cycle of $`\alpha \cup \beta`, the classes
$`\varepsilon` lose nothing in the smaller group.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass`: the class in
  $`H_1(T^2) = \mathbb{Z}^2` of a cycle of $`\alpha \cup \beta`.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom`: the induced map
  $`\operatorname{CurveHomology} \to \mathbb{Z}^2 / \langle(1, 0), (1, 0)\rangle`.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom`: the induced map
  $`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass_mem_span`: every cycle of
  $`\alpha \cup \beta` is homologous in the torus to a multiple of $`\alpha`.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_injective` and
  {forward}`TauCeti.HeegaardRegionSystem.not_surjective_circleTimesSphereCurveHomologySingularHom`:
  the map to $`H_1(S^1 \times S^2; \mathbb{Z})` is injective and not onto.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_epsilon`: the
  class $`\varepsilon(p_0, p_1)` in the first homology of $`S^1 \times S^2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology of the manifold
  presented by a Heegaard diagram), §2.4 (Definition 2.11 of $`\varepsilon(x, y)`) and §3.1 (the
  genus-one diagram of $`S^1 \times S^2`).
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)

namespace TauCeti

namespace HeegaardRegionSystem

variable {r : Fin 3}

/-! ### The class of a cycle in the torus -/

variable (r) in
/-- *The class of a cycle of $`\alpha \cup \beta` in $`H_1(T^2) = \mathbb{Z}^2`.* In the diagram of
$`S^1 \times S^2` drawn on the torus, the $`\alpha`-arc and the $`\beta`-arc starting at either
intersection point both lift to the displacement $`(1/2, 0)` in $`\mathbb{R}^2`. A cycle whose
$`\alpha`- and $`\beta`-coefficients have totals $`A` and $`B` is a closed loop of total
displacement $`((A + B) / 2, 0)`, its class in $`H_1(T^2) = \mathbb{Z}^2`; by the cycle condition
$`(A + B) / 2` is the sum of the coefficients of the two arcs leaving $`p_0`
({forward}`two_mul_circleTimesSphereArcClass_apply_zero`). -/
def circleTimesSphereArcClass : (circleTimesSphere r).arcCycles →+ (Fin 2 → ℤ) where
  toFun c := ![(c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 0 + (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 0, 0]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' c d := by
    ext i
    fin_cases i
    · simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.zero_eta,
        Matrix.cons_val_zero]
      ring
    · simp

/-- The first coordinate of the class of a cycle is the sum of its coefficients on the two arcs
leaving $`p_0`. -/
@[simp]
theorem circleTimesSphereArcClass_apply_zero (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c 0 =
      (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 0 + (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 0 :=
  (rfl)

/-- The second coordinate of the class of a cycle vanishes: no cycle of $`\alpha \cup \beta` winds
around the second circle factor of the torus. -/
@[simp]
theorem circleTimesSphereArcClass_apply_one (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c 1 = 0 :=
  (rfl)

/-- Twice the first coordinate of the class of a cycle is $`A + B`, for $`A` and $`B` the totals of
its $`\alpha`- and $`\beta`-coefficients: the class is the total displacement of the cycle, each arc
contributing $`1/2`. -/
theorem two_mul_circleTimesSphereArcClass_apply_zero (c : (circleTimesSphere r).arcCycles) :
    2 * circleTimesSphereArcClass r c 0 =
      ∑ j, (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 j + ∑ j, (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 j := by
  have h := mem_arcCycles_circleTimesSphere_iff.mp c.property
  rw [circleTimesSphereArcClass_apply_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  omega

/-- *Boundaries of domains are null-homologous in the torus.* The boundary of every domain of
the diagram of $`S^1 \times S^2` has class zero in $`H_1(T^2)`. -/
theorem circleTimesSphereArcClass_domainBoundary (D : Fin 3 → ℤ) :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).domainBoundary_mem_arcCycles D⟩ = 0 := by
  ext i
  fin_cases i <;> simp

/-- *The class of $`\alpha`.* The cycle running once around $`\alpha` has class $`(1, 0)`. -/
@[simp]
theorem circleTimesSphereArcClass_alpha :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).one_zero_mem_arcCycles⟩ = ![1, 0] := by
  ext i
  fin_cases i <;> simp

/-- *The class of $`\beta`.* The cycle running once around $`\beta` has class $`(1, 0)`, the class
of $`\alpha`: the two attaching circles are isotopic. -/
@[simp]
theorem circleTimesSphereArcClass_beta :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).zero_one_mem_arcCycles⟩ = ![1, 0] := by
  ext i
  fin_cases i <;> simp

/-- *Every cycle of $`\alpha \cup \beta` is homologous in the torus to a multiple of $`\alpha`.* The
class of every cycle lies in $`\langle(1, 0)\rangle = \langle[\alpha], [\beta]\rangle`. -/
theorem circleTimesSphereArcClass_mem_span (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c ∈ Submodule.span ℤ {![1, 0], ![1, 0]} :=
  (mem_span_lens_iff 0 1).mpr (by simp)

/-! ### {name}`CurveHomology` and $`H_1(T^2) / \langle[\alpha], [\beta]\rangle` -/

variable (r) in
/-- *The class map $`\operatorname{CurveHomology} \to H_1(T^2) / \langle[\alpha], [\beta]\rangle`.*
The class of a cycle of $`\alpha \cup \beta` in $`H_1(T^2) = \mathbb{Z}^2`
({name}`circleTimesSphereArcClass`) induces a homomorphism from the curve homology of the diagram of
$`S^1 \times S^2` to
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0), (1, 0)\rangle`. Its
domain is trivial, so it is zero ({forward}`circleTimesSphereCurveHomologyStraightHom_eq_zero`) and
injective ({forward}`circleTimesSphereCurveHomologyStraightHom_injective`), but not onto
({forward}`not_surjective_circleTimesSphereCurveHomologyStraightHom`). -/
def circleTimesSphereCurveHomologyStraightHom :
    (circleTimesSphere r).CurveHomology →+
      (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup :=
  CurveHomology.lift _ ((QuotientAddGroup.mk' _).comp (circleTimesSphereArcClass r)) fun c _ ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (circleTimesSphereArcClass_mem_span c)

/-- The class of a cycle of $`\alpha \cup \beta` is the class of its displacement in
$`\mathbb{Z}^2`. -/
theorem circleTimesSphereCurveHomologyStraightHom_mk (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereCurveHomologyStraightHom r (CurveHomology.mk _ c) =
      QuotientAddGroup.mk (circleTimesSphereArcClass r c) :=
  CurveHomology.lift_mk _ _ _ c

/-- The class map $`\operatorname{CurveHomology} \to H_1(T^2) / \langle[\alpha], [\beta]\rangle` is
zero, since its domain is trivial ({name}`subsingleton_curveHomology_circleTimesSphere`). -/
@[simp]
theorem circleTimesSphereCurveHomologyStraightHom_eq_zero :
    circleTimesSphereCurveHomologyStraightHom r = 0 :=
  Subsingleton.elim _ _

/-- The class map $`\operatorname{CurveHomology} \to H_1(T^2) / \langle[\alpha], [\beta]\rangle` is
injective. -/
theorem circleTimesSphereCurveHomologyStraightHom_injective :
    Function.Injective (circleTimesSphereCurveHomologyStraightHom r) :=
  Function.injective_of_subsingleton _

/-- *The loop dual to $`\alpha` is not a cycle of $`\alpha \cup \beta`.* The class of the straight
loop of direction $`(0, 1)`, which generates
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`,
is not the class of any cycle of $`\alpha \cup \beta`. -/
theorem mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom :
    (QuotientAddGroup.mk ![0, 1] :
        (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup) ∉
      (circleTimesSphereCurveHomologyStraightHom r).range := by
  rintro ⟨ξ, hξ⟩
  have h : (![0, 1] : Fin 2 → ℤ) ∈ Submodule.span ℤ {![1, 0], ![1, 0]} := by
    simpa [QuotientAddGroup.eq_zero_iff] using hξ.symm
  simpa using (mem_span_lens_iff 0 1).mp h

/-- *The image of {name}`CurveHomology` is proper.* The class map
$`\operatorname{CurveHomology} \to H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`
is not onto. -/
theorem not_surjective_circleTimesSphereCurveHomologyStraightHom :
    ¬Function.Surjective (circleTimesSphereCurveHomologyStraightHom r) := fun h ↦
  mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom (h _)

/-- *The class $`\varepsilon(p_0, p_1)` is the class of the drawn loop.* Under the class map, the
class $`\varepsilon(p_0, p_1)` of the region system, built from paths in the arcs of
$`\alpha \cup \beta`, is the class modulo $`\langle[\alpha], [\beta]\rangle` of the loop drawn on
the torus from $`p_0` to $`p_1` along $`\alpha` and back along $`\beta`, for any height {lean}`ε` of
the curve $`\beta`. -/
theorem circleTimesSphereCurveHomologyStraightHom_epsilon (ε : ℝ) :
    circleTimesSphereCurveHomologyStraightHom r
        ((circleTimesSphere r).epsilon (circleTimesSphereGenerator r 0)
          (circleTimesSphereGenerator r 1)) =
      QuotientAddGroup.mk (torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε)))) := by
  rw [torusFirstHomologyEquiv_circleTimesSphereLoop]
  simp

/-! ### {name}`CurveHomology` and $`H_1(S^1 \times S^2)` -/

variable (r) in
/-- *The curve homology of the diagram of $`S^1 \times S^2` in $`H_1(S^1 \times S^2; \mathbb{Z})`.*
The class map $`\operatorname{CurveHomology} \to H_1(T^2) / \langle[\alpha], [\beta]\rangle`
({name}`circleTimesSphereCurveHomologyStraightHom`), followed by the identification of
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle` with the first singular homology of $`S^1 \times S^2`
by the drawing of the torus on the Heegaard torus of $`S^1 \times S^2`, the $`0`-surgery on the
unknot ({name}`TauCeti.circleTimesSphereDiagramQuotientEquiv`). Its domain is trivial, so it is zero
({forward}`circleTimesSphereCurveHomologySingularHom_eq_zero`) and injective
({forward}`circleTimesSphereCurveHomologySingularHom_injective`), but not onto
({forward}`not_surjective_circleTimesSphereCurveHomologySingularHom`). -/
def circleTimesSphereCurveHomologySingularHom :
    (circleTimesSphere r).CurveHomology →+
      ((singularChains ℤ).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 :=
  circleTimesSphereDiagramQuotientEquiv.toAddMonoidHom.comp
    (circleTimesSphereCurveHomologyStraightHom r)

/-- The map $`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})` is the class map
{name}`circleTimesSphereCurveHomologyStraightHom` followed by
{name}`TauCeti.circleTimesSphereDiagramQuotientEquiv`. -/
theorem circleTimesSphereCurveHomologySingularHom_apply (x : (circleTimesSphere r).CurveHomology) :
    circleTimesSphereCurveHomologySingularHom r x =
      circleTimesSphereDiagramQuotientEquiv (circleTimesSphereCurveHomologyStraightHom r x) := by
  rw [circleTimesSphereCurveHomologySingularHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- *The image of a cycle is the image of its lattice class.* The map
$`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})` sends the class of a cycle of
$`\alpha \cup \beta` to the image in $`S^1 \times S^2`, along the drawing of the diagram on its
Heegaard torus, of its lattice class {name}`circleTimesSphereArcClass` in
$`H_1(\mathbb{R}^2 / \mathbb{Z}^2; \mathbb{Z}) = \mathbb{Z}^2`. -/
theorem circleTimesSphereCurveHomologySingularHom_mk (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereCurveHomologySingularHom r (CurveHomology.mk _ c) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm
          (circleTimesSphereArcClass r c)) := by
  rw [circleTimesSphereCurveHomologySingularHom_apply, circleTimesSphereCurveHomologyStraightHom_mk,
    circleTimesSphereDiagramQuotientEquiv_mk]

/-- The map $`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})` is zero, since its
domain is trivial ({name}`subsingleton_curveHomology_circleTimesSphere`). -/
@[simp]
theorem circleTimesSphereCurveHomologySingularHom_eq_zero :
    circleTimesSphereCurveHomologySingularHom r = 0 :=
  Subsingleton.elim _ _

/-- The map $`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})` is injective. -/
theorem circleTimesSphereCurveHomologySingularHom_injective :
    Function.Injective (circleTimesSphereCurveHomologySingularHom r) :=
  Function.injective_of_subsingleton _

/-- *A generator of $`H_1(S^1 \times S^2; \mathbb{Z})` is not in the image of
{name}`CurveHomology`.* The class in $`H_1(S^1 \times S^2; \mathbb{Z})` of the straight loop of
direction $`(0, 1)` drawn on the Heegaard torus, the image of a generator of
$`\mathbb{Z}^2 / \langle(1, 0)\rangle` under {name}`TauCeti.circleTimesSphereDiagramQuotientEquiv`,
is not the image of any class of {name}`CurveHomology`. -/
theorem singularHomologyMap_zero_one_notMem_range_circleTimesSphereCurveHomologySingularHom :
    singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm ![0, 1]) ∉
      (circleTimesSphereCurveHomologySingularHom r).range := by
  rintro ⟨ξ, hξ⟩
  refine mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom (r := r)
    ⟨ξ, circleTimesSphereDiagramQuotientEquiv.injective ?_⟩
  rw [← circleTimesSphereCurveHomologySingularHom_apply, hξ,
    circleTimesSphereDiagramQuotientEquiv_mk]

/-- *The image of {name}`CurveHomology` in $`H_1(S^1 \times S^2; \mathbb{Z})` is proper.* The map
$`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z}) \cong \mathbb{Z}` is not onto:
the curve homology of this diagram, which is trivial, does not exhaust
$`H_1(S^1 \times S^2; \mathbb{Z})`. -/
theorem not_surjective_circleTimesSphereCurveHomologySingularHom :
    ¬Function.Surjective (circleTimesSphereCurveHomologySingularHom r) := fun h ↦
  singularHomologyMap_zero_one_notMem_range_circleTimesSphereCurveHomologySingularHom (h _)

/-- *The class $`\varepsilon(p_0, p_1)` in the first homology of $`S^1 \times S^2`.* Under the map
$`\operatorname{CurveHomology} \to H_1(S^1 \times S^2; \mathbb{Z})`, the class
$`\varepsilon(p_0, p_1)` of the region system is the class in $`S^1 \times S^2` of the loop drawn on
its Heegaard torus from $`p_0` to $`p_1` along $`\alpha` and back along $`\beta`, for any height
{lean}`ε` of the curve $`\beta`. -/
theorem circleTimesSphereCurveHomologySingularHom_epsilon (ε : ℝ) :
    circleTimesSphereCurveHomologySingularHom r
        ((circleTimesSphere r).epsilon (circleTimesSphereGenerator r 0)
          (circleTimesSphereGenerator r 1)) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε))) := by
  rw [circleTimesSphereCurveHomologySingularHom_apply,
    circleTimesSphereCurveHomologyStraightHom_epsilon, circleTimesSphereDiagramQuotientEquiv_mk,
    LinearEquiv.symm_apply_apply]

end HeegaardRegionSystem

end TauCeti
