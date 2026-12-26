/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import scripts.DocRoles

set_option doc.verso true

/-!
# The partial operator of an operator on a common domain

An unbounded operator on a space $`H` is often given, as in the analysis of Floer trajectories, by a
bounded operator $`A : D \to L H` on a smaller space $`D` together with a bounded injective
inclusion $`\iota : D \to L H`: the asymptotic operator $`J_0 (\partial_t - S)` of a Floer cylinder
is bounded from $`H^1(S^1)` to $`L^2(S^1)`. Such pairs $`(\iota, A)` are the input of the trajectory
operators
{name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain")}`TauCeti.WeakDerivStep.domainTrajectoryOperator`.
The partial linear operator on $`H` with domain $`\operatorname{range}(\iota)`, acting by
$`\iota x \mapsto A x`, is {name}`LinearMap.domainOperator` of the underlying linear maps,
{lean}`fun {R D H : Type} [CommRing R] [AddCommGroup D] [Module R D] [TopologicalSpace D] [AddCommGroup H] [Module R H] [TopologicalSpace H] (ι A : D →L[R] H) (hι : Function.Injective ι) => ι.toLinearMap.domainOperator A.toLinearMap hι`,
whose construction and graph API only use linear maps. This file translates the conditions usually
placed on the pair into the native theory of partial operators, over topological modules. $`A` may
take values in a second space $`K`, as for the weak gradient
{name (scope := "TauCeti.Analysis.Sobolev.W1p.ClosedOperator")}`TauCeti.weakGradientPMap`. The
normed closedness criteria and the characterization of the resolvent set for Banach spaces are in
{module -checked}`TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain`; symmetry and
self-adjointness on an inner product space are in
{module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain`.

* *Graph.* The graph of the partial operator is the range of $`x \mapsto (\iota x, A x)`
  ({name}`LinearMap.graph_domainOperator`), so the operator is closed exactly when that range is
  ({forward}`ContinuousLinearMap.isClosed_domainOperator_iff_isClosed_range`).
* *Cores.* If the partial operator is closed, the image under $`\iota` of a dense submodule $`S` of
  $`D` is a core of it ({forward}`ContinuousLinearMap.hasCore_domainOperator_map`): the operator is
  the closure of its restriction to $`\iota(S)` ({name}`LinearPMap.HasCore`), because
  $`x \mapsto (\iota x, A x)` is continuous and maps $`S` onto the graph of that restriction.
* *Resolvent.* If $`c \cdot \iota - A : D \to H` is invertible, $`c` is a resolvent point with
  resolvent $`\iota \circ (c \cdot \iota - A)^{-1}`
  ({forward}`ContinuousLinearMap.resolvent_domainOperator`), and at a resolvent point the shift
  $`c \cdot \iota - A` is bijective
  ({forward}`ContinuousLinearMap.bijective_smul_sub_of_mem_continuousResolventSet`). If moreover
  $`\iota` is a compact operator, the partial operator has compact resolvent
  ({forward}`ContinuousLinearMap.hasCompactResolvent_domainOperator`). If $`A` is invertible, $`0`
  is a resolvent point
  ({forward}`ContinuousLinearMap.mem_continuousResolventSet_domainOperator_of_isInvertible`).

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Sections III.5.2, III.5.3 (cores of closed
  operators) and III.6.8.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, Section 4 (paths of self-adjoint operators on a fixed domain $`W \subset H`).
-/

public section

noncomputable section

open Function

namespace ContinuousLinearMap

section Closed

variable {R D H K : Type*} [CommRing R] [AddCommGroup D] [Module R D] [TopologicalSpace D]
  [AddCommGroup H] [Module R H] [TopologicalSpace H]
  [AddCommGroup K] [Module R K] [TopologicalSpace K]
  {ι : D →L[R] H} {A : D →L[R] K} {hι : Injective ι}

/-- {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι` is closed exactly when the range
of $`x \mapsto (\iota x, A x)` is closed. -/
theorem isClosed_domainOperator_iff_isClosed_range :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed ↔
      IsClosed (Set.range (ι.prod A)) := by
  rw [LinearPMap.IsClosed, LinearMap.graph_domainOperator, ← coe_prod, LinearMap.coe_range,
    coe_coe]

end Closed

/-! ### Cores -/

section Core

variable {R D H K : Type*} [CommRing R] [TopologicalSpace R] [AddCommGroup D] [Module R D]
  [TopologicalSpace D] [AddCommGroup H] [Module R H] [TopologicalSpace H] [ContinuousAdd H]
  [ContinuousSMul R H] [AddCommGroup K] [Module R K] [TopologicalSpace K] [ContinuousAdd K]
  [ContinuousSMul R K] {ι : D →L[R] H} {A : D →L[R] K} {hι : Injective ι}

/-- *Dense submodules give cores.* If the partial operator
{lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`, with domain
$`\operatorname{range}(\iota)` and acting by $`\iota x \mapsto A x`, is closed, then the image under
{lean}`ι` of a dense submodule {lean}`S` of {lean}`D` is a core of it: the operator is the closure
of its restriction to $`\iota(S)`. -/
theorem hasCore_domainOperator_map
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) {S : Submodule R D}
    (hS : Dense (S : Set D)) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).HasCore (S.map ι.toLinearMap) := by
  refine (hcl.hasCore_iff_graph_subset_closure
    ((LinearMap.domain_domainOperator ι.toLinearMap A.toLinearMap hι).symm ▸
      LinearMap.map_le_range)).2 ?_
  rintro ⟨_, _⟩ hp
  obtain ⟨x, rfl, rfl⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1 hp
  -- `(ι x, A x)` is a limit of the points `(ι y, A y)`, `y ∈ S`, of the graph of the restriction.
  have hx : (ι.prod A) x ∈ closure ((ι.prod A) '' S) :=
    mem_closure_image (ι.prod A).continuous.continuousAt (by rw [hS.closure_eq]; trivial)
  rw [prod_apply] at hx
  refine closure_mono ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  rw [prod_apply]
  have hyT := LinearMap.apply_mem_domain_domainOperator ι.toLinearMap A.toLinearMap hι y
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨ι y, Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hy, hyT⟩⟩, rfl, ?_⟩
  exact (LinearPMap.domRestrict_apply (y := ⟨ι y, hyT⟩) rfl).trans
    (LinearMap.domainOperator_apply_mk _ _ _ y hyT)

end Core

section Resolvent

variable {R D H : Type*} [CommRing R] [AddCommGroup D] [Module R D] [TopologicalSpace D]
  [AddCommGroup H] [Module R H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousConstSMul R H] {ι A : D →L[R] H} {hι : Injective ι} {c : R}

/-- On the domain of {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`, the shift
$`c \cdot I -` {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι` is the shift
$`c \cdot \iota - A` of the pair. -/
theorem smul_sub_domainOperator_apply
    {y : (ι.toLinearMap.domainOperator A.toLinearMap hι).domain} {x : D} (hx : ι x = y) :
    c • (y : H) - ι.toLinearMap.domainOperator A.toLinearMap hι y = (c • ι - A) x := by
  rw [LinearMap.domainOperator_apply _ _ hι hx, ← hx, coe_coe, _root_.sub_apply,
    _root_.smul_apply]

/-- If $`c \cdot \iota - A` is invertible, then $`\iota \circ (c \cdot \iota - A)^{-1}` inverts the
shift $`c \cdot I -` {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`. -/
theorem isResolventAt_domainOperator (h : (c • ι - A).IsInvertible) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).IsResolventAt c
      (ι ∘L (c • ι - A).inverse) := by
  refine LinearPMap.isResolventAt_iff_forall_mem_graph.2 ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩
  · have hx : c • ι ((c • ι - A).inverse y) - A ((c • ι - A).inverse y) = y := by
      simpa using h.self_apply_inverse y
    refine (LinearMap.mem_graph_domainOperator_iff _ _ hι).2
      ⟨(c • ι - A).inverse y, by simp, ?_⟩
    simp only [coe_coe, comp_apply]
    generalize (c • ι - A).inverse y = x at hx ⊢
    rw [← hx, sub_sub_cancel]
  · obtain ⟨x, hx, hAx⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ hι).1 hp
    rw [coe_coe] at hx hAx
    have hshift : c • ι x - A x = (c • ι - A) x := by simp
    rw [← hx, ← hAx, hshift, comp_apply, h.inverse_apply_self]

/-- If $`c \cdot \iota - A` is invertible, then {lean}`c` is a resolvent point of
{lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`. -/
theorem mem_continuousResolventSet_domainOperator (h : (c • ι - A).IsInvertible) :
    c ∈ (ι.toLinearMap.domainOperator A.toLinearMap hι).continuousResolventSet :=
  (isResolventAt_domainOperator h).mem_continuousResolventSet

/-- If {lean}`A` is invertible, then $`0` is a resolvent point of
{lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`.
-/
theorem mem_continuousResolventSet_domainOperator_of_isInvertible (h : A.IsInvertible) :
    0 ∈ (ι.toLinearMap.domainOperator A.toLinearMap hι).continuousResolventSet :=
  mem_continuousResolventSet_domainOperator (by rwa [zero_smul, zero_sub, isInvertible_neg_iff])

/-- If $`c \cdot \iota - A` is invertible, the resolvent of
{lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι` at {lean}`c` is
$`\iota \circ (c \cdot \iota - A)^{-1}`. -/
theorem resolvent_domainOperator (h : (c • ι - A).IsInvertible) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).resolvent c = ι ∘L (c • ι - A).inverse :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_domainOperator h)

/-- The shift $`c \cdot I -` {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι` on its
domain is bijective exactly when the shift $`c \cdot \iota - A : D \to H` is. -/
theorem bijective_smul_sub_domainOperator_iff :
    Bijective (fun y : (ι.toLinearMap.domainOperator A.toLinearMap hι).domain ↦
        c • (y : H) - ι.toLinearMap.domainOperator A.toLinearMap hι y) ↔
      Bijective (c • ι - A) := by
  let e : D ≃ (ι.toLinearMap.domainOperator A.toLinearMap hι).domain :=
    (LinearEquiv.ofInjective (ι : D →ₗ[R] H) hι).toEquiv.trans
      (Equiv.subtypeEquivRight fun y ↦ by rw [LinearMap.domain_domainOperator])
  rw [← e.bijective_comp]
  refine iff_of_eq (congrArg Bijective (funext fun x ↦ ?_))
  exact smul_sub_domainOperator_apply (LinearEquiv.ofInjective_apply (h := hι) _ x).symm

/-- At a resolvent point {lean}`c` of
{lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι`, the shift
$`c \cdot \iota - A : D \to H` is bijective. -/
theorem bijective_smul_sub_of_mem_continuousResolventSet
    (h : c ∈ (ι.toLinearMap.domainOperator A.toLinearMap hι).continuousResolventSet) :
    Bijective (c • ι - A) := by
  obtain ⟨R, hR⟩ := LinearPMap.mem_continuousResolventSet_iff.1 h
  exact bijective_smul_sub_domainOperator_iff.1 hR.smul_sub_bijective

/-- If {lean}`ι` is a compact operator and $`c \cdot \iota - A` is invertible for some {lean}`c`,
then {lean}`LinearMap.domainOperator ι.toLinearMap A.toLinearMap hι` has compact resolvent. -/
theorem hasCompactResolvent_domainOperator (hcpt : IsCompactOperator ι)
    (h : (c • ι - A).IsInvertible) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).HasCompactResolvent :=
  .of_isCompactOperator_resolvent (mem_continuousResolventSet_domainOperator h) <| by
    rw [resolvent_domainOperator h]
    exact hcpt.comp_clm _

end Resolvent

end ContinuousLinearMap
