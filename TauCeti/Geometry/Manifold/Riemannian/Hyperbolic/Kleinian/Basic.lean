/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.ProperAction
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.FixedPoint
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Kleinian groups and torsion-free Kleinian groups

A _Kleinian group_ is a discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})`. Through the
Möbius action on hyperbolic three-space $`\mathbb{H}^3` = {lean}`TauCeti.UpperHalfSpace ℂ`, which is
proper, a subgroup of $`\operatorname{PSL}(2, \mathbb{C})` is discrete exactly when it acts properly
discontinuously on $`\mathbb{H}^3`
({forward}`TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`, and
{name}`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology` in general).

A subgroup $`\Gamma` is a _torsion-free Kleinian group_ ({forward}`Subgroup.IsTorsionFreeKleinian`)
when it acts on $`\mathbb{H}^3` properly discontinuously and freely; the quotient
$`\Gamma \backslash \mathbb{H}^3` is then a hyperbolic three-manifold. This is equivalent to
$`\Gamma` being discrete and torsion free
({forward}`Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`): the
stabilizers of a properly discontinuous action are finite, so freeness follows from
torsion-freeness, and conversely an element of finite order of $`\operatorname{PSL}(2, \mathbb{C})`
fixes a point of $`\mathbb{H}^3`
({name}`TauCeti.UpperHalfSpace.exists_smul_eq_self_of_isOfFinOrder`), so freeness forces
torsion-freeness. The property passes to subgroups and is invariant under conjugation.

## Main definitions

* {forward}`Subgroup.IsTorsionFreeKleinian`: a subgroup of $`\operatorname{PSL}(2, \mathbb{C})`
  acting properly discontinuously and freely on $`\mathbb{H}^3`.

## Main results

* {forward}`TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`: a discrete subgroup of
  $`\operatorname{PSL}(2, \mathbb{C})` acts properly discontinuously on $`\mathbb{H}^3`.
* {forward}`TauCeti.UpperHalfSpace.countable_of_discrete`: a discrete subgroup of
  $`\operatorname{PSL}(2, \mathbb{C})` is countable.
* {forward}`Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`: a subgroup of
  $`\operatorname{PSL}(2, \mathbb{C})` is a torsion-free Kleinian group iff it is discrete and
  torsion free.
* {forward}`Subgroup.IsTorsionFreeKleinian.of_le`,
  {forward}`Subgroup.isTorsionFreeKleinian_conjAct_smul_iff`: torsion-free Kleinian groups are
  closed under subgroups and conjugation.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups Acting on Hyperbolic Space_, Springer (1998),
  Chapter 2, §1 (discrete subgroups of $`\operatorname{PSL}(2, \mathbb{C})` act properly
  discontinuously on $`\mathbb{H}^3`) and §2.
* A. F. Beardon, _The Geometry of Discrete Groups_, Springer GTM 91 (1983), §5.3.
* C. Maclachlan, A. W. Reid, _The Arithmetic of Hyperbolic 3-Manifolds_, Springer GTM 219
  (2003), §1.2 (Kleinian groups, and torsion-free Kleinian groups as fundamental groups of
  hyperbolic three-manifolds).
-/

public section

open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfSpace

/-- *Kleinian groups act properly discontinuously.* A discrete subgroup of
$`\operatorname{PSL}(2, \mathbb{C})` acts properly discontinuously on $`\mathbb{H}^3`, since the
action of $`\operatorname{PSL}(2, \mathbb{C})` is proper. -/
instance properlyDiscontinuousSMul_of_discrete (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ) :=
  (Γ.properlyDiscontinuousSMul_iff_discreteTopology).2 ‹_›

/-- A discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` is countable, since it acts properly
discontinuously on the σ-compact space $`\mathbb{H}^3`. -/
instance countable_of_discrete (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ] : Countable Γ :=
  countable_of_properlyDiscontinuousSMul Γ (T := UpperHalfSpace ℂ)

end TauCeti.UpperHalfSpace

namespace Subgroup

open TauCeti TauCeti.UpperHalfSpace

/-- A subgroup {lean}`Γ` of $`\operatorname{PSL}(2, \mathbb{C})` is a *torsion-free Kleinian group*
when it acts on hyperbolic three-space $`\mathbb{H}^3` properly discontinuously and freely, so that
$`\Gamma \backslash \mathbb{H}^3` is a hyperbolic three-manifold. Equivalently, {lean}`Γ` is
discrete and torsion free
({forward}`Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree`). -/
structure IsTorsionFreeKleinian (Γ : Subgroup PSL(2, ℂ)) : Prop where
  /-- {lean}`Γ` acts properly discontinuously on $`\mathbb{H}^3`. -/
  properlyDiscontinuousSMul : ProperlyDiscontinuousSMul Γ (UpperHalfSpace ℂ)
  /-- {lean}`Γ` acts freely on $`\mathbb{H}^3`: every stabilizer is trivial. -/
  stabilizer_eq_bot (p : UpperHalfSpace ℂ) : MulAction.stabilizer Γ p = ⊥

variable {Γ Δ : Subgroup PSL(2, ℂ)}

/-- A torsion-free Kleinian group is discrete. -/
theorem IsTorsionFreeKleinian.discreteTopology (hΓ : Γ.IsTorsionFreeKleinian) :
    DiscreteTopology Γ :=
  have := hΓ.properlyDiscontinuousSMul
  (Γ.properlyDiscontinuousSMul_iff_discreteTopology).1 this

/-- A torsion-free Kleinian group is torsion free: an element of finite order fixes a point of
$`\mathbb{H}^3`, so it lies in a stabilizer, which is trivial. -/
theorem IsTorsionFreeKleinian.isMulTorsionFree (hΓ : Γ.IsTorsionFreeKleinian) :
    IsMulTorsionFree Γ := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.2 fun g hg hfin ↦ hg ?_
  obtain ⟨p, hp⟩ := exists_smul_eq_self_of_isOfFinOrder (Submonoid.isOfFinOrder_coe.2 hfin)
  have hmem : g ∈ MulAction.stabilizer Γ p := by
    rwa [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  rwa [hΓ.stabilizer_eq_bot p, mem_bot] at hmem

/-- *Torsion-free Kleinian groups are the discrete torsion-free subgroups of
$`\operatorname{PSL}(2, \mathbb{C})`.* A discrete subgroup acts properly discontinuously, so its
stabilizers are finite, hence trivial when it is torsion free; conversely the action of a
torsion-free Kleinian group is properly discontinuous, hence the group is discrete, and free, hence
the group is torsion free. -/
theorem isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree :
    Γ.IsTorsionFreeKleinian ↔ DiscreteTopology Γ ∧ IsMulTorsionFree Γ := by
  refine ⟨fun hΓ ↦ ⟨hΓ.discreteTopology, hΓ.isMulTorsionFree⟩, fun ⟨_, _⟩ ↦ ⟨inferInstance, ?_⟩⟩
  intro p
  rw [eq_bot_iff]
  intro g hg
  have hfin : IsOfFinOrder g :=
    Submonoid.isOfFinOrder_coe.2 (isOfFinOrder_of_finite (⟨g, hg⟩ : MulAction.stabilizer Γ p))
  exact mem_bot.2 hfin.eq_one'

/-- *Torsion-free Kleinian groups are closed under subgroups.* -/
theorem IsTorsionFreeKleinian.of_le (hΓ : Γ.IsTorsionFreeKleinian) (h : Δ ≤ Γ) :
    Δ.IsTorsionFreeKleinian := by
  have := hΓ.discreteTopology
  have := hΓ.isMulTorsionFree
  exact isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2
    ⟨.of_subset (s := (Γ : Set PSL(2, ℂ))) ‹_› h,
      (inclusion_injective h).isMulTorsionFree (inclusion h)⟩

/-- *Torsion-free Kleinian groups are closed under conjugation*: a conjugate $`g \Gamma g^{-1}` of a
subgroup $`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` is a torsion-free Kleinian group exactly
when {lean}`Γ` is. -/
@[simp]
theorem isTorsionFreeKleinian_conjAct_smul_iff (g : PSL(2, ℂ)) :
    (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsTorsionFreeKleinian ↔
      Γ.IsTorsionFreeKleinian := by
  suffices h : ∀ (Γ : Subgroup PSL(2, ℂ)) (g : PSL(2, ℂ)), Γ.IsTorsionFreeKleinian →
      (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsTorsionFreeKleinian by
    refine ⟨fun hΓ ↦ ?_, h Γ g⟩
    simpa [smul_smul, ← map_mul] using h _ g⁻¹ hΓ
  intro Γ g hΓ
  have := hΓ.discreteTopology
  have := hΓ.isMulTorsionFree
  exact isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2 ⟨inferInstance,
    (equivSMul (ConjAct.toConjAct g) Γ).symm.injective.isMulTorsionFree
      (equivSMul (ConjAct.toConjAct g) Γ).symm.toMonoidHom⟩

end Subgroup
