/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Coinvariants.Basic
public import TauCeti.Topology.Algebra.Module.Compact
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Topology.Algebra.GroupAction.TypeTags
import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import scripts.DocRoles

set_option doc.verso true

/-!
# First cohomology of the profinite integers with profinite and rational coefficients

Let $`M` be a topological abelian group with a continuous action of the profinite integers
{forward_lean (ns := TauCeti.zHat)}`zHat`. Evaluation of continuous $`1`-cocycles at the topological
generator {name (full := TauCeti.zHat.gen)}`zHat.gen` is the additive homomorphism
{name}`TauCeti.zHat.evalGen` from $`H^1(\operatorname{zHat}, M)` to
$`M / (\operatorname{gen} - 1) M`. It is injective whenever $`M` is $`T_1`
({name}`TauCeti.zHat.evalGen_injective`), and it is surjective for discrete torsion $`M`
({name}`TauCeti.zHat.evalGen_surjective`). This file proves surjectivity, and hence

$`H^1(\operatorname{zHat}, M) \simeq_{+} M / (\operatorname{gen} - 1) M`

through {name}`TauCeti.zHat.h1AddEquivCoinvariantsOfSurjective`, for three further classes of
coefficients:

* *profinite coefficients*: $`M` compact and totally disconnected;
* *integral coefficients*: $`M` a finitely generated Hausdorff topological module over a compact
  totally disconnected ring, for instance a finitely generated $`\mathbb{Z}_p`-module with a
  continuous action, which is a compact module by {name}`TauCeti.IsCompactModule.of_finite`;
* *rational coefficients*: $`M` a finite-dimensional Hausdorff topological vector space over a
  locally compact field with an ultrametric norm, for instance a finite-dimensional
  $`\mathbb{Q}_p`-representation of {forward_lean (ns := TauCeti.zHat)}`zHat`.

The action is a continuous ({name}`ContinuousSMul`) action by additive maps; it need not be linear
over the coefficient ring or field.

For profinite $`M`, a continuous $`1`-cocycle $`f` is the same as a continuous homomorphic section
$`g \mapsto (f g, g)` of the semidirect product $`M \rtimes \operatorname{zHat}`, which is a
profinite group. Such a section may be prescribed at {name (full := TauCeti.zHat.gen)}`zHat.gen`
({name}`GroupExtension.exists_splitting_continuous_zHat_apply_gen_eq`), so every $`m \in M` is the
value at {name (full := TauCeti.zHat.gen)}`zHat.gen` of a continuous cocycle
({name}`TauCeti.FactorSet.mem_Z1_of_splitting`). This is the argument of
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Cocycle")}`TauCeti.freeProP.exists_mem_Z1_forall_apply_of_eq`
for free pro-$`p` groups.

For rational coefficients the orbit of $`c \in V` under {forward_lean (ns := TauCeti.zHat)}`zHat` is
compact, hence bounded in coordinates. The elements all of whose translates have coordinates bounded
by the same constant form a compact {forward_lean (ns := TauCeti.zHat)}`zHat`-stable subgroup of
$`V` containing $`c`, because the norm of the field is ultrametric. It is totally disconnected, as
$`V` is, so the profinite case applies to it.

Some hypothesis of this kind is needed. For the trivial action on the circle
$`\mathbb{R} / \mathbb{Z}` or on the real line, $`H^1(\operatorname{zHat}, M)` is the group of
continuous homomorphisms {forward_lean (ns := TauCeti.zHat)}`zHat → M`. Their images are profinite
subgroups of $`M`, hence finite, so evaluation at {name (full := TauCeti.zHat.gen)}`zHat.gen` only
reaches the torsion elements of $`M / (\operatorname{gen} - 1) M = M`.

## Main results

* {forward}`TauCeti.zHat.exists_apply_gen_eq_of_profinite`,
  {forward}`TauCeti.zHat.evalGen_surjective_of_profinite`: profinite coefficients.
* {forward}`TauCeti.zHat.evalGen_surjective_of_moduleFinite`: finitely generated modules over a
  compact totally disconnected ring.
* {forward}`TauCeti.zHat.exists_apply_gen_eq_of_finiteDimensional`,
  {forward}`TauCeti.zHat.evalGen_surjective_of_finiteDimensional`: finite-dimensional vector spaces
  over a locally compact ultrametric field.

## References

* K. Rubin, _Euler Systems_, 1999 draft, Appendix B, Lemma 2.8.
* J.-P. Serre, _Local Fields_, Chapter XIII, §1, Proposition 1, for finite coefficients.
-/

public noncomputable section

namespace TauCeti.zHat

open ContCohomology Topology

universe u v

section Profinite

variable (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [DistribMulAction zHat.{u} M]
  [ContinuousSMul zHat.{u} M]

variable {M} in
/-- *Every element of a profinite continuous {name}`zHat`-module is the value at {name}`zHat.gen` of
a continuous $`1`-cocycle.* -/
theorem exists_apply_gen_eq_of_profinite (m : M) : ∃ f : Z1 zHat.{u} M, f.val gen = m := by
  -- The cocycle is the `M`-component of a continuous homomorphic section of the semidirect
  -- product `M ⋊ zHat` sending `zHat.gen` to `(m, zHat.gen)`. The argument is that of
  -- `TauCeti.freeProP.exists_mem_Z1_forall_apply_of_eq`, with the splitting of extensions of
  -- `zHat` in place of that of extensions of a free pro-`p` group.
  -- The semidirect product is the extension attached to the trivial factor set; it is profinite.
  have _ : IsTopologicalGroup (FactorSet.trivial zHat.{u} (Multiplicative M)).Extension :=
    FactorSet.Extension.isTopologicalGroup FactorSet.continuous_trivial
  obtain ⟨s, hs, hsg⟩ := GroupExtension.exists_splitting_continuous_zHat_apply_gen_eq
    (FactorSet.trivial zHat.{u} (Multiplicative M)).groupExtension
    (by rw [FactorSet.groupExtension_rightHom]; exact FactorSet.continuous_rightHom _)
    ⟨Multiplicative.ofAdd m, gen⟩
    (by rw [FactorSet.groupExtension_rightHom, FactorSet.rightHom_apply])
  exact ⟨⟨_, FactorSet.mem_Z1_of_splitting s hs⟩,
    congrArg (fun z ↦ Multiplicative.toAdd z.left) hsg⟩

/-- *Evaluation at {name}`zHat.gen` is surjective on $`H^1(\operatorname{zHat}, M)`* for every
profinite continuous {name}`zHat`-module {lean}`M`. -/
theorem evalGen_surjective_of_profinite : Function.Surjective (evalGen.{u} M) :=
  evalGen_surjective_of_forall_exists exists_apply_gen_eq_of_profinite.{u}

end Profinite

section ModuleFinite

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [TotallyDisconnectedSpace R]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
  [Module R M] [Module.Finite R M] [ContinuousSMul R M]
  [DistribMulAction zHat.{u} M] [ContinuousSMul zHat.{u} M]

include R in
/-- *Evaluation at {name}`zHat.gen` is surjective on $`H^1(\operatorname{zHat}, M)`* for every
finitely generated Hausdorff topological module {lean}`M` over a compact totally disconnected ring,
for instance a finitely generated $`\mathbb{Z}_p`-module, with a continuous action of {name}`zHat`.
-/
theorem evalGen_surjective_of_moduleFinite : Function.Surjective (evalGen.{u} M) :=
  have hM := IsCompactModule.of_finite (R := R) (M := M)
  have := hM.compactSpace
  have := hM.totallyDisconnectedSpace
  evalGen_surjective_of_profinite M

end ModuleFinite

section FiniteDimensional

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  (V : Type v) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
  [Module K V] [ContinuousSMul K V] [FiniteDimensional K V]
  [DistribMulAction zHat.{u} V] [ContinuousSMul zHat.{u} V]

include K in
/-- Every element {lean}`c` of a finite-dimensional Hausdorff vector space over a locally compact
ultrametric field with a continuous {name}`zHat`-action lies in a compact totally disconnected
{name}`zHat`-stable additive subgroup. -/
private theorem exists_isCompact_addSubgroup (c : V) :
    ∃ N : AddSubgroup V, c ∈ N ∧ (∀ g : zHat.{u}, ∀ x ∈ N, g • x ∈ N) ∧ IsCompact (N : Set V) ∧
      TotallyDisconnectedSpace N := by
  let e : V ≃L[K] (Fin (Module.finrank K V) → K) :=
    (Module.finBasis K V).equivFun.toContinuousLinearEquiv
  have : TotallyDisconnectedSpace V := e.symm.toHomeomorph.totallyDisconnectedSpace
  -- The orbit of `c` is compact, so its coordinates are bounded by some `r > 0`.
  obtain ⟨r₀, hr₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (e.continuous.comp (continuous_id.smul continuous_const) : Continuous fun g : zHat.{u} ↦
      e (g • c)).continuousOn
  have hr : 0 < max r₀ 1 := lt_max_of_lt_right one_pos
  -- `T` is the closed ball of radius `r` in coordinates, an additive subgroup since the norm is
  -- ultrametric, and `N` the elements all of whose translates lie in `T`.
  let T : AddSubgroup V := (IsUltrametricDist.closedBall_openAddSubgroup _ hr).toAddSubgroup.comap
    (e : V →+ (Fin (Module.finrank K V) → K))
  have hT (x : V) : x ∈ T ↔ ‖e x‖ ≤ max r₀ 1 := by
    simp [T, IsUltrametricDist.closedBall_openAddSubgroup]
  let N : AddSubgroup V := ⨅ g : zHat.{u}, T.comap (DistribSMul.toAddMonoidHom V g)
  have hN (x : V) : x ∈ N ↔ ∀ g : zHat.{u}, g • x ∈ T := by
    simp [N, AddSubgroup.mem_iInf]
  refine ⟨N, (hN c).mpr fun g ↦ (hT _).mpr ((hr₀ g trivial).trans (le_max_left _ _)),
    fun g x hx ↦ (hN _).mpr fun g' ↦ by rw [smul_smul]; exact (hN x).mp hx _, ?_, inferInstance⟩
  have hTc : IsCompact (T : Set V) := by
    have : (T : Set V) = e ⁻¹' Metric.closedBall 0 (max r₀ 1) := by
      ext x
      simp [hT]
    rw [this]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hTcl : IsClosed (T : Set V) := hTc.isClosed
  refine hTc.of_isClosed_subset ?_ fun x hx ↦ by simpa using (hN x).mp hx 1
  have : (N : Set V) = ⋂ g : zHat.{u}, (fun x ↦ g • x) ⁻¹' (T : Set V) := by
    ext x
    simp [hN]
  rw [this]
  exact isClosed_iInter fun g ↦ hTcl.preimage (continuous_const_smul g)

include K in
variable {V} in
/-- *Every element of a finite-dimensional Hausdorff vector space over a locally compact ultrametric
field with a continuous {name}`zHat`-action is the value at {name}`zHat.gen` of a continuous
$`1`-cocycle.* The action need not be linear. -/
theorem exists_apply_gen_eq_of_finiteDimensional (c : V) : ∃ f : Z1 zHat.{u} V, f.val gen = c := by
  obtain ⟨N, hcN, hN, hNc, _⟩ := exists_isCompact_addSubgroup.{u} K V c
  let := N.restrictDistribMulAction hN
  have : ContinuousSMul zHat.{u} N := N.restrictDistribMulAction_continuousSMul hN
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  obtain ⟨f, hf⟩ := exists_apply_gen_eq_of_profinite.{u} (⟨c, hcN⟩ : N)
  -- Push the cocycle forward along the equivariant inclusion `N → V`.
  exact ⟨ContCohomology.cocyclesMap1 zHat N zHat V (ContinuousMonoidHom.id _) N.subtype
    continuous_subtypeVal (N.restrictDistribMulAction_coe_smul hN) f,
    (ContCohomology.cocyclesMap1_apply _ _ _ _ _ _ _ _ f gen).trans (congrArg Subtype.val hf)⟩

include K in
/-- *Evaluation at {name}`zHat.gen` is surjective on $`H^1(\operatorname{zHat}, V)`* for every
finite-dimensional Hausdorff vector space {lean}`V` over a locally compact ultrametric field, for
instance a finite-dimensional $`\mathbb{Q}_p`-vector space, with a continuous action of
{name}`zHat`. -/
theorem evalGen_surjective_of_finiteDimensional : Function.Surjective (evalGen.{u} V) :=
  evalGen_surjective_of_forall_exists (exists_apply_gen_eq_of_finiteDimensional.{u} K)

end FiniteDimensional

end TauCeti.zHat
