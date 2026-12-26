/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.Cohomology
public import TauCeti.Topology.Algebra.GroupExtension.Splitting
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of the profinite integers split, and $`H^2(\hat{\mathbb{Z}}, M)` vanishes

Let $`1 \to M \to E \to \hat{\mathbb{Z}} \to 1` be an extension of groups whose total group $`E` is
profinite and whose projection is continuous. Choose a preimage $`e \in E` of the generator
{name (full := TauCeti.zHat.gen)}`zHat.gen`. The universal property of $`\hat{\mathbb{Z}}`
({name}`TauCeti.zHat.lift`) extends it to a continuous homomorphism $`\hat{\mathbb{Z}} \to E`, and
this is a section of the projection because both composites agree on the generator. So every such
extension splits by a continuous homomorphic section, which may be prescribed at the generator
({forward}`GroupExtension.exists_splitting_continuous_zHat_apply_gen_eq`). Nothing is assumed of the
kernel: in contrast with the free pro-$`p` groups, $`\hat{\mathbb{Z}}` is free on one generator as a
profinite group, not only as a pro-$`p` group.

Read through the classification of profinite extensions by continuous $`H^2`
({name}`TauCeti.ProfiniteGroupExtension.subsingleton_H2_of_forall_exists_splitting`), this is the
vanishing of the explicit second continuous cohomology $`H^2(\hat{\mathbb{Z}}, M)` for *every*
profinite abelian group $`M` with a continuous action of $`\hat{\mathbb{Z}}`, with no primary or
torsion hypothesis on $`M` ({forward}`TauCeti.zHat.subsingleton_H2`). The finite discrete modules
are among these coefficients; the consequences for Mathlib's continuous cohomology and for the
cohomological dimension of $`\hat{\mathbb{Z}}` are drawn in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension`.

The splitting is adapted from the splitting of extensions of free pro-$`p` groups,
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Free.Extension")}`GroupExtension.exists_splitting_continuous_freeProP_forall_apply_of_eq`
in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Extension`, and the vanishing of
$`H^2` follows the vanishing for projective pro-$`p` groups,
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology")}`TauCeti.IsProjective.subsingleton_H2`
in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology`.

## Main results

* {forward}`GroupExtension.exists_splitting_continuous_zHat_apply_gen_eq`: an extension of
  $`\hat{\mathbb{Z}}` with profinite total group and continuous projection has a continuous
  homomorphic section taking any prescribed preimage of the generator as its value at the generator.
* {forward}`TauCeti.zHat.subsingleton_H2`, {forward}`TauCeti.zHat.subsingleton_H2_additive`:
  *$`H^2(\hat{\mathbb{Z}}, M) = 0`* for every profinite abelian group $`M` with a continuous action
  of $`\hat{\mathbb{Z}}`, written multiplicatively and additively.

## References

* J.-P. Serre, _Local Fields_, Chapter XIII, §1, Proposition 2.
* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Section 7.6.
-/

public section

namespace TauCeti

universe u v

/-! ### Extensions of $`\hat{\mathbb{Z}}` split -/

section Splitting

variable {M : Type*} [Group M] {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] (S : GroupExtension M E zHat.{u})

/-- *Extensions of $`\hat{\mathbb{Z}}` split, with a prescribed value at the generator.* Given an
extension $`1 \to M \to E \to \hat{\mathbb{Z}} \to 1` of groups with profinite total group and
continuous projection, and a preimage {lean}`e` of the generator {name}`zHat.gen`, there is a
continuous homomorphic section sending {name}`zHat.gen` to {lean}`e`: the universal property of
$`\hat{\mathbb{Z}}` extends {lean}`e` to a continuous homomorphism, which is a section because both
composites agree on the generator. -/
theorem _root_.GroupExtension.exists_splitting_continuous_zHat_apply_gen_eq
    (hrh : Continuous S.rightHom) (e : E) (he : S.rightHom e = zHat.gen) :
    ∃ s : S.Splitting, Continuous ⇑s ∧ s zHat.gen = e := by
  have hσ : (⟨S.rightHom, hrh⟩ : E →ₜ* zHat).comp (zHat.lift e) =
      ContinuousMonoidHom.id _ :=
    zHat.hom_ext ((congrArg S.rightHom (zHat.lift_gen e)).trans he)
  obtain ⟨s, hs, hsσ⟩ := S.exists_splitting_continuous_of_comp_eq_id (zHat.lift e)
    (congrArg ContinuousMonoidHom.toMonoidHom hσ)
  exact ⟨s, hs, (hsσ _).trans (zHat.lift_gen e)⟩

end Splitting

/-! ### The vanishing of $`H^2(\hat{\mathbb{Z}}, M)` -/

namespace zHat

open ContCohomology

section Multiplicative

variable {M : Type v} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
  [TotallyDisconnectedSpace M] [MulDistribMulAction zHat.{u} M] [ContinuousSMul zHat.{u} M]

/-- *$`H^2(\hat{\mathbb{Z}}, M)` vanishes*, for {lean}`M` a profinite abelian group, written
multiplicatively, with a continuous action of $`\hat{\mathbb{Z}}`: every class of the explicit
second continuous cohomology group is the class of a profinite extension of $`\hat{\mathbb{Z}}` by
{lean}`M`, and every such extension splits. -/
instance subsingleton_H2 : Subsingleton (H2 zHat.{u} (Additive M)) :=
  ProfiniteGroupExtension.subsingleton_H2_of_forall_exists_splitting fun Y ↦
    have ⟨e, he⟩ := Y.toGroupExtension.rightHom_surjective gen
    have ⟨s, hs, _⟩ :=
      Y.toGroupExtension.exists_splitting_continuous_zHat_apply_gen_eq Y.continuous_rightHom e he
    ⟨s, hs⟩

end Multiplicative

/-- *$`H^2(\hat{\mathbb{Z}}, M)` vanishes, additive form*, for {lean}`M` a profinite abelian group,
written additively, with a continuous action of $`\hat{\mathbb{Z}}`. No torsion hypothesis on
{lean}`M` is needed. -/
instance subsingleton_H2_additive {M : Type v} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [TotallyDisconnectedSpace M]
    [DistribMulAction zHat.{u} M] [ContinuousSMul zHat.{u} M] : Subsingleton (H2 zHat.{u} M) :=
  -- `Additive (Multiplicative M)` is `M` with the same instances, so the multiplicative statement
  -- applies as it stands.
  subsingleton_H2 (M := Multiplicative M)

end zHat

end TauCeti
