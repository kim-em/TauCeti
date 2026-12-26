/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2` of a free pro-$`p` group vanishes

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a type
$`X`. It is projective ({name}`TauCeti.isProjective_of_hasPGroupSolutions` at
{name}`TauCeti.hasPGroupSolutions_freeProP`), so every extension $`1 \to M \to E \to F \to 1` of
topological groups with profinite total group $`E` and pro-$`p` kernel $`M` splits by a continuous
homomorphic section ({name}`GroupExtension.exists_splitting_continuous_of_isProjective`).

Read through the classification of profinite extensions by continuous $`H^2`, this is the vanishing
of the second continuous cohomology of a free pro-$`p` group with coefficients in any profinite
pro-$`p` abelian $`F`-module $`M`: every class of the explicit $`H^2(F, M)` is the class of a
profinite extension of $`F` by $`M`, and the class of a split extension is zero. That vanishing is
{name}`TauCeti.IsProjective.subsingleton_H2` applied to the projectivity of $`F`, and this file
records its consequences in the forms the free pro-$`p` theory consumes: for a $`p`-primary torsion
module written additively ({forward}`TauCeti.freeProP.subsingleton_H2_of_isAddPGroup`), in
particular for $`\mathbb{F}_p` with any continuous action
({forward}`TauCeti.freeProP.subsingleton_H2_zmod`), and, transported through the degree-two
comparison with Mathlib's {name}`continuousCohomology`, for a finite discrete $`p`-primary
$`F`-module ({forward}`TauCeti.freeProP.subsingleton_continuousCohomology_two`, with the additive
form {forward}`TauCeti.freeProP.subsingleton_continuousCohomology_two_of_isAddPGroup`).

No finiteness of $`X` is needed: the universal property of
{forward_lean (ns := TauCeti.freeProP)}`freeProP p X` holds for every type, and the argument uses
nothing else about $`F`.

## Main results

* {forward}`TauCeti.freeProP.subsingleton_H2_of_isAddPGroup`: *$`H^2(F, M) = 0`* for $`F` free
  pro-$`p` and $`M` a profinite $`p`-primary torsion abelian $`F`-module written additively, and
  {forward}`TauCeti.freeProP.subsingleton_H2_zmod` for $`\mathbb{F}_p` with any continuous action.
* {forward}`TauCeti.freeProP.subsingleton_continuousCohomology_two`: the same in Mathlib's
  {name}`continuousCohomology`, for a finite discrete $`p`-primary $`F`-module, and
  {forward}`TauCeti.freeProP.subsingleton_continuousCohomology_two_of_isAddPGroup` for such a module
  written additively.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §3.4.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. III, §5.
-/

public section

namespace TauCeti

universe u v

open ContCohomology

variable {p : ℕ} {X : Type u}

namespace freeProP

/-! ### The vanishing of $`H^2` -/

section Additive

variable {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [DistribMulAction (freeProP p X) M]
  [ContinuousSMul (freeProP p X) M]

/-- *$`H^2` of a free pro-{lean}`p` group vanishes, additive form.* For
{forward_lean}`F = freeProP p X` and {lean}`M` a profinite {lean}`p`-primary torsion abelian group,
written additively, with a continuous action of $`F`, the explicit second continuous cohomology
group $`H^2(F, M)` is zero. -/
theorem subsingleton_H2_of_isAddPGroup (hM : IsAddPGroup p M) :
    Subsingleton (H2 (freeProP p X) M) :=
  IsProjective.subsingleton_H2_of_isAddPGroup
    (isProjective_of_hasPGroupSolutions (hasPGroupSolutions_freeProP p X)) (isProP_freeProP p X) hM

/-- *$`H^2(F, \mathbb{F}_p) = 0` for a free pro-{lean}`p` group $`F`*, for every continuous action
of $`F` on $`\mathbb{F}_p`. -/
theorem subsingleton_H2_zmod [NeZero p] [DistribMulAction (freeProP p X) (ZMod p)]
    [ContinuousSMul (freeProP p X) (ZMod p)] : Subsingleton (H2 (freeProP p X) (ZMod p)) :=
  subsingleton_H2_of_isAddPGroup (fun m ↦
    ⟨1, by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩)

end Additive

section Discrete

variable {M : Type u} [CommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
  [MulDistribMulAction (freeProP p X) M] [ContinuousSMul (freeProP p X) M]

/-- *$`H^2` of a free pro-{lean}`p` group vanishes*, in Mathlib's continuous cohomology: for a
finite discrete {lean}`p`-primary abelian group {lean}`M` with a continuous action of
{forward_lean}`F = freeProP p X`, the canonical $`\operatorname{continuousCohomology}(2)` of the
topological representation attached to {lean}`M` is zero. -/
theorem subsingleton_continuousCohomology_two (hM : IsPGroup p M) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ (freeProP p X) (Additive M))) :=
  haveI := (isProjective_of_hasPGroupSolutions (hasPGroupSolutions_freeProP p X)).subsingleton_H2
    (isProP_freeProP p X) hM.isProP
  (explicitH2AddEquivContinuousCohomology (freeProP p X) (Additive M)).toEquiv.symm.subsingleton

end Discrete

/-- *$`H^2` of a free pro-{lean}`p` group vanishes on finite additive coefficients*, in Mathlib's
continuous cohomology: for a finite discrete {lean}`p`-primary torsion abelian group {lean}`M`,
written additively, with a continuous action of {forward_lean}`F = freeProP p X`, the canonical
$`\operatorname{continuousCohomology}(2)` of the topological representation attached to {lean}`M` is
zero. -/
theorem subsingleton_continuousCohomology_two_of_isAddPGroup (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [Finite M] [DistribMulAction (freeProP p X) M]
    [ContinuousSMul (freeProP p X) M] (hM : IsAddPGroup p M) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ (freeProP p X) M)) :=
  haveI := subsingleton_H2_of_isAddPGroup (X := X) hM
  (explicitH2AddEquivContinuousCohomology (freeProP p X) M).toEquiv.symm.subsingleton

end freeProP

end TauCeti
