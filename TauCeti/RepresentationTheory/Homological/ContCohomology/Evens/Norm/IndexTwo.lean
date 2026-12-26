/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.IndexTwoNorm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.TensorInduction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Evens norm at index two in degree one

For a compact open subgroup $`U` of index two in a locally compact group $`G`, the general Evens
norm {name}`OpenSubgroup.evensNorm`, a map
$`H^1(U, \mathbb{F}_2) \to H^{2 \cdot 1}(G, \mathbb{F}_2)` defined through the diagonal tensor in
the tensor-induced resolution, agrees with the explicit index-two norm
{name}`TauCeti.ContCohomology.evensNormIndexTwo`, a map
$`H^1(U, \mathbb{F}_2) \to H^2(G, \mathbb{F}_2)` defined as the class of the
two-point graph cocycle
```
ν_α (γ, η) = b₁ γ · b_s η                     if γ ∈ U,
ν_α (γ, η) = b₁ γ · b₁ η + b₁ η · b_s η       otherwise.
```
So the graph cocycle, and with it the identities of the index-two norm (restriction to $`U`,
polarization, the norm of a restricted class, the $`D_{16}` pullback), describe the multiplicative
transfer itself rather than an ad hoc formula. Both statements hold up to the degree transport
{name}`TauCeti.ContinuousCohomology.degreeCast` between $`2` and $`|G/U| \cdot 1`.

The computation on representatives is
{name}`TauCeti.ContCohomology.smoothTensorInducedDiagonalClass_eq_graphClass`, for the transversal
$`\{1, s\}`; the general norm may be computed with that transversal by
{name (full := OpenSubgroup.evensNorm_cochainClass)}`evensNorm_cochainClass`, and the class of a
continuous homomorphism is the class of its homogeneous cochain by
{name}`TauCeti.ContCohomology.homClass_eq_cochainClass`.

## Main results

* {forward}`OpenSubgroup.evensNorm_eq_graphClass`: the Evens norm of the class of a continuous
  homomorphism $`\alpha : U \to \mathbb{F}_2` is its graph class.
* {forward}`OpenSubgroup.evensNormIndexTwo_eq`: the index-two norm is the Evens norm on all of
  $`H^1(U, \mathbb{F}_2)`.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_,
  Trans. Amer. Math. Soc. *108* (1963), Sections 2–5.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313, Lemma 2.4, for the index-two graph normalization.
-/

public section

namespace OpenSubgroup

open TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : OpenSubgroup G) [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]

/-- *The Evens norm of a character at index two is its graph class:* for {lean}`U` of index two and
a continuous homomorphism $`\alpha : U \to \mathbb{F}_2`, the norm $`N_U^G` of the class of
{lean}`α` is the class of the two-point graph cocycle of {lean}`α`, up to the transport of degrees
from $`2` to {lean}`Fintype.card (G ⧸ U.toSubgroup) * 1`. The finite index of {lean}`U` and the
local compactness of {lean}`G`, which {name}`graphClass` requires, are derived from the finite
quotient and the compact open subgroup. -/
theorem evensNorm_eq_graphClass (hU : U.toSubgroup.index = 2)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    letI : LocallyCompactSpace G :=
      (isCompact_iff_compactSpace.2
        ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
        (U.isOpen'.mem_nhds U.one_mem)
    U.evensNorm (homClass U.toSubgroup α hα) =
      (ContinuousCohomology.degreeCast (trivialF2 G)
        (by rw [mul_one, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hU] :
          2 = Fintype.card (G ⧸ U.toSubgroup) * 1)).hom
        (graphClass U hU α hα) := by
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2
      ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
      (U.isOpen'.mem_nhds U.one_mem)
  obtain ⟨s, hs, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hU
  rw [homClass_eq_cochainClass, evensNorm_cochainClass U
    ⟨Set.range (U.toSubgroup.indexTwoTransversal s),
      Subgroup.isComplement_range_left (Subgroup.indexTwoTransversal_mk hU hs)⟩,
    tensorNormCocycleClass_def,
    smoothTensorInducedDiagonalClass_eq_graphClass U hU s hs α hα _ _ _ _
      ((trivialF2 U.toSubgroup).cochainToGradedResolution_apply 1 _)]
  -- The comparison writes its degree transport as an `eqToHom` and the statement as
  -- `degreeCast`; generalizing the target degree makes both transports along `2 = 2`.
  generalize_proofs h₁ h₂
  revert h₁ h₂
  generalize Fintype.card (G ⧸ U.toSubgroup) * 1 = k
  rintro - rfl
  simp

/-- *The index-two Evens norm is the Evens norm:* for {lean}`U` of index two, the explicit index-two
norm {name}`TauCeti.ContCohomology.evensNormIndexTwo` applied to {lean}`U` and {lean}`hU`, defined
by the graph cocycle, is the general Evens norm $`N_U^G` on $`H^1(U, \mathbb{F}_2)`, up to the
transport of degrees from {lean}`Fintype.card (G ⧸ U.toSubgroup) * 1` to $`2`. As in
{name}`evensNorm_eq_graphClass`, finite index and local compactness are derived from the other
assumptions. -/
theorem evensNormIndexTwo_eq (hU : U.toSubgroup.index = 2)
    (x : continuousCohomology 1 (trivialF2 U.toSubgroup)) :
    letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    letI : LocallyCompactSpace G :=
      (isCompact_iff_compactSpace.2
        ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
        (U.isOpen'.mem_nhds U.one_mem)
    evensNormIndexTwo U hU x =
      (ContinuousCohomology.degreeCast (trivialF2 G)
        (by rw [mul_one, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hU] :
          Fintype.card (G ⧸ U.toSubgroup) * 1 = 2)).hom
        (U.evensNorm x) := by
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2
      ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
      (U.isOpen'.mem_nhds U.one_mem)
  obtain ⟨α, hα, rfl⟩ := homClass_surjective U.toSubgroup x
  rw [evensNormIndexTwo_homClass, evensNorm_eq_graphClass U hU, ← CategoryTheory.comp_apply]
  simp

end OpenSubgroup
