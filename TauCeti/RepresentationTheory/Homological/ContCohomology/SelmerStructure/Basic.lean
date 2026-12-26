/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer structures and their Selmer groups

Let $`M` be a $`G`-module. A *Selmer structure* on $`M`, relative to a family $`(H i, N i)` of
"local" groups and modules, consists of a localisation map $`H^1(G, M) \to H^1(H i, N i)` for each
index $`i`, given as the pullback along a compatible pair $`(H i \to G, M \to N i)`, together with a
*local condition*: a subgroup of each $`H^1(H i, N i)`. Its *Selmer group* is the subgroup of
$`H^1(G, M)` of classes whose every localisation satisfies the local condition,

```
Sel_𝓕(M) = {c ∈ H¹(G, M) | ∀ i, loc_i c ∈ 𝓕_i}.
```

In the arithmetic application $`G` is the absolute Galois group of a global field $`K`, $`M` is a
discrete $`G_K`-module, the index runs over the places $`v` of $`K`, $`H v = G_{K_v}` maps to $`G_K`
through a choice of embedding of separable closures, and $`N v` is the corresponding module over
$`K_v`. The $`m`-Selmer group and the Shafarevich–Tate group of an elliptic curve
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic`) are the
Selmer groups of two Selmer structures of this kind. Allowing a coefficient map $`M \to N i`, rather
than restricting the action on $`M` itself, is what lets the local module be formed over a separable
closure of the local field. Rubin also requires the local conditions at almost all places to be the
unramified classes; that is a property of a Selmer structure over a global field, not part of the
data here, and none of the statements below use it.

## Main definitions

* {forward}`TauCeti.ContCohomology.SelmerStructure`: localisation data and local conditions.
* {forward}`TauCeti.ContCohomology.SelmerStructure.localization`: the localisation map
  $`H^1(G, M) \to H^1(H i, N i)`.
* {forward}`TauCeti.ContCohomology.SelmerStructure.selmerGroup`: the Selmer group.
* {forward}`TauCeti.ContCohomology.SelmerStructure.compGroupHom`: the same local data on $`M` as a
  module over a group $`G'` through which $`G` acts by a continuous homomorphism $`r` from $`G` to
  $`G'`, such as $`G_{K,S}`.

## Main results

* {forward}`TauCeti.ContCohomology.SelmerStructure.mem_selmerGroup_iff`: a class is Selmer exactly
  when every localisation satisfies the local condition.
* {forward}`TauCeti.ContCohomology.SelmerStructure.selmerGroup_compGroupHom`: the Selmer group over
  $`G'` is the preimage of the Selmer group over $`G` under pullback $`H^1(G', M) \to H^1(G, M)`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.5.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

variable (G : Type*) [Monoid G] [TopologicalSpace G]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {ι : Type*} (H : ι → Type*) [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)]

/-- *A Selmer structure* on the {lean}`G`-module {lean}`M`, relative to the local groups $`H i` and
local modules $`N i`: for each index $`i`, a compatible pair
$`(\operatorname{groupHom}(i), \operatorname{coeffHom}(i))` along which $`H^1(G, M)` is localised to
$`H^1(H i, N i)`, and a local condition subgroup of $`H^1(H i, N i)`. -/
structure SelmerStructure where
  /-- The map from the {lean}`i`th local group to {lean}`G`, such as the inclusion of a
  decomposition group. -/
  groupHom : ∀ i, H i →ₜ* G
  /-- The map from {lean}`M` to the {lean}`i`th local module. -/
  coeffHom : ∀ i, M →+ N i
  continuous_coeffHom : ∀ i, Continuous (coeffHom i)
  coeffHom_smul : ∀ i (h : H i) (x : M), coeffHom i (groupHom i h • x) = h • coeffHom i x
  /-- The local condition at {lean}`i`, a subgroup of $`H^1(H i, N i)`. -/
  localCondition : ∀ i, AddSubgroup (H1 (H i) (N i))

namespace SelmerStructure

variable {G M H N}

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- Selmer structures with the same local groups, coefficient maps and local conditions are
equal. -/
@[ext]
theorem ext {𝓕 𝓖 : SelmerStructure G M H N} (h₁ : 𝓕.groupHom = 𝓖.groupHom)
    (h₂ : 𝓕.coeffHom = 𝓖.coeffHom) (h₃ : 𝓕.localCondition = 𝓖.localCondition) : 𝓕 = 𝓖 := by
  cases 𝓕; cases 𝓖; cases h₁; cases h₂; cases h₃; rfl

variable (𝓕 : SelmerStructure G M H N)

/-- *The localisation map* $`H^1(G, M) \to H^1(H i, N i)` of a Selmer structure: pullback along the
compatible pair $`(\operatorname{groupHom}(i), \operatorname{coeffHom}(i))`. -/
def localization (i : ι) : H1 G M →+ H1 (H i) (N i) :=
  explicitMap1 _ _ _ _ (𝓕.groupHom i) (𝓕.coeffHom i) (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i)

/-- {lean}`𝓕.localization i` is the pullback along {lean}`(𝓕.groupHom i, 𝓕.coeffHom i)`. -/
theorem localization_eq_explicitMap1 (i : ι) :
    𝓕.localization i = explicitMap1 _ _ _ _ (𝓕.groupHom i) (𝓕.coeffHom i)
      (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i) :=
  (rfl)

/-- *The Selmer group* of a Selmer structure: the classes in $`H^1(G, M)` whose localisation at
every index lies in the local condition. -/
def selmerGroup : AddSubgroup (H1 G M) :=
  ⨅ i, (𝓕.localCondition i).comap (𝓕.localization i)

/-- A class is Selmer exactly when its localisation at every index satisfies the local
condition. -/
@[simp]
theorem mem_selmerGroup_iff {c : H1 G M} :
    c ∈ 𝓕.selmerGroup ↔ ∀ i, 𝓕.localization i c ∈ 𝓕.localCondition i := by
  simp only [selmerGroup, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Every localisation of a Selmer class satisfies the corresponding local condition. -/
theorem localization_mem (c : 𝓕.selmerGroup) (i : ι) :
    𝓕.localization i c ∈ 𝓕.localCondition i :=
  (mem_selmerGroup_iff 𝓕).mp c.property i

/-! ### Passing to a group through which the global group acts -/

section CompGroupHom

variable {G' : Type*} [Monoid G'] [TopologicalSpace G'] [DistribMulAction G' M]
  [ContinuousSMul G' M] (r : G →ₜ* G') (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

/-- *A Selmer structure through a homomorphism of the global group.* If {lean}`G` acts on {lean}`M`
through an arbitrary continuous homomorphism {lean}`r : G →ₜ* G'` (not necessarily surjective),
composing the local group homomorphisms of {lean}`𝓕` with {lean}`r` gives a Selmer structure on
{lean}`M` as a {lean}`G'`-module, with the same local modules, coefficient maps and local
conditions. For example, for the restriction $`G_K \to G_{K,S}` from the absolute Galois group of a
number field to the Galois group of its maximal extension unramified outside $`S`, this is the
Selmer structure on $`H^1(G_{K,S}, M)` with the local conditions of {lean}`𝓕`. -/
def compGroupHom : SelmerStructure G' M H N where
  groupHom i := r.comp (𝓕.groupHom i)
  coeffHom := 𝓕.coeffHom
  continuous_coeffHom := 𝓕.continuous_coeffHom
  coeffHom_smul i h x := by
    rw [ContinuousMonoidHom.comp_toFun, hsmul, 𝓕.coeffHom_smul]
  localCondition := 𝓕.localCondition

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- The local group homomorphisms of {lean}`𝓕.compGroupHom r hsmul` are those of {lean}`𝓕` followed
by {lean}`r`. -/
@[simp]
theorem compGroupHom_groupHom (i : ι) :
    (𝓕.compGroupHom r hsmul).groupHom i = r.comp (𝓕.groupHom i) :=
  (rfl)

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- {lean}`𝓕.compGroupHom r hsmul` has the coefficient maps of {lean}`𝓕`. -/
@[simp]
theorem compGroupHom_coeffHom : (𝓕.compGroupHom r hsmul).coeffHom = 𝓕.coeffHom :=
  (rfl)

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- {lean}`𝓕.compGroupHom r hsmul` has the local conditions of {lean}`𝓕`. -/
@[simp]
theorem compGroupHom_localCondition :
    (𝓕.compGroupHom r hsmul).localCondition = 𝓕.localCondition :=
  (rfl)

/-- The localisation maps of {lean}`𝓕.compGroupHom r hsmul` are those of {lean}`𝓕` after pulling
back along {lean}`r` from $`H^1(G', M)` to $`H^1(G, M)`. -/
theorem localization_compGroupHom (i : ι) :
    (𝓕.compGroupHom r hsmul).localization i =
      (𝓕.localization i).comp
        (explicitMap1 G' M G M r (AddMonoidHom.id M) continuous_id hsmul) := by
  rw [localization_eq_explicitMap1, localization_eq_explicitMap1,
    ← explicitMap1_comp G' M G M r (AddMonoidHom.id M) continuous_id hsmul (H i) (N i)
      (𝓕.groupHom i) (𝓕.coeffHom i) (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i)]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl (AddMonoidHom.comp_id _).symm

/-- *The Selmer group through {lean}`r`* is the preimage of the Selmer group of {lean}`𝓕` under the
pullback $`H^1(G', M) \to H^1(G, M)` along {lean}`r`. -/
theorem selmerGroup_compGroupHom :
    (𝓕.compGroupHom r hsmul).selmerGroup =
      𝓕.selmerGroup.comap (explicitMap1 G' M G M r (AddMonoidHom.id M) continuous_id hsmul) := by
  ext c
  simp [localization_compGroupHom]

end CompGroupHom

end SelmerStructure

end TauCeti.ContCohomology
