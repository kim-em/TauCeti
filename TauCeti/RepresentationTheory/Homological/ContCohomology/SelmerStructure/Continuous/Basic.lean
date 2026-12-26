/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SelmerData.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer structures with compact and rational coefficients

The discrete Selmer structures of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic")}`TauCeti.ContCohomology.SelmerStructure`
localise the explicit $`H^1` of a discrete module. For a compact lattice $`T`, a rational
representation $`V = T \otimes \mathbb{Q}_p` or any other topological representation
$`X \colon \operatorname{TopRep}(R, G)` over a topological ring $`R`, the same diagram is formed
with Mathlib's continuous cohomology $`\operatorname{continuousCohomology}(1, X)`, an $`R`-module.
Fix local groups $`H(i)` with continuous homomorphisms $`\varphi(i) \colon H(i) \to G`
(in the arithmetic application, decomposition groups $`G_{K_v} \to G_{K,\Sigma}`).
A Selmer structure on $`X` consists of a local coefficient morphism
$`\operatorname{res}(\varphi(i), X) \longrightarrow Y(i)` and an
$`R`-submodule of $`H^1(H i, Y i)` for each $`i`. Its localisation maps are the maps
$`\operatorname{resMap}(\varphi(i))` of these compatible pairs, and it gives Selmer data over $`R`
({name}`TauCeti.SelmerData`), whose operations (relaxed and strict conditions, the kernel
description) then apply.

The local groups are a parameter rather than a field, so that Selmer structures on different
coefficients over the same places can be compared. A coefficient morphism
$`a : X \longrightarrow X'` together with local morphisms $`b i : Y i \longrightarrow Y' i` making
the coefficient squares commute commutes with the localisation maps
({forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.localization_comp_coeffMap`). So $`a`
carries Selmer classes into Selmer classes for the pushed-forward local conditions, and the
pulled-back local conditions cut out the preimage of the Selmer module. For $`T \to V \to A = V/T`
this is the propagation of a local condition on $`V` to $`T` (preimage) and to $`A` (image). The
comparison of the discrete quotient $`A` with the discrete interface is
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Continuous.Discrete`.

## Main definitions

* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure`: local coefficient morphisms and local
  conditions for a topological representation.
* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.localization`: the $`R`-linear
  localisation map $`H^1(G, X) \to H^1(H i, Y i)`.
* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.toSelmerData`: the Selmer data over
  $`R`.
* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.withLocalConditions`: replace the local
  conditions.

## Main results

* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.mem_selmerModule_toSelmerData_iff`: a
  class is Selmer exactly when every localisation satisfies the local condition.
* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.localization_comp_coeffMap`:
  localisation commutes with change of coefficients.
* {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.map_selmerModule_le`,
  {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.selmerModule_eq_comap`,
  {forward}`TauCeti.ContinuousCohomology.TopSelmerStructure.selmerModule_withLocalConditions_comap`:
  Selmer classes map to Selmer classes, and pulled-back conditions give the preimage of the Selmer
  module.

## References

* B. Mazur and K. Rubin, _Kolyvagin systems_, Mem. Amer. Math. Soc. 168 (2004), arXiv v1,
  Definition 1.1 and Definition 2.1.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.1 and I.5.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe u v w

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type*} {H : ι → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)]

variable (φ : ∀ i, H i →ₜ* G) (X : TopRep.{max v w} R G) (Y : ∀ i, TopRep.{max v w} R (H i))

/-- *A Selmer structure on a topological representation* {lean}`X` of {lean}`G`, over the local
groups $`\varphi(i)` from $`H(i)` to $`G` (continuous monoid homomorphisms): a local coefficient
morphism $`\operatorname{res}(\varphi(i), X) \longrightarrow Y(i)` along which $`H^1(G, X)` is
localised to $`H^1(H i, Y i)`, and a local condition, an {lean}`R`-submodule of $`H^1(H i, Y i)`,
for each index $`i`. -/
@[ext]
structure TopSelmerStructure where
  /-- The local coefficient morphism $`\operatorname{res}(\varphi(i), X) \longrightarrow Y(i)`. -/
  coeffHom : ∀ i, TopRep.res (φ i : H i →* G) X ⟶ Y i
  /-- The local condition at {lean}`i`, an {lean}`R`-submodule of $`H^1(H i, Y i)`. -/
  localCondition : ∀ i, Submodule R (continuousCohomology 1 (Y i))

namespace TopSelmerStructure

variable {φ X Y} (𝓕 : TopSelmerStructure φ X Y)

/-- *The localisation map* $`H^1(G, X) \to H^1(H i, Y i)` of a Selmer structure: the map on
continuous cohomology of the compatible pair {lean}`(φ i, 𝓕.coeffHom i)`. -/
def localization (i : ι) : continuousCohomology 1 X →ₗ[R] continuousCohomology 1 (Y i) :=
  (resMap (φ i) (𝓕.coeffHom i) 1).hom.toLinearMap

/-- {lean}`𝓕.localization i` is the linear map underlying the map of the compatible pair
{lean}`(φ i, 𝓕.coeffHom i)`. -/
theorem localization_def (i : ι) :
    𝓕.localization i = (resMap (φ i) (𝓕.coeffHom i) 1).hom.toLinearMap :=
  (rfl)

/-- {lean}`𝓕.localization i` is the map of the compatible pair {lean}`(φ i, 𝓕.coeffHom i)`. -/
theorem localization_apply (i : ι) (c : continuousCohomology 1 X) :
    𝓕.localization i c = resMap (φ i) (𝓕.coeffHom i) 1 c :=
  (rfl)

/-- *The Selmer data over {lean}`R` of a Selmer structure*: its localisation maps and local
conditions. -/
def toSelmerData : SelmerData R ι (continuousCohomology 1 X) fun i => continuousCohomology 1 (Y i)
    where
  localization := 𝓕.localization
  localCondition := 𝓕.localCondition

/-- The localisation maps of {lean}`𝓕.toSelmerData` are those of {lean}`𝓕`. -/
@[simp]
theorem toSelmerData_localization : 𝓕.toSelmerData.localization = 𝓕.localization :=
  (rfl)

/-- The local conditions of {lean}`𝓕.toSelmerData` are those of {lean}`𝓕`. -/
@[simp]
theorem toSelmerData_localCondition : 𝓕.toSelmerData.localCondition = 𝓕.localCondition :=
  (rfl)

/-- A class is Selmer exactly when its localisation at every index satisfies the local
condition. -/
theorem mem_selmerModule_toSelmerData_iff {c : continuousCohomology 1 X} :
    c ∈ 𝓕.toSelmerData.selmerModule ↔ ∀ i, 𝓕.localization i c ∈ 𝓕.localCondition i :=
  𝓕.toSelmerData.mem_selmerModule_iff

/-- Replace the local conditions of a Selmer structure, keeping the coefficient morphisms. -/
def withLocalConditions (L : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    TopSelmerStructure φ X Y :=
  { 𝓕 with localCondition := L }

omit [IsTopologicalGroup G] in
/-- Replacing the local conditions keeps the coefficient morphisms. -/
@[simp]
theorem withLocalConditions_coeffHom (L : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    (𝓕.withLocalConditions L).coeffHom = 𝓕.coeffHom :=
  (rfl)

omit [IsTopologicalGroup G] in
/-- The replaced Selmer structure has the prescribed local conditions. -/
@[simp]
theorem withLocalConditions_localCondition
    (L : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    (𝓕.withLocalConditions L).localCondition = L :=
  (rfl)

omit [IsTopologicalGroup G] in
/-- Replacing the local conditions twice retains only the last ones. -/
@[simp]
theorem withLocalConditions_withLocalConditions
    (L L' : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    (𝓕.withLocalConditions L).withLocalConditions L' = 𝓕.withLocalConditions L' :=
  (rfl)

omit [IsTopologicalGroup G] in
/-- Replacing the local conditions by the original ones changes nothing. -/
@[simp]
theorem withLocalConditions_self : 𝓕.withLocalConditions 𝓕.localCondition = 𝓕 :=
  (rfl)

/-- Replacing the local conditions keeps the localisation maps. -/
@[simp]
theorem withLocalConditions_localization
    (L : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    (𝓕.withLocalConditions L).localization = 𝓕.localization :=
  (rfl)

/-- Replacing the local conditions of a Selmer structure replaces those of its Selmer data. -/
@[simp]
theorem toSelmerData_withLocalConditions
    (L : ∀ i, Submodule R (continuousCohomology 1 (Y i))) :
    (𝓕.withLocalConditions L).toSelmerData = 𝓕.toSelmerData.withLocalConditions L :=
  SelmerData.ext (by simp) (by simp)

/-! ### Change of coefficients -/

section Map

variable {X' : TopRep.{max v w} R G} {Y' : ∀ i, TopRep.{max v w} R (H i)}
  (𝓖 : TopSelmerStructure φ X' Y')
  {a : X ⟶ X'} {b : ∀ i, Y i ⟶ Y' i}

/-- *Localisation commutes with change of coefficients.* For a coefficient morphism
$`a : X \longrightarrow X'` and local morphisms {lean}`b i : Y i ⟶ Y' i` making the coefficient
squares commute, the coefficient map of {lean}`a` followed by the localisation of {lean}`𝓖` is the
localisation of {lean}`𝓕` followed by the coefficient map of {lean}`b i`. -/
theorem localization_comp_coeffMap
    (h : ∀ i, (TopRep.resFunctor (φ i : H i →* G)).map a ≫ 𝓖.coeffHom i = 𝓕.coeffHom i ≫ b i)
    (i : ι) :
    𝓖.localization i ∘ₗ (coeffMap a 1).hom.toLinearMap =
      (coeffMap (b i) 1).hom.toLinearMap ∘ₗ 𝓕.localization i := by
  ext c
  exact congr($((map_comp_coeffMap (φ i) (𝓕.coeffHom i) (𝓖.coeffHom i) a (b i) (h i) 1).symm) c)

/-- *Selmer classes map to Selmer classes* under a change of coefficients commuting with the local
coefficient morphisms that carries each local condition of {lean}`𝓕` into that of {lean}`𝓖`. -/
theorem map_selmerModule_le
    (h : ∀ i, (TopRep.resFunctor (φ i : H i →* G)).map a ≫ 𝓖.coeffHom i = 𝓕.coeffHom i ≫ b i)
    (hL : ∀ i, (𝓕.localCondition i).map (coeffMap (b i) 1).hom.toLinearMap ≤
      𝓖.localCondition i) :
    𝓕.toSelmerData.selmerModule.map (coeffMap a 1).hom.toLinearMap ≤
      𝓖.toSelmerData.selmerModule :=
  𝓕.toSelmerData.map_selmerModule_le 𝓖.toSelmerData (𝓕.localization_comp_coeffMap 𝓖 h) hL

/-- *Propagation to a target of coefficients.* A change of coefficients commuting with the local
coefficient morphisms carries the Selmer module of {lean}`𝓕` into that of {lean}`𝓖` with its local
conditions replaced by the images of those of {lean}`𝓕`; for $`V \to A = V/T` this is the propagated
condition on $`A`. -/
theorem map_selmerModule_le_withLocalConditions_map
    (h : ∀ i, (TopRep.resFunctor (φ i : H i →* G)).map a ≫ 𝓖.coeffHom i = 𝓕.coeffHom i ≫ b i) :
    𝓕.toSelmerData.selmerModule.map (coeffMap a 1).hom.toLinearMap ≤
      (𝓖.withLocalConditions fun i =>
        (𝓕.localCondition i).map (coeffMap (b i) 1).hom.toLinearMap).toSelmerData.selmerModule :=
  𝓕.map_selmerModule_le _ h fun _ => le_rfl

/-- *Propagation to a source of coefficients.* If a change of coefficients commutes with the local
coefficient morphisms and the local conditions of {lean}`𝓕` are the preimages of those of {lean}`𝓖`,
then the Selmer module of {lean}`𝓕` is the preimage of that of {lean}`𝓖`; for $`T \to V` this is the
propagated condition on the lattice $`T`. -/
theorem selmerModule_eq_comap
    (h : ∀ i, (TopRep.resFunctor (φ i : H i →* G)).map a ≫ 𝓖.coeffHom i = 𝓕.coeffHom i ≫ b i)
    (hL : ∀ i, 𝓕.localCondition i =
      (𝓖.localCondition i).comap (coeffMap (b i) 1).hom.toLinearMap) :
    𝓕.toSelmerData.selmerModule =
      𝓖.toSelmerData.selmerModule.comap (coeffMap a 1).hom.toLinearMap :=
  𝓕.toSelmerData.selmerModule_eq_comap 𝓖.toSelmerData (𝓕.localization_comp_coeffMap 𝓖 h) hL

/-- *Pulled-back local conditions.* For a change of coefficients commuting with the local
coefficient morphisms, the Selmer module of {lean}`𝓕` with its local conditions replaced by the
preimages of those of {lean}`𝓖` is the preimage of the Selmer module of {lean}`𝓖`; for $`T \to V`
this is the propagated condition on the lattice $`T`. -/
theorem selmerModule_withLocalConditions_comap
    (h : ∀ i, (TopRep.resFunctor (φ i : H i →* G)).map a ≫ 𝓖.coeffHom i = 𝓕.coeffHom i ≫ b i) :
    (𝓕.withLocalConditions fun i =>
        (𝓖.localCondition i).comap (coeffMap (b i) 1).hom.toLinearMap).toSelmerData.selmerModule =
      𝓖.toSelmerData.selmerModule.comap (coeffMap a 1).hom.toLinearMap :=
  (𝓕.withLocalConditions _).selmerModule_eq_comap 𝓖 h fun _ => rfl

end Map

end TopSelmerStructure

end TauCeti.ContinuousCohomology
