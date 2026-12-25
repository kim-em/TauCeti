/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The local Artin map at a place of an algebraic closure

Let $`K` be a number field, $`\Omega` an algebraically closed normal extension of $`K`, $`e`, a ring
homomorphism from $`\Omega` to $`\mathbb{Q}_p^{alg}`, an embedding, and
$`A = e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})` the place of $`\Omega` it induces, above the finite
place $`v` of $`K` induced by $`e` on $`K`. For $`\Omega` equal to {name}`AlgebraicClosure` $`K`,
every place of $`\Omega` above $`p` is of this form
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding")}`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`).

The embedding $`e` extends to a continuous $`\mathbb{Q}_p`-embedding $`K_v \to \mathbb{Q}_p^{alg}`
({name}`RingHom.adicCompletionAlgHom`), over which $`\mathbb{Q}_p^{alg}` is an algebraic closure of
$`K_v`; this gives a $`\mathbb{Q}_p`-isomorphism $`\iota : K_v^{alg} \simeq \mathbb{Q}_p^{alg}`
extending it ({forward}`TauCeti.PadicAlgCl.algebraicClosureEquiv`). Conjugation by $`\iota`
identifies $`G_{K_v}` with the subgroup of $`\operatorname{Gal}(\mathbb{Q}_p^{alg}/\mathbb{Q}_p)`
fixing $`\iota(K_v)`, which is the subgroup fixing $`e(K)` since $`K` is dense in $`K_v`; and
{name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` identifies that subgroup with the
decomposition group $`D_A`. The composite is an isomorphism of topological groups
$`G_{K_v} \simeq D_A` ({forward}`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`),
intertwined with $`e` and $`\iota`.

Transporting the geometric local Artin map of $`K_v` along it gives

```
Art_A = geometricArtinMapAt K e : K_vˣ →* D_A^ab,
```

with values in the topological abelianization of $`D_A`. Its normalization is inherited from
{name}`TauCeti.ClassFieldTheory.geometricArtinMap`: a uniformizer goes to the class of the image of
the inverse of an arithmetic Frobenius lift in $`G_{K_v}`
({name}`TauCeti.ClassFieldTheory.isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer`).
The comparison with Frobenius elements at $`A` is not made here.

The statements use the $`\mathbb{Q}_p`-algebra structure on $`K_v` given by
{name}`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`, activated locally.

## Main definitions

* {forward}`TauCeti.PadicAlgCl.algebraicClosureEquiv` applied to $`K` and $`e`: a
  $`\mathbb{Q}_p`-isomorphism $`K_v^{alg} \simeq \mathbb{Q}_p^{alg}` extending the extension
  {name}`RingHom.adicCompletionAlgHom` of $`e` to $`K_v`.
* {forward}`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup` applied to $`K` and
  $`e`: the isomorphism of topological groups $`G_{K_v} \simeq D_A`.
* {forward}`TauCeti.PadicAlgCl.geometricArtinMapAt` applied to $`K` and $`e`: the local Artin map
  $`\operatorname{Art}_A`, a group homomorphism from $`K_v^\times` to $`D_A^{ab}`, at the place
  $`A`, in the geometric normalization.

## Main results

* {forward}`TauCeti.PadicAlgCl.fixingSubgroup_fieldRange_algebraicClosureEquiv`: the subgroup of
  $`\operatorname{Gal}(\mathbb{Q}_p^{alg}/\mathbb{Q}_p)` fixing $`\iota(K_v)` is the subgroup fixing
  $`e(K)`.
* {forward}`TauCeti.PadicAlgCl.apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply`: the image
  of $`\tau \in G_{K_v}` in $`D_A` acts on $`\Omega` as $`\iota \circ \tau \circ \iota^{-1}` acts on
  $`e(\Omega)`.
* {forward}`TauCeti.PadicAlgCl.geometricArtinMapAt_eq_mk`: $`\operatorname{Art}_A(x)` is the class
  of the image in $`D_A` of any representative of the geometric local Artin symbol of $`x`.
* {forward}`TauCeti.PadicAlgCl.continuous_geometricArtinMapAt`,
  {forward}`TauCeti.PadicAlgCl.denseRange_geometricArtinMapAt`: $`\operatorname{Art}_A` is
  continuous with dense image.

## Provenance

The construction is the counterpart, for the decomposition groups of Mathlib's valuation subrings
and Tau Ceti's geometric local Artin map, of [New.artinAt][ArtinMap-114] and
[New.IsPlaceOver.denseRange\_localArtin][ArtinMap-608] in
[grh/src/Lib/ClassField/Local/ArtinMap.lean][ArtinMap] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). The map is transported here along {name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` and
{name}`AlgEquiv.restrictScalarsAutCongr`; the proofs are new.

[ArtinMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Local/ArtinMap.lean
[ArtinMap-114]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Local/ArtinMap.lean#L114
[ArtinMap-608]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Local/ArtinMap.lean#L608
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField PadicAlgCl

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

section Galois

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- $`\mathbb{Q}_p^{alg}` as an algebra over $`K_v` through the extension of {lean}`e` to $`K_v`. -/
private abbrev adicCompletionAlgebra : Algebra Kᵥ (PadicAlgCl p) :=
  ((e.comp (algebraMap K Ω)).adicCompletionAlgHom p).toRingHom.toAlgebra

private theorem isScalarTower_adicCompletionAlgebra :
    letI := adicCompletionAlgebra K e
    IsScalarTower ℚ_[p] Kᵥ (PadicAlgCl p) :=
  letI := adicCompletionAlgebra K e
  IsScalarTower.of_algebraMap_eq fun x ↦
    (((e.comp (algebraMap K Ω)).adicCompletionAlgHom p).commutes x).symm

private theorem isAlgClosure_adicCompletionAlgebra :
    letI := adicCompletionAlgebra K e
    IsAlgClosure Kᵥ (PadicAlgCl p) :=
  letI := adicCompletionAlgebra K e
  haveI := isScalarTower_adicCompletionAlgebra K e
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _⟩

/-- *$`\mathbb{Q}_p^{alg}` as an algebraic closure of $`K_v`.* A $`\mathbb{Q}_p`-isomorphism from
the algebraic closure of $`K_v` onto $`\mathbb{Q}_p^{alg}` that restricts to the extension
{name}`RingHom.adicCompletionAlgHom` of {lean}`e` on $`K_v`
({forward}`TauCeti.PadicAlgCl.algebraicClosureEquiv_algebraMap`). -/
def algebraicClosureEquiv : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  letI := adicCompletionAlgebra K e
  haveI := isScalarTower_adicCompletionAlgebra K e
  haveI := isAlgClosure_adicCompletionAlgebra K e
  (IsAlgClosure.equiv Kᵥ (AlgebraicClosure Kᵥ) (PadicAlgCl p)).restrictScalars ℚ_[p]

/-- {lean}`algebraicClosureEquiv K e` restricts to the extension of {lean}`e` on $`K_v`. -/
@[simp]
theorem algebraicClosureEquiv_algebraMap (x : Kᵥ) :
    algebraicClosureEquiv K e (algebraMap Kᵥ (AlgebraicClosure Kᵥ) x) =
      (e.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  unfold algebraicClosureEquiv
  -- the `K_v`-algebra structure of the definition, whose `algebraMap` is the extension of `e`
  let := adicCompletionAlgebra K e
  exact AlgEquiv.commutes _ x

/-- *The Galois group over $`\iota(K_v)` is the Galois group over $`e(K)`.* The subgroup of
$`\operatorname{Gal}(\mathbb{Q}_p^{alg}/\mathbb{Q}_p)` fixing the image of $`K_v` under
{lean}`algebraicClosureEquiv K e` is the subgroup fixing $`e(K)`. -/
theorem fixingSubgroup_fieldRange_algebraicClosureEquiv :
    ((algebraicClosureEquiv K e : AlgebraicClosure Kᵥ →ₐ[ℚ_[p]] PadicAlgCl p).comp
        (IsScalarTower.toAlgHom ℚ_[p] Kᵥ (AlgebraicClosure Kᵥ))).fieldRange.fixingSubgroup =
      (adjoin ℚ_[p] (Set.range (e ∘ algebraMap K Ω))).fixingSubgroup := by
  ext g
  rw [mem_fixingSubgroup_adjoin_range_iff_of_denseRange K e
    (HeightOneSpectrum.denseRange_algebraMap K _)
    ((e.comp (algebraMap K Ω)).continuous_adicCompletionAlgHom p)
    ((e.comp (algebraMap K Ω)).adicCompletionAlgHom_algebraMap p),
    IntermediateField.mem_fixingSubgroup_iff]
  simp

variable [Normal K Ω] [IsAlgClosed Ω]

/-- *The decomposition group at a place of {lean}`Ω` as the absolute Galois group of the
completion.* For the place $`A = e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})` of {lean}`Ω` above the
place $`v` of {lean}`K` induced by {lean}`e`, the isomorphism of topological groups
$`G_{K_v} \simeq D_A` sending $`\tau` to the automorphism of {lean}`Ω` that {lean}`e` intertwines
with $`\iota \circ \tau \circ \iota^{-1}`, where
$`\iota = \operatorname{algebraicClosureEquiv}(K, e)`
({forward}`TauCeti.PadicAlgCl.apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply`). -/
def absoluteGaloisGroupEquivDecompositionSubgroup :
    Field.absoluteGaloisGroup Kᵥ ≃ₜ*
      ((integerValuationSubring p).comap e).decompositionSubgroup K :=
  ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ).trans <|
    ({ MulEquiv.subgroupCongr (fixingSubgroup_fieldRange_algebraicClosureEquiv K e) with
        continuous_toFun := continuous_subtypeVal.subtype_mk _
        continuous_invFun := continuous_subtypeVal.subtype_mk _ } :
      _ ≃ₜ* _).trans (decompositionSubgroupEquiv K e).symm

/-- {lean}`decompositionSubgroupEquiv K e` takes the image of $`\tau \in G_{K_v}` in $`D_A` to the
conjugate $`\iota \circ \tau \circ \iota^{-1}`, where
$`\iota = \operatorname{algebraicClosureEquiv}(K, e)`. -/
@[simp]
theorem coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup
    (τ : Field.absoluteGaloisGroup Kᵥ) :
    (decompositionSubgroupEquiv K e (absoluteGaloisGroupEquivDecompositionSubgroup K e τ) :
      PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ τ : _) :=
  congrArg Subtype.val ((decompositionSubgroupEquiv K e).apply_symm_apply _)

/-- The image in $`D_A` of $`\tau \in G_{K_v}` acts on {lean}`Ω` as
$`\iota \circ \tau \circ \iota^{-1}` acts on $`e(\Omega)`, where
$`\iota = \operatorname{algebraicClosureEquiv}(K, e)`. -/
@[simp]
theorem apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply
    (τ : Gal(AlgebraicClosure Kᵥ/Kᵥ)) (x : Ω) :
    e ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) x) =
      algebraicClosureEquiv K e (τ ((algebraicClosureEquiv K e).symm (e x))) := by
  rw [← decompositionSubgroupEquiv_apply_apply,
    coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup K e τ]
  exact AlgEquiv.restrictScalarsAutCongr_apply_apply _ (algebraicClosureEquiv K e) τ (e x)

end Galois

section ArtinMap

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- *The local Artin map at a place of {lean}`Ω`.* For the place
$`A = e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})` of {lean}`Ω` above the place $`v` of {lean}`K`
induced by {lean}`e`, the homomorphism $`\operatorname{Art}_A` from $`K_v^\times` to $`D_A^{ab}`
into the topological abelianization of the decomposition group: the geometric local Artin map of
$`K_v` ({name}`TauCeti.ClassFieldTheory.geometricArtinMap`) transported along
{lean}`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
def geometricArtinMapAt : (Kᵥ)ˣ →*
    TopologicalAbelianization (((integerValuationSubring p).comap e).decompositionSubgroup K) :=
  ((absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr :
    _ →* _).comp (ClassFieldTheory.geometricArtinMap Kᵥ)

/-- $`\operatorname{Art}_A(x)` is the image of the geometric local Artin symbol of {lean}`x` under
the isomorphism $`G_{K_v}^{ab} \simeq D_A^{ab}` induced by
{lean}`absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
@[simp]
theorem geometricArtinMapAt_apply (x : (Kᵥ)ˣ) :
    geometricArtinMapAt K e x = (absoluteGaloisGroupEquivDecompositionSubgroup K e
      ).topologicalAbelianizationCongr (ClassFieldTheory.geometricArtinMap Kᵥ x) := by
  rw [geometricArtinMapAt, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- $`\operatorname{Art}_A(x)` is the class of the image in $`D_A` of any representative
$`\tau \in G_{K_v}` of the geometric local Artin symbol of {lean}`x`. -/
theorem geometricArtinMapAt_eq_mk {x : (Kᵥ)ˣ} {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ x) :
    geometricArtinMapAt K e x =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : TopologicalAbelianization _) := by
  rw [geometricArtinMapAt_apply, ← hτ]
  exact ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ τ

/-- The local Artin map at a place of {lean}`Ω` is continuous. -/
theorem continuous_geometricArtinMapAt : Continuous (geometricArtinMapAt K e) :=
  (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr.continuous.comp
    (ClassFieldTheory.continuous_geometricArtinMap Kᵥ)

/-- The local Artin map at a place of {lean}`Ω` has dense image. -/
theorem denseRange_geometricArtinMapAt : DenseRange (geometricArtinMapAt K e) :=
  let j := (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr
  j.surjective.denseRange.comp (ClassFieldTheory.denseRange_geometricArtinMap Kᵥ) j.continuous

end ArtinMap

end TauCeti.PadicAlgCl
