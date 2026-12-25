/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.Data.Finset.Basic
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Subfield
public import TauCeti.NumberTheory.Multiquadratic.Subfield.Count
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic subfields are exactly the subset-product subfields

For square roots $`\operatorname{root}(i)` of radicands $`d i \in K` over a field $`K`, the nonempty
subset products $`\prod_{i \in S} \operatorname{root}(i)` generate quadratic subfields of the
multiquadratic field $`M = K(\operatorname{root}_i : i)`, and when $`2 \ne 0`, under square-class
independence, distinct nonempty subsets give distinct subfields
({module}`TauCeti.NumberTheory.Multiquadratic.Quadratic.Subfield`). Separately, $`M` has exactly
$`2^n - 1` quadratic subfields ({module}`TauCeti.NumberTheory.Multiquadratic.Subfield.Count`). Since
the nonempty subsets of an $`n`-element index type also number $`2^n - 1`, the injective
subset-product assignment is forced by counting to be a *bijection*: every quadratic subfield of
$`M` is $`K(\prod_{i \in S} \operatorname{root}(i))` for a unique nonempty subset $`S`.

This completes the arithmetic description of the quadratic subfield family: the abstract
subfield/subspace dictionary counts the quadratic subfields as hyperplanes of $`\mathbb{F}_2^n`, and
this file identifies each of them concretely as a subset-product radical extension, the form the
genus-field constructions consume.

## Main results

* {forward}`TauCeti.Multiquadratic.quadraticSubfieldOfFinset_bijective`: the assignment
  $`S \mapsto K(\prod_{i \in S} \operatorname{root}(i))` from the nonempty subsets of the index type
  to the quadratic subfields of $`M` ({name}`TauCeti.Multiquadratic.quadraticSubfieldOfFinset`, in
  {module}`TauCeti.NumberTheory.Multiquadratic.Quadratic.Subfield`) is a bijection.
* {forward}`TauCeti.Multiquadratic.exists_finset_of_finrank_two`: *classification* — every quadratic
  subfield of $`M` is a subset-product subfield $`K(\prod_{i \in S} \operatorname{root}(i))` for
  some nonempty $`S`.
* {forward}`TauCeti.Multiquadratic.nonemptyFinsetEquivQuadraticSubfield`: the bijection packaged as
  an equivalence.

## Provenance

The two ingredients this synthesises — the injective subset-product family and the hyperplane
count of the quadratic subfields — are built on the square-class machinery migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization of
L. Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
  {d : ι → K} {root : ι → L}

variable (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
  (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))

include hroot hindep in
/-- *The subset-product assignment is a bijection.* Injective by
{name}`quadraticSubfieldOfFinset_injective`, its domain (the nonempty subsets) and codomain (the
quadratic subfields) both have cardinality $`2^n - 1`, so the injection is a bijection. -/
theorem quadraticSubfieldOfFinset_bijective [Finite ι] [NeZero (2 : K)] :
    Function.Bijective (quadraticSubfieldOfFinset hroot hindep) := by
  classical
  let := Fintype.ofFinite ι
  -- The quadratic subfields form a finite type: they inject into the finite subspace lattice.
  have : Finite (IntermediateField K (adjoin K (Set.range root))) :=
    Finite.of_equiv _
      ((intermediateFieldEquivSubmodule hroot hindep).toEquiv.trans OrderDual.ofDual).symm
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨quadraticSubfieldOfFinset_injective hroot hindep, ?_⟩
  rw [card_nonempty_finset, card_quadratic_intermediateField_adjoin_range hroot hindep]

include hroot hindep in
/-- *Classification of the quadratic subfields.* Under square-class independence, every quadratic
subfield {lean}`F` of the multiquadratic field $`M = K(\operatorname{root}_i : i)` is a
subset-product subfield: there is a nonempty subset $`S` with
$`F = K(\prod_{i \in S} \operatorname{root}(i))`. (The subset is in fact unique, by
{name}`quadraticSubfieldOfFinset_bijective`, but this statement asserts only existence.) -/
theorem exists_finset_of_finrank_two [Finite ι] [NeZero (2 : K)]
    (F : IntermediateField K (adjoin K (Set.range root))) (hF : Module.finrank K F = 2) :
    ∃ S : Finset ι, S.Nonempty ∧ F = adjoin K {prodRootMem (K := K) root S} := by
  obtain ⟨⟨S, hS⟩, hSeq⟩ :=
    (quadraticSubfieldOfFinset_bijective hroot hindep).surjective ⟨F, hF⟩
  refine ⟨S, hS, ?_⟩
  have hval := congrArg Subtype.val hSeq
  rw [quadraticSubfieldOfFinset_val] at hval
  exact hval.symm

/-- *Classification inside a generated ambient field.* If the roots $`\operatorname{root}(i)`
generate {lean}`L` over {lean}`K`, every quadratic intermediate field of $`L / K` is generated by a
product of a nonempty finite subset of those roots. This is the whole-field form of
{name}`exists_finset_of_finrank_two`, which states the same classification for the intermediate
fields of the adjoin presentation $`K(\operatorname{root}(i) : i)`; use this version when {lean}`L`
is presented as a field in its own right. -/
theorem exists_finset_of_finrank_two_of_adjoin_eq_top [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (htop : adjoin K (Set.range root) = ⊤) (F : IntermediateField K L)
    (hF : Module.finrank K F = 2) :
    ∃ S : Finset ι, S.Nonempty ∧ F = adjoin K {∏ i ∈ S, root i} := by
  let e : adjoin K (Set.range root) ≃ₐ[K] L :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let F' : IntermediateField K (adjoin K (Set.range root)) := F.comap e.toAlgHom
  have hmapF' : F'.map e.toAlgHom = F :=
    IntermediateField.map_comap_eq_self_of_surjective e.surjective F
  let eF : F' ≃ₐ[K] F :=
    (IntermediateField.equivMap F' e.toAlgHom).trans (IntermediateField.equivOfEq hmapF')
  have hF' : Module.finrank K F' = 2 :=
    (LinearEquiv.finrank_eq eF.toLinearEquiv).trans hF
  obtain ⟨S, hS, hF'S⟩ := exists_finset_of_finrank_two hroot hindep F' hF'
  refine ⟨S, hS, ?_⟩
  have hmap := congrArg (IntermediateField.map e.toAlgHom) hF'S
  rw [hmapF', IntermediateField.adjoin_map, Set.image_singleton] at hmap
  -- `e` is the inclusion `K(rootᵢ : i) → L` in disguise, so it fixes each root and their products.
  have he : ∀ x : adjoin K (Set.range root), e.toAlgHom x = (x : L) := fun _ => rfl
  rwa [he, prodRootMem_coe] at hmap

include hroot hindep in
/-- *The quadratic subfields of $`M` are indexed by the nonempty subsets.* The bijection
{name}`quadraticSubfieldOfFinset`, packaged as an equivalence between the nonempty subsets of the
index type and the quadratic subfields of the multiquadratic field. -/
@[expose] noncomputable def nonemptyFinsetEquivQuadraticSubfield [Finite ι] [NeZero (2 : K)] :
    {S : Finset ι // S.Nonempty} ≃
      {F : IntermediateField K (adjoin K (Set.range root)) // Module.finrank K F = 2} :=
  Equiv.ofBijective _ (quadraticSubfieldOfFinset_bijective hroot hindep)

include hroot hindep in
/-- {name}`nonemptyFinsetEquivQuadraticSubfield` sends a nonempty subset {lean}`S` to the
subset-product subfield {lean}`quadraticSubfieldOfFinset hroot hindep S`. -/
@[simp] theorem nonemptyFinsetEquivQuadraticSubfield_apply [Finite ι] [NeZero (2 : K)]
    (S : {S : Finset ι // S.Nonempty}) :
    nonemptyFinsetEquivQuadraticSubfield hroot hindep S
      = quadraticSubfieldOfFinset hroot hindep S :=
  rfl

end TauCeti.Multiquadratic
