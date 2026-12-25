/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.ZMod
public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Subfield
import scripts.DocRoles

set_option doc.verso true

/-!
# The subfield lattice of a multiquadratic field

For square roots $`\operatorname{root}(i)` of radicands $`d(i)` over a field $`K` with $`2 \ne 0`,
square-class independence makes $`M = K(\operatorname{root}_i : i)` Galois with group
$`(\mathbb{Z}/2)^n` ({module}`TauCeti.NumberTheory.Multiquadratic.Galois.Group`). The fundamental
theorem of Galois theory turns the lattice of intermediate fields of $`M/K` into the
(order-reversed) lattice of subgroups of $`\operatorname{Gal}(M/K)`; transporting along the
isomorphism $`\operatorname{Gal}(M/K) \simeq (\mathbb{Z}/2)^n` lands in the subgroups of
$`\iota \to \mathbb{Z}/2`, and an additive subgroup of an $`\mathbb{F}_2`-vector space is the same
thing as an $`\mathbb{F}_2`-subspace. Composing these identifications gives an order-reversing
bijection between the intermediate fields of $`M/K` and the $`\mathbb{F}_2`-subspaces of
$`\iota \to \mathbb{Z}/2`.

This is the dictionary "subfields ↔ subspaces of $`\mathbb{F}_2^n`" that organises, for instance,
the quadratic subfields and the genus-field constructions.

## Main results

* {forward}`TauCeti.Multiquadratic.intermediateFieldEquivSubmodule`: for square-class independent
  radicands, the order-reversing bijection
  $`\operatorname{IntermediateField}(K, M) \simeq_o \operatorname{Submodule}(\mathbb{Z}/2, \iota \to \mathbb{Z}/2)^{\mathrm{od}}`.
* {forward}`TauCeti.Multiquadratic.card_intermediateField_adjoin_range`: its cardinality reading —
  for a finite index type, the number of intermediate fields of $`M/K` is the number of
  $`\mathbb{F}_2`-subspaces of $`\iota \to \mathbb{Z}/2`. For an infinite index type there is no
  bijection to read off (there are infinitely many of each), and the statement is only the equality
  of two {name}`Nat.card`s that are both $`0`.

## Provenance

The Galois-group identification this builds on is migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization of L.
Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture. The subfield/subspace
dictionary itself assembles Mathlib's Galois correspondence
({name}`IsGalois.intermediateFieldEquivSubgroup`) with the subgroup ↔ subspace order isomorphisms
for $`\mathbb{F}_2`-vector spaces ({name}`Subgroup.toAddSubgroup'`,
{name}`AddSubgroup.toZModSubmodule`).
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
  {d : ι → K} {root : ι → L}

/-- *The subfield lattice of a multiquadratic field is the $`\mathbb{F}_2`-subspace lattice of
$`(\mathbb{Z}/2)^n`.* If no nonempty subset product of the radicands $`d(i)` is a square in
{lean}`K` (and $`2 \ne 0`), then the intermediate fields of $`M = K(\operatorname{root}_i : i)` over
{lean}`K` correspond, order-reversingly, to the $`\mathbb{F}_2`-subspaces of
$`\iota \to \mathbb{Z}/2`: a larger subfield is fixed by a smaller group, hence matches a smaller
subspace.

The bijection is the composite of Mathlib's Galois correspondence
{name}`IsGalois.intermediateFieldEquivSubgroup` (intermediate fields ↔ subgroups of the Galois
group, dualised), the Galois-group isomorphism {name}`galoisGroupEquiv`
($`\operatorname{Gal}(M/K) \simeq \operatorname{Multiplicative}(\iota \to \mathbb{Z}/2)`), and the
identification of subgroups of an $`\mathbb{F}_2`-vector space with its subspaces. -/
noncomputable def intermediateFieldEquivSubmodule [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    IntermediateField K (adjoin K (Set.range root)) ≃o
      (Submodule (ZMod 2) (ι → ZMod 2))ᵒᵈ :=
  haveI := finiteDimensional_adjoin_range hroot
  haveI := isGalois hroot
  IsGalois.intermediateFieldEquivSubgroup.trans
    (OrderIso.dual
      ((galoisGroupEquiv hroot hindep).mapSubgroup.trans
        (Subgroup.toAddSubgroup'.trans (AddSubgroup.toZModSubmodule 2))))

/-- The subspace attached to an intermediate field is the image of its fixing subgroup under the
sign-pattern Galois-group equivalence. -/
@[simp] theorem intermediateFieldEquivSubmodule_apply_ofDual [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) :
    (intermediateFieldEquivSubmodule hroot hindep F).ofDual =
      AddSubgroup.toZModSubmodule 2
        (Subgroup.toAddSubgroup'
          ((galoisGroupEquiv hroot hindep).mapSubgroup F.fixingSubgroup)) :=
by
  rw [intermediateFieldEquivSubmodule]
  rfl

/-- A sign vector belongs to the subspace attached to an intermediate field exactly when it is the
sign pattern of an automorphism fixing that field. -/
theorem mem_intermediateFieldEquivSubmodule_apply_ofDual_iff [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) (v : ι → ZMod 2) :
    v ∈ (intermediateFieldEquivSubmodule hroot hindep F).ofDual ↔
      ∃ σ ∈ F.fixingSubgroup, signPattern root σ = v := by
  rw [intermediateFieldEquivSubmodule]
  simp [Subgroup.mem_map]

/-- The intermediate field attached to a subspace is the fixed field of the automorphisms whose
sign patterns lie in that subspace. -/
@[simp] theorem mem_intermediateFieldEquivSubmodule_symm_apply_iff [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (x : adjoin K (Set.range root)) :
    x ∈ (intermediateFieldEquivSubmodule hroot hindep).symm (OrderDual.toDual U) ↔
      ∀ σ, signPattern root σ ∈ U → σ x = x := by
  suffices (∀ v ∈ U, ((galoisGroupEquiv hroot hindep).symm (Multiplicative.ofAdd v)) x = x) ↔
      ∀ σ, signPattern root σ ∈ U → σ x = x by
    simpa [intermediateFieldEquivSubmodule] using this
  constructor
  · intro h σ hσ
    have hσeq : (galoisGroupEquiv hroot hindep).symm
        (Multiplicative.ofAdd (signPattern root σ)) = σ := by
      apply (galoisGroupEquiv hroot hindep).injective
      rw [MulEquiv.apply_symm_apply, galoisGroupEquiv_apply]
    simpa [hσeq] using h (signPattern root σ) hσ
  · intro h v hv
    exact h ((galoisGroupEquiv hroot hindep).symm (Multiplicative.ofAdd v)) (by
      have happ := (galoisGroupEquiv hroot hindep).apply_symm_apply (Multiplicative.ofAdd v)
      rw [galoisGroupEquiv_apply] at happ
      simpa [Multiplicative.ofAdd.injective happ] using hv)

/-- *The number of subfields of a multiquadratic field.* Under square-class independence, for a
finite index type the intermediate fields of $`M = K(\operatorname{root}_i : i)` over {lean}`K` are
in bijection with the $`\mathbb{F}_2`-subspaces of $`\iota \to \mathbb{Z}/2`
({name}`intermediateFieldEquivSubmodule`), so there are exactly as many of them. (For $`|\iota| = n`
this count is the number of subspaces of $`\mathbb{F}_2^n`, the Galois number $`G_n`.) For an
infinite index type both sets are infinite and the statement is only the equality of two
{name}`Nat.card`s that are both $`0`, by the convention for the cardinality of an infinite type. -/
theorem card_intermediateField_adjoin_range [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) :
    Nat.card (IntermediateField K (adjoin K (Set.range root)))
      = Nat.card (Submodule (ZMod 2) (ι → ZMod 2)) := by
  by_cases hι : Finite ι
  swap
  · have := not_finite_iff_infinite.mp hι
    have : Infinite (Submodule (ZMod 2) (ι → ZMod 2)) := Submodule.infinite_pi_of_infinite
    have : Infinite (IntermediateField K (adjoin K (Set.range root))) :=
      haveI := infinite_quadratic_intermediateField hroot hindep
      Infinite.of_injective (Subtype.val :
        {F : IntermediateField K (adjoin K (Set.range root)) // Module.finrank K F = 2} → _)
        Subtype.val_injective
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
  exact Nat.card_congr <|
    (intermediateFieldEquivSubmodule hroot hindep).toEquiv.trans
      (OrderDual.toDual (α := Submodule (ZMod 2) (ι → ZMod 2))).symm

end TauCeti.Multiquadratic
