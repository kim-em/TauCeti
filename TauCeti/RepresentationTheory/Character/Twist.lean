/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a representation by a linear character

Tensoring a representation $`\rho` with a one-dimensional representation does not change its
carrier: the line can be absorbed by {name}`TensorProduct.lid`, leaving the same module with the
action rescaled by the character. This file records that rescaled action directly as
$`\operatorname{charTwist}(\chi, \rho)`, $`g \mapsto \chi g \cdot \rho g` for a linear character
$`\chi`, a monoid homomorphism from $`G` to $`k^\times`, and proves that it is the tensor product
with $`\operatorname{ofLinearCharacter}(\chi)` ({forward}`Representation.tprodEquivCharTwist`).

Working with the twist rather than with the tensor product is what makes its basic theory
transparent. Because every value of $`\chi` is a _unit_, a submodule is stable under
$`\chi g \cdot \rho g` exactly when it is stable under $`\rho g`, so the twist has literally the
same subrepresentations ({forward}`Representation.subrepresentationCharTwistOrderIso`) and is
irreducible exactly when $`\rho` is ({forward}`Representation.isIrreducible_charTwist_iff`). Neither
statement is visible through the tensor product without transporting along {name}`TensorProduct.lid`
first.

The twists form an action of the character group: twisting by $`1` changes nothing and twisting
twice multiplies the characters.  The main consumer is the determinant twist of the general linear
group, where $`\chi = \det^m` turns a polynomial representation into a rational one.

This is a module of its own rather than a section of
{module}`TauCeti.RepresentationTheory.LinearCharacter.Basic`, which it extends: the twist needs the
tensor product and the subrepresentation lattice. Consumers of the bare one-dimensional
representation need neither.

## Main definitions

* {forward}`Representation.charTwist`: the representation $`g \mapsto \chi g \cdot \rho g`.
* {forward}`Representation.subrepresentationCharTwistOrderIso`: the twist has the same lattice of
  subrepresentations as $`\rho`, by the identity on carriers.
* {forward}`Representation.tprodEquivCharTwist` and
  {forward}`Representation.tprodOfLinearCharacterEquivCharTwist`: the tensor product of $`\rho` with
  $`\operatorname{ofLinearCharacter}(\chi)` *is* the twist, on either side, along
  {name}`TensorProduct.lid` and {name}`TensorProduct.rid`.
* {forward}`Representation.ofLinearCharacterTprodEquiv`: the tensor product of the lines of
  $`\chi_1` and $`\chi_2` is the line of $`\chi_1 \chi_2`, along {name}`TensorProduct.lid` for $`k`
  over $`k`.
* {forward}`Representation.IntertwiningMap.charTwistLinearEquiv`: the intertwining maps between two
  representations are the intertwining maps between their twists by a common linear character.

## Main results

* {forward}`Representation.charTwist_one` and {forward}`Representation.charTwist_charTwist`:
  twisting is an action of the character group of monoid homomorphisms from $`G` to $`k^\times`.
* {forward}`Representation.charTwist_trivial`: twisting the trivial representation of the line gives
  the one-dimensional representation of the character.
* {forward}`Representation.lid_ofLinearCharacter_tprod_apply` and
  {forward}`Representation.rid_tprod_ofLinearCharacter_apply`: {name}`TensorProduct.lid` and
  {name}`TensorProduct.rid` carry the action of
  $`(\operatorname{ofLinearCharacter}(\chi)) \otimes \rho` and of
  $`\rho \otimes (\operatorname{ofLinearCharacter}(\chi))` to the action of $`\rho` rescaled by
  $`\chi`.
* {forward}`Representation.lid_ofLinearCharacter_tprod_ofLinearCharacter_apply`:
  {name}`TensorProduct.lid` for $`k` over $`k` carries the action of the tensor product of the lines
  of $`\chi_1` and $`\chi_2` to that of $`\chi_1 \chi_2`.
* {forward}`Representation.comp_charTwist_eq_charTwist_comp_iff`: a linear map intertwines two
  representations exactly when it intertwines their twists by a common character.
* {forward}`Representation.isIrreducible_charTwist_iff`: *the twist of an irreducible representation
  is irreducible*, and conversely.
* {forward}`Representation.hasFiniteMultiplicities_charTwist_iff`: the twist has finite
  multiplicities exactly when the representation does.
* {forward}`Representation.char_charTwist`: the trace character of the twist is $`\chi` times the
  character of $`\rho`.
* {forward}`Representation.trace_nondegenerate_charTwist_iff`: twisting preserves and reflects
  nondegeneracy of the trace pairing tested on the spanning operators.
* {forward}`Representation.invariants_charTwist_trivial_eq_bot`: if $`\chi g - 1` acts injectively
  on $`V` for some $`g`, then $`G` acting on $`V` through $`\chi` has no nonzero invariant vector.
* {forward}`Representation.isEmpty_equiv_charTwist_trivial`: under the same hypothesis on a nonzero
  $`V`, $`G` acting on $`V` through $`\chi` is not equivalent to the trivial representation.
* {forward}`Representation.ker_inf_stabilizer_le_stabilizer_charTwist`: the kernel of $`\chi` meets
  the stabilizer of $`v` for $`\rho` inside the stabilizer of $`v` for the twist, and
  {forward}`Representation.ker_inf_ker_le_ker_charTwist` does the same for kernels.
* {forward}`Representation.charTwist_comp`: restricting a twist along a homomorphism $`f` twists the
  restriction by $`\chi \circ f` (the composite {name}`MonoidHom.comp`).
* {forward}`Representation.charTwist_comp_subtype_of_le_ker`: on a subgroup inside the kernel of
  $`\chi`, the twist restricts to $`\rho`.
* {forward}`Representation.asAlgebraHom_charTwist`: on the group algebra, the twist acts through the
  algebra automorphism {name}`MonoidAlgebra.charTwist` of $`\chi` on $`k[G]`.
* {forward}`Representation.span_range_charTwist`: twisting does not change the linear span of the
  operators.
* {forward}`Representation.lsmul_equivariant_of_smul_twist`: scalar multiplication
  {name}`Algebra.lsmul` over $`F`, with $`F` acting on $`V` is $`G`-equivariant from
  $`(\rho_{\mu}, \rho)` to a character twist $`\rho'` ($`\rho' g v = \mu g \cdot \rho g v`).

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15, where the
  rational representations of $`\operatorname{GL} n` are the determinant twists of the polynomial
  ones.
* The trace-pairing assertion is the basis-free form of the source project's twist lemma for trace
  nondegeneracy in [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  ([72fead1][grhlean-72fead1],
  [src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean][SemisimpleRepresentations]).
* {forward}`Representation.lsmul_equivariant_of_smul_twist` is adapted from
  [grh-lean](https://github.com/lsernau/grh-lean) (at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
  Anthropic, PBC), [src/Lib/PadicHodge/Characters.lean][Characters] (the source's twist-pairing
  decomposition lemma).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SemisimpleRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean
[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
-/

public section

open scoped TensorProduct

namespace Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w}

section CommSemiring

variable [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- *The twist of a representation by a linear character*: the same carrier, with $`\rho g` rescaled
by the unit $`\chi g`. It is the tensor product with the one-dimensional representation of {lean}`χ`
({forward}`Representation.tprodEquivCharTwist`), with the line absorbed. -/
def charTwist (χ : G →* kˣ) (ρ : Representation k G V) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      smul_smul, mul_comm]

@[simp]
theorem charTwist_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    charTwist χ ρ g = (χ g : k) • ρ g :=
  (rfl)

theorem charTwist_apply_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) (v : V) :
    charTwist χ ρ g v = (χ g : k) • ρ g v :=
  (rfl)

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem charTwist_one (ρ : Representation k G V) : charTwist (1 : G →* kˣ) ρ = ρ :=
  MonoidHom.ext fun _ => by simp

/-- Twisting twice multiplies the characters: the twists are an action of {lean}`G →* kˣ`. -/
theorem charTwist_charTwist (χ ψ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ (charTwist ψ ρ) = charTwist (χ * ψ) ρ :=
  MonoidHom.ext fun g => LinearMap.ext fun v => by
    simp [mul_smul]

/-- Twisting by $`\chi^{-1}` and then by {lean}`χ` gives back the representation. -/
@[simp]
theorem charTwist_charTwist_inv (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ (charTwist χ⁻¹ ρ) = ρ := by
  rw [charTwist_charTwist, (mul_inv_cancel χ : χ * χ⁻¹ = 1), charTwist_one]

/-- Twisting by {lean}`χ` and then by $`\chi^{-1}` gives back the representation. -/
@[simp]
theorem charTwist_inv_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ⁻¹ (charTwist χ ρ) = ρ := by
  rw [charTwist_charTwist, (inv_mul_cancel χ : χ⁻¹ * χ = 1), charTwist_one]

/-- Restricting a twist along a monoid homomorphism {lean}`f` gives the twist of the restriction by
{lean}`χ.comp f`. -/
theorem charTwist_comp {H : Type*} [Monoid H] (χ : G →* kˣ) (ρ : Representation k G V)
    (f : H →* G) : (charTwist χ ρ).comp f = charTwist (χ.comp f) (ρ.comp f) :=
  MonoidHom.ext fun _ => by simp

/-- Twisting the trivial representation of the coefficient line by {lean}`χ` gives the
one-dimensional representation of {lean}`χ`. So the one-dimensional representations are the twists
of the trivial one, and {name}`Representation.charTwist` extends
{name}`Representation.ofLinearCharacter`. -/
@[simp]
theorem charTwist_trivial (χ : G →* kˣ) :
    charTwist χ (trivial k G k) = ofLinearCharacter χ :=
  MonoidHom.ext fun _ => LinearMap.ext fun x => by
    simp [ofLinearCharacter_apply, smul_eq_mul]

/-- On the group algebra, the twist of {lean}`ρ` by {lean}`χ` acts through the twist of $`k[G]` by
{lean}`χ`: an element $`x : k[G]` acts on {lean}`charTwist χ ρ` as {lean}`MonoidAlgebra.charTwist χ`
applied to $`x` acts on {lean}`ρ`. -/
theorem asAlgebraHom_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).asAlgebraHom = ρ.asAlgebraHom.comp (MonoidAlgebra.charTwist χ).toAlgHom :=
  MonoidAlgebra.algHom_ext (fun g ↦ by simp) (AlgHom.ext fun a ↦ by simp)

/-- Twisting by a unit-valued character does not change the linear span of the operators. -/
@[simp]
theorem span_range_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    Submodule.span k (Set.range (charTwist χ ρ)) = Submodule.span k (Set.range ρ) := by
  rw [← toSubmodule_range_asAlgebraHom, ← toSubmodule_range_asAlgebraHom,
    asAlgebraHom_charTwist, AlgHom.range_comp,
    (AlgHom.range_eq_top _).mpr (MonoidAlgebra.charTwist χ).surjective, Algebra.map_top]

/-- Nondegeneracy of the trace pairing on the span of a representation, tested against the
spanning family of operators, is unchanged by a linear character twist. -/
theorem trace_nondegenerate_charTwist_iff (χ : G →* kˣ) (ρ : Representation k G V) :
    (∀ x ∈ Submodule.span k (Set.range (charTwist χ ρ)),
      (∀ g, LinearMap.trace k V (x * charTwist χ ρ g) = 0) → x = 0) ↔
    (∀ x ∈ Submodule.span k (Set.range ρ),
      (∀ g, LinearMap.trace k V (x * ρ g) = 0) → x = 0) := by
  simp only [span_range_charTwist, charTwist_apply, mul_smul_comm, map_smul, smul_eq_mul,
    Units.mul_right_eq_zero]

/-- A submodule stable under {lean}`ρ` is stable under any twist of {lean}`ρ`. -/
theorem charTwist_apply_mem_of_apply_mem {χ : G →* kˣ} {ρ : Representation k G V}
    {p : Submodule k V} (hp : ∀ (g : G) ⦃v : V⦄, v ∈ p → ρ g v ∈ p) (g : G) ⦃v : V⦄ (hv : v ∈ p) :
    charTwist χ ρ g v ∈ p :=
  p.smul_mem _ (hp g hv)

/-- Conversely a submodule stable under a twist of {lean}`ρ` is stable under {lean}`ρ`, the
character values being units. -/
theorem apply_mem_of_charTwist_apply_mem {χ : G →* kˣ} {ρ : Representation k G V}
    {p : Submodule k V} (hp : ∀ (g : G) ⦃v : V⦄, v ∈ p → charTwist χ ρ g v ∈ p) (g : G) ⦃v : V⦄
    (hv : v ∈ p) : ρ g v ∈ p := by
  have h := p.smul_mem ((χ g)⁻¹ : kˣ) (hp g hv)
  rwa [charTwist_apply_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul] at h

variable (χ : G →* kˣ) (ρ : Representation k G V)

/-- *A twist has the same subrepresentations as the representation it twists*, by the identity on
carriers: the character values are units, so they scale a stable submodule into itself and back. -/
def subrepresentationCharTwistOrderIso : Subrepresentation (charTwist χ ρ) ≃o Subrepresentation ρ
    where
  toFun p := ⟨p.toSubmodule, apply_mem_of_charTwist_apply_mem p.apply_mem_toSubmodule⟩
  invFun p := ⟨p.toSubmodule, charTwist_apply_mem_of_apply_mem p.apply_mem_toSubmodule⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem toSubmodule_subrepresentationCharTwistOrderIso (p : Subrepresentation (charTwist χ ρ)) :
    (subrepresentationCharTwistOrderIso χ ρ p).toSubmodule = p.toSubmodule :=
  (rfl)

@[simp]
theorem toSubmodule_subrepresentationCharTwistOrderIso_symm (p : Subrepresentation ρ) :
    ((subrepresentationCharTwistOrderIso χ ρ).symm p).toSubmodule = p.toSubmodule :=
  (rfl)

/-- *{name}`TensorProduct.lid` carries the action of
$`(\operatorname{ofLinearCharacter}(\chi)) \otimes \rho` to the action of {lean}`ρ` rescaled by
{lean}`χ`.* This is the equivariance datum behind {forward}`Representation.tprodEquivCharTwist`,
recorded on elements so that it can be used without unfolding that equivalence. -/
theorem lid_ofLinearCharacter_tprod_apply (g : G) (x : k ⊗[k] V) :
    _root_.TensorProduct.lid k V (((ofLinearCharacter χ).tprod ρ) g x)
      = (χ g : k) • ρ g (_root_.TensorProduct.lid k V x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul c v =>
    simp only [tprod_apply, _root_.TensorProduct.map_tmul, ofLinearCharacter_apply,
      _root_.TensorProduct.lid_tmul, map_smul, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- *The tensor product with the one-dimensional representation of a character is the twist by that
character*, along {name}`TensorProduct.lid`. This is the identification that lets the twist be read
as the usual tensor product $`\chi \otimes \rho`, and conversely lets a tensor product with a line
be computed on the original carrier. -/
noncomputable def tprodEquivCharTwist :
    ((ofLinearCharacter χ).tprod ρ).Equiv (charTwist χ ρ) :=
  .mk (_root_.TensorProduct.lid k V) fun g =>
    LinearMap.ext fun x => lid_ofLinearCharacter_tprod_apply χ ρ g x

@[simp]
theorem toLinearMap_tprodEquivCharTwist :
    (tprodEquivCharTwist χ ρ).toLinearMap = (_root_.TensorProduct.lid k V).toLinearMap :=
  (rfl)

@[simp]
theorem tprodEquivCharTwist_tmul (x : k) (v : V) :
    tprodEquivCharTwist χ ρ (x ⊗ₜ[k] v) = x • v :=
  (rfl)

/-- The inverse of {name}`Representation.tprodEquivCharTwist` puts the line $`1` in front. -/
@[simp]
theorem tprodEquivCharTwist_symm_apply (v : V) :
    (tprodEquivCharTwist χ ρ).symm v = (1 : k) ⊗ₜ[k] v :=
  (rfl)

/-- *The multiplication {name}`TensorProduct.lid` for $`k` over $`k` carries the action of the
tensor product of the lines of {lean}`χ₁` and {lean}`χ₂` to the action on the line of
$`\chi_1 \chi_2`.* This is the equivariance datum behind
{forward}`Representation.ofLinearCharacterTprodEquiv`, recorded on elements so that it can be used
without unfolding that equivalence. -/
theorem lid_ofLinearCharacter_tprod_ofLinearCharacter_apply (χ₁ χ₂ : G →* kˣ) (g : G)
    (x : k ⊗[k] k) :
    _root_.TensorProduct.lid k k (((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) g x)
      = ofLinearCharacter (χ₁ * χ₂) g (_root_.TensorProduct.lid k k x) := by
  simpa [mul_assoc] using lid_ofLinearCharacter_tprod_apply χ₁ (ofLinearCharacter χ₂) g x

/-- *The tensor product of two lines is the line of the product character*, along the multiplication
{lean}`(_root_.TensorProduct.lid k k : k ⊗[k] k ≃ₗ[k] k)`. This is the unbundled form of
{name (scope := "TauCeti.RepresentationTheory.LinearCharacter.Tensor")}`FDRep.ofTensorOfIso`, over
any commutative semiring. -/
noncomputable def ofLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ) :
    ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)).Equiv (ofLinearCharacter (χ₁ * χ₂)) :=
  .mk (_root_.TensorProduct.lid k k) fun g ↦
    LinearMap.ext (lid_ofLinearCharacter_tprod_ofLinearCharacter_apply χ₁ χ₂ g)

/-- The linear equivalence underlying {name}`Representation.ofLinearCharacterTprodEquiv` is the
multiplication {name}`TensorProduct.lid` for $`k` over $`k`. -/
@[simp]
theorem toLinearEquiv_ofLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ) :
    (ofLinearCharacterTprodEquiv χ₁ χ₂).toLinearEquiv = _root_.TensorProduct.lid k k :=
  (rfl)

@[simp]
theorem ofLinearCharacterTprodEquiv_tmul (χ₁ χ₂ : G →* kˣ) (x y : k) :
    ofLinearCharacterTprodEquiv χ₁ χ₂ (x ⊗ₜ y) = x * y := by
  simp [ofLinearCharacterTprodEquiv]

@[simp]
theorem ofLinearCharacterTprodEquiv_symm_apply (χ₁ χ₂ : G →* kˣ) (x : k) :
    (ofLinearCharacterTprodEquiv χ₁ χ₂).symm x = 1 ⊗ₜ x := by
  simp [ofLinearCharacterTprodEquiv]

/-- *{name}`TensorProduct.rid` carries the action of
$`\rho \otimes (\operatorname{ofLinearCharacter}(\chi))` to the action of {lean}`ρ` rescaled by
{lean}`χ`.* This is the mirror of {name}`Representation.lid_ofLinearCharacter_tprod_apply` for a
line on the right, and the equivariance datum behind
{forward}`Representation.tprodOfLinearCharacterEquivCharTwist`. -/
theorem rid_tprod_ofLinearCharacter_apply (g : G) (x : V ⊗[k] k) :
    _root_.TensorProduct.rid k V ((ρ.tprod (ofLinearCharacter χ)) g x)
      = (χ g : k) • ρ g (_root_.TensorProduct.rid k V x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul v c =>
    simp only [tprod_apply, _root_.TensorProduct.map_tmul, ofLinearCharacter_apply,
      _root_.TensorProduct.rid_tmul, map_smul, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- *The tensor product with the one-dimensional representation of a character on the right is also
the twist by that character*, along {name}`TensorProduct.rid`: the mirror of
{name}`Representation.tprodEquivCharTwist`, so that a consumer holding $`\rho \otimes \chi` reaches
the twist theory without flipping the factors first. -/
noncomputable def tprodOfLinearCharacterEquivCharTwist :
    (ρ.tprod (ofLinearCharacter χ)).Equiv (charTwist χ ρ) :=
  .mk (_root_.TensorProduct.rid k V) fun g =>
    LinearMap.ext fun x => rid_tprod_ofLinearCharacter_apply χ ρ g x

@[simp]
theorem toLinearMap_tprodOfLinearCharacterEquivCharTwist :
    (tprodOfLinearCharacterEquivCharTwist χ ρ).toLinearMap
      = (_root_.TensorProduct.rid k V).toLinearMap :=
  (rfl)

@[simp]
theorem tprodOfLinearCharacterEquivCharTwist_tmul (v : V) (x : k) :
    tprodOfLinearCharacterEquivCharTwist χ ρ (v ⊗ₜ[k] x) = x • v :=
  (rfl)

/-- The inverse of {name}`Representation.tprodOfLinearCharacterEquivCharTwist` tensors with $`1` on
the right. -/
@[simp]
theorem tprodOfLinearCharacterEquivCharTwist_symm_apply (v : V) :
    (tprodOfLinearCharacterEquivCharTwist χ ρ).symm v = v ⊗ₜ[k] (1 : k) :=
  (rfl)

variable {W : Type*} [AddCommMonoid W] [Module k W] {ρ} {σ : Representation k G W}

/-- *A common twist does not change which linear maps intertwine*: a linear map intertwines
{lean}`charTwist χ ρ g` with {lean}`charTwist χ σ g` exactly when it intertwines {lean}`ρ g` with
{lean}`σ g`, the unit {lean}`χ g` occurring on both sides. -/
theorem comp_charTwist_eq_charTwist_comp_iff (f : V →ₗ[k] W) (g : G) :
    f ∘ₗ charTwist χ ρ g = charTwist χ σ g ∘ₗ f ↔ f ∘ₗ ρ g = σ g ∘ₗ f := by
  refine ⟨fun hf => LinearMap.ext fun v => ?_, fun hf => LinearMap.ext fun v => ?_⟩
  · have h := congr(((χ g)⁻¹ : kˣ) • $hf v)
    simpa [charTwist_apply_apply, ← Units.smul_def] using h
  · simpa [charTwist_apply_apply] using congr((χ g : k) • $hf v)

namespace IntertwiningMap

/-- *Intertwining maps are unchanged by a common twist*: a linear map intertwines {lean}`ρ` and
{lean}`σ` exactly when it intertwines {lean}`charTwist χ ρ` and {lean}`charTwist χ σ`
({name}`Representation.comp_charTwist_eq_charTwist_comp_iff`), so the two spaces of intertwining
maps are identified, keeping the underlying linear map. -/
def charTwistLinearEquiv :
    IntertwiningMap ρ σ ≃ₗ[k] IntertwiningMap (charTwist χ ρ) (charTwist χ σ) where
  toFun f := ⟨f.toLinearMap, fun g => (comp_charTwist_eq_charTwist_comp_iff χ _ g).mpr
      (f.isIntertwining' g)⟩
  invFun f := ⟨f.toLinearMap, fun g => (comp_charTwist_eq_charTwist_comp_iff χ _ g).mp
      (f.isIntertwining' g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_charTwistLinearEquiv (f : IntertwiningMap ρ σ) :
    ⇑(charTwistLinearEquiv χ f) = ⇑f :=
  (rfl)

@[simp]
theorem coe_charTwistLinearEquiv_symm (f : IntertwiningMap (charTwist χ ρ) (charTwist χ σ)) :
    ⇑((charTwistLinearEquiv χ).symm f) = ⇑f :=
  (rfl)

end IntertwiningMap

namespace Equiv

/-- Twist both representations in an equivariant equivalence by a common character,
keeping the underlying linear equivalence. -/
def charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (Representation.charTwist χ ρ).Equiv (Representation.charTwist χ σ) :=
  .mk e.toLinearEquiv fun g ↦
    (comp_charTwist_eq_charTwist_comp_iff χ _ g).mpr (e.toIntertwiningMap.isIntertwining' g)

/-- Forgetting invertibility commutes with a common character twist. -/
@[simp]
theorem toIntertwiningMap_charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (e.charTwist χ).toIntertwiningMap =
      IntertwiningMap.charTwistLinearEquiv χ e.toIntertwiningMap :=
  (rfl)

/-- A common character twist preserves the underlying linear equivalence. -/
@[simp]
theorem toLinearEquiv_charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (e.charTwist χ).toLinearEquiv = e.toLinearEquiv :=
  (rfl)

/-- A common character twist preserves evaluation of an equivariant equivalence. -/
@[simp]
theorem charTwist_apply (e : ρ.Equiv σ) (χ : G →* kˣ) (v : V) :
    e.charTwist χ v = e v :=
  (rfl)

/-- A common character twist preserves inverse evaluation of an equivariant equivalence. -/
@[simp]
theorem charTwist_symm_apply (e : ρ.Equiv σ) (χ : G →* kˣ) (w : W) :
    (e.charTwist χ).symm w = e.symm w :=
  (rfl)

end Equiv

end CommSemiring

section Group

variable [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V] (χ : G →* kˣ)
  (ρ : Representation k G V)

/-- A vector fixed by $`\rho g` is fixed by the twist $`\chi g \cdot \rho g` when $`g` is in the
kernel of {lean}`χ`. -/
theorem ker_inf_stabilizer_le_stabilizer_charTwist (v : V) :
    χ.ker ⊓ ρ.stabilizer v ≤ (charTwist χ ρ).stabilizer v := fun g hg ↦ by
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, mem_stabilizer] at hg
  simp [mem_stabilizer, hg.1, hg.2]

/-- An element in the kernels of {lean}`χ` and of {lean}`ρ` is in the kernel of the twist. -/
theorem ker_inf_ker_le_ker_charTwist : χ.ker ⊓ ρ.ker ≤ (charTwist χ ρ).ker := fun g hg ↦ by
  simp [MonoidHom.mem_ker.mp hg.1, MonoidHom.mem_ker.mp hg.2]

/-- On a subgroup inside the kernel of {lean}`χ`, the twist by {lean}`χ` restricts to {lean}`ρ`. -/
@[simp]
theorem charTwist_comp_subtype_of_le_ker {U : Subgroup G} (hU : U ≤ χ.ker) :
    (charTwist χ ρ).comp U.subtype = ρ.comp U.subtype := by
  have hχU : χ.comp U.subtype = 1 := MonoidHom.ext fun g ↦ MonoidHom.mem_ker.1 (hU g.property)
  rw [charTwist_comp, hχU, charTwist_one]

end Group

section Invariants

variable [CommRing k] [Group G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)

/-- *A character moving every vector fixes none.* Let {lean}`G` act on a module {lean}`V` through
the character {lean}`χ`, {lean}`g` acting as multiplication by {lean}`χ g`. If $`\chi g - 1` acts
injectively on {lean}`V` for some {lean}`g`, the invariants are zero, since an invariant $`v` has
$`(\chi g - 1) \cdot v = 0`. For a sign character this applies as soon as {lean}`χ g = -1` and
multiplication by $`2` is injective on {lean}`V`. For the trivial character the twist is the trivial
representation, whose invariants are all of {lean}`V`. -/
theorem invariants_charTwist_trivial_eq_bot {g : G} (hg : IsSMulRegular V ((χ g : k) - 1)) :
    (charTwist χ (trivial k G V)).invariants = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot k).2 <| hg ?_
  have hv' : (χ g : k) • v = v := by simpa [charTwist_apply_apply] using hv g
  simp only [smul_zero, sub_smul, one_smul, hv', sub_self]

end Invariants

section CommRing

variable [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)

/-- *The character of a twist is the pointwise product* of the twisting character with the
character of the representation. This uses only linearity of the trace, with no freeness or
finiteness assumption on {lean}`V`. -/
@[simp]
theorem char_charTwist (ρ : Representation k G V) (g : G) :
    (charTwist χ ρ).character g = (χ g : k) * ρ.character g := by
  rw [character, character, charTwist_apply, map_smul, smul_eq_mul]

/-- *A character moving every vector is not the trivial action.* If $`\chi g - 1` acts injectively
on a nonzero module {lean}`V` for some {lean}`g`, then {lean}`G` acting on {lean}`V` through
{lean}`χ` is not equivalent to the trivial representation: an equivalence $`\varphi` would give
$`\varphi ((\chi g - 1) \cdot v) = 0` for every $`v`. Over a field the hypothesis is just
{lean}`χ g ≠ 1`. -/
theorem isEmpty_equiv_charTwist_trivial [Nontrivial V] {g : G}
    (hg : IsSMulRegular V ((χ g : k) - 1)) :
    IsEmpty ((charTwist χ (trivial k G V)).Equiv (trivial k G V)) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
  rw [trivial_apply, Equiv.coe_toIntertwiningMap, charTwist_apply_apply, trivial_apply] at h
  refine hv (hg (?_ : ((χ g : k) - 1) • v = ((χ g : k) - 1) • 0))
  rw [smul_zero, sub_smul, one_smul, sub_eq_zero]
  exact φ.toLinearEquiv.injective (by simpa using h)

end CommRing

section Field

variable [Field k] [Monoid G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)
  (ρ : Representation k G V)

/-- *A twist of an irreducible representation is irreducible*, and only a twist of an irreducible
one is: twisting by a character does not change the lattice of subrepresentations. -/
@[simp]
theorem isIrreducible_charTwist_iff : (charTwist χ ρ).IsIrreducible ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (subrepresentationCharTwistOrderIso χ ρ)

/-- The instance form of {name}`Representation.isIrreducible_charTwist_iff`: a twist of an
irreducible representation is irreducible. -/
instance isIrreducible_charTwist [ρ.IsIrreducible] : (charTwist χ ρ).IsIrreducible :=
  (isIrreducible_charTwist_iff χ ρ).mpr ‹_›

variable {χ ρ} in
/-- *A twist of a representation with finite multiplicities has finite multiplicities*: the
intertwining maps from an irreducible $`\sigma` to the twist of {lean}`ρ` by {lean}`χ` are those
from the irreducible twist of $`\sigma` by $`\chi^{-1}` to {lean}`ρ`. -/
theorem HasFiniteMultiplicities.charTwist (hρ : ρ.HasFiniteMultiplicities) :
    (charTwist χ ρ).HasFiniteMultiplicities := by
  rw [hasFiniteMultiplicities_iff]
  intro U hU
  have : (Representation.charTwist χ⁻¹ U.toRepresentation).IsIrreducible :=
    (isIrreducible_charTwist_iff _ _).2 hU
  have := hρ.finiteDimensional (Representation.charTwist χ⁻¹ U.toRepresentation)
  have := (IntertwiningMap.charTwistLinearEquiv χ
    (ρ := Representation.charTwist χ⁻¹ U.toRepresentation) (σ := ρ)).finiteDimensional
  rwa [charTwist_charTwist_inv] at this

/-- *A twist has finite multiplicities exactly when the representation does.* -/
@[simp]
theorem hasFiniteMultiplicities_charTwist_iff :
    (charTwist χ ρ).HasFiniteMultiplicities ↔ ρ.HasFiniteMultiplicities := by
  refine ⟨fun h ↦ ?_, HasFiniteMultiplicities.charTwist⟩
  have := h.charTwist (χ := χ⁻¹)
  rwa [charTwist_inv_charTwist] at this

end Field

section ScalarTwist

variable {F G R V : Type*} [CommSemiring F] [Monoid G] [Semiring R] [Algebra F R]
  [AddCommMonoid V] [Module F V] [Module R V] [IsScalarTower F R V]

/-- Scalar multiplication $`(a, v) \mapsto a \cdot v` is {lean}`G`-equivariant from
$`(\rho_{\mu}, \rho)` to the character twist {lean}`ρ'` ({lean}`ρ' g v = μ g • ρ g v`). -/
theorem lsmul_equivariant_of_smul_twist {ρ_μ : Representation F G R}
    {ρ ρ' : Representation F G V} {μ : G → R} (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (g : G) (a : R) (v : V) :
    Algebra.lsmul F F V (ρ_μ g a) (ρ g v) = ρ' g (Algebra.lsmul F F V a v) := by
  simp [hμ, hρ', hρR]

end ScalarTwist

end Representation
