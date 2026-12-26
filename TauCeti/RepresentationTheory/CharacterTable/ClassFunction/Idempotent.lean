/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Central idempotents attached to class functions and irreducible characters

To any class function $`f \in \operatorname{ClassFunction}(k, G)` on a finite group $`G` over a
field $`k`, this file attaches the central group-algebra element

$`e_f = (|G|^{-1} f(1)) \cdot \sum_g f(g^{-1})\, g`

({forward}`TauCeti.Representation.classFunctionIdempotent` and its central counterpart
{forward}`TauCeti.Representation.classFunctionIdempotentCenter`). Unlike
{name}`TauCeti.Representation.primitiveCentralIdempotent`, which takes a bundled representation
$`\rho`, this construction takes only the class function $`f` itself, so it applies directly to
families of characters indexed by algebraic data (such as Green's label characters $`\Xi_c` on
$`\operatorname{GL}_n(\mathbb{F}_q)`).

When $`f = \operatorname{ofCharacter}(\rho)`
({name}`TauCeti.ClassFunction.ofCharacter`), the element agrees with
$`\operatorname{primitiveCentralIdempotent}(\rho)`; over $`\mathbb{C}`, when $`f` is a virtual
character, $`f(g^{-1}) = \operatorname{star}(f(g))` recovers the Hermitian coefficient formula
$`(f(1) / |G|) \cdot \operatorname{star}(f(g))`. Over an algebraically closed field $`k` in which
$`|G|` is invertible, any family of class functions whose nonzero entries are distinct irreducible
characters yields a family of pairwise orthogonal central idempotents.

## Main definitions

* {forward}`TauCeti.Representation.classFunctionIdempotentCenter`: the central element
  $`(|G|^{-1} f(1)) \cdot \sum_g f(g^{-1})\, g` in the center {name}`Subalgebra.center` of $`k[G]`
  over $`k` attached to a class function $`f`.
* {forward}`TauCeti.Representation.classFunctionIdempotent`: the same element in $`k[G]`.

## Main statements

* {forward}`TauCeti.Representation.classFunctionIdempotentCenter_coe`,
  {forward}`TauCeti.Representation.classFunctionIdempotent_mem_center`,
  {forward}`TauCeti.Representation.classFunctionIdempotent_coeff`,
  {forward}`TauCeti.Representation.classFunctionIdempotent_eq_sum`,
  {forward}`TauCeti.Representation.classFunctionIdempotent_zero`,
  {forward}`TauCeti.Representation.classFunctionIdempotentCenter_zero`: centrality, coefficient,
  sum, and zero formulas.
* {forward}`Representation.classFunctionIdempotent_ofCharacter`,
  {forward}`Representation.classFunctionIdempotentCenter_ofCharacter`: agreement with
  {name}`TauCeti.Representation.primitiveCentralIdempotent` on representation characters.
* {forward}`TauCeti.Representation.classFunctionIdempotent_coeff_of_mem_virtualCharacters`: over
  $`\mathbb{C}`, the coefficients of a virtual character's element are
  $`(f(1) / |G|) \cdot \operatorname{star}(f(g))`.
* {forward}`TauCeti.Representation.classFunctionIdempotent_mul_classFunctionIdempotent`,
  {forward}`TauCeti.Representation.isIdempotentElem_classFunctionIdempotent`,
  {forward}`TauCeti.Representation.classFunctionIdempotent_ne_zero`: product law, idempotency, and
  nonvanishing for irreducible characters.
* {forward}`TauCeti.Representation.orthogonalIdempotents_classFunctionIdempotent`,
  {forward}`TauCeti.Representation.orthogonalIdempotents_classFunctionIdempotentCenter`:
  orthogonality for families of class functions whose nonzero entries are distinct irreducible
  characters.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/LocalGL/Green/LabelCharacters.lean][LabelCharacters] (the source's label idempotent,
its agreement with the primitive central idempotent, its orthogonality lemma,
the class-function property of its coefficients), generalized from Green's label characters on
$`\operatorname{GL}_n(k)` over $`\mathbb{C}` to arbitrary class functions and irreducible-character
families on any finite group $`G` over a field $`k`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LabelCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Green/LabelCharacters.lean
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

namespace Representation

universe u v w

section Basic

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

open scoped Classical in
/-- The central group-algebra element $`(|G|^{-1} f(1)) \cdot \sum_g f(g^{-1})\, g` attached to a
class function {lean}`f : ClassFunction k G`, read as an element of
{lean}`Subalgebra.center k k[G]`. -/
noncomputable def classFunctionIdempotentCenter (f : ClassFunction k G) :
    Subalgebra.center k k[G] :=
  ((Nat.card G : k)⁻¹ * f.val 1) •
    ofConjClassesCenter (ClassFunction.toConjClasses (ClassFunction.invMap f))

/-- The group-algebra element $`(|G|^{-1} f(1)) \cdot \sum_g f(g^{-1})\, g` attached to a class
function {lean}`f`.
-/
noncomputable def classFunctionIdempotent (f : ClassFunction k G) : k[G] :=
  classFunctionIdempotentCenter f

/-- Coercing {lean}`classFunctionIdempotentCenter f` to $`k[G]` yields
{lean}`classFunctionIdempotent f`. -/
@[simp]
theorem classFunctionIdempotentCenter_coe (f : ClassFunction k G) :
    (classFunctionIdempotentCenter f : k[G]) = classFunctionIdempotent f :=
  (rfl)

/-- The element attached to a class function lies in the centre of the group algebra. -/
theorem classFunctionIdempotent_mem_center (f : ClassFunction k G) :
    classFunctionIdempotent f ∈ Subalgebra.center k k[G] :=
  (classFunctionIdempotentCenter f).property

/-- The coefficient of {lean}`g` in {lean}`classFunctionIdempotent f` is $`|G|^{-1} f(1) f(g^{-1})`.
-/
@[simp]
theorem classFunctionIdempotent_coeff (f : ClassFunction k G) (g : G) :
    (classFunctionIdempotent f).coeff g = (Nat.card G : k)⁻¹ * f.val 1 * f.val g⁻¹ := by
  classical
  simp [classFunctionIdempotent, classFunctionIdempotentCenter, ClassFunction.invMap_apply]

/-- Sum expansion
{lean}`classFunctionIdempotent f = ∑ g, MonoidAlgebra.single g ((Nat.card G : k)⁻¹ * f.val 1 * f.val g⁻¹)`.
-/
theorem classFunctionIdempotent_eq_sum (f : ClassFunction k G) :
    classFunctionIdempotent f =
      ∑ g : G, MonoidAlgebra.single g ((Nat.card G : k)⁻¹ * f.val 1 * f.val g⁻¹) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]

/-- The element attached to the zero class function is $`0`. -/
@[simp]
theorem classFunctionIdempotent_zero :
    classFunctionIdempotent (0 : ClassFunction k G) = 0 := by
  ext g
  simp

/-- The central element attached to the zero class function is $`0`. -/
@[simp]
theorem classFunctionIdempotentCenter_zero :
    classFunctionIdempotentCenter (0 : ClassFunction k G) = 0 := by
  apply Subtype.ext
  exact classFunctionIdempotent_zero

/-- On the character of a representation {lean}`ρ`, {name}`classFunctionIdempotent` agrees with
{lean}`TauCeti.Representation.primitiveCentralIdempotent ρ`. -/
theorem _root_.Representation.classFunctionIdempotent_ofCharacter {V : Type w} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) :
    classFunctionIdempotent (ClassFunction.ofCharacter ρ) = primitiveCentralIdempotent ρ := by
  ext g
  simp [ClassFunction.ofCharacter_apply]

/-- On the character of a representation {lean}`ρ`, {name}`classFunctionIdempotentCenter` agrees
with {lean}`TauCeti.Representation.primitiveCentralIdempotentCenter ρ`. -/
theorem _root_.Representation.classFunctionIdempotentCenter_ofCharacter {V : Type w}
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    classFunctionIdempotentCenter (ClassFunction.ofCharacter ρ) =
      primitiveCentralIdempotentCenter ρ := by
  apply Subtype.ext
  rw [classFunctionIdempotentCenter_coe, primitiveCentralIdempotentCenter_coe]
  exact ρ.classFunctionIdempotent_ofCharacter

end Basic

section Complex

variable {G : Type v} [Group G] [Fintype G]

/-- Over $`\mathbb{C}`, for a virtual character {lean}`f`, the coefficient of {lean}`g` in
{lean}`classFunctionIdempotent f` is $`(f(1) / |G|) \cdot \operatorname{star}(f(g))`. -/
theorem classFunctionIdempotent_coeff_of_mem_virtualCharacters {f : ClassFunction ℂ G}
    (hf : (f : G → ℂ) ∈ virtualCharacters ℂ G) (g : G) :
    (classFunctionIdempotent f).coeff g = f.val 1 / Nat.card G * star (f.val g) := by
  rw [classFunctionIdempotent_coeff, ← conj_apply_of_mem_virtualCharacters hf g, div_eq_inv_mul,
    RCLike.star_def]

end Complex

section Orthogonality

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
  [IsAlgClosed k] [Invertible (Nat.card G : k)]

open scoped Classical in
/-- *Product law for irreducible-character idempotents*: for
$`f_1, f_2 \in \operatorname{irreducibleCharacters}(k, G)`, $`e_{f_1} \cdot e_{f_2}` equals
$`e_{f_1}` when $`f_1 = f_2` and $`0` otherwise. -/
theorem classFunctionIdempotent_mul_classFunctionIdempotent {f₁ f₂ : ClassFunction k G}
    (hf₁ : (f₁ : G → k) ∈ irreducibleCharacters k G)
    (hf₂ : (f₂ : G → k) ∈ irreducibleCharacters k G) :
    classFunctionIdempotent f₁ * classFunctionIdempotent f₂ =
      if f₁ = f₂ then classFunctionIdempotent f₁ else 0 := by
  obtain ⟨n₁, ρ₁, _, hρ₁⟩ := mem_irreducibleCharacters_iff.mp hf₁
  obtain ⟨n₂, ρ₂, _, hρ₂⟩ := mem_irreducibleCharacters_iff.mp hf₂
  have hf₁_eq : f₁ = ClassFunction.ofCharacter ρ₁ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ₁])
  have hf₂_eq : f₂ = ClassFunction.ofCharacter ρ₂ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ₂])
  rw [hf₁_eq, hf₂_eq, ρ₁.classFunctionIdempotent_ofCharacter,
    ρ₂.classFunctionIdempotent_ofCharacter,
    primitiveCentralIdempotent_mul_primitiveCentralIdempotent]
  by_cases h : Nonempty (ρ₁.Equiv ρ₂)
  · have heq : ClassFunction.ofCharacter ρ₁ = ClassFunction.ofCharacter ρ₂ :=
      Subtype.ext (funext fun g ↦ by
        rw [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply,
          _root_.Representation.char_iso h.some])
    rw [ite_eq_left h, ite_eq_left heq, primitiveCentralIdempotent_eq_of_nonempty_equiv ρ₁ ρ₂ h]
  · rw [ite_eq_right h, ite_eq_right]
    intro heq
    exact h (_root_.Representation.nonempty_equiv_of_character_eq_of_isIrreducible ρ₂ ρ₁
      (funext fun g ↦ by
        rw [← ClassFunction.ofCharacter_apply, ← ClassFunction.ofCharacter_apply, heq]))

/-- The element attached to an irreducible character is idempotent. -/
theorem isIdempotentElem_classFunctionIdempotent {f : ClassFunction k G}
    (hf : (f : G → k) ∈ irreducibleCharacters k G) :
    IsIdempotentElem (classFunctionIdempotent f) := by
  classical
  rw [IsIdempotentElem, classFunctionIdempotent_mul_classFunctionIdempotent hf hf, ite_eq_left rfl]

/-- The element attached to an irreducible character is nonzero. -/
theorem classFunctionIdempotent_ne_zero {f : ClassFunction k G}
    (hf : (f : G → k) ∈ irreducibleCharacters k G) :
    classFunctionIdempotent f ≠ 0 := by
  obtain ⟨n, ρ, _, hρ⟩ := mem_irreducibleCharacters_iff.mp hf
  have hf_eq : f = ClassFunction.ofCharacter ρ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ])
  rw [hf_eq, ρ.classFunctionIdempotent_ofCharacter]
  exact primitiveCentralIdempotent_ne_zero ρ

/-- Any family of class functions whose nonzero entries are pairwise distinct irreducible
characters yields a family of orthogonal idempotents in $`k[G]`. -/
theorem orthogonalIdempotents_classFunctionIdempotent {ι : Type*} {f : ι → ClassFunction k G}
    (hf : ∀ i, f i = 0 ∨ (f i : G → k) ∈ irreducibleCharacters k G)
    (hinj : ∀ i j, f i ≠ 0 → f i = f j → i = j) :
    OrthogonalIdempotents fun i ↦ classFunctionIdempotent (f i) where
  idem i := by
    rcases hf i with h0 | hirr
    · simp [h0, IsIdempotentElem]
    · exact isIdempotentElem_classFunctionIdempotent hirr
  ortho i j hij := by
    rcases hf i with hi0 | hi_irr
    · simp [hi0]
    · rcases hf j with hj0 | hj_irr
      · simp [hj0]
      · classical
        have hne : f i ≠ f j := fun heq ↦ hij (hinj i j (fun h0 ↦
          classFunctionIdempotent_ne_zero hi_irr (by rw [h0, classFunctionIdempotent_zero])) heq)
        rw [classFunctionIdempotent_mul_classFunctionIdempotent hi_irr hj_irr, ite_eq_right hne]

/-- Any family of class functions whose nonzero entries are pairwise distinct irreducible
characters yields a family of orthogonal idempotents in {lean}`Subalgebra.center k k[G]`. -/
theorem orthogonalIdempotents_classFunctionIdempotentCenter {ι : Type*} {f : ι → ClassFunction k G}
    (hf : ∀ i, f i = 0 ∨ (f i : G → k) ∈ irreducibleCharacters k G)
    (hinj : ∀ i j, f i ≠ 0 → f i = f j → i = j) :
    OrthogonalIdempotents fun i ↦ classFunctionIdempotentCenter (f i) :=
  ⟨fun i ↦ Subtype.ext ((orthogonalIdempotents_classFunctionIdempotent hf hinj).idem i),
    fun _ _ hij ↦ Subtype.ext ((orthogonalIdempotents_classFunctionIdempotent hf hinj).ortho hij)⟩

end Orthogonality

end Representation

end TauCeti
