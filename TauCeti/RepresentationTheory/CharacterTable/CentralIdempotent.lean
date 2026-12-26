/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Cardinal.Finite
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive central idempotents of a group algebra

Attached to a representation $`\rho` of a finite group $`G` over a field $`k`, with character
$`\chi`, is the group-algebra element $`\sum_g \chi(g^{-1}) g`, called
{forward}`TauCeti.Representation.characterSum` here. Because the character is a class function, this
element is a combination of class sums, and it is built as one by
{name}`TauCeti.ofConjClassesCenter`, so its centrality comes for free. An irreducible representation
$`\sigma` therefore sees it as the single scalar recorded by the central character of
{module}`TauCeti.RepresentationTheory.CharacterTable.CentralCharacter`.

Two computations of one trace pin that scalar down. The trace of the action of
$`\sum_g \chi(g^{-1}) g` on $`\sigma` is the scalar times the degree $`\psi(1)` on one side and
$`\sum_g \chi(g^{-1}) \psi(g)` on the other, which the orthogonality relations of Mathlib's
{name}`Representation.char_orthonormal` evaluate to $`|G|` or to $`0` according to whether $`\rho`
and $`\sigma` are isomorphic. Two consequences follow. Taking $`\sigma = \rho`, the product of the
scalar with the degree $`\chi(1)` is $`|G|`, a unit, so *the degree of an irreducible representation
is itself a unit in $`k`*: the characteristic of $`k` divides no irreducible degree, which is what
makes dividing by degrees legitimate below. Rescaling then gives the *primitive central idempotent*

$`e_{\rho} = (\chi(1) / |G|) \sum_g \chi(g^{-1}) g`,

which acts as the identity on $`\rho` and as zero on every irreducible representation not isomorphic
to $`\rho`.

The multiplicative identities are obtained coefficient by coefficient rather than through a
Wedderburn decomposition. The coefficient of $`x` in
$`(\sum_g \chi(g^{-1}) g) \cdot (\sum_g \psi(g^{-1}) g)` is $`\sum_g \chi(g^{-1}) \psi(x^{-1} g)`,
which is exactly the trace of $`\sigma(x^{-1})` composed with the action of $`\sum_g \chi(g^{-1}) g`
on $`\sigma`; that action is a scalar when $`\sigma` is irreducible, so the trace collapses to a
multiple of $`\psi(x^{-1})`, the coefficient of $`x` in $`\sum_g \psi(g^{-1}) g`. Orthogonality of
the idempotents, and $`e_{\rho}^2 = e_{\rho}`, are then read off from the values of the central
character.

That the $`e_{\rho}` sum to $`1` needs the classification of the irreducible representations
indexing that sum, so it is not proved here but in
{module -checked}`TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition`, downstream
of the completeness of the irreducible characters.

## Main definitions

* {forward}`TauCeti.Representation.characterSum`: the group-algebra element
  $`\sum_g \chi(g^{-1}) g`, with {forward}`TauCeti.Representation.characterSumCenter` the same
  element read in the centre.
* {forward}`TauCeti.Representation.primitiveCentralIdempotent`: the element
  $`e_{\rho} = (\chi(1) / |G|) \sum_g \chi(g^{-1}) g` of a representation, with
  {forward}`TauCeti.Representation.primitiveCentralIdempotentCenter` the same element read in the
  centre.

## Main statements

* {forward}`TauCeti.Representation.characterSum_eq_sum`: the character sum is the sum
  $`\sum_g \chi(g^{-1}) g` over the group, with {forward}`TauCeti.Representation.characterSum_coeff`
  its coefficients and {forward}`TauCeti.Representation.characterSumCenter_eq_sum_classSumCenter`
  its expansion in the class sums, of which
  {forward}`TauCeti.Representation.primitiveCentralIdempotentCenter_eq_sum_classSumCenter` is the
  rescaled form for $`e_{\rho}`.
* {forward}`Representation.mul_characterSum_coeff`: the coefficient of
  $`a \cdot \operatorname{characterSum}(\rho)` at $`g` is
  $`\operatorname{Tr}(\rho(g^{-1}) \circ \rho(a))`.
* {forward}`TauCeti.Representation.characterSum_mul_characterSum`: multiplying by
  $`\sum_g \chi(g^{-1}) g` rescales the character sum of an irreducible representation by the scalar
  its central character records.
* {forward}`TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one`: that
  scalar, times the degree, is $`|G|` for isomorphic representations and $`0` otherwise.
* {forward}`Representation.isUnit_char_one`: the degree of an irreducible representation is a unit
  in $`k`.
* {forward}`TauCeti.Representation.primitiveCentralIdempotent_eq_of_nonempty_equiv`: $`e_{\rho}`
  depends only on the isomorphism class of $`\rho`.
* {forward}`TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter`: an
  irreducible representation sees $`e_{\rho}` as $`1` or as $`0` according to whether it is
  isomorphic to $`\rho`, with
  {forward}`TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter_self` the
  diagonal case.
* {forward}`TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent`: $`e_{\rho}` acts as the
  identity on $`\rho` and as zero on an irreducible representation not isomorphic to $`\rho`.
* {forward}`TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent`: the
  idempotents attached to non-isomorphic irreducible representations are orthogonal, with
  {forward}`TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent` the diagonal case
  and {forward}`TauCeti.Representation.primitiveCentralIdempotent_ne_zero` their nonvanishing.

## References

See J.-P. Serre, _Linear Representations of Finite Groups_, Section 2.6, or I. M. Isaacs, *Character
Theory of Finite Groups*, Theorem 2.12.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

namespace Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w} {W : Type*}
variable [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : Representation k G V) (σ : Representation k G W)

/-! ### The character sum -/

section Defs

variable [Fintype G]

open scoped Classical in
/-- The character sum $`\sum_g \chi(g^{-1}) g`, read as an element of the centre of the group
algebra.

Its coefficients $`g \mapsto \chi(g^{-1})` form a class function, so the element is assembled from
the class sums by {name}`TauCeti.ofConjClassesCenter`, which is where its centrality comes from;
{forward}`TauCeti.Representation.characterSum_eq_sum` recovers the formula $`\sum_g \chi(g^{-1}) g`.

Decidability of equality on {lean}`G` is only what indexes the class sums, so it is taken
classically rather than being a hypothesis of the definition. -/
noncomputable def characterSumCenter : Subalgebra.center k k[G] :=
  ofConjClassesCenter (ClassFunction.toConjClasses
    ⟨fun g => ρ.character g⁻¹, ClassFunction.mem_iff.mpr fun g h => by
      simpa [mul_assoc] using ρ.char_conj g⁻¹ h⟩)

/-- The group-algebra element $`\sum_g \chi(g^{-1}) g` attached to a representation with character
$`\chi`.

It is central because the character is a class function, and it is the unnormalized form of
{forward}`TauCeti.Representation.primitiveCentralIdempotent`. -/
noncomputable def characterSum : k[G] :=
  characterSumCenter ρ

/-- The underlying group-algebra element of the central character sum is the character sum. -/
@[simp]
theorem characterSumCenter_coe : (characterSumCenter ρ : k[G]) = characterSum ρ :=
  (rfl)

/-- The character sum lies in the centre of the group algebra. -/
theorem characterSum_mem_center : characterSum ρ ∈ Subalgebra.center k k[G] :=
  (characterSumCenter ρ).property

/-- The coefficients of $`\sum_g \chi(g^{-1}) g` are the character values at the inverses.

This is the simp normal form: the class-sum combination is evaluated. -/
@[simp]
theorem characterSum_coeff (g : G) : (characterSum ρ).coeff g = ρ.character g⁻¹ := by
  classical
  simp [characterSum, characterSumCenter]

/-- The character sum is the sum $`\sum_g \chi(g^{-1}) g` over the group. -/
theorem characterSum_eq_sum :
    characterSum ρ = ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]

/-- *The class-sum expansion of the character sum.* For any choice {lean}`r` of representatives of
the conjugacy classes, $`\sum_g \chi(g^{-1}) g` is the combination $`\sum_C \chi(r(C)^{-1}) K_C` of
the class sums $`K_C`.

This is the form in which the character sum is built, made available to consumers: the coefficients
$`g \mapsto \chi(g^{-1})` are constant on conjugacy classes, so only the value at one representative
of each class occurs. -/
theorem characterSumCenter_eq_sum_classSumCenter [DecidableEq G] (r : ConjClasses G → G)
    (hr : ∀ C, ConjClasses.mk (r C) = C) :
    characterSumCenter ρ =
      ∑ C : ConjClasses G, ρ.character (r C)⁻¹ • classSumCenter (k := k) C := by
  apply Subtype.ext
  ext g
  rw [characterSumCenter_coe]
  simp only [characterSum_coeff, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    classSumCenter_coe, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, classSum_coeff, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have key : ∀ {a b : G}, IsConj a b → ρ.character a⁻¹ = ρ.character b⁻¹ := by
    rintro a b h
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    simpa [mul_assoc] using (ρ.char_conj a⁻¹ c).symm
  exact (key (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)))).symm

/-- The action of the character sum of {lean}`ρ` on a representation {lean}`σ`, as a linear
combination of the operators of {lean}`σ`. -/
theorem asAlgebraHom_characterSum :
    σ.asAlgebraHom (characterSum ρ) = ∑ g : G, ρ.character g⁻¹ • σ g := by
  simp [characterSum_eq_sum, map_sum, _root_.Representation.asAlgebraHom_single]

/-- *Trace formula for multiplication by a character sum.* For any $`a : k[G]` and $`g : G`, the
coefficient of {lean}`g` in {lean}`a * characterSum ρ` is
$`\operatorname{Tr}(\rho(g^{-1}) \circ \rho(a))`. -/
theorem _root_.Representation.mul_characterSum_coeff (a : k[G]) (g : G) :
    (a * characterSum ρ).coeff g = LinearMap.trace k V (ρ g⁻¹ * ρ.asAlgebraHom a) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
    ρ.trace_mul_asAlgebraHom_eq_sum a g⁻¹]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, characterSum_coeff, mul_inv_rev, inv_inv]

end Defs

/-! ### Multiplying by a character sum -/

section Product

variable [Fintype G] [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible]

/-- *Multiplication by the character sum of {lean}`ρ`* rescales the character sum of an irreducible
{lean}`σ` by the scalar that the central character of {lean}`σ` records.

The coefficient of $`x` on the left is $`\sum_g \chi(g^{-1}) \psi(x^{-1} g)`, which
{name}`Representation.mul_characterSum_coeff` identifies with a trace; a central
element acts on an irreducible representation by a scalar, so that trace collapses to a multiple of
$`\psi(x^{-1})`, the coefficient of $`x` on the right. -/
theorem characterSum_mul_characterSum :
    characterSum ρ * characterSum σ =
      centralCharacter σ (characterSumCenter ρ) • characterSum σ := by
  ext x
  have hscalar : σ.asAlgebraHom (characterSum ρ) =
      centralCharacter σ (characterSumCenter ρ) • LinearMap.id := by
    rw [← characterSumCenter_coe ρ]
    exact asAlgebraHom_center σ (characterSumCenter ρ)
  rw [σ.mul_characterSum_coeff, hscalar, ← Module.End.one_eq_id, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul]
  simp [_root_.Representation.character]

end Product

/-! ### The scalar attached to a pair of irreducible representations -/

section Scalar

variable [Fintype G] [FiniteDimensional k W] [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- *The scalar by which the character sum of {lean}`ρ` acts on an irreducible {lean}`σ`.* In
division-free form: the value of the central character of {lean}`σ` on $`\sum_g \chi(g^{-1}) g`,
times the degree $`\psi(1)` of {lean}`σ`, is $`|G|` when {lean}`ρ` and {lean}`σ` are isomorphic and
$`0` otherwise.

This is the orthogonality relation of the irreducible characters, read through the central
character. -/
theorem centralCharacter_characterSumCenter_mul_character_one :
    centralCharacter σ (characterSumCenter ρ) * σ.character 1 =
      Nat.card G * (if Nonempty (ρ.Equiv σ) then 1 else 0) := by
  have htrace : LinearMap.trace k W (σ.asAlgebraHom (characterSum ρ)) =
      ∑ g : G, σ.character g * ρ.character g⁻¹ := by
    simpa only [_root_.map_one, one_mul, characterSum_coeff, smul_eq_mul, mul_comm] using
      σ.trace_mul_asAlgebraHom_eq_sum (characterSum ρ) 1
  have hcenter := trace_asAlgebraHom_center σ (characterSumCenter ρ)
  rw [characterSumCenter_coe, htrace, ← σ.char_one] at hcenter
  rw [← hcenter, ← _root_.Representation.char_orthonormal σ ρ, ← mul_assoc,
    mul_inv_cancel₀ (Invertible.ne_zero _), one_mul]

end Scalar

/-! ### The degree of an irreducible representation is a unit -/

section Degree

variable [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible]

/-- *The degree of an irreducible representation is a unit in the base field.* Over an
algebraically closed field whose characteristic does not divide $`|G|`, that characteristic divides
no irreducible degree.

This is the diagonal case of
{name}`TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one`: the degree
times the scalar by which the character sum acts is $`|G|`, which is a unit by hypothesis. -/
theorem _root_.Representation.isUnit_char_one : IsUnit (ρ.character 1) := by
  classical
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have h := centralCharacter_characterSumCenter_mul_character_one ρ ρ
  rw [ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩, mul_one] at h
  exact isUnit_of_mul_isUnit_right (h ▸ isUnit_of_invertible (Nat.card G : k))

end Degree

/-! ### The primitive central idempotents -/

section Idempotent

variable [Fintype G]

/-- *The primitive central idempotent* $`e_{\rho} = (\chi(1) / |G|) \sum_g \chi(g^{-1}) g` attached
to a representation {lean}`ρ` with character $`\chi`, over any field.

For an irreducible representation over an algebraically closed field whose characteristic does not
divide $`|G|`, it is the Wedderburn projector onto the block of {lean}`ρ`: it acts as the identity
on {lean}`ρ` and as zero on every irreducible representation not isomorphic to {lean}`ρ`, by
{forward}`TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent`, and it is idempotent by
{forward}`TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent`. More generally, when
$`|G|` is invertible in {lean}`k` and {lean}`ρ` stays irreducible over an algebraically closed
extension of {lean}`k`, it is idempotent by
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split")}`Representation.isIdempotentElem_primitiveCentralIdempotent_of_baseChange`.
Such hypotheses are carried by the theorems rather than by the definition, which is the bare formula
and need not be idempotent: the element attached to $`\rho \oplus \rho` is $`4 e_{\rho}`, since its
character is $`2 \chi`. When $`|G|` is zero in {lean}`k` the inverse $`(|G| : k)^{-1}` is $`0`, so
the element is $`0`. Use {name}`TauCeti.Representation.characterSum` for the unnormalized element
$`\sum_g \chi(g^{-1}) g`. -/
noncomputable def primitiveCentralIdempotent : k[G] :=
  ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSum ρ

/-- The primitive central idempotent is the character sum rescaled by $`\chi(1) / |G|`. -/
theorem _root_.Representation.primitiveCentralIdempotent_eq_smul :
    primitiveCentralIdempotent ρ = ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSum ρ := by
  rfl

/-- The coefficients of the primitive central idempotent.

This is the simp normal form: the definition is evaluated to the coefficient
$`(\chi(1) / |G|) \cdot \chi(g^{-1})`. -/
@[simp]
theorem primitiveCentralIdempotent_coeff (g : G) :
    (primitiveCentralIdempotent ρ).coeff g =
      (Nat.card G : k)⁻¹ * ρ.character 1 * ρ.character g⁻¹ := by
  simp [primitiveCentralIdempotent]

/-- *Equivalent representations have the same primitive central idempotent.* The idempotent is built
from the character alone, and equivalent representations have equal characters, so $`e_{\rho}` is an
invariant of the isomorphism class of {lean}`ρ`. -/
theorem primitiveCentralIdempotent_eq_of_nonempty_equiv (h : Nonempty (ρ.Equiv σ)) :
    primitiveCentralIdempotent ρ = primitiveCentralIdempotent σ := by
  have hc : ρ.character = σ.character := _root_.Representation.char_iso h.some
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [primitiveCentralIdempotent_coeff, primitiveCentralIdempotent_coeff, hc]

/-- The primitive central idempotent lies in the centre of the group algebra. -/
theorem primitiveCentralIdempotent_mem_center :
    primitiveCentralIdempotent ρ ∈ Subalgebra.center k k[G] :=
  Subalgebra.smul_mem _ (characterSum_mem_center ρ) _

/-- The primitive central idempotent, read as an element of the centre of the group algebra. -/
noncomputable def primitiveCentralIdempotentCenter : Subalgebra.center k k[G] :=
  ⟨primitiveCentralIdempotent ρ, primitiveCentralIdempotent_mem_center ρ⟩

/-- The underlying group-algebra element of the central primitive idempotent is the primitive
central idempotent. -/
@[simp]
theorem primitiveCentralIdempotentCenter_coe :
    (primitiveCentralIdempotentCenter ρ : k[G]) = primitiveCentralIdempotent ρ :=
  (rfl)

/-- The primitive central idempotent is the character sum rescaled by $`\chi(1) / |G|`, in the
centre. -/
theorem primitiveCentralIdempotentCenter_eq_smul :
    primitiveCentralIdempotentCenter ρ =
      ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSumCenter ρ := by
  apply Subtype.ext
  simp [primitiveCentralIdempotent]

/-- *The class-sum expansion of the primitive central idempotent.* For any choice {lean}`r` of
representatives of the conjugacy classes,
$`e_{\rho} = \sum_C \frac{\chi(1)}{|G|} \chi(r(C)^{-1}) K_C` in the class sums $`K_C`.

This is {name}`TauCeti.Representation.characterSumCenter_eq_sum_classSumCenter` rescaled. -/
theorem primitiveCentralIdempotentCenter_eq_sum_classSumCenter [DecidableEq G]
    (r : ConjClasses G → G) (hr : ∀ C, ConjClasses.mk (r C) = C) :
    primitiveCentralIdempotentCenter ρ =
      ∑ C : ConjClasses G,
        ((Nat.card G : k)⁻¹ * ρ.character 1 * ρ.character (r C)⁻¹) • classSumCenter (k := k) C := by
  rw [primitiveCentralIdempotentCenter_eq_smul, characterSumCenter_eq_sum_classSumCenter ρ r hr,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [smul_smul]

section FiniteDimensionalRight

variable [FiniteDimensional k W] [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- *An irreducible representation sees $`e_{\rho}` as $`1` or as $`0`*, according to whether it is
isomorphic to {lean}`ρ`. -/
theorem centralCharacter_primitiveCentralIdempotentCenter :
    centralCharacter σ (primitiveCentralIdempotentCenter ρ) =
      if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  have hne : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
  refine mul_right_cancel₀ (σ.isUnit_char_one).ne_zero ?_
  rw [primitiveCentralIdempotentCenter_eq_smul, map_smul, smul_eq_mul, mul_assoc,
    centralCharacter_characterSumCenter_mul_character_one ρ σ]
  rcases isEmpty_or_nonempty (ρ.Equiv σ) with hE | hN
  · rw [ite_eq_right (not_nonempty_iff.2 hE)]
    ring
  · rw [ite_eq_left hN, mul_one, one_mul, _root_.Representation.char_iso hN.some, mul_assoc,
      mul_comm (σ.character 1), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- *An irreducible representation sees its own primitive central idempotent as $`1`.* This is the
diagonal case of {name}`TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter`.
-/
@[simp]
theorem centralCharacter_primitiveCentralIdempotentCenter_self [FiniteDimensional k V] :
    centralCharacter ρ (primitiveCentralIdempotentCenter ρ) = 1 := by
  classical
  rw [centralCharacter_primitiveCentralIdempotentCenter,
    ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩]

end FiniteDimensionalRight

section Action

variable [IsAlgClosed k] [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- *$`e_{\rho}` is the Wedderburn projector onto the block of {lean}`ρ`*: it acts as the identity
on {lean}`ρ` itself and as zero on every irreducible representation not isomorphic to {lean}`ρ`. -/
theorem asAlgebraHom_primitiveCentralIdempotent :
    σ.asAlgebraHom (primitiveCentralIdempotent ρ) =
      if Nonempty (ρ.Equiv σ) then LinearMap.id else 0 := by
  have : FiniteDimensional k W := σ.asModuleEquiv.finiteDimensional
  rw [← primitiveCentralIdempotentCenter_coe ρ, asAlgebraHom_center σ,
    centralCharacter_primitiveCentralIdempotentCenter ρ σ]
  split <;> simp

end Action

section Orthogonality

variable [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- *The primitive central idempotents are orthogonal*: $`e_{\rho} e_{\sigma}` is $`e_{\sigma}` when
{lean}`ρ` and {lean}`σ` are isomorphic, and $`0` otherwise. -/
theorem primitiveCentralIdempotent_mul_primitiveCentralIdempotent :
    primitiveCentralIdempotent ρ * primitiveCentralIdempotent σ =
      if Nonempty (ρ.Equiv σ) then primitiveCentralIdempotent σ else 0 := by
  have : FiniteDimensional k W := σ.asModuleEquiv.finiteDimensional
  have hval : ((Nat.card G : k)⁻¹ * ρ.character 1) *
      centralCharacter σ (characterSumCenter ρ) = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
    rw [← centralCharacter_primitiveCentralIdempotentCenter ρ σ,
      primitiveCentralIdempotentCenter_eq_smul, map_smul, smul_eq_mul]
  rw [primitiveCentralIdempotent, primitiveCentralIdempotent, smul_mul_smul_comm,
    characterSum_mul_characterSum ρ σ, smul_smul, mul_right_comm, hval]
  split
  · rw [one_mul]
  · rw [zero_mul, zero_smul]

/-- *Each primitive central idempotent is idempotent.* -/
theorem isIdempotentElem_primitiveCentralIdempotent :
    IsIdempotentElem (primitiveCentralIdempotent ρ) := by
  classical
  rw [IsIdempotentElem, primitiveCentralIdempotent_mul_primitiveCentralIdempotent ρ ρ,
    ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩]

/-- *A primitive central idempotent is nonzero*: its coefficient at $`1` is $`\chi(1)^2 / |G|`, and
the degree of an irreducible representation is a unit. -/
theorem primitiveCentralIdempotent_ne_zero : primitiveCentralIdempotent ρ ≠ 0 := by
  intro h
  have hcoeff : (primitiveCentralIdempotent ρ).coeff 1 = 0 := by rw [h]; simp
  rw [primitiveCentralIdempotent_coeff, inv_one] at hcoeff
  have hcard : ((Nat.card G : k))⁻¹ ≠ 0 := inv_ne_zero (Invertible.ne_zero _)
  have hdeg := (ρ.isUnit_char_one).ne_zero
  exact mul_ne_zero (mul_ne_zero hcard hdeg) hdeg hcoeff

end Orthogonality

end Idempotent

end Representation

end TauCeti
