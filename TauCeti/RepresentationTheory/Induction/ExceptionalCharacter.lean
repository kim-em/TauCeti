/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.TrivialIntersection
public import TauCeti.RepresentationTheory.Induction.VirtualCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# The exceptional character attached to a trivial-intersection subgroup

Let $`H` be a trivial-intersection subgroup of a finite group $`G` ({name}`TauCeti.IsTISubgroup`):
one meeting each of its distinct conjugates trivially, as a Frobenius complement does. Induction
from such an $`H` is an isometry on the class functions that vanish at the identity
({name}`TauCeti.characterPairing_ind_ind`, whose support form is
{name}`TauCeti.isometry_ind_of_isTISet`), but it does not send characters to characters:
$`\operatorname{Ind}_H^G \varphi` has degree $`|G : H| \cdot \varphi(1)`, not $`\varphi(1)`. The
classical repair is to induce not $`\varphi` but $`\varphi` corrected by a multiple of the trivial
character, and to add that multiple back on $`G`:

$`\varphi^* = \operatorname{Ind}_H^G (\varphi - \varphi(1) \cdot 1_H) + \varphi(1) \cdot 1_G`.

This file builds that class function, {forward}`TauCeti.ClassFunction.indExtend` applied to $`H`
and $`\varphi`, as a $`k`-linear map in $`\varphi`, and proves what makes it useful. It has the
same degree
({forward}`TauCeti.ClassFunction.indExtend_apply_one`) and *restricts back to $`\varphi`*
({forward}`TauCeti.ClassFunction.comap_subtype_indExtend`); and the assignment
$`\varphi \mapsto \varphi^*` *preserves the character pairing*
({forward}`TauCeti.ClassFunction.characterPairing_indExtend_indExtend`), so it carries a norm-$`1`
virtual character of $`H` to a norm-$`1` virtual character of $`G`. Over an algebraically closed
field of characteristic zero in which $`|G|` is invertible, a norm-$`1` virtual character is $`\pm`
an irreducible character, and the degree pins down the sign: $`\varphi^*` is an *irreducible
character of $`G`* ({forward}`TauCeti.ClassFunction.indExtend_mem_irreducibleCharacters`).
Restriction inverts the assignment, so $`\varphi \mapsto \varphi^*` is injective
({forward}`TauCeti.ClassFunction.indExtend_injective`), and $`\operatorname{Irr}(H)` embeds into
$`\operatorname{Irr}(G)` with $`\operatorname{Res}_H \varphi^* = \varphi`.

That embedding is the exceptional-character correspondence, the step at which the
character-theoretic proof of Frobenius's theorem produces the irreducible characters of $`G` whose
common kernel is the Frobenius kernel.  Nothing here asserts that the kernel is a subgroup; that
uses the family of these characters and is a separate target.

## Why the correction term is needed

Two properties of $`\varphi^*` are in tension, and the correction is exactly what reconciles them.
The pairing is preserved only for class functions vanishing at the identity — $`\operatorname{Ind}`
is an isometry _there_, and $`\operatorname{Ind} 1_H` has norm $`\#(H \backslash G / H)`, not $`1` —
while a character of $`G` must take the value $`\varphi(1)` at the identity, and
$`\operatorname{Ind} \varphi` takes $`|G : H| \cdot \varphi(1)`. Subtracting $`\varphi(1) \cdot 1_H`
before inducing buys the first, and adding $`\varphi(1) \cdot 1_G` afterwards buys the second,
without disturbing the first: the trivial character of $`G` is itself the extension of the trivial
character of $`H`, and the cross terms cancel. This is why
{forward}`TauCeti.ClassFunction.characterPairing_indExtend_indExtend` is an identity of pairings on
the nose, with no error term.

## Main definitions

* {forward}`TauCeti.ClassFunction.indExtend`: the $`k`-linear map $`\varphi \mapsto \varphi^*`
  above, with {forward}`TauCeti.ClassFunction.indExtend_def` its defining formula.

## Main results

* {forward}`TauCeti.ClassFunction.comap_subtype_indExtend`:
  $`\operatorname{Res}_H \varphi^* = \varphi`, and
  {forward}`TauCeti.ClassFunction.indExtend_apply_one`: $`\varphi\cdot(1) = \varphi(1)`.
* {forward}`TauCeti.ClassFunction.characterPairing_indExtend_indExtend`:
  $`\langle\varphi^*, \psi^*\rangle_G = \langle\varphi, \psi\rangle_H`.
* {forward}`TauCeti.ClassFunction.indExtend_ofCharacter_trivial`: the trivial character of $`H`
  extends to the trivial character of $`G`.
* {forward}`TauCeti.ClassFunction.indExtend_mem_virtualCharacters`: $`\varphi^*` is a virtual
  character of $`G` when $`\varphi` is one of $`H` of integral degree.
* {forward}`TauCeti.ClassFunction.indExtend_mem_irreducibleCharacters`: *$`\varphi^*` is an
  irreducible character of $`G` when $`\varphi` is one of $`H`*, and
  {forward}`TauCeti.ClassFunction.indExtend_injective`: distinct class functions have distinct
  extensions.

## Implementation notes

{forward}`TauCeti.ClassFunction.indExtend` is bundled as a $`k`-linear map, matching
{name}`Subgroup.indClassFunction`: the value at the identity is a linear functional of $`\varphi`,
so the correction is linear in $`\varphi` too, and the pairing identity then says exactly that the
map is an isometry for {name}`TauCeti.ClassFunction.characterPairing`. Because the definition is not
exposed, {forward}`TauCeti.ClassFunction.indExtend_def` records the defining formula for consumers.

The trivial character is spelled as {name}`TauCeti.ClassFunction.ofCharacter` of
{name}`Representation.trivial`, as elsewhere in this directory, rather than as a bundled constant
function; the private lemmas
{forward}`TauCeti.ClassFunction.comap_subtype_ofCharacter_trivial` and
{forward}`TauCeti.ClassFunction.characterPairing_ofCharacter_trivial_self` are what the proofs need
of it, and neither belongs in this file's interface.

{forward}`TauCeti.ClassFunction.indExtend_mem_virtualCharacters` carries the hypothesis that
$`\varphi(1)` is the image of an integer. That is not decoration: the correction term is the scalar
multiple $`\varphi(1) \cdot 1_G`, which lies in the virtual-character lattice — an additive
subgroup, not a $`k`-submodule — only for an integral scalar. For a virtual character $`\varphi`
over an algebraically closed field the degree is automatically integral, and
{forward}`TauCeti.ClassFunction.indExtend_mem_irreducibleCharacters` discharges the hypothesis with
the degree of an irreducible character.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Chapter 7, Lemma 7.2 and Theorem 7.5.
-/

public section

namespace TauCeti

universe u v

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G}

variable (H) in
/-- *The exceptional extension $`\varphi^*` of a class function $`\varphi` of a subgroup {lean}`H`*:
induce $`\varphi` corrected by $`\varphi(1)` times the trivial character of {lean}`H`, then add
$`\varphi(1)` times the trivial character of {lean}`G`.

The corrected class function vanishes at the identity, which is what makes induction from a
trivial-intersection subgroup an isometry on it; adding the multiple of the trivial character of
{lean}`G` back restores the degree, $`\varphi\cdot(1) = \varphi(1)`. -/
noncomputable def indExtend [H.FiniteIndex] : ClassFunction k H →ₗ[k] ClassFunction k G where
  toFun φ := H.indClassFunction (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)) +
    φ.val 1 • ofCharacter (Representation.trivial k G k)
  map_add' φ ψ := by
    have hval : ((φ + ψ : ClassFunction k H) : H → k) 1 = φ.val 1 + ψ.val 1 := rfl
    have hinner : (φ + ψ : ClassFunction k H) -
        ((φ + ψ : ClassFunction k H) : H → k) 1 • ofCharacter (Representation.trivial k H k) =
          (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)) +
            (ψ - ψ.val 1 • ofCharacter (Representation.trivial k H k)) := by
      rw [hval, add_smul]
      abel
    rw [hinner, hval, map_add, add_smul]
    abel
  map_smul' c φ := by
    have hval : ((c • φ : ClassFunction k H) : H → k) 1 = c * φ.val 1 := rfl
    have hinner : (c • φ : ClassFunction k H) -
        ((c • φ : ClassFunction k H) : H → k) 1 • ofCharacter (Representation.trivial k H k) =
          c • (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)) := by
      rw [hval, smul_sub, mul_smul]
    rw [hinner, hval, map_smul, RingHom.id_apply, smul_add, mul_smul]

/-- *The defining formula of the exceptional extension.*  The definition itself is not exposed,
so this is what a consumer unfolds it with. -/
theorem indExtend_def [H.FiniteIndex] (φ : ClassFunction k H) :
    indExtend H φ = H.indClassFunction (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)) +
      φ.val 1 • ofCharacter (Representation.trivial k G k) :=
  (rfl)

/-- *The exceptional extension of the trivial character is the trivial character.*

Here the correction cancels the induction outright, $`1_H - 1_H = 0`, so nothing is induced and the
whole value is the correction term on {lean}`G`. No hypothesis on {lean}`H` is needed, and the
normalization this records is what makes the extension an _extension_ rather than an arbitrary
repair. -/
@[simp]
theorem indExtend_ofCharacter_trivial [H.FiniteIndex] :
    indExtend H (ofCharacter (Representation.trivial k H k)) =
      ofCharacter (Representation.trivial k G k) := by
  rw [indExtend_def]
  simp

/-- The corrected class function $`\varphi - \varphi(1) \cdot 1_H` vanishes at the identity, as
designed. -/
private theorem sub_smul_trivial_apply_one (φ : ClassFunction k H) :
    ((φ - φ.val 1 • ofCharacter (Representation.trivial k H k) : ClassFunction k H) : H → k) 1 =
      0 := by
  simp

/-- Forgetting the class-function bundling of an induced class function. -/
private theorem coe_ind [H.FiniteIndex] (f : ClassFunction k H) :
    ((H.indClassFunction f : ClassFunction k G) : G → k) = Subgroup.indClassFun H (f : H → k) :=
  funext fun g => Subgroup.indClassFunction_apply H f g

/-- The trivial character of {lean}`G` restricts to the trivial character of {lean}`H`. -/
private theorem comap_subtype_ofCharacter_trivial :
    comap H.subtype (ofCharacter (Representation.trivial k G k)) =
      ofCharacter (Representation.trivial k H k) :=
  Subtype.ext (funext fun _ => by simp)

/-- The trivial character has norm $`1`. -/
private theorem characterPairing_ofCharacter_trivial_self [Fintype G]
    (hG : IsUnit (Nat.card G : k)) :
    characterPairing (ofCharacter (Representation.trivial k G k))
      (ofCharacter (Representation.trivial k G k)) = (1 : k) := by
  rw [characterPairing_ofCharacter_trivial_left]
  simp only [ofCharacter_apply, Representation.char_trivial, Module.finrank_self, Nat.cast_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ hG.ne_zero

/-- The trivial character of {lean}`G` is the constant function $`1`. -/
private theorem coe_ofCharacter_trivial :
    ((ofCharacter (Representation.trivial k G k) : ClassFunction k G) : G → k) = 1 :=
  funext fun _ => by simp

/-- Induction takes a class function vanishing at the identity to one vanishing at the identity:
every summand of the coset sum at the identity is the value of {lean}`f` at the identity. -/
private theorem ind_apply_one_of_apply_one_eq_zero [H.FiniteIndex] {f : ClassFunction k H}
    (hf : (f : H → k) 1 = 0) : (H.indClassFunction f).val 1 = 0 := by
  classical
  rw [Subgroup.indClassFunction_apply, Subgroup.indClassFun_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  -- the representative conjugates the identity to the identity, so every summand is `f 1`
  simp only [mul_one, inv_mul_cancel, one_mem, ↓reduceDIte]
  exact hf

/-- Expanding the pairing of two class functions each corrected by a multiple of the trivial
character. -/
private theorem characterPairing_sub_smul_trivial [Fintype G] (hG : IsUnit (Nat.card G : k))
    (f g : ClassFunction k G) (c d : k) :
    characterPairing (f - c • ofCharacter (Representation.trivial k G k))
        (g - d • ofCharacter (Representation.trivial k G k)) =
      characterPairing f g - d * characterPairing f (ofCharacter (Representation.trivial k G k)) -
        c * characterPairing g (ofCharacter (Representation.trivial k G k)) + c * d := by
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    characterPairing_ofCharacter_trivial_self hG,
    characterPairing_symm (ofCharacter (Representation.trivial k G k)) g]
  ring

/-- Expanding the pairing of a corrected class function against the trivial character. -/
private theorem characterPairing_sub_smul_trivial_right [Fintype G]
    (hG : IsUnit (Nat.card G : k)) (f : ClassFunction k G) (c : k) :
    characterPairing (f - c • ofCharacter (Representation.trivial k G k))
        (ofCharacter (Representation.trivial k G k)) =
      characterPairing f (ofCharacter (Representation.trivial k G k)) - c := by
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    characterPairing_ofCharacter_trivial_self hG]
  ring

/-- *The exceptional extension has the same degree as the class function it came from.*

The correction term is what makes this work: $`\varphi - \varphi(1) \cdot 1_H` vanishes at the
identity, so its induction does too, and the value at the identity is the correction term alone. -/
@[simp]
theorem indExtend_apply_one [H.FiniteIndex] (φ : ClassFunction k H) :
    (indExtend H φ).val 1 = φ.val 1 := by
  rw [indExtend_def, Submodule.coe_add, Pi.add_apply,
    ind_apply_one_of_apply_one_eq_zero (sub_smul_trivial_apply_one φ), SetLike.val_smul,
    coe_ofCharacter_trivial]
  simp

section Restriction

variable [H.FiniteIndex]

/-- *The exceptional extension restricts back to the class function it came from*, for a
trivial-intersection subgroup.

The correction term is what makes this work: $`\varphi - \varphi(1) \cdot 1_H` vanishes at the
identity, so restriction undoes its induction
({name}`Subgroup.comap_subtype_indClassFunction_eq_self`), and the trivial character of {lean}`G`
restricts to that of {lean}`H`, returning the term that was subtracted. -/
theorem comap_subtype_indExtend (hH : IsTISubgroup H) (φ : ClassFunction k H) :
    comap H.subtype (indExtend H φ) = φ := by
  rw [indExtend_def, map_add, map_smul,
    H.comap_subtype_indClassFunction_eq_self hH _ (sub_smul_trivial_apply_one φ),
    comap_subtype_ofCharacter_trivial, sub_add_cancel]

/-- *Distinct class functions have distinct exceptional extensions*, restriction being a left
inverse of the extension. -/
theorem indExtend_injective (hH : IsTISubgroup H) :
    Function.Injective (indExtend (k := k) H) := fun φ ψ h => by
  rw [← comap_subtype_indExtend hH φ, ← comap_subtype_indExtend hH ψ, h]

end Restriction

section Pairing

variable [Fintype G]

open scoped Classical in
/-- *The exceptional extension preserves the character pairing*, for a trivial-intersection
subgroup of a finite group whose order is invertible in {lean}`k`.

Both the induction isometry and the correction term are used, and the point is that the correction
costs nothing. Writing $`\theta = \varphi - \varphi(1) \cdot 1_H`, induction is an isometry on
$`\theta` because $`\theta` vanishes at the identity; the cross terms
$`\langle\operatorname{Ind} \theta, 1_G\rangle` collapse to $`\langle\theta, 1_H\rangle` by
Frobenius reciprocity, because the trivial character of {lean}`G` restricts to that of {lean}`H`;
and $`1_G` has norm $`1`. Expanding, every occurrence of $`\varphi(1)` and $`\psi(1)` cancels. -/
theorem characterPairing_indExtend_indExtend (hG : IsUnit (Nat.card G : k)) (hH : IsTISubgroup H)
    (φ ψ : ClassFunction k H) :
    characterPairing (indExtend H φ) (indExtend H ψ) = characterPairing φ ψ := by
  have hk : IsUnit (Nat.card H : k) := isUnit_natCard_subgroup H hG
  -- Frobenius reciprocity against the trivial character, which restricts to the trivial character
  have hcross : ∀ f : ClassFunction k H,
      characterPairing (H.indClassFunction f) (ofCharacter (Representation.trivial k G k)) =
        characterPairing f (ofCharacter (Representation.trivial k H k)) :=
    fun f => by rw [characterPairing_ind hG, comap_subtype_ofCharacter_trivial]
  -- the induction isometry on the two corrected class functions
  have hAB : characterPairing
      (H.indClassFunction (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)))
      (H.indClassFunction (ψ - ψ.val 1 • ofCharacter (Representation.trivial k H k))) =
        characterPairing φ ψ -
          ψ.val 1 * characterPairing φ (ofCharacter (Representation.trivial k H k)) -
          φ.val 1 * characterPairing ψ (ofCharacter (Representation.trivial k H k)) +
          φ.val 1 * ψ.val 1 := by
    rw [characterPairing_ind_ind hG hH _ _ (sub_smul_trivial_apply_one ψ),
      characterPairing_sub_smul_trivial hk]
  have hAtG : characterPairing
      (H.indClassFunction (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)))
      (ofCharacter (Representation.trivial k G k)) =
        characterPairing φ (ofCharacter (Representation.trivial k H k)) - φ.val 1 := by
    rw [hcross, characterPairing_sub_smul_trivial_right hk]
  have htGB : characterPairing (ofCharacter (Representation.trivial k G k))
      (H.indClassFunction (ψ - ψ.val 1 • ofCharacter (Representation.trivial k H k))) =
        characterPairing ψ (ofCharacter (Representation.trivial k H k)) - ψ.val 1 := by
    rw [characterPairing_symm, hcross, characterPairing_sub_smul_trivial_right hk]
  -- expand both extensions by bilinearity and cancel
  simp only [indExtend_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hAB, hAtG, htGB, characterPairing_ofCharacter_trivial_self hG]
  ring

end Pairing

section VirtualCharacter

variable [Finite G]

/-- *The exceptional extension of a virtual character of integral degree is a virtual
character.*

Both summands are accounted for: induction preserves the virtual-character lattice, and the
correction terms are integer multiples of the trivial character, which is the character of the
trivial representation. Integrality of $`\varphi(1)` is what makes those multiples lie in the
lattice, which is an additive subgroup and not a {lean}`k`-submodule. -/
theorem indExtend_mem_virtualCharacters {φ : ClassFunction k H} {n : ℤ}
    (hφ : (φ : H → k) ∈ virtualCharacters k H) (hn : φ.val 1 = (n : k)) :
    ((indExtend H φ : ClassFunction k G) : G → k) ∈ virtualCharacters k G := by
  have hsub : ((φ - φ.val 1 • ofCharacter (Representation.trivial k H k) : ClassFunction k H) :
      H → k) ∈ virtualCharacters k H := by
    have : ((φ - φ.val 1 • ofCharacter (Representation.trivial k H k) : ClassFunction k H) :
        H → k) = (φ : H → k) - n • (1 : H → k) := by
      rw [Submodule.coe_sub, SetLike.val_smul, coe_ofCharacter_trivial, hn,
        Int.cast_smul_eq_zsmul]
    rw [this]
    exact sub_mem hφ (zsmul_mem one_mem_virtualCharacters n)
  have hind : ((H.indClassFunction (φ - φ.val 1 • ofCharacter (Representation.trivial k H k)) :
      ClassFunction k G) : G → k) ∈ virtualCharacters k G := by
    rw [coe_ind]
    exact Subgroup.indClassFun_mem_virtualCharacters H hsub
  have hcorr : ((φ.val 1 • ofCharacter (Representation.trivial k G k) : ClassFunction k G) :
      G → k) ∈ virtualCharacters k G := by
    have : ((φ.val 1 • ofCharacter (Representation.trivial k G k) : ClassFunction k G) : G → k) =
        n • (1 : G → k) := by
      rw [SetLike.val_smul, coe_ofCharacter_trivial, hn, Int.cast_smul_eq_zsmul]
    rw [this]
    exact zsmul_mem one_mem_virtualCharacters n
  rw [indExtend_def, Submodule.coe_add]
  exact add_mem hind hcorr

end VirtualCharacter

section Irreducible

variable [Finite G] [IsAlgClosed k] [CharZero k] [Invertible (Nat.card G : k)]

open scoped Classical in
/-- *The exceptional extension of an irreducible character of a trivial-intersection subgroup is
an irreducible character of the whole group.*

This is the exceptional-character correspondence: over an algebraically closed field of
characteristic zero in which $`|G|` is invertible, $`\varphi \mapsto \varphi^*` sends
$`\operatorname{Irr}(H)` into $`\operatorname{Irr}(G)`, injectively by
{name}`TauCeti.ClassFunction.indExtend_injective`, and with
$`\operatorname{Res}_H \varphi^* = \varphi` by
{name}`TauCeti.ClassFunction.comap_subtype_indExtend`.

The proof is the norm-$`1` test.  The extension is a virtual character of norm $`1` whose value at
the identity is the degree of {lean}`φ`, a natural number, so it is an irreducible character
({name}`TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one`). -/
theorem indExtend_mem_irreducibleCharacters (hH : IsTISubgroup H) {φ : ClassFunction k H}
    (hφ : (φ : H → k) ∈ irreducibleCharacters k H) :
    ((indExtend H φ : ClassFunction k G) : G → k) ∈ irreducibleCharacters k G := by
  have hG : IsUnit (Nat.card G : k) := isUnit_of_invertible _
  have hk : IsUnit (Nat.card H : k) := isUnit_natCard_subgroup H hG
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Nat.card H : k) := invertibleOfNonzero hk.ne_zero
  obtain ⟨j, hj⟩ := exists_irreducibleCharacter_eq (k := k) hφ
  -- the degree of `φ`, a natural number
  have hdeg : φ.val 1 = (characterDegree k j : k) := by
    rw [← hj, irreducibleCharacter_one]
  -- `φ` has norm `1` and is a virtual character
  have hφclass : φ = ofCharacter (irreducibleRepresentation k j) :=
    Subtype.ext (funext fun x => by
      rw [ofCharacter_apply, character_irreducibleRepresentation, hj])
  have hnorm : characterPairing φ φ = 1 := by
    rw [hφclass]
    simp
  have hvirt : (φ : H → k) ∈ virtualCharacters k H := by
    rw [← hj]
    exact irreducibleCharacter_mem_virtualCharacters j
  -- so the extension is a virtual character of norm `1` and of the same degree
  have hstarnorm : characterPairing (indExtend H φ) (indExtend H φ) = 1 := by
    rw [characterPairing_indExtend_indExtend hG hH φ φ, hnorm]
  have hone : (indExtend H φ).val 1 = (characterDegree k j : k) := by
    rw [indExtend_apply_one, hdeg]
  exact mem_irreducibleCharacters_of_characterPairing_self_eq_one
    (indExtend_mem_virtualCharacters hvirt (n := (characterDegree k j : ℤ)) (by simpa using hdeg))
    hstarnorm hone

end Irreducible

end ClassFunction

end TauCeti
