/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur indicator

For a finite group $`G` and a finite-dimensional representation $`\rho` of $`G` over a field $`k`,
the *Frobenius-Schur indicator* is the average of the character over squares,
$`\nu_2(\rho) = |G|^{-1} \sum_g \chi(g^2)`.

The point of the indicator is what it counts. Mathlib's {name}`Representation.character` averages to
the dimension of the invariants ({name}`Representation.card_inv_mul_sum_char_eq_finrank`), and
{name}`Representation.char_symmetricSquare_sub_char_exteriorSquare` says that the summand
$`\chi(g^2)` is the difference of the symmetric-square and exterior-square characters at $`g`.
Averaging that identity gives the main result of this file: the indicator is the signed count

$`\nu_2(\rho) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`

of the invariants in the symmetric and exterior squares. Reading the companion identity
{name}`Representation.char_tensorSquare` the same way shows that those same two invariant dimensions
sum to the dimension of the invariants of $`V \otimes V`.

Both identities are proved in $`k` wherever $`|G|` is invertible in $`k`, with *no hypothesis on
characteristic two*, because the two character identities they average hold over every field: the
tensor square need not split for the two invariant counts to add up. The price is that a count of
invariants only ever appears here through its image in $`k`, so in characteristic $`p` the
additivity of the invariant dimensions is an identity of residues. For any finite group over a field
of characteristic zero it upgrades to an equality of natural numbers, and there the indicator is an
integer.

The {name}`FDRep`-level indicator and its agreement with this module-level one are at the end of the
file.

## Main definitions

* {forward}`TauCeti.Representation.frobeniusSchurIndicator`:
  $`\nu_2(\rho) = |G|^{-1} \sum_g \chi(g^2)`.
* {forward}`FDRep.frobeniusSchurIndicator`: the same indicator, for $`V` in {name}`FDRep` over
  $`k` and $`G`.

## Main results

* {forward}`TauCeti.Representation.frobeniusSchurIndicator_eq_sub_finrank_invariants`: *the
  indicator is the signed count of invariants in the two squares*,
  $`\nu_2(\rho) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.
* {forward}`TauCeti.Representation.finrank_invariants_tprod_self`: *the two invariant dimensions add
  to that of the tensor square*,
  $`\dim (V \otimes V)^G = \dim (\operatorname{Sym}^2 V)^G + \dim (\Lambda^2 V)^G`, as an identity
  in $`k` in general ({forward}`TauCeti.Representation.finrank_invariants_tprod_self_cast`) and as
  natural numbers in characteristic zero.
* {forward}`TauCeti.Representation.frobeniusSchurIndicator_eq_intCast`: in characteristic zero the
  indicator is the integer $`\dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.
* {forward}`FDRep.frobeniusSchurIndicator_def`: the {name}`FDRep`-level indicator is the indicator
  of the underlying representation.

## Implementation notes

The definition asks only for a {forward_lean}`Fintype G`: invertibility of $`|G|` is a hypothesis of
the theorems, not of the object. The two statements that do not mention the indicator build the
{name}`Fintype` they average over inside their proofs. The identity in $`k` takes only
{forward_lean}`∀ (k : Type) [Field k], Invertible (Nat.card G : k)`, which already forces $`G` to be
finite since {name}`Nat.card` of an infinite type is $`0`; the natural-number form takes
{forward_lean}`Finite G` and {forward_lean}`∀ (k : Type) [Field k], CharZero k` and builds that
invertibility instance in its proof.

The {name}`FDRep`-level indicator is the module-level one applied to {name}`FDRep.ρ` of $`V` rather
than a second copy of the average, so {forward}`FDRep.frobeniusSchurIndicator_def` unfolds that one
definition and nothing else, and every theorem about the average transfers through it. Neither
definition is {attr}`@[expose]`d, so the two lemmas
{forward}`TauCeti.Representation.frobeniusSchurIndicator_def` and
{forward}`FDRep.frobeniusSchurIndicator_def` are the only route to the two averages from another
module; that is what they are for. It is also why both are proved by a parenthesised
{lean}`(rfl)`: a proof written syntactically as
{lit}`:= rfl` is implicitly tagged {attr}`@[defeq]`, and
validating that tag on an exported theorem asks that every definition it unfolds be exposed, which
these two deliberately are not. The parentheses suppress the tag, which is what {attr}`@[defeq]`'s
own documentation prescribes them for; a bare {name}`rfl` does not compile here.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Lemma 4.4 and Theorem 4.5.
* J.-P. Serre, _Linear Representations of Finite Groups_, GTM 42 (1977), §13.2.
-/

public section

universe v w w'

variable {k : Type} {G : Type v} {V : Type w}

namespace TauCeti

open Module (finrank)

namespace Representation

section Fintype

variable [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

/-- *The Frobenius-Schur indicator* of a representation of a finite group,
$`\nu_2(\rho) = |G|^{-1} \sum_g \chi(g^2)`. It is the theorems below, not the average itself, that
ask for {lean}`V` to be finite-dimensional and for $`|G|` to be invertible in {lean}`k`. -/
noncomputable def frobeniusSchurIndicator (ρ : Representation k G V) : k :=
  (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character (g ^ 2)

/-- The defining equation of the indicator, $`\nu_2(\rho) = |G|^{-1} \sum_g \chi(g^2)`. The
definition is not {attr}`@[expose]`d, so this is how it unfolds outside this file. -/
theorem frobeniusSchurIndicator_def (ρ : Representation k G V) :
    frobeniusSchurIndicator ρ = (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character (g ^ 2) :=
  (rfl)

/-- Equivalent representations have the same Frobenius-Schur indicator, since they have the same
character. -/
theorem frobeniusSchurIndicator_eq_of_equiv {W : Type w'} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (φ : Representation.Equiv ρ σ) :
    frobeniusSchurIndicator ρ = frobeniusSchurIndicator σ := by
  simp only [frobeniusSchurIndicator, Representation.char_iso φ]

variable [FiniteDimensional k V]

/-- The Frobenius-Schur indicator of a trivial representation is its dimension: every $`\chi(g^2)`
is $`\dim V`, and the average of a constant is that constant. -/
@[simp]
theorem frobeniusSchurIndicator_trivial [Invertible (Nat.card G : k)] :
    frobeniusSchurIndicator (Representation.trivial k G V) = (finrank k V : k) := by
  have hchar : ∀ g : G, (Representation.trivial k G V).character (g ^ 2) = (finrank k V : k) := by
    intro g
    have h1 : (Representation.trivial k G V) (g ^ 2) = LinearMap.id (R := k) (M := V) := by
      ext v; rw [Representation.trivial_apply, LinearMap.id_apply]
    rw [Representation.character, h1, LinearMap.trace_id]
  simp only [frobeniusSchurIndicator, hchar, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Invertible.ne_zero _), one_mul]

/-- *The Frobenius-Schur indicator counts invariants in the two squares.* Averaging
{name}`Representation.char_symmetricSquare_sub_char_exteriorSquare` over the group,
$`\nu_2(\rho) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.

This holds over every field in which $`|G|` is invertible, characteristic two included, because the
character identity it averages does; what fails in characteristic two is the splitting of the
tensor square itself, not this count. -/
theorem frobeniusSchurIndicator_eq_sub_finrank_invariants [Invertible (Nat.card G : k)]
    (ρ : Representation k G V) :
    frobeniusSchurIndicator ρ =
      (finrank k (ρ.symmetricPower 2).invariants : k) -
        (finrank k (ρ.exteriorPower 2).invariants : k) := by
  rw [← Representation.card_inv_mul_sum_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_eq_finrank, ← mul_sub, ← Finset.sum_sub_distrib,
    frobeniusSchurIndicator]
  simp_rw [Representation.char_symmetricSquare_sub_char_exteriorSquare, sq]

end Fintype

section Finite

variable [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Invertible (Nat.card G : k)]

omit [Finite G] in
/-- *The two invariant dimensions add to that of the tensor square*, as an identity in {lean}`k`:
averaging {name}`Representation.char_tensorSquare` gives
$`\dim (V \otimes V)^G = \dim (\operatorname{Sym}^2 V)^G + \dim (\Lambda^2 V)^G` in {lean}`k`.

As with {name}`TauCeti.Representation.frobeniusSchurIndicator_eq_sub_finrank_invariants`, no
hypothesis on characteristic two is needed: this is an equality of invariant dimensions, not a
decomposition of the tensor square. In characteristic $`p` it is an identity of residues only; see
{forward}`TauCeti.Representation.finrank_invariants_tprod_self` for the characteristic-zero form. -/
theorem finrank_invariants_tprod_self_cast (ρ : Representation k G V) :
    (finrank k (Representation.tprod ρ ρ).invariants : k) =
      (finrank k (ρ.symmetricPower 2).invariants : k) +
        (finrank k (ρ.exteriorPower 2).invariants : k) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦
    Invertible.ne_zero (Nat.card G : k) (by simp [h])
  have : Fintype G := Fintype.ofFinite G
  rw [← Representation.card_inv_mul_sum_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_eq_finrank, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [← Representation.char_tensorSquare ρ g, Representation.char_tensor, Pi.mul_apply, sq]

omit [Invertible (Nat.card G : k)] in
/-- *The two invariant dimensions add to that of the tensor square*, as natural numbers: over a
field of characteristic zero,
$`\dim (V \otimes V)^G = \dim (\operatorname{Sym}^2 V)^G + \dim (\Lambda^2 V)^G`. -/
theorem finrank_invariants_tprod_self [CharZero k] (ρ : Representation k G V) :
    finrank k (Representation.tprod ρ ρ).invariants =
      finrank k (ρ.symmetricPower 2).invariants + finrank k (ρ.exteriorPower 2).invariants := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  exact_mod_cast finrank_invariants_tprod_self_cast (k := k) ρ

end Finite

section CharZero

variable [Field k] [CharZero k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- *In characteristic zero the Frobenius-Schur indicator is an integer*, namely the difference
$`\dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G` of the two invariant counts. In
characteristic zero $`|G|` is automatically invertible, so no such hypothesis is needed. -/
theorem frobeniusSchurIndicator_eq_intCast (ρ : Representation k G V) :
    frobeniusSchurIndicator ρ =
      (((finrank k (ρ.symmetricPower 2).invariants : ℤ) -
        (finrank k (ρ.exteriorPower 2).invariants : ℤ) : ℤ) : k) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants]
  push_cast
  rfl

end CharZero

end Representation

namespace FDRep

variable [Field k] [Group G] [Fintype G]

/-- *The Frobenius-Schur indicator* of a finite-dimensional representation presented as an object of
{lean}`FDRep k G`: the indicator $`|G|^{-1} \sum_g \chi(g^2)` of the underlying representation
{lean}`V.ρ`. -/
noncomputable def _root_.FDRep.frobeniusSchurIndicator (V : FDRep k G) : k :=
  Representation.frobeniusSchurIndicator V.ρ

/-- The two forms of the indicator agree: the {name}`FDRep`-level indicator of {lean}`V` is the
indicator of the underlying representation {lean}`V.ρ`. It is a {tactic}`simp` lemma, so results
proved on the module spine apply to the {name}`FDRep`-level indicator automatically. -/
@[simp]
theorem _root_.FDRep.frobeniusSchurIndicator_def (V : FDRep k G) :
    FDRep.frobeniusSchurIndicator V = Representation.frobeniusSchurIndicator V.ρ :=
  (rfl)

end FDRep

end TauCeti
