/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.PointStabilizer
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Symmetric.Standard
import scripts.DocRoles

set_option doc.verso true

/-!
# Inducing the trivial representation from a point stabilizer

Let $`\alpha` be a finite set and let $`x_0 : \alpha`. The symmetric group
{forward_lean}`Equiv.Perm α` acts transitively on $`\alpha`, so the coset space of the stabilizer of
$`x_0` is $`\alpha` itself, and inducing the trivial representation of that stabilizer produces the
permutation representation of {forward_lean}`Equiv.Perm α` on $`\alpha`. Over any commutative ring
$`k`, its character counts fixed points and is $`1` plus the standard character. The invariant line
complements the standard representation exactly when $`|\alpha|` is a unit in $`k`, by
{name}`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`.

For $`|\alpha| \ge 2` the stabilizer has two double cosets: a permutation either fixes $`x_0` or
does not, and each possibility is a single double coset by
{name}`TauCeti.card_doubleCosetQuotient_stabilizer`. Over a field in which
$`|\operatorname{Perm}(\alpha)|` is invertible this gives
$`\langle\operatorname{Ind} 1, \operatorname{Ind} 1\rangle = 2`. In this case the trivial line and
the irreducible standard representation each occur once.

## Main definitions

* {forward}`TauCeti.indTrivialStabilizerEquiv`: inducing the trivial representation of the
  stabilizer of $`x_0` gives the permutation representation on $`\alpha`, as an equivalence of
  representations, read on generators by {forward}`TauCeti.indTrivialStabilizerEquiv_apply_mk`.

## Main statements

* {forward}`TauCeti.char_ind_trivial_stabilizer`: the character of the induced trivial
  representation at $`\sigma` is the number of points fixed by $`\sigma`, cast into $`k`. Over a
  field, {forward}`TauCeti.finrank_ind_trivial_stabilizer` gives its dimension $`|\alpha|`.
* {forward}`TauCeti.char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation`: the induced
  character is the trivial character plus the standard character over any commutative ring.
* {forward}`TauCeti.characterPairing_ind_trivial_stabilizer`: for $`|\alpha| \ge 2` and
  $`|\operatorname{Perm}(\alpha)|` invertible in the field $`k`, the self-pairing is $`2`, the
  number of double cosets.
* {forward}`TauCeti.card_doubleCosetQuotient_stabilizer_fin_four`,
  {forward}`TauCeti.finrank_ind_trivial_stabilizer_fin_four`,
  {forward}`TauCeti.finrank_augmentationSubrepresentation_fin_four` and
  {forward}`TauCeti.isIrreducible_standardRepresentation_fin_four`: the $`S_4` instance -- two
  double cosets, a $`4`-dimensional induced representation, and a $`3`-dimensional standard
  representation, which is an irreducible complement to the trivial line over a field in which
  $`4 \ne 0`.

## Implementation notes

The two double cosets of the point stabilizer are counted in
{module}`TauCeti.GroupTheory.DoubleCoset.PointStabilizer`, which is pure group theory, and the
identification of the coset space with $`\alpha` is {name}`TauCeti.quotientStabilizerEquiv`, in
{module}`TauCeti.GroupTheory.GroupAction.Transitive`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, §2.3 and §7.3.
-/

public section

open MulAction

namespace TauCeti

open ClassFunction

universe u v

/-! ### The induced representation is the permutation representation on the points -/

section Equivalence

variable (k : Type u) [CommRing k] {α : Type v} (x₀ : α)

/-- *Inducing the trivial representation of a point stabilizer.* Because {lean}`Equiv.Perm α` acts
transitively on {lean}`α`, inducing the trivial representation of the stabilizer of {lean}`x₀` gives
the permutation representation of {lean}`Equiv.Perm α` on {lean}`α` itself. -/
noncomputable def indTrivialStabilizerEquiv :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).Equiv
      (Representation.ofMulAction k (Equiv.Perm α) α) :=
  (indTrivialEquiv k (stabilizer (Equiv.Perm α) x₀)).trans
    (ofMulActionEquivCongr k (quotientStabilizerEquiv (Equiv.Perm α) x₀)
      (quotientStabilizerEquiv_smul (Equiv.Perm α) x₀))

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
/-- The generator computation rule for {name}`TauCeti.indTrivialStabilizerEquiv`: the generator
carried by {lean}`σ` goes to the basis vector of the point {lean}`σ⁻¹ x₀`. -/
@[simp↓]
theorem indTrivialStabilizerEquiv_apply_mk (σ : Equiv.Perm α) (a : k) :
    indTrivialStabilizerEquiv k x₀
        (Representation.IndV.mk (stabilizer (Equiv.Perm α) x₀).subtype
          (Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k) σ a) =
      MonoidAlgebra.single (σ⁻¹ x₀) a := by
  rw [indTrivialStabilizerEquiv, Representation.Equiv.trans_apply, indTrivialEquiv_apply_mk,
    ofMulActionEquivCongr_apply_single, quotientStabilizerEquiv_mk, Equiv.Perm.smul_def]

/-- *The permutation character.* The character at {lean}`σ` of the trivial representation of the
stabilizer of {lean}`x₀` induced up to {lean}`Equiv.Perm α` is the number of points of {lean}`α`
fixed by {lean}`σ`, cast into {lean}`k`.

Not a {tactic}`simp` lemma: the general {name}`TauCeti.char_ind_trivial` is one, and it already
rewrites this left-hand side -- to the number of fixed _cosets_ -- so tagging this specialisation
fails the {name}`Batteries.Linter.simpNF` linter. -/
theorem char_ind_trivial_stabilizer [Finite α] (σ : Equiv.Perm α) :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).character σ = Nat.card {x : α // σ x = x} := by
  rw [Representation.char_iso (indTrivialStabilizerEquiv k x₀), char_ofMulAction]
  simp only [Equiv.Perm.smul_def]

/-- *The permutation character is the trivial character plus the standard one.* The trivial quotient
contributes $`1` over any commutative ring, even when $`|\alpha|` is not a unit in {lean}`k` and the
invariant line does not split off. -/
theorem char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation [Finite α]
    (σ : Equiv.Perm α) :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).character σ =
      1 + (standardRepresentation k α).character σ := by
  have : Nonempty α := ⟨x₀⟩
  rw [Representation.char_iso (indTrivialStabilizerEquiv k x₀), char_standardRepresentation,
    add_comm, sub_add_cancel]

end Equivalence

section Induced

variable (k : Type u) [Field k] {α : Type v} (x₀ : α)

/-- The induced representation has dimension the number of points. -/
theorem finrank_ind_trivial_stabilizer [Fintype α] :
    Module.finrank k (Representation.IndV (stabilizer (Equiv.Perm α) x₀).subtype
        (Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k)) = Fintype.card α := by
  rw [(indTrivialStabilizerEquiv k x₀).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis α k)]

/-- *The self-pairing of the permutation character is $`2`*, the number of double cosets of the
point stabilizer.  So the permutation representation has exactly two irreducible constituents, each
occurring once. -/
theorem characterPairing_ind_trivial_stabilizer [Fintype α] [DecidableEq α] [Nontrivial α]
    (hG : IsUnit (Nat.card (Equiv.Perm α) : k)) :
    characterPairing
        (ofCharacter ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
          (stabilizer (Equiv.Perm α) x₀).subtype))
        (ofCharacter ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
          (stabilizer (Equiv.Perm α) x₀).subtype)) = 2 := by
  rw [characterPairing_ind_trivial_eq_card_doubleCosetQuotient k
    (stabilizer (Equiv.Perm α) x₀) (stabilizer (Equiv.Perm α) x₀) hG,
    card_doubleCosetQuotient_stabilizer x₀]
  norm_num

end Induced

/-! ### The $`S_4` instance

$`G = S_4` with $`H` the stabilizer of a point is the worked example: the induced trivial
representation is the natural permutation representation on four points, there are two double
cosets, and over a field in which $`4 \ne 0` the representation splits as the trivial one plus a
three-dimensional irreducible. -/

section SymmetricFour

variable (k : Type u) [Field k] (x₀ : Fin 4)

/-- The stabilizer of a point of {lean}`Fin 4` has two double cosets in $`S_4`: the two orbits of
$`S_4` on ordered pairs of points, the diagonal and the off-diagonal one. -/
theorem card_doubleCosetQuotient_stabilizer_fin_four :
    Nat.card (DoubleCoset.Quotient (↑(stabilizer (Equiv.Perm (Fin 4)) x₀))
      (↑(stabilizer (Equiv.Perm (Fin 4)) x₀) : Set (Equiv.Perm (Fin 4)))) = 2 :=
  card_doubleCosetQuotient_stabilizer x₀

/-- $`\operatorname{Ind}_{S_3}^{S_4} 1` is four-dimensional: it is the permutation representation on
four points. -/
theorem finrank_ind_trivial_stabilizer_fin_four :
    Module.finrank k (Representation.IndV (stabilizer (Equiv.Perm (Fin 4)) x₀).subtype
        (Representation.trivial k (stabilizer (Equiv.Perm (Fin 4)) x₀) k)) = 4 := by
  rw [finrank_ind_trivial_stabilizer k x₀]
  simp

/-- The complementary constituent of $`\operatorname{Ind}_{S_3}^{S_4} 1` is three-dimensional. -/
theorem finrank_augmentationSubrepresentation_fin_four :
    Module.finrank k
        (augmentationSubrepresentation k (Equiv.Perm (Fin 4)) (Fin 4)).toSubmodule = 3 := by
  simp

/-- The standard representation of $`S_4` is irreducible over a field in which $`4` is nonzero, so
$`\operatorname{Ind}_{S_3}^{S_4} 1` really is the trivial representation plus a three-dimensional
irreducible. -/
theorem isIrreducible_standardRepresentation_fin_four (h : (4 : k) ≠ 0) :
    (standardRepresentation k (Fin 4)).IsIrreducible :=
  isIrreducible_standardRepresentation (by simp) (Or.inr (by simpa using h))

end SymmetricFour

end TauCeti
