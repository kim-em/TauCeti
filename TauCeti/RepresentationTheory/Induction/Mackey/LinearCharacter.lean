/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Two
public import TauCeti.RepresentationTheory.Induction.Mackey.Split
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.GroupTheory.IndexNormal
import scripts.DocRoles

set_option doc.verso true

/-!
# Inducing a linear character from a normal subgroup

Let $`N` be a normal subgroup of a finite group $`G` and let $`\chi` (a monoid homomorphism from
$`N` to $`k^\times`) be a linear character, carried by the one-dimensional representation
{name}`FDRep.ofLinearCharacter` of $`\chi`. The Mackey
irreducibility criterion for a normal subgroup,
{name}`TauCeti.simple_indFDRep_iff_of_normal`, asks that the representation be irreducible --
automatic here, a line having no proper nonzero subrepresentation -- and that no conjugate
$`{}^s \chi` for $`s \notin N` be isomorphic to $`\chi`. On a line that second condition is an
identity in the monoid homomorphisms from $`N` to $`k^\times`, because a one-dimensional
representation is determined by the scalar it acts by:
{name}`FDRep.nonempty_iso_ofLinearCharacter_iff`. The criterion therefore becomes elementary group
theory: $`\operatorname{Ind}_N^G \chi` is irreducible exactly when *no element outside $`N`
stabilizes $`\chi`*, that is, when for every $`s \notin N` there is an $`x \in N` with
$`\chi(s x s^{-1}) \ne \chi(x)`.

A subgroup of *index two inverted by conjugation* -- the rotation subgroup of a dihedral or of a
generalized quaternion group -- makes the condition uniform in $`s`: conjugation sends $`\chi` to
$`\chi^{-1}` for every $`s \notin N`, so the criterion collapses to $`\chi \ne \chi^{-1}`, that some
value of $`\chi` fails to square to $`1`. This is
{forward}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv`, and the inversion need only
be checked on a single element outside $`N`.

When $`\chi` is moreover *faithful* the condition loses all reference to $`\chi`:
$`\chi(s x s^{-1}) \ne \chi(x)` becomes $`s x s^{-1} \ne x`, so the induced representation is
irreducible exactly when the centralizer of $`N` in $`G` is contained in $`N`. This is the form the
classical examples are checked in -- $`A_3 \triangleleft S_3` in
{module -checked}`TauCeti.RepresentationTheory.Induction.Mackey.SymmetricThree.Basic`, and the
rotation subgroup of a dihedral group -- where the ambient group is visibly nonabelian on $`N`.

The whole file is the normal-subgroup half of a dichotomy already visible in $`S_3`: nothing induced
from the _non-normal_ point stabilizer of $`S_3` is irreducible
({name (scope := "TauCeti.RepresentationTheory.Induction.Mackey.SymmetricThree.Basic")}`TauCeti.not_simple_indFDRep_stabilizer_perm_fin_three`),
while a faithful character of the normal subgroup $`A_3` does induce irreducibly.

## Main statements

* {forward}`TauCeti.conjNormalFDRep_ofLinearCharacter`: conjugating a one-dimensional representation
  conjugates its linear character, as an equality of objects.
* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_iff`: *the Mackey criterion for an induced
  linear character* -- $`\operatorname{Ind}_N^G \chi` is irreducible exactly when no element outside
  $`N` stabilizes $`\chi`.
* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv`: for an inverted subgroup
  of index two, exactly when some value of $`\chi` is not a square root of $`1`.
* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_centralizer_le`: for a faithful $`\chi`,
  exactly when $`C_G(N) \le N`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Chapter 7.4, Proposition 23 and its
  corollary for a normal subgroup.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

section Conjugation

variable {k G : Type u} [CommRing k] [Group G] {N : Subgroup G} [N.Normal]

/-- *Conjugating a one-dimensional representation conjugates its linear character.* Both sides are
the line {lean}`k` with $`x : N` acting by the scalar $`\chi(g^{-1} x g)`, so this is an equality of
objects of {lean}`FDRep k N`, not merely an isomorphism. -/
@[simp]
theorem conjNormalFDRep_ofLinearCharacter (g : G) (χ : N →* kˣ) :
    conjNormalFDRep g (FDRep.ofLinearCharacter χ) =
      FDRep.ofLinearCharacter (χ.comp (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom) :=
  FDRep.actionRes_obj_ofLinearCharacter _ _

/-- *A conjugate of a one-dimensional representation is isomorphic to it exactly when the
conjugated linear character is the same one.*  There is no room for anything but an equality of
scalars: a line is determined by the character it carries.

Not a {tactic}`simp` lemma: with {name}`conjNormalFDRep_ofLinearCharacter` tagged, {tactic}`simp`
already rewrites this left-hand side to {lean}`χ.comp (MulAut.conjNormal g)⁻¹.toMonoidHom = χ`
through {name}`FDRep.nonempty_iso_ofLinearCharacter_iff`, so tagging it too is a
{name (full := Batteries.Linter.simpNF)}`simpNF` violation.
This is the pointwise spelling of that same condition. -/
theorem nonempty_iso_conjNormalFDRep_ofLinearCharacter_iff (g : G) (χ : N →* kˣ) :
    Nonempty (conjNormalFDRep g (FDRep.ofLinearCharacter (k := k) χ) ≅ FDRep.ofLinearCharacter χ) ↔
      ∀ x : N, χ (MulAut.conjNormal g⁻¹ x) = χ x := by
  rw [conjNormalFDRep_ofLinearCharacter, FDRep.nonempty_iso_ofLinearCharacter_iff]
  exact DFunLike.ext_iff

end Conjugation

section Criterion

variable {k G : Type u} [Field k] [Group G] {N : Subgroup G} [N.Normal] [Finite G] [IsAlgClosed k]
  [NeZero (Nat.card G : k)]

/-- *The Mackey irreducibility criterion for an induced linear character.* For a normal subgroup
$`N \triangleleft G` and a linear character {lean}`χ : N →* kˣ`, the induced representation
$`\operatorname{Ind}_N^G \chi` is irreducible exactly when *no element of {lean}`G` outside
{lean}`N` stabilizes {lean}`χ`*: for every $`s \notin N` some $`x \in N` has
$`\chi(s x s^{-1}) \ne \chi(x)`.

The irreducibility of {lean}`χ` itself, which the general criterion also asks for, is automatic: a
line has no proper nonzero subrepresentation. -/
theorem simple_indFDRep_ofLinearCharacter_iff (χ : N →* kˣ) :
    Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ↔
      ∀ s ∉ N, ∃ x : N, χ (MulAut.conjNormal s x) ≠ χ x := by
  rw [simple_indFDRep_iff_of_normal]
  simp only [not_nonempty_iff.symm, nonempty_iso_conjNormalFDRep_ofLinearCharacter_iff, not_forall,
    and_iff_right (FDRep.simple_ofLinearCharacter χ)]
  -- The general criterion conjugates by `s⁻¹`; reindex over the complement of `N`, which is
  -- closed under inversion.
  exact ⟨fun h s hs => by simpa using h s⁻¹ (fun hc => hs (by simpa using inv_mem hc)),
    fun h s hs => by simpa using h s⁻¹ (fun hc => hs (by simpa using inv_mem hc))⟩

omit [N.Normal] in
/-- *The Mackey criterion for a linear character of an inverted subgroup of index two:* the induced
representation is irreducible exactly when some value of {lean}`χ` is not a square root of $`1`.
Conjugation by any element outside {lean}`N` inverts it, by
{name}`TauCeti.conj_eq_inv_of_notMem_of_index_two`, so $`{}^s \chi = \chi^{-1}` for every such
{lean}`s` and the criterion becomes the single condition $`\chi \ne \chi^{-1}`. The inversion
hypothesis is asked of the one outside element {lean}`s` only. -/
theorem simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv (hindex : N.index = 2) {s : G}
    (hs : s ∉ N) (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) (χ : N →* kˣ) :
    Simple (indFDRep (FDRep.ofLinearCharacter χ)) ↔ ∃ x, χ x ^ 2 ≠ 1 := by
  let _ : N.Normal := Subgroup.normal_of_index_eq_two hindex
  rw [simple_indFDRep_ofLinearCharacter_iff]
  -- Conjugation by any `t` outside `N` inverts `χ`, so `χ ({}^t x) ≠ χ x` says exactly that `χ x`
  -- is not its own inverse; only the existence of such an `x` is left on either side.
  have key : ∀ {t : G}, t ∉ N → ∀ x : N, (χ (MulAut.conjNormal t x) ≠ χ x ↔ χ x ^ 2 ≠ 1) := by
    intro t ht x
    have hconj : MulAut.conjNormal t x = x⁻¹ :=
      Subtype.ext (by
        rw [MulAut.conjNormal_apply]
        simpa using conj_eq_inv_of_notMem_of_index_two hindex hs hinv ht x.property)
    rw [hconj, map_inv, ne_eq, ne_eq, inv_eq_iff_mul_eq_one, ← sq]
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ t ht => ⟨x, (key ht x).mpr hx⟩⟩
  obtain ⟨x, hx⟩ := h s hs
  exact ⟨x, (key hs x).mp hx⟩

/-- *A faithful linear character of a normal subgroup induces irreducibly exactly when the
centralizer of that subgroup is no bigger than the subgroup.* Faithfulness turns the Mackey
condition $`\chi(s x s^{-1}) \ne \chi(x)` into $`s x s^{-1} \ne x`, so all reference to {lean}`χ`
disappears and only the position of {lean}`N` inside {lean}`G` is left. -/
theorem simple_indFDRep_ofLinearCharacter_iff_centralizer_le {χ : N →* kˣ}
    (hχ : Function.Injective χ) :
    Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ↔
      Subgroup.centralizer (N : Set G) ≤ N := by
  rw [simple_indFDRep_ofLinearCharacter_iff]
  constructor
  · intro h s hs
    by_contra hsN
    obtain ⟨x, hx⟩ := h s hsN
    refine hx (congrArg χ (Subtype.ext ?_))
    rw [MulAut.conjNormal_apply, ← Subgroup.mem_centralizer_iff.mp hs (x : G) x.property]
    group
  · intro h s hs
    by_contra hall
    refine hs (h (Subgroup.mem_centralizer_iff.mpr fun x hxN => ?_))
    have hx : s * x * s⁻¹ = x := by
      have hconj := congrArg Subtype.val (hχ (not_not.mp (not_exists.mp hall ⟨x, hxN⟩)))
      rwa [MulAut.conjNormal_apply] at hconj
    conv_lhs => rw [← hx]
    group

end Criterion

end TauCeti
