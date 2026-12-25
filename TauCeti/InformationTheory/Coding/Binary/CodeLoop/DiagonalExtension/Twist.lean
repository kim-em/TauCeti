/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Representation
public import TauCeti.RepresentationTheory.Normalizer
import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists of the monomial representation of a diagonal extension by automorphisms

Let $`\theta` be a factor set of a binary linear code $`C`, let $`Q` be the diagonal extension of
its code loop ({name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension`), and let $`\rho` be the
monomial representation of $`Q` on the functions on $`C`
({name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension.representation`). This file shows that every
automorphism $`\alpha` of $`Q` is implemented on that module: over a field $`k` of characteristic
not two there is an invertible operator $`T` on the functions on $`C` with

$`T \circ \rho(g) = \rho(\alpha(g)) \circ T` for all $`g` in $`Q`,

that is, an equivalence of $`\rho` with its twist $`\rho \circ \alpha`. The reason is that $`\rho`
is absolutely irreducible and its character is supported on the centre $`\{1, x_{-1}\}` of $`Q`,
which every automorphism fixes elementwise
({name (full := TauCeti.BinaryCode.CodeLoop.DiagonalExtension.trace_representation_map)}`trace_representation_map`);
an absolutely irreducible representation is determined by its character, in any characteristic. No
hypothesis on the code is needed. The representation is faithful, so the invertible operators
normalizing its image act on $`Q` by automorphisms ({name}`Representation.normalizerHom`), and the
statement says that this action is onto the automorphism group of $`Q`.

Every such operator $`T` is a similitude of the standard bilinear form
$`\sum_c f_1(c) \cdot f_2(c)`, which $`\rho` preserves: it multiplies the form by a nonzero scalar.
The same holds for an equivalence of $`\rho` with its twist by any endomorphism of $`Q`.

For the Parker loop, the code loop of the extended binary Golay code, $`Q` is Conway's extraspecial
group $`Q_x` of order $`2^{25}` and $`\rho` is its action on the module $`4096_x`. The centralizer
$`2^{1 + 24} . \operatorname{Co}_1` of an involution of the Monster acts on $`4096_x` tensored with
the $`24`-dimensional space of the Leech lattice, and in Conway's construction its elements act
there through operators on $`4096_x` implementing automorphisms of $`Q_x` in this sense, paired with
isometries of the Leech lattice. The operators $`\rho g` implement the inner automorphisms, and
{name (scope := "TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.StandardAut")}`TauCeti.BinaryCode.CodeLoop.standardAutRepresentation`
gives explicit operators implementing the standard automorphisms; for an arbitrary automorphism the
existence statement of this file supplies an operator without a formula.

## Main results

The following are in the namespace {name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension`.

* {forward (full := TauCeti.BinaryCode.CodeLoop.DiagonalExtension.nonempty_equiv_representation_comp)}`nonempty_equiv_representation_comp`:
  over a field of characteristic not two, the monomial representation is equivalent to its twist by
  every automorphism.
* {forward (full := TauCeti.BinaryCode.CodeLoop.DiagonalExtension.normalizerHom_representation_surjective)}`normalizerHom_representation_surjective`:
  every automorphism of the group is induced by an invertible operator normalizing the image of the
  monomial representation.
* {forward (full := TauCeti.BinaryCode.CodeLoop.DiagonalExtension.exists_ne_zero_forall_equiv_dotProduct_eq_mul)}`exists_ne_zero_forall_equiv_dotProduct_eq_mul`:
  an equivalence of the monomial representation with its twist by an endomorphism of the group
  multiplies the standard bilinear form by a nonzero scalar.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math. 79
  (1985), 513–540, where automorphisms of $`Q_x` are made to act on $`4096_x` through the
  uniqueness of that representation.
-/

public section

namespace TauCeti.BinaryCode.CodeLoop.DiagonalExtension

open Matrix

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

variable (k : Type*) [Field k] [NeZero (2 : k)] {θ : LoopFactorSet C}

/-- *Every automorphism of the diagonal extension of a code loop is implemented on the monomial
representation.* Over a field of characteristic not two, the monomial representation $`\rho` on the
functions on the code is equivalent to its twist $`\rho \circ \alpha` by every automorphism
{lean}`α` of the group: some invertible operator $`T` satisfies
$`T \circ \rho(g) = \rho(\alpha(g)) \circ T` for all $`g`. -/
theorem nonempty_equiv_representation_comp (α : DiagonalExtension θ ≃* DiagonalExtension θ) :
    Nonempty ((representation k θ).Equiv
      ((representation k θ).comp (α : DiagonalExtension θ →* DiagonalExtension θ))) :=
  (isAbsolutelyIrreducible_representation k θ).nonempty_equiv_comp
    (α : DiagonalExtension θ →* DiagonalExtension θ) α.surjective fun g ↦ by
    simp only [Representation.character, MonoidHom.coe_ofClass, trace_representation_map]

/-- *Every automorphism of the diagonal extension of a code loop is induced by an operator
normalizing the monomial representation.* Over a field of characteristic not two, the action
{name}`Representation.normalizerHom` of the normalizer of the image of the monomial representation
on the group is onto its automorphism group. -/
theorem normalizerHom_representation_surjective (θ : LoopFactorSet C) :
    Function.Surjective ((representation k θ).normalizerHom (representation_injective k θ)) :=
  fun α ↦ (Representation.mem_range_normalizerHom_iff _).mpr
    (nonempty_equiv_representation_comp k α)

/-- *Operators implementing an endomorphism of the diagonal extension of a code loop are
similitudes.* Over a field of characteristic not two, an equivalence {lean}`e` of the monomial
representation $`\rho` with its twist $`\rho \circ \varphi` by an endomorphism {lean}`φ` of the
group, that is, an invertible operator with $`e \circ \rho(g) = \rho(\varphi(g)) \circ e` for all
$`g`, multiplies the standard bilinear form on the functions on the code by a nonzero scalar. -/
theorem exists_ne_zero_forall_equiv_dotProduct_eq_mul [Fintype C]
    {φ : DiagonalExtension θ →* DiagonalExtension θ}
    (e : (representation k θ).Equiv ((representation k θ).comp φ)) :
    ∃ a : k, a ≠ 0 ∧ ∀ f₁ f₂ : C → k, e f₁ ⬝ᵥ e f₂ = a * (f₁ ⬝ᵥ f₂) := by
  -- The standard bilinear form is invariant and, being a perfect pairing, not zero.
  have hB := isInvariantForm_representation_dotProductBilin k θ
  exact hB.exists_ne_zero_forall_apply_equiv_eq_mul dotProductBilin_ne_zero
    (isAbsolutelyIrreducible_representation k θ) (hB.comp φ) dotProductBilin_ne_zero e

end TauCeti.BinaryCode.CodeLoop.DiagonalExtension
