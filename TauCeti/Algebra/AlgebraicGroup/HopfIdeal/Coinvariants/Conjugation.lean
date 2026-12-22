/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation on the functions invariant under a normal subgroup

Let $`G = \operatorname{Spec} H` be an affine group over a commutative ring $`R` and
$`N \subseteq G` a normal closed subgroup, cut out by a normal Hopf ideal $`I`. Conjugation by a
rational point $`g` of $`G` carries $`N` to itself, so it carries a function invariant under right
translation by $`N` to another such function: the coordinate automorphism of $`x \mapsto g x g^{-1}`
preserves the coinvariants of $`I`. Over a field, where $`\operatorname{Spec} H^N` is the quotient
$`G/N`, this says that conjugation by $`g` descends to $`G/N`.

This is the conjugation counterpart of
{name (scope := "TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Translation")}`TauCeti.HopfIdeal.leftTranslationAlgEquiv_mem_coinvariants`,
which needs no normality.

## Main declarations

* {forward}`TauCeti.HopfIdeal.IsNormal.pointConjugationAlgHom_mem_coinvariants`: conjugation by a
  rational point preserves the coinvariants of a normal Hopf ideal.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §5.c.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  {I : HopfIdeal R H}

/-- *Conjugation by a rational point preserves the functions invariant under a normal subgroup.* If
{lean}`I` is a normal Hopf ideal and {lean}`x` is a coinvariant of {lean}`I`, then the pullback of
{lean}`x` along $`y \mapsto g y g^{-1}` is again a coinvariant of {lean}`I`, for every rational
point {lean}`g`. -/
theorem IsNormal.pointConjugationAlgHom_mem_coinvariants (hI : I.IsNormal)
    (g : WithConv (H →ₐ[R] R)) {x : H} (hx : x ∈ I.coinvariants) :
    HopfAlgebra.pointConjugationAlgHom g x ∈ I.coinvariants := by
  refine (mem_coinvariants_iff_forall_mul (H := _root_.CommHopfAlgCat.of R H)).mpr ?_
  intro A a n hn
  -- Evaluating the conjugated function at a point evaluates the function at the conjugate.
  have key (y : WithConv (H →ₐ[R] A)) :
      y.ofConv (HopfAlgebra.pointConjugationAlgHom g x) =
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g * y *
          (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹).ofConv x := by
    rw [← HopfAlgebra.comp_pointConjugationAlgHom g y, ofConv_toConv, AlgHom.comp_apply]
  rw [key (a * n), key a, ← conj_mul]
  exact ofConv_mul_apply_of_mem_coinvariants (H := _root_.CommHopfAlgCat.of R H) hx _
    ((CommHopfAlgCat.quotientPointsSubgroup_normal (_root_.CommHopfAlgCat.of R H) I hI A).conj_mem
      n hn (AlgHom.mapValue (H := H) (Algebra.ofId R A) g))

end TauCeti.HopfIdeal
