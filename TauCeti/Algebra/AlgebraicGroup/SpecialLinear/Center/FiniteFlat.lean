/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite flatness of the center of the special linear group

For a positive integer $`n`, the center of $`\operatorname{SL}_n` is the finite diagonalizable group
$`\mu_n`. The preceding center calculation identifies its coordinate Hopf algebra with the group
algebra $`k[\operatorname{Multiplicative}(\operatorname{ZMod}(n))]`. The standard group-algebra
basis therefore makes this coordinate ring finite free of rank $`n` over $`k`.

This file transports the standard group-algebra basis across
{name (full := TauCeti.SpecialLinear.centerCoordinateIsoGroupAlgebra)}`SpecialLinear.centerCoordinateIsoGroupAlgebra`
to the represented center of $`\operatorname{SL}_n`. It follows that the center coordinate ring is
finite free and faithfully flat of rank $`n`. In particular, the structure morphism from that center
to the trivial group is a central isogeny. This is the finite-kernel input for the standard central
isogeny from $`\operatorname{SL}_n` to its adjoint form.

No reducedness or smoothness assertion is made: when the characteristic divides $`n`, $`\mu_n` is
finite flat but nonreduced, exactly as the group-scheme statement requires.

## Main declarations

* {forward}`TauCeti.SpecialLinear.moduleFinite_centerCoordinate`: the represented center of
  $`\operatorname{SL}_n` is finite over the ground field.
* {forward}`TauCeti.SpecialLinear.moduleFaithfullyFlat_centerCoordinate`: it is faithfully flat.
* {forward}`TauCeti.SpecialLinear.finrank_centerCoordinate`: its rank is $`n`.
* {forward}`TauCeti.SpecialLinear.centerDefiningIdeal_ne_augmentation`: for $`1 < n`, the
  scheme-theoretic center $`Z(\operatorname{SL}_n) = \mu_n` is nontrivial over every field.
* {forward}`TauCeti.SpecialLinear.isCentralIsogeny_centerStructureMorphism`: the center's structure
  morphism is a central isogeny.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Examples 2.4 and 5.49, and §21.4.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapter 3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace SpecialLinear

variable {k : Type u} [Field k] (n : ℕ)

-- This is kept private because the public API records the resulting intrinsic module properties.
private noncomputable def centerCoordinateLinearEquiv (hn : 0 < n) :
    CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)) ≃ₗ[k]
      MonoidAlgebra k (Multiplicative (ZMod n)) :=
  LinearEquiv.ofBijective
    (centerCoordinateIsoGroupAlgebra n hn).hom.hom.toLinearMap
    (ConcreteCategory.bijective_of_isIso (centerCoordinateIsoGroupAlgebra n hn).hom)

/-- The represented center coordinate algebra of $`\operatorname{SL}_n` is a free module over the
ground field. -/
theorem moduleFree_centerCoordinate (hn : 0 < n) :
    Module.Free k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  let _ : Module.Free k (MonoidAlgebra k (Multiplicative (ZMod n))) := by
    infer_instance
  exact Module.Free.of_equiv (centerCoordinateLinearEquiv n hn).symm

/-- The represented center coordinate algebra of $`\operatorname{SL}_n` is finite as a module over
the ground field. -/
theorem moduleFinite_centerCoordinate (hn : 0 < n) :
    Module.Finite k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let _ : Module.Finite k (MonoidAlgebra k (Multiplicative (ZMod n))) := by
    infer_instance
  exact Module.Finite.equiv (centerCoordinateLinearEquiv n hn).symm

/-- The represented center coordinate algebra of $`\operatorname{SL}_n` is a finite-type algebra
over the ground field. -/
theorem finiteType_centerCoordinate (hn : 0 < n) :
    Algebra.FiniteType k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  exact (moduleFinite_centerCoordinate n hn).finiteType

/-- The represented center coordinate algebra of $`\operatorname{SL}_n` is faithfully flat over the
ground field. -/
theorem moduleFaithfullyFlat_centerCoordinate (hn : 0 < n) :
    Module.FaithfullyFlat k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let _ : Module.FaithfullyFlat k (MonoidAlgebra k (Multiplicative (ZMod n))) := by
    infer_instance
  exact Module.FaithfullyFlat.of_linearEquiv k
    (MonoidAlgebra k (Multiplicative (ZMod n))) (centerCoordinateLinearEquiv n hn)

/-- The represented center coordinate algebra of $`\operatorname{SL}_n` has rank {lean}`n` over the
ground field. -/
theorem finrank_centerCoordinate (hn : 0 < n) :
    Module.finrank k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) = n := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [(centerCoordinateLinearEquiv n hn).finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod n)) k)]
  simp

/-- For $`1 < n`, the scheme-theoretic center $`Z(\operatorname{SL}_n) = \mu_n` is nontrivial over
every field. -/
theorem centerDefiningIdeal_ne_augmentation {n : ℕ} (hn : 1 < n) :
    CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) ≠
      HopfIdeal.augmentation k (coordinateHopfAlgebra k n) := by
  intro heq
  have hrank := finrank_centerCoordinate (k := k) n (Nat.zero_lt_of_lt hn)
  have haug := HopfIdeal.finrank_quotient_augmentation (R := k) (coordinateHopfAlgebra k n)
  rw [heq, haug] at hrank
  omega

/-- The structure morphism from the represented center of $`\operatorname{SL}_n` to the trivial
group is a central isogeny. The kernel is the center itself, identified with the finite flat group
$`\mu_n`. -/
theorem isCentralIsogeny_centerStructureMorphism (hn : 0 < n) :
    CommHopfAlgCat.IsCentralIsogeny
      (CommHopfAlgCat.ofHom
        (Bialgebra.unitBialgHom k
          (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
            (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))))) := by
  let _ : Module.Finite k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    moduleFinite_centerCoordinate n hn
  let _ : Module.FaithfullyFlat k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    moduleFaithfullyFlat_centerCoordinate n hn
  let _ : Coalgebra.IsCocomm k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    (CommHopfAlgCat.isCentral_centerDefiningIdeal
      (coordinateHopfAlgebra k n)).isCocomm_quotient
  exact CommHopfAlgCat.isCentralIsogeny_unit_of_isCocomm
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
      (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)))

end SpecialLinear

end

end TauCeti
