/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.Split
public import TauCeti.RepresentationTheory.GroupAlgebra.Split.RootsOfUnity
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting $`C_3` in characteristic $`2`

$`\mathbb{F}_2` does not split $`C_3`
({forward}`TauCeti.GroupAlgebraBlockExamples.not_scalarSchur_zmod_two_c₃`). If $`\mathbb{F}_2` split
$`C_3`, every block of $`\mathbb{F}_2[C_3]` would stay a block over every extension field
({name}`TauCeti.IsBlockIdempotent.centerMapRingHom_of_scalarSchur`). Over a field of characteristic
$`2` containing a root of $`X^2 + X + 1`, such as the algebraic closure of $`\mathbb{F}_2`, the
block $`r + r^2` splits into two blocks
({name}`TauCeti.GroupAlgebraBlockExamples.not_isBlockIdempotent_centerMapRingHom_r_add_r_sq`). So
some simple $`\mathbb{F}_2[C_3]`-module has endomorphisms beyond the scalars: the two-dimensional
one, on which $`r` acts with the eigenvalues of $`\mathbb{F}_4 \setminus \mathbb{F}_2`.

The infinite field $`\mathbb{F}_4(T)` does split $`C_3`
({forward}`TauCeti.GroupAlgebraBlockExamples.scalarSchur_ratFunc_galoisField_two_two`). Splitting
results for finite fields do not apply to it; instead it contains the primitive cube roots of unity
of $`\mathbb{F}_4`
({forward}`TauCeti.GroupAlgebraBlockExamples.hasEnoughRootsOfUnity_ratFunc_galoisField_two_two`), so
the generator $`r` is diagonalizable over $`\mathbb{F}_4(T)` and every simple representation of
$`C_3` over it is a line ({name}`TauCeti.finrank_end_eq_one_of_hasEnoughRootsOfUnity`).
-/

public section

open CategoryTheory

namespace TauCeti.GroupAlgebraBlockExamples

/-- *$`\mathbb{F}_2` does not split {name}`C₃`*: some simple finite-dimensional representation of
{name}`C₃` over $`\mathbb{F}_2` has an endomorphism space of dimension other than $`1`. -/
theorem not_scalarSchur_zmod_two_c₃ :
    ¬ ∀ V : FDRep (ZMod 2) C₃, Simple V → Module.finrank (ZMod 2) (V ⟶ V) = 1 := by
  intro hk
  let K := AlgebraicClosure (ZMod 2)
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (k := K)
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) (by
      rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree = 2 by
        compute_degree!]
      decide)
  have hα' : α ^ 2 + α + 1 = 0 := by simpa using hα
  exact not_isBlockIdempotent_centerMapRingHom_r_add_r_sq hα'
    (isBlockIdempotent_r_add_r_sq.centerMapRingHom_of_scalarSchur hk (ZMod.castHom (dvd_refl 2) K))

/-- $`\mathbb{F}_4(T)` contains a primitive cube root of unity, the image of one of $`\mathbb{F}_4`.
-/
theorem hasEnoughRootsOfUnity_ratFunc_galoisField_two_two :
    HasEnoughRootsOfUnity (RatFunc (GaloisField 2 2)) 3 := by
  have : HasEnoughRootsOfUnity (GaloisField 2 2) 3 :=
    hasEnoughRootsOfUnity_of_dvd_natCard_sub_one (by
      rw [GaloisField.card 2 2 two_ne_zero]; norm_num)
  exact .of_injective (algebraMap (GaloisField 2 2) (RatFunc (GaloisField 2 2))).injective

attribute [local instance] hasEnoughRootsOfUnity_ratFunc_galoisField_two_two in
/-- *The infinite field $`\mathbb{F}_4(T)` splits {name}`C₃`*: every simple finite-dimensional
representation of {name}`C₃` over $`\mathbb{F}_4(T)` has a one-dimensional endomorphism space. -/
theorem scalarSchur_ratFunc_galoisField_two_two (V : FDRep (RatFunc (GaloisField 2 2)) C₃)
    [Simple V] : Module.finrank (RatFunc (GaloisField 2 2)) (V ⟶ V) = 1 :=
  finrank_end_eq_one_of_hasEnoughRootsOfUnity (m := 3)
    (fun g ↦ by simpa using pow_card_eq_one (x := g)) V

end TauCeti.GroupAlgebraBlockExamples
