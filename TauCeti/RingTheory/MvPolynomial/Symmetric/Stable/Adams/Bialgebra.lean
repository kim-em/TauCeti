/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
import TauCeti.Algebra.HopfAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Adams operations are morphisms of Hopf algebras

Over a commutative ring $`R`, the substitution $`x_i \mapsto x_i^n` respects the splitting of an
alphabet into two, so the Adams operation $`\psi_n` of {name}`TauCeti.SymmetricFunction.adams`
commutes with the comultiplication and the counit of $`\Lambda_R`. It is therefore a morphism of
bialgebras, and hence commutes with the antipode.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.adamsBialgHom` applied to $`R` and $`n`: $`\psi_n` as a
  morphism of bialgebras.

## Main results

* {forward}`TauCeti.SymmetricFunction.comul_adams`,
  {forward}`TauCeti.SymmetricFunction.counit_adams`,
  {forward}`TauCeti.SymmetricFunction.antipode_adams`: $`\psi_n` commutes with the comultiplication,
  the counit and the antipode, so it is a morphism of Hopf algebras.

## References

* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, Exercises 2.9.9 and
  2.9.10: the compatibility of the Frobenius endomorphisms $`f \mapsto f(x_0^n, x_1^n, \ldots)` of
  $`\Lambda` with the Hopf structure.
-/

public section

namespace TauCeti

open _root_.MvPolynomial

namespace SymmetricFunction

section Bialgebra

variable (R : Type*) [CommRing R] (n : ℕ) [NeZero n]

/-- *The Adams operation commutes with the comultiplication*:
$`\Delta(\psi_n f) = (\psi_n \otimes \psi_n)(\Delta f)`. -/
@[simp]
theorem comul_adams (x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (adams R n x) =
      Algebra.TensorProduct.map (adams R n) (adams R n) (Coalgebra.comul (R := R) x) := by
  have h (d e : ℕ) : (splitSpecialization R d e).comp
      (Algebra.TensorProduct.map (adams R n) (adams R n)) =
        (expand n).comp (splitSpecialization R d e) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  refine ext_splitSpecialization R fun d => ?_
  have hd := AlgHom.congr_fun (h d d) (Coalgebra.comul (R := R) x)
  simp only [AlgHom.comp_apply, splitSpecialization_comul, specialization_adams,
    rename_expand] at hd ⊢
  exact hd.symm

/-- *The Adams operation commutes with the counit.* -/
@[simp]
theorem counit_adams (x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (adams R n x) = Coalgebra.counit (R := R) x := by
  -- in the empty alphabet, every polynomial is a constant, which `expand n` fixes
  have h : expand n (specialization R 0 x) = specialization R 0 x := by
    rw [eq_C_of_isEmpty (specialization R 0 x), expand_C]
  refine C_injective (Fin 0) R ?_
  rw [C_counit, C_counit, specialization_adams, h]

/-- *The Adams operation $`\psi_n` as a morphism of bialgebras.* -/
noncomputable def adamsBialgHom : SymmetricFunction R →ₐc[R] SymmetricFunction R :=
  BialgHom.ofAlgHom (adams R n) (AlgHom.ext fun x => counit_adams R n x)
    (AlgHom.ext fun x => (comul_adams R n x).symm)

/-- The bialgebra morphism {name}`TauCeti.SymmetricFunction.adamsBialgHom` is the Adams operation.
-/
@[simp]
theorem adamsBialgHom_apply (x : SymmetricFunction R) : adamsBialgHom R n x = adams R n x :=
  (rfl)

/-- The algebra homomorphism underlying {name}`TauCeti.SymmetricFunction.adamsBialgHom` is the Adams
operation. -/
@[simp]
theorem adamsBialgHom_toAlgHom :
    (adamsBialgHom R n : SymmetricFunction R →ₐ[R] SymmetricFunction R) = adams R n :=
  AlgHom.ext (adamsBialgHom_apply R n)

/-- *The Adams operation commutes with the antipode*: $`S(\psi_n f) = \psi_n(S f)`, so $`\psi_n` is
a morphism of Hopf algebras. -/
@[simp]
theorem antipode_adams (x : SymmetricFunction R) :
    HopfAlgebra.antipode R (adams R n x) = adams R n (HopfAlgebra.antipode R x) := by
  rw [← adamsBialgHom_apply, ← adamsBialgHom_apply, BialgHomClass.map_antipode]

end Bialgebra

end SymmetricFunction

end TauCeti
