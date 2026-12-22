/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.Basic
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Laurent
import scripts.DocRoles

set_option doc.verso true

/-!
# The PBW Rees algebra with the parameter inverted

The PBW Rees algebra $`\operatorname{reesAlgebra}(R, L)` is a family over the parameter line $`R[t]`
whose fibre at $`t = 1` is the enveloping algebra $`U_R(L)` and whose fibre at $`t = 0` is, for $`L`
free over $`R`, the symmetric algebra. Away from $`t = 0` the family is constant: after scalar
extension along $`R[t] \to R[t, t^{-1}]` it becomes $`R[t, t^{-1}] \otimes_{R} U_R(L)`, with the
Rees generator $`j(x) = \iota(x) t` going to $`t \otimes \iota(x)` and the parameter going to
$`t \otimes 1`. Only the scalar extension along the commutative parameter ring is used; no
noncommutative localization is involved.

This comparison holds over every commutative ring and for every Lie algebra; it requires neither
freeness of the Lie algebra nor a characteristic hypothesis, only the exhaustive PBW filtration.

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesLaurentEquiv`: the $`R[t, t^{-1}]`-algebra
  isomorphism
  $`R[t, t^{-1}] \otimes_{R[t]} \operatorname{reesAlgebra}(R, L) \simeq R[t, t^{-1}] \otimes_R U_R(L)`.

## References

* J. Dixmier, _Enveloping Algebras_, for the Rees construction of a filtered enveloping algebra.
-/

public section

open Polynomial LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- Inverting the parameter of the PBW Rees algebra gives the constant family: the scalar
extension along $`R[t] \to R[t, t^{-1}]` is $`R[t, t^{-1}] \otimes_{R} U_R(L)`. -/
noncomputable def reesLaurentEquiv :
    (R[T;T⁻¹] ⊗[R[X]] reesAlgebra R L) ≃ₐ[R[T;T⁻¹]] R[T;T⁻¹] ⊗[R] U :=
  coeffSubalgebra.baseChangeLaurentEquiv (pbwFiltration R L) (one_mem_pbwFiltration R L 1)
    (iSup_pbwFiltration_eq_top R L)

variable {R L}

/-- The comparison multiplies the image of the Rees factor under {name}`toLaurentTensor` by the
scalar factor. -/
@[simp]
theorem reesLaurentEquiv_tmul (f : R[T;T⁻¹]) (p : reesAlgebra R L) :
    reesLaurentEquiv R L (f ⊗ₜ[R[X]] p) = f • toLaurentTensor R U p :=
  coeffSubalgebra.baseChangeLaurentEquiv_tmul _ _ _ f p

/-- The comparison sends the Rees generator $`j(x)` to $`t \otimes \iota(x)`. -/
theorem reesLaurentEquiv_one_tmul_reesGenerator (x : L) :
    reesLaurentEquiv R L (1 ⊗ₜ[R[X]] reesGenerator R L x) =
      T 1 ⊗ₜ _root_.UniversalEnvelopingAlgebra.ι R x := by
  rw [reesLaurentEquiv_tmul, coe_reesGenerator, toLaurentTensor_monomial, one_smul,
    Nat.cast_one]

/-- The inverse comparison sends the image {forward_lean}`toLaurentTensor p` to $`1 \otimes p`. -/
@[simp]
theorem reesLaurentEquiv_symm_toLaurentTensor (p : reesAlgebra R L) :
    (reesLaurentEquiv R L).symm (toLaurentTensor R U p) = 1 ⊗ₜ[R[X]] p :=
  coeffSubalgebra.baseChangeLaurentEquiv_symm_toLaurentTensor _ _ _ p

/-- The inverse comparison sends $`f \otimes \iota(x)` to $`f t^{-1} \otimes j(x)`. -/
-- Rewrite before the simplifier expands the canonical enveloping generator.
@[simp↓]
theorem reesLaurentEquiv_symm_tmul_ι (f : R[T;T⁻¹]) (x : L) :
    (reesLaurentEquiv R L).symm (f ⊗ₜ _root_.UniversalEnvelopingAlgebra.ι R x) =
      (f * T (-1)) ⊗ₜ[R[X]] reesGenerator R L x := by
  have hx := ι_mem_pbwFiltration_one R L x
  have h : reesGenerator R L x = coeffSubalgebra.monomial (pbwFiltration R L) 1 _ hx :=
    Subtype.ext (by rw [coe_reesGenerator, coeffSubalgebra.coe_monomial])
  rw [h, reesLaurentEquiv, coeffSubalgebra.baseChangeLaurentEquiv_symm_tmul_of_mem _ _ _ f hx,
    Nat.cast_one]

end TauCeti.UniversalEnvelopingAlgebra
