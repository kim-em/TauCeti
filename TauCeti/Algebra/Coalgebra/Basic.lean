/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.Coalgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coalgebra extensionality and counit identities

Coalgebra structures are determined by their comultiplication and counit.
The counit recovers an element from either leg of a finite representation of its coproduct.

If the comultiplication of an element $`a` of a coalgebra is a pure tensor $`b \otimes c`, then the
counit law $`(\varepsilon \otimes id) \circ \Delta = id` determines $`a` from it: applying it to
$`\Delta a = b \otimes c` gives $`a = \varepsilon(b) \cdot c`. In particular
$`\Delta a = a \otimes c` gives $`a = \varepsilon(a) \cdot c`, so in a bialgebra an element fixed by
the regular coaction, $`\Delta a = a \otimes 1`, is the scalar multiple $`\varepsilon(a) \cdot 1` of
the identity. The same holds after a linear map $`g` is applied to one leg:
$`(id \otimes g) (\Delta a) = b \otimes m` gives $`g a = \varepsilon(b) \cdot m`, and
$`(g \otimes id) (\Delta a) = m \otimes b` gives the same conclusion.

## Main declarations

* {forward}`Coalgebra.ext`: equality of coalgebras from equality of comultiplication and counit.
* {forward}`Coalgebra.sum_smul_counit`: the right counit identity in a finite coproduct
  representation.
* {forward}`Coalgebra.mul'_map_counit_counit_comul`:
  $`\varepsilon(a_1) \varepsilon(a_2) = \varepsilon(a)`.
* {forward}`Coalgebra.mul'_map_counit_comp_comul`:
  $`(\varepsilon \circ f)(a_1) (\varepsilon \circ g)(a_2) = s t \varepsilon(a)` when
  $`\varepsilon \circ f = s \varepsilon` and $`\varepsilon \circ g = t \varepsilon`.
* {forward}`Coalgebra.comul_eq_lTensor_lift_lTensor_comul`:
  $`a_1 \otimes a_2 = a_1 \otimes \varepsilon(a_2) a_3`.
* {forward}`Coalgebra.map_comul_sub_counit`: the coproduct after subtracting the counit term in each
  factor.
* {forward}`TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul`: $`\Delta a = b \otimes c` implies
  $`a = \varepsilon(b) \cdot c`.
* {forward}`TauCeti.Coalgebra.apply_eq_counit_smul_of_lTensor_comul_eq_tmul` and
  {forward}`TauCeti.Coalgebra.apply_eq_counit_smul_of_rTensor_comul_eq_tmul`: for a linear map $`g`,
  $`(id \otimes g) (\Delta a) = b \otimes m` or $`(g \otimes id) (\Delta a) = m \otimes b` implies
  $`g a = \varepsilon(b) \cdot m`.

## References

* M. E. Sweedler, _Hopf Algebras_, Chapter 1.
-/

public section

open scoped TensorProduct

namespace Coalgebra

section Semiring

variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

omit [Coalgebra R A] in
/-- Coalgebra structures with the same comultiplication and counit are equal. -/
@[ext] theorem ext {c d : Coalgebra R A} (hcomul : c.comul = d.comul)
    (hcounit : c.counit = d.counit) : c = d := by
  cases c with
  | @mk cs _ _ _ =>
    cases d with
    | @mk ds _ _ _ =>
      cases cs
      cases ds
      cases hcomul
      cases hcounit
      rfl

/-- Applying the counit to the second leg of a finite coproduct representation recovers
its represented element. -/
lemma sum_smul_counit {a : A} (𝓡 : Repr R a ι) :
    ∑ i ∈ 𝓡.index, counit (R := R) (𝓡.right i) • 𝓡.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R A) (sum_tmul_counit_eq 𝓡)

/-- Applying the counit to both legs of the comultiplication and multiplying gives the counit:
$`\varepsilon(a_1) \varepsilon(a_2) = \varepsilon(a)`. -/
theorem mul'_map_counit_counit_comul (a : A) :
    LinearMap.mul' R R (TensorProduct.map counit counit (comul (R := R) a)) = counit a := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_counit_comul]
  simp

/-- If the functionals $`\varepsilon \circ f` and $`\varepsilon \circ g` are the multiples
$`s \varepsilon` and $`t \varepsilon` of the counit, then
$`(\varepsilon \circ f)(a_1) (\varepsilon \circ g)(a_2) = s t \varepsilon(a)`. -/
theorem mul'_map_counit_comp_comul {f g : A →ₗ[R] A} {s t : R}
    (hf : counit ∘ₗ f = s • counit) (hg : counit ∘ₗ g = t • counit) (a : A) :
    LinearMap.mul' R R (TensorProduct.map (counit ∘ₗ f) (counit ∘ₗ g) (comul a)) =
      s * t * counit (R := R) a := by
  simp [hf, hg, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    mul'_map_counit_counit_comul, mul_assoc, mul_left_comm]

/-- The comultiplication is recovered from the iterated comultiplication
$`(id \otimes \Delta) \circ \Delta` by contracting its middle leg with the counit:
$`a_1 \otimes a_2 = a_1 \otimes \varepsilon(a_2) a_3`. -/
theorem comul_eq_lTensor_lift_lTensor_comul (a : A) :
    comul (R := R) a = (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)).lTensor A
      (comul.lTensor A (comul a)) := by
  rw [← LinearMap.lTensor_comp_apply, lift_lsmul_comp_counit_comp_comul, LinearMap.lTensor_id,
    LinearMap.id_apply]

end Semiring

/-- Applying {lean}`fun a : A => a - counit (R := R) a • g` to both factors of the coproduct gives
the reduced coproduct formula relative to {lean}`g`. -/
theorem map_comul_sub_counit {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (g x : A) :
    TensorProduct.map (LinearMap.id - (counit (R := R)).smulRight g)
        (LinearMap.id - counit.smulRight g) (comul x) =
      comul x - g ⊗ₜ[R] x - x ⊗ₜ[R] g + counit (R := R) x • (g ⊗ₜ[R] g) := by
  let η : R →ₗ[R] A := (LinearMap.id : R →ₗ[R] R).smulRight g
  set q : A →ₗ[R] A := counit.smulRight g with hq
  have hη : q = η ∘ₗ counit := LinearMap.ext fun a => by simp [q, η]
  have hleft : q.rTensor A (comul x) = g ⊗ₜ[R] x := by
    simp [hη, η, LinearMap.rTensor_comp_apply]
  have hright : q.lTensor A (comul x) = x ⊗ₜ[R] g := by
    simp [hη, η, LinearMap.lTensor_comp_apply]
  rw [← LinearMap.lTensor_comp_rTensor]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
    LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
    hleft, map_sub, hright, LinearMap.lTensor_tmul]
  rw [hq, LinearMap.smulRight_apply, TensorProduct.tmul_smul]
  abel

end Coalgebra

namespace TauCeti.Coalgebra

universe u v

variable {R : Type u} {A : Type v}
variable [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

/-- An element whose comultiplication is the pure tensor $`b \otimes c` is the scalar multiple of
{lean}`c` by the counit of {lean}`b`. -/
theorem eq_counit_smul_of_comul_eq_tmul {a b c : A}
    (h : Coalgebra.comul (R := R) a = b ⊗ₜ[R] c) :
    a = Coalgebra.counit (R := R) b • c := by
  simpa [h] using congr(TensorProduct.lid R A $(Coalgebra.rTensor_counit_comul (R := R) a)).symm

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- If a linear map {lean}`g`, applied to the second leg of the comultiplication of {lean}`a`, gives
the pure tensor $`b \otimes m`, then $`g a = \varepsilon(b) \cdot m`: apply
$`\varepsilon \otimes id` to $`(id \otimes g) (\Delta a) = b \otimes m`. -/
theorem apply_eq_counit_smul_of_lTensor_comul_eq_tmul {g : A →ₗ[R] M} {a b : A} {m : M}
    (h : g.lTensor A (Coalgebra.comul (R := R) a) = b ⊗ₜ[R] m) :
    g a = Coalgebra.counit (R := R) b • m := by
  have h' := congr(TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := A)).rTensor M $h))
  -- `ε ⊗ id` commutes with `id ⊗ g`, and `(ε ⊗ id) (Δ a) = 1 ⊗ a`.
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, Coalgebra.rTensor_counit_comul] at h'
  simpa using h'

/-- If a linear map {lean}`g`, applied to the first leg of the comultiplication of {lean}`a`, gives
the pure tensor $`m \otimes b`, then $`g a = \varepsilon(b) \cdot m`: apply
$`id \otimes \varepsilon` to $`(g \otimes id) (\Delta a) = m \otimes b`. -/
theorem apply_eq_counit_smul_of_rTensor_comul_eq_tmul {g : A →ₗ[R] M} {a b : A} {m : M}
    (h : g.rTensor A (Coalgebra.comul (R := R) a) = m ⊗ₜ[R] b) :
    g a = Coalgebra.counit (R := R) b • m := by
  have h' := congr(TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := A)).lTensor M $h))
  -- `id ⊗ ε` commutes with `g ⊗ id`, and `(id ⊗ ε) (Δ a) = a ⊗ 1`.
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, Coalgebra.lTensor_counit_comul] at h'
  simpa using h'

end TauCeti.Coalgebra
