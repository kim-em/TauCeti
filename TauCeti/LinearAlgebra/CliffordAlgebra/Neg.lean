/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford algebras of $`Q` and $`-Q` over a ring containing a square root of $`-1`

There is in general no algebra isomorphism between the Clifford algebras of a quadratic form $`Q`
and of its negative; Mathlib's {name}`CliffordAlgebra.evenEquivEvenNeg` only identifies their even
subalgebras. If the coefficient ring contains an element $`u` with $`u \cdot u = -1`, however, the
vectors $`u \cdot \iota (-Q) m` satisfy the Clifford relation of $`Q`, and
$`\iota Q m \mapsto u \cdot \iota (-Q) m` extends to an algebra isomorphism
{forward}`CliffordAlgebra.equivNeg` of the full Clifford algebras. Over $`\mathbb{C}`, with
{forward_lean}`u = Complex.I`, this is the map $`v \mapsto i v` from the complexified Clifford
algebra of a real form to that of its negative, which compares the positive-definite and
negative-definite (geometric) sign conventions for Clifford multiplication.

The isomorphism preserves the $`\mathbb{Z}/2`-grading and commutes with the grade involution,
reversal and Clifford conjugation. On the even subalgebra the factors of $`u` pair up to
$`u \cdot u = -1`, so a bivector $`\iota(Q, a) \cdot \iota(Q, b)` goes to
$`-(\iota(-Q, a) \cdot \iota(-Q, b))`; this is the sign of {name}`CliffordAlgebra.evenToNeg`, and
{forward}`CliffordAlgebra.equivNeg` restricts to that map on even elements. In particular, the
complex isomorphism of $`\mathbb{C} \otimes V` restricts on the image of the real even subalgebra to
the scalar extension of {name}`CliffordAlgebra.evenEquivEvenNeg`. For a nonzero real vector space it
is not the scalar extension of any real isomorphism of the full algebras: it sends a nonzero real
generator $`\iota Q m` to $`i \cdot \iota (-Q) m`, which is not real. (When the vector space is
zero, both algebras are the scalars and the isomorphism is the identity.)

The target form is a parameter $`Q'` with a proof of $`Q' = -Q`, as for Mathlib's
{name}`CliffordAlgebra.evenToNeg`. This covers the inverse direction, and the base-changed form
{name}`QuadraticForm.baseChange` of $`-Q` to $`A`, which is only propositionally equal to
$`-\operatorname{baseChange}_A(Q)`.

## Main results

* {forward}`CliffordAlgebra.equivNeg`: the $`R`-algebra isomorphism
  $`\operatorname{CliffordAlgebra}(Q) \simeq_{\mathrm{alg}} \operatorname{CliffordAlgebra}(Q')`,
  $`\iota Q m \mapsto u \cdot \iota Q' m`, for $`Q' = -Q` and $`u \cdot u = -1`.
* {forward}`CliffordAlgebra.equivNeg_symm`: its inverse is the same construction for $`-u`.
* {forward}`CliffordAlgebra.equivNeg_ι_mul_ι`: a bivector $`\iota(Q, a) \cdot \iota(Q, b)` goes to
  $`-(\iota(Q', a) \cdot \iota(Q', b))`.
* {forward}`CliffordAlgebra.equivNeg_coe`: on even elements it is {name}`CliffordAlgebra.evenToNeg`.
* {forward}`CliffordAlgebra.map_evenOdd_equivNeg`: it carries $`\operatorname{evenOdd}(Q, i)` onto
  $`\operatorname{evenOdd}(Q', i)`.
* {forward}`CliffordAlgebra.equivNeg_involute`, {forward}`CliffordAlgebra.equivNeg_reverse`,
  {forward}`CliffordAlgebra.equivNeg_star`: compatibility with the Clifford involutions.
* {forward}`CliffordAlgebra.map_equivNeg`: naturality along quadratic isometries.
* {forward}`CliffordAlgebra.equivNeg_ofBaseChangeAux`: after extension of scalars to an algebra
  containing $`u`, it restricts on real even elements to {name}`CliffordAlgebra.evenEquivEvenNeg`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §§1–3.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section General

variable (Q Q' : QuadraticForm R M) (h : Q' = -Q) {u : R} (hu : u * u = -1)

/-- If $`u \cdot u = -1`, the Clifford algebras of {lean}`Q` and of $`Q' = -Q` are isomorphic, by
the algebra map sending a vector $`\iota Q m` to $`u \cdot \iota Q' m`; this is
{name}`CliffordAlgebra.equivOfIsometry` for the isometry $`m \mapsto u \cdot m`. Over $`\mathbb{C}`,
with {forward_lean}`u = Complex.I`, this is the map $`v \mapsto i v` between the complexified
Clifford algebras of a real form and of its negative. -/
def equivNeg : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q' :=
  equivOfIsometry (QuadraticMap.isometryEquivNeg h hu)

/-- {name}`CliffordAlgebra.equivNeg` multiplies each vector by {lean}`u`. -/
@[simp]
theorem equivNeg_ι (m : M) : equivNeg Q Q' h hu (ι Q m) = u • ι Q' m :=
  (map_apply_ι _ m).trans <| (congrArg (ι Q') (QuadraticMap.isometryEquivNeg_apply h hu m)).trans
    (map_smul (ι Q') u m)

/-- The inverse of {name}`CliffordAlgebra.equivNeg` multiplies each vector by $`-u`. -/
@[simp]
theorem equivNeg_symm_ι (m : M) : (equivNeg Q Q' h hu).symm (ι Q' m) = -(u • ι Q m) :=
  (equivNeg Q Q' h hu).symm_apply_eq.mpr (by simp [smul_smul, hu])

/-- The inverse of {name}`CliffordAlgebra.equivNeg` for {lean}`u` is
{name}`CliffordAlgebra.equivNeg` for $`-u`, in the opposite direction. -/
theorem equivNeg_symm :
    (equivNeg Q Q' h hu).symm =
      equivNeg Q' Q (by rw [h, neg_neg]) (u := -u) (by rw [neg_mul_neg, hu]) := by
  rw [equivNeg, equivOfIsometry_symm, QuadraticMap.isometryEquivNeg_symm]
  rfl

/-- A bivector {lean}`ι Q a * ι Q b` goes to the negative {lean}`-(ι Q' a * ι Q' b)` of the
corresponding bivector, since the two factors of {lean}`u` multiply to $`-1`. -/
theorem equivNeg_ι_mul_ι (a b : M) :
    equivNeg Q Q' h hu (ι Q a * ι Q b) = -(ι Q' a * ι Q' b) := by
  rw [map_mul, equivNeg_ι, equivNeg_ι, smul_mul_smul_comm, hu, neg_one_smul]

/-- On the even subalgebra, {name}`CliffordAlgebra.equivNeg` is Mathlib's
{name}`CliffordAlgebra.evenToNeg`; for $`Q' = -Q` this is {name}`CliffordAlgebra.evenEquivEvenNeg`
({name}`CliffordAlgebra.evenEquivEvenNeg_apply`). In particular it does not depend on the choice of
{lean}`u` there. -/
@[simp]
theorem equivNeg_coe (x : even Q) :
    equivNeg Q Q' h hu (x : CliffordAlgebra Q) = (evenToNeg Q Q' h x : CliffordAlgebra Q') := by
  have key : (equivNeg Q Q' h hu).toAlgHom.comp (even Q).val =
      (even Q').val.comp (evenToNeg Q Q' h) := by
    ext m₁ m₂ : 4
    simp [equivNeg_ι_mul_ι]
  exact congr($key x)

/-- {name}`CliffordAlgebra.equivNeg` commutes with the grade involution. -/
@[simp]
theorem equivNeg_involute (x : CliffordAlgebra Q) :
    equivNeg Q Q' h hu (involute x) = involute (equivNeg Q Q' h hu x) :=
  map_involute _ x

/-- {name}`CliffordAlgebra.equivNeg` commutes with reversal. -/
@[simp]
theorem equivNeg_reverse (x : CliffordAlgebra Q) :
    equivNeg Q Q' h hu (reverse x) = reverse (equivNeg Q Q' h hu x) :=
  map_reverse _ x

/-- {name}`CliffordAlgebra.equivNeg` commutes with Clifford conjugation. -/
@[simp]
theorem equivNeg_star (x : CliffordAlgebra Q) :
    equivNeg Q Q' h hu (star x) = star (equivNeg Q Q' h hu x) :=
  map_star _ x

/-- {name}`CliffordAlgebra.equivNeg` preserves the $`\mathbb{Z}/2`-grading: it carries
{lean}`evenOdd Q i` onto {lean}`evenOdd Q' i`. -/
theorem map_evenOdd_equivNeg (i : ZMod 2) :
    (evenOdd Q i).map (equivNeg Q Q' h hu).toLinearMap = evenOdd Q' i :=
  map_evenOdd_equivOfIsometry _ i

variable {Q Q'} in
/-- An element lies in {lean}`evenOdd Q' i` after applying {name}`CliffordAlgebra.equivNeg` exactly
when it lies in {lean}`evenOdd Q i`. -/
@[simp]
theorem equivNeg_mem_evenOdd_iff {x : CliffordAlgebra Q} {i : ZMod 2} :
    equivNeg Q Q' h hu x ∈ evenOdd Q' i ↔ x ∈ evenOdd Q i :=
  equivOfIsometry_mem_evenOdd_iff _

/-- {name}`CliffordAlgebra.equivNeg` is natural along quadratic isometries: for an isometry
{lean}`f` from {lean}`Q` to {lean}`Q₂`, whose underlying linear map is also an isometry {lean}`f'`
from {lean}`Q'` to {lean}`Q₂'`, the isomorphisms for {lean}`Q` and for {lean}`Q₂` intertwine the
algebra maps induced by {lean}`f` and by {lean}`f'`. -/
theorem map_equivNeg {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] {Q₂ Q₂' : QuadraticForm R M₂}
    (h₂ : Q₂' = -Q₂) (f : Q →qᵢ Q₂) (f' : Q' →qᵢ Q₂') (hf : f'.toLinearMap = f.toLinearMap)
    (x : CliffordAlgebra Q) :
    map f' (equivNeg Q Q' h hu x) = equivNeg Q₂ Q₂' h₂ hu (map f x) := by
  have key : f'.comp (QuadraticMap.isometryEquivNeg h hu).toIsometry =
      (QuadraticMap.isometryEquivNeg h₂ hu).toIsometry.comp f :=
    QuadraticMap.Isometry.ext fun m ↦ by
      simpa using congr($hf (u • m))
  exact (AlgHom.congr_fun (map_comp_map _ _) x).trans <| congr(map $key x).trans
    (AlgHom.congr_fun (map_comp_map _ _) x).symm

end General

section BaseChange

variable {A : Type*} [CommRing A] [Algebra R A] [Invertible (2 : R)]
variable (Q : QuadraticForm R M) {u : A} (hu : u * u = -1)

/-- After extension of scalars to an algebra containing {lean}`u` with $`u \cdot u = -1`, the
isomorphism {name}`CliffordAlgebra.equivNeg` of the extended Clifford algebras of {lean}`Q` and
$`-Q` restricts on the image of the even subalgebra to the scalar extension of
{name}`CliffordAlgebra.evenEquivEvenNeg`. Over $`\mathbb{C}`, this compares $`v \mapsto i v` with
the real even-algebra comparison of {lean}`Q` and $`-Q`. -/
theorem equivNeg_ofBaseChangeAux (x : even Q) :
    equivNeg (Q.baseChange A) ((-Q).baseChange A) (QuadraticForm.baseChange_neg Q) hu
        (ofBaseChangeAux A Q x) =
      ofBaseChangeAux A (-Q) (evenEquivEvenNeg Q x) := by
  have key : ((equivNeg (Q.baseChange A) ((-Q).baseChange A) (QuadraticForm.baseChange_neg Q)
      hu).toAlgHom.restrictScalars R).comp ((ofBaseChangeAux A Q).comp (even Q).val) =
      (ofBaseChangeAux A (-Q)).comp ((even (-Q)).val.comp (evenEquivEvenNeg Q).toAlgHom) := by
    ext m₁ m₂ : 4
    simp [equivNeg_ι_mul_ι]
  exact congr($key x)

end BaseChange

end CliffordAlgebra
