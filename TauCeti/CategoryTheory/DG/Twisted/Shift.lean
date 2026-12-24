/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.AdditiveClosure.Shift
public import TauCeti.CategoryTheory.DG.Twisted.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Shifts of twisted objects

Let $`C` be a differential graded category. The twisted objects $`(\bigoplus_i X_i[r_i], \delta)` of
the additive closure of the shift closure of $`C` are shifted summandwise: the shift by $`n` is the
twisted object $`(\bigoplus_i X_i[r_i + n], \delta)`, whose twisting matrix has the same entries as
$`\delta`, viewed as morphisms of $`C`. Since
$`\operatorname{Hom}(X_i[r_i + n], X_j[r_j + n]) = \operatorname{Hom}(X_i, X_j)[r_j - r_i] = \operatorname{Hom}(X_i[r_i], X_j[r_j])`
in the shift closure, with the same differential and composition signs, this is the image of the
twisted object under the DG functor induced by the shift $`X[r] \mapsto X[r + n]` of the shift
closure ({name}`TauCeti.DGShiftClosure.shiftFunctor`). So the shift is a DG functor
{forward}`TauCeti.DGTwistedObject.shiftFunctor` (shifting by $`n`), which does not change the matrix
entries of morphisms.

What makes $`P[n]` the shift of $`P` is a closed invertible morphism $`P \to P[n]` of degree $`-n`:
composing with it identifies $`\operatorname{Hom}(Z, P[n])` with $`\operatorname{Hom}(Z, P)[n]` and
$`\operatorname{Hom}(P[n], Z)` with $`\operatorname{Hom}(P, Z)[-n]`. It is the diagonal matrix
{forward}`TauCeti.DGTwistedObject.toShift` whose entry at the summand $`X_i[r_i]` is
$`(-1)^{n \cdot r_i}` times the identity of $`X_i` ({name}`TauCeti.DGShiftClosure.toShift`), that
is, the comparison morphism {name}`TauCeti.DGAdditiveClosure.toShift` of the underlying objects. The
signs make it natural up to the Koszul sign,
$`\sigma_Q \circ f = (-1)^{n \cdot p} \, f[n] \circ \sigma_P` for $`f` of degree $`p`
({forward}`TauCeti.DGTwistedObject.dgComp_toShift`). Applied to the twisting matrix, of degree one,
this says that $`\sigma_P` is closed for the twisted differential
$`d\sigma + (-1)^n \, \delta[n] \circ \sigma - \sigma \circ \delta`. Without the signs it would not
be: the identity entries alone would leave the error
$`((-1)^n - (-1)^{n \cdot (1 + r_j - r_i)}) \cdot \delta_{ij}` in the entry from $`X_i` to $`X_j`.
The diagonal matrix {forward}`TauCeti.DGTwistedObject.fromShift` with the same entries is its
inverse, of degree $`n`.

The shifts do not compose strictly: $`P[a][b]` has summands $`X_i[r_i + a + b]` and $`P[a + b]` has
summands $`X_i[r_i + (a + b)]`. They are identified by closed degree-zero isomorphisms built from
the comparison morphisms: {forward}`TauCeti.DGTwistedObject.shiftAddHom` applied to $`P`, $`a` and
$`b` is the composite $`P[a + b] \to P \to P[b] \to P[a][b]` whose last map is the shift by $`b` of
$`P \to P[a]`. Composing directly through $`P \to P[a] \to P[a][b]` instead gives
$`(-1)^{a \cdot b}` times {forward (full := TauCeti.DGTwistedObject.shiftAddHom)}`shiftAddHom`
applied to $`P`, $`a` and $`b`
({forward}`TauCeti.DGTwistedObject.shiftAddHom_eq_negOnePow_smul_dgComp`), by the Koszul-sign
naturality of the comparison morphisms. This second description makes the associativity and unit
coherences of these isomorphisms a cancellation of comparison morphisms, the signs
$`(-1)^{(a + b) \cdot c + a \cdot b}` and $`(-1)^{a \cdot (b + c) + b \cdot c}` agreeing.

In the same way the shifts commute up to the closed degree-zero isomorphism
{forward}`TauCeti.DGTwistedObject.shiftCommHom` applied to $`P`, $`a` and $`b`, the composite of
comparison morphisms $`P[a][b] \to P[a] \to P \to P[b] \to P[b][a]`. The shift by $`b` of the
comparison morphism $`P[a] \to P` is $`(-1)^{a \cdot b}` times this isomorphism followed by the
comparison morphism $`P[b][a] \to P[b]` ({forward}`TauCeti.DGTwistedObject.dgMap_fromShift`); this
is the sign by which the shift of a cone differs from the cone of the shifted morphism.

Shifts are the second ingredient, with extensions (see
{module -checked}`TauCeti.CategoryTheory.DG.Twisted.Extension`), of the cone
$`(Q \oplus P[1], \delta)` of a closed degree-zero morphism $`u : P \longrightarrow Q` of twisted
objects, along the closed degree-one morphism $`P[1] \to P \to Q`.

## Main definitions

* {forward}`TauCeti.DGTwistedObject.shiftFunctor`: the DG functor shifting every summand of a
  twisted object by $`n`.
* {forward}`TauCeti.DGTwistedObject.toShift` and {forward}`TauCeti.DGTwistedObject.fromShift`: the
  comparison morphisms $`P \to P[n]` of degree $`-n` and $`P[n] \to P` of degree $`n`.
* {forward}`TauCeti.DGTwistedObject.shiftAddHom` and {forward}`TauCeti.DGTwistedObject.shiftAddInv`:
  the mutually inverse closed degree-zero morphisms $`P[a + b] \to P[a][b]` and
  $`P[a][b] \to P[a + b]`.
* {forward}`TauCeti.DGTwistedObject.shiftCommHom`: the closed degree-zero isomorphism
  $`P[a][b] \to P[b][a]`.

## Main results

* {forward}`TauCeti.DGTwistedObject.dgHomEquiv_toShift` and
  {forward}`TauCeti.DGTwistedObject.dgHomEquiv_fromShift`: the comparison morphisms are those of the
  underlying objects of the additive closure.
* {forward}`TauCeti.DGTwistedObject.dgHomEquiv_twist_shiftFunctor_obj` and
  {forward}`TauCeti.DGTwistedObject.dgHomEquiv_dgMap_shiftFunctor`: the shift does not change the
  matrix entries of the twist or of a morphism, as morphisms of $`C`.
* {forward}`TauCeti.DGTwistedObject.dgDifferential_toShift` and
  {forward}`TauCeti.DGTwistedObject.dgDifferential_fromShift`: the comparison morphisms are closed.
* {forward}`TauCeti.DGTwistedObject.dgComp_toShift_fromShift` and
  {forward}`TauCeti.DGTwistedObject.dgComp_fromShift_toShift`: they are mutually inverse (with
  forms {forward}`TauCeti.DGTwistedObject.dgComp_toShift_fromShift_assoc` and
  {forward}`TauCeti.DGTwistedObject.dgComp_fromShift_toShift_assoc` for reassociated composites).
* {forward}`TauCeti.DGTwistedObject.dgComp_toShift` and
  {forward}`TauCeti.DGTwistedObject.dgComp_fromShift`: they are natural up to the Koszul sign, and
  {forward}`TauCeti.DGTwistedObject.toShift_dgComp_dgMap_assoc` and
  {forward}`TauCeti.DGTwistedObject.dgMap_dgComp_fromShift_assoc` are the sign-free forms for
  degree-zero morphisms.
* {forward}`TauCeti.DGTwistedObject.dgComp_shiftAddHom_shiftAddInv` and
  {forward}`TauCeti.DGTwistedObject.dgComp_shiftAddInv_shiftAddHom`: the comparisons of iterated
  shifts are inverse.
* {forward}`TauCeti.DGTwistedObject.dgMap_dgComp_shiftAddHom`:
  {forward (full := TauCeti.DGTwistedObject.shiftAddHom)}`shiftAddHom` is natural.
* {forward}`TauCeti.DGTwistedObject.shiftAddHom_assoc`,
  {forward}`TauCeti.DGTwistedObject.shiftAddHom_zero_add` and
  {forward}`TauCeti.DGTwistedObject.shiftAddHom_add_zero`: the associativity and unit coherences of
  {forward (full := TauCeti.DGTwistedObject.shiftAddHom)}`shiftAddHom`.
* {forward}`TauCeti.DGTwistedObject.dgComp_shiftCommHom_shiftCommHom`:
  {forward_lean (ns := TauCeti.DGTwistedObject)}`shiftCommHom P a b` and
  {forward_lean (ns := TauCeti.DGTwistedObject)}`shiftCommHom P b a` are inverse, and
  {forward}`TauCeti.DGTwistedObject.shiftCommHom_eq_dgComp_shiftAddInv` expresses
  {forward (full := TauCeti.DGTwistedObject.shiftCommHom)}`shiftCommHom` through the comparisons of
  iterated shifts.
* {forward}`TauCeti.DGTwistedObject.dgMap_fromShift`: the shift of a comparison morphism, and
  {forward}`TauCeti.DGTwistedObject.dgMap_fromShift_self` its form for the shift by its own degree,
  where {forward}`TauCeti.DGTwistedObject.shiftCommHom_self` makes the comparison of shifts the
  identity.

## References

* A. I. Bondal and M. M. Kapranov, _Enhanced triangulated categories_, Section 1.
* V. Drinfeld, _DG quotients of DG categories_, Section 2.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

namespace DGTwistedObject

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/- `matrixEquiv` is a local name for `TauCeti.DGAdditiveClosure.dgHomEquiv`, which identifies a
morphism of the additive closure with its matrix of entries; the unqualified name `dgHomEquiv`
refers to `TauCeti.DGTwistedObject.dgHomEquiv` in this namespace. -/
open DGAdditiveClosure renaming dgHomEquiv → matrixEquiv

/-! ### The shift functor -/

/-- The DG functor shifting the twisted objects of the additive closure of the shift closure by
{lean}`n`: it sends $`(\bigoplus_i X_i[r_i], \delta)` to $`(\bigoplus_i X_i[r_i + n], \delta)`, the
entries of the twisting matrix and of every morphism being unchanged as morphisms of {lean}`C`. -/
-- This is reducible so that the summands of the shift of `P` are reducibly indexed by those of
-- `P`.
noncomputable abbrev shiftFunctor (n : ℤ) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))
      (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))) :=
  (DGShiftClosure.shiftFunctor R n).mapDGAdditiveClosure.mapDGTwistedObject

variable {R}

/-- The shift does not change the entries of the twisting matrix, as morphisms of {lean}`C`. -/
theorem dgHomEquiv_twist_shiftFunctor_obj (n : ℤ)
    (P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))) (i j : P.obj.ι) :
    matrixEquiv R _ _ 1 ((shiftFunctor R n).obj P).twist i j =
      DGShiftClosure.shiftHomEquiv R _ _ n 1 (matrixEquiv R _ _ 1 P.twist i j) := by
  dsimp only [EnrichedFunctor.mapDGTwistedObjectObj]
  rw [EnrichedFunctor.dgMap_mapDGAdditiveClosure]
  exact (EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom _ P.twist i j).trans
    (DGShiftClosure.dgMap_shiftFunctor R n _)

/-- The shift does not change the entries of a morphism, as morphisms of {lean}`C`. -/
theorem dgHomEquiv_dgMap_shiftFunctor (n : ℤ)
    {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} {p : ℤ} (f : DGHom R p P Q)
    (i : P.obj.ι) (j : Q.obj.ι) :
    matrixEquiv R _ _ p (dgHomEquiv R _ _ p ((shiftFunctor R n).dgMap p f)) i j =
      DGShiftClosure.shiftHomEquiv R _ _ n p (matrixEquiv R _ _ p (dgHomEquiv R P Q p f) i j) := by
  rw [EnrichedFunctor.dgMap_mapDGTwistedObject, EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom,
    EnrichedFunctor.dgMap_mapDGAdditiveClosure]
  exact (EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom _ _ i j).trans
    (DGShiftClosure.dgMap_shiftFunctor R n _)

/-- The shift of an object of the additive closure with the zero twist is the shifted object with
the zero twist. -/
theorem shiftFunctor_obj_ofObj (n : ℤ) (M : DGAdditiveClosure (DGShiftClosure C)) :
    (shiftFunctor R n).obj (ofObj R M) =
      ofObj R ⟨M.ι, fun i ↦ ⟨(M.X i).obj, (M.X i).shift + n⟩⟩ :=
  eq_ofObj_of_twist_eq_zero R (map_zero _)

/-! ### The comparison morphisms of twisted objects -/

variable (P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))) (n : ℤ)

/-- The comparison morphism $`P \to P[n]` of degree $`-n`: the diagonal matrix whose entry at the
summand $`X_i[r_i]` is $`(-1)^{n \cdot r_i}` times the identity of $`X_i`. -/
noncomputable def toShift : DGHom R (-n) P ((shiftFunctor R n).obj P) :=
  (dgHomEquiv R _ _ (-n)).symm (DGAdditiveClosure.toShift R P.obj n)

/-- The comparison morphism $`P[n] \to P` of degree {lean}`n`: the diagonal matrix whose entry at
the summand $`X_i[r_i]` is $`(-1)^{n \cdot r_i}` times the identity of $`X_i`. -/
noncomputable def fromShift : DGHom R n ((shiftFunctor R n).obj P) P :=
  (dgHomEquiv R _ _ n).symm (DGAdditiveClosure.fromShift R P.obj n)

/-- The matrix of $`P \to P[n]` is the comparison morphism of the underlying objects. -/
@[simp]
theorem dgHomEquiv_toShift :
    dgHomEquiv R _ _ (-n) (toShift P n) = DGAdditiveClosure.toShift R P.obj n :=
  LinearEquiv.apply_symm_apply _ _

/-- The matrix of $`P[n] \to P` is the inverse comparison morphism of the underlying objects. -/
@[simp]
theorem dgHomEquiv_fromShift :
    dgHomEquiv R _ _ n (fromShift P n) = DGAdditiveClosure.fromShift R P.obj n :=
  LinearEquiv.apply_symm_apply _ _

/-- *The comparison morphisms are natural up to the Koszul sign*: for $`f : P \longrightarrow Q` of
degree {lean}`p`, {lean}`f` followed by $`Q \to Q[n]` is $`(-1)^{n \cdot p}` times $`P \to P[n]`
followed by the shift of {lean}`f`. -/
theorem dgComp_toShift {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))}
    {p m : ℤ} (f : DGHom R p P Q) (h : p + -n = m) :
    dgComp R f (toShift Q n) h =
      (n * p).negOnePow • dgComp R (toShift P n) ((shiftFunctor R n).dgMap p f) (by omega) :=
  (dgHomEquiv R _ _ _).injective <| by
    rw [map_zsmul_unit, dgHomEquiv_dgComp, dgHomEquiv_dgComp, dgHomEquiv_toShift,
      dgHomEquiv_toShift, EnrichedFunctor.dgMap_mapDGTwistedObject,
      EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom,
      DGAdditiveClosure.dgComp_toShift]

/-- *The inverse comparison morphisms are natural up to the Koszul sign*: for
$`f : P \longrightarrow Q` of degree {lean}`p`, the shift of {lean}`f` followed by $`Q[n] \to Q` is
$`(-1)^{n \cdot p}` times $`P[n] \to P` followed by {lean}`f`. -/
theorem dgComp_fromShift {P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))}
    {p m : ℤ} (f : DGHom R p P Q) (h : p + n = m) :
    dgComp R ((shiftFunctor R n).dgMap p f) (fromShift Q n) h =
      (n * p).negOnePow • dgComp R (fromShift P n) f (by omega) :=
  (dgHomEquiv R _ _ _).injective <| by
    rw [map_zsmul_unit, dgHomEquiv_dgComp, dgHomEquiv_dgComp, dgHomEquiv_fromShift,
      dgHomEquiv_fromShift, EnrichedFunctor.dgMap_mapDGTwistedObject,
      EnrichedFunctor.dgHomEquiv_mapDGTwistedObjectHom,
      DGAdditiveClosure.dgComp_fromShift]

/-- *The comparison morphism $`P \to P[n]` is closed* for the twisted differential: by
naturality, $`\sigma \circ \delta = (-1)^n \, \delta[n] \circ \sigma`, which cancels the twisting
terms of $`D \sigma`. -/
@[simp↓]
theorem dgDifferential_toShift : dgDifferential R (-n) (toShift P n) = 0 :=
  (dgHomEquiv R _ _ (-n + 1)).injective <| by
    rw [dgHomEquiv_dgDifferential, map_zero, dgHomEquiv_toShift,
      DGAdditiveClosure.dgDifferential_toShift, DGAdditiveClosure.dgComp_toShift, mul_one,
      Int.negOnePow_neg, zero_add]
    exact sub_self _

/-- The comparison morphisms $`P \to P[n] \to P` compose to the identity of {lean}`P`. -/
@[simp↓]
theorem dgComp_toShift_fromShift :
    dgComp R (toShift P n) (fromShift P n) (neg_add_cancel n) = dgId R P :=
  (dgHomEquiv R _ _ 0).injective <| by
    rw [dgHomEquiv_dgComp, dgHomEquiv_dgId, dgHomEquiv_toShift,
      dgHomEquiv_fromShift, DGAdditiveClosure.dgComp_toShift_fromShift]

/-- The comparison morphisms $`P[n] \to P \to P[n]` compose to the identity of $`P[n]`. -/
@[simp↓]
theorem dgComp_fromShift_toShift :
    dgComp R (fromShift P n) (toShift P n) (add_neg_cancel n) =
      dgId R ((shiftFunctor R n).obj P) :=
  (dgHomEquiv R _ _ 0).injective <| by
    rw [dgHomEquiv_dgComp, dgHomEquiv_dgId, dgHomEquiv_toShift,
      dgHomEquiv_fromShift, DGAdditiveClosure.dgComp_fromShift_toShift]

/-- The comparison morphisms $`P \to P[n] \to P` followed by {lean}`x` compose to {lean}`x`. -/
@[simp↓]
theorem dgComp_toShift_fromShift_assoc
    {Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} {q m : ℤ} (x : DGHom R q P Z)
    (h : n + q = m) (h' : -n + m = q) :
    dgComp R (toShift P n) (dgComp R (fromShift P n) x h) h' = x := by
  rw [← dgComp_assoc R _ _ x (neg_add_cancel n) h (by omega), dgComp_toShift_fromShift,
    dgId_dgComp]

/-- The comparison morphisms $`P[n] \to P \to P[n]` followed by {lean}`x` compose to {lean}`x`. -/
@[simp↓]
theorem dgComp_fromShift_toShift_assoc
    {Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} {q m : ℤ}
    (x : DGHom R q ((shiftFunctor R n).obj P) Z) (h : -n + q = m) (h' : n + m = q) :
    dgComp R (fromShift P n) (dgComp R (toShift P n) x h) h' = x := by
  rw [← dgComp_assoc R _ _ x (add_neg_cancel n) h (by omega), dgComp_fromShift_toShift,
    dgId_dgComp]

/-- *The comparison morphisms are natural in degree zero*: for $`f : P \longrightarrow Q` of degree
zero, $`P \to P[n]` followed by the shift of {lean}`f` and {lean}`x` is {lean}`f` followed by
$`Q \to Q[n]` and {lean}`x`. -/
theorem toShift_dgComp_dgMap_assoc
    {P Q Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} (f : DGHom R 0 P Q)
    {q m : ℤ} (x : DGHom R q ((shiftFunctor R n).obj Q) Z) (h : -n + q = m) :
    dgComp R (toShift P n) (dgComp R ((shiftFunctor R n).dgMap 0 f) x (zero_add q)) h =
      dgComp R f (dgComp R (toShift Q n) x h) (zero_add m) := by
  rw [← dgComp_assoc R _ _ x (add_zero (-n)) (zero_add q) (by omega),
    ← dgComp_assoc R f _ x (zero_add (-n)) h (by omega), dgComp_toShift n f (zero_add (-n)),
    mul_zero, Int.negOnePow_zero, one_smul]

/-- *The inverse comparison morphisms are natural in degree zero*: for $`f : P \longrightarrow Q` of
degree zero, the shift of {lean}`f` followed by $`Q[n] \to Q` and {lean}`x` is $`P[n] \to P`
followed by {lean}`f` and {lean}`x`. -/
theorem dgMap_dgComp_fromShift_assoc
    {P Q Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} (f : DGHom R 0 P Q)
    {q m : ℤ} (x : DGHom R q Q Z) (h : n + q = m) :
    dgComp R ((shiftFunctor R n).dgMap 0 f) (dgComp R (fromShift Q n) x h) (zero_add m) =
      dgComp R (fromShift P n) (dgComp R f x (zero_add q)) h := by
  rw [← dgComp_assoc R _ _ x (zero_add n) h (by omega), dgComp_fromShift n f (zero_add n),
    mul_zero, Int.negOnePow_zero, one_smul,
    dgComp_assoc R _ f x (add_zero n) (zero_add q) (by omega)]

/-- The comparison morphism $`P[n] \to P` is closed, as the inverse of a closed morphism. -/
@[simp↓]
theorem dgDifferential_fromShift : dgDifferential R n (fromShift P n) = 0 :=
  dgDifferential_eq_zero_of_dgComp_eq_dgId R (dgDifferential_toShift P n) (neg_add_cancel n)
    (dgComp_toShift_fromShift P n) (dgComp_fromShift_toShift P n)

/-! ### Degree bookkeeping

The coherences below compare composites of comparison morphisms whose degrees are integer
expressions such as $`-a + -b` and $`a + -(a + b)`, which agree only propositionally. The general
rewriting rules {name}`TauCeti.dgComp_assoc_eq_castDeg`, {name}`TauCeti.castDeg_dgComp_eq_castDeg`,
{name}`TauCeti.dgComp_castDeg_eq_castDeg` and {name}`TauCeti.dgId_dgComp_eq_castDeg`, together with
the following rules for the comparison morphisms, bring such composites to a normal form: a degree
transport {name}`castDeg` of a right-associated composite whose intermediate degrees are the sums of
the degrees of the factors. Two composites of the same factors then agree up to the outer degree
transport. The rules are applied with {tactic}`simp -proj`, which keeps the shifted objects
{lean}`(shiftFunctor R n).obj P` folded so that the comparison lemmas about
{forward}`TauCeti.DGTwistedObject.toShift` and {forward}`TauCeti.DGTwistedObject.fromShift` keep
matching. -/

section calculus

variable {P Q} {Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))}

private theorem dgComp_fromShift_toShift' (n : ℤ) {m : ℤ} (h : n + -n = m) :
    dgComp R (fromShift P n) (toShift P n) h = castDeg R (by omega) (dgId R _) := by
  obtain rfl : m = 0 := by omega
  rw [dgComp_fromShift_toShift, castDeg_self]

private theorem dgComp_toShift_fromShift' (n : ℤ) {m : ℤ} (h : -n + n = m) :
    dgComp R (toShift P n) (fromShift P n) h = castDeg R (by omega) (dgId R _) := by
  obtain rfl : m = 0 := by omega
  rw [dgComp_toShift_fromShift, castDeg_self]

private theorem dgComp_toShift_fromShift_assoc' (n : ℤ) {q m m' : ℤ} (x : DGHom R q P Z)
    (h : n + q = m) (h' : -n + m = m') :
    dgComp R (toShift P n) (dgComp R (fromShift P n) x h) h' = castDeg R (by omega) x := by
  obtain rfl : m' = q := by omega
  simpa only [castDeg_self] using dgComp_toShift_fromShift_assoc P n x h h'

private theorem dgComp_fromShift_toShift_assoc' (n : ℤ) {q m m' : ℤ}
    (x : DGHom R q ((shiftFunctor R n).obj P) Z) (h : -n + q = m) (h' : n + m = m') :
    dgComp R (fromShift P n) (dgComp R (toShift P n) x h) h' = castDeg R (by omega) x := by
  obtain rfl : m' = q := by omega
  simpa only [castDeg_self] using dgComp_fromShift_toShift_assoc P n x h h'

private theorem toShift_dgComp_dgMap (n : ℤ) (f : DGHom R 0 P Q) {m : ℤ} (h : -n + 0 = m) :
    dgComp R (toShift P n) ((shiftFunctor R n).dgMap 0 f) h =
      castDeg R (by omega) (dgComp R f (toShift Q n) rfl) := by
  subst h
  rw [dgComp_toShift n f rfl, mul_zero, Int.negOnePow_zero, one_smul,
    dgComp_eq_castDeg_dgComp R (n := 0 + -n), castDeg_castDeg, castDeg_self]

private theorem toShift_dgComp_dgMap_assoc' (n : ℤ) (f : DGHom R 0 P Q) {q m m' : ℤ}
    (x : DGHom R q ((shiftFunctor R n).obj Q) Z) (h : 0 + q = m) (h' : -n + m = m') :
    dgComp R (toShift P n) (dgComp R ((shiftFunctor R n).dgMap 0 f) x h) h' =
      castDeg R (by omega) (dgComp R f (dgComp R (toShift Q n) x rfl) rfl) := by
  subst h h'
  rw [← dgComp_assoc R _ _ x rfl rfl (by omega), toShift_dgComp_dgMap,
    castDeg_dgComp_eq_castDeg, dgComp_assoc_eq_castDeg, castDeg_castDeg]

private theorem dgMap_dgComp_fromShift_assoc' (n : ℤ) (f : DGHom R 0 P Q) {q m m' : ℤ}
    (x : DGHom R q Q Z) (h : n + q = m) (h' : 0 + m = m') :
    dgComp R ((shiftFunctor R n).dgMap 0 f) (dgComp R (fromShift Q n) x h) h' =
      castDeg R (by omega) (dgComp R (fromShift P n) (dgComp R f x rfl) rfl) := by
  subst h h'
  rw [← dgComp_assoc R _ _ x rfl rfl (by omega), dgComp_fromShift n f rfl, mul_zero,
    Int.negOnePow_zero, one_smul, dgComp_assoc_eq_castDeg]

end calculus

/-! ### The comparison of iterated shifts -/

section comparison

/-- The comparison $`P[a + b] \to P[a][b]`, a closed degree-zero isomorphism: the comparison
morphisms $`P[a + b] \to P \to P[b]` followed by the shift by {lean}`b` of the comparison morphism
$`P \to P[a]`. -/
noncomputable def shiftAddHom (a b : ℤ) :
    DGHom R 0 ((shiftFunctor R (a + b)).obj P)
      ((shiftFunctor R b).obj ((shiftFunctor R a).obj P)) :=
  dgComp R (fromShift P (a + b))
    (dgComp R (toShift P b) ((shiftFunctor R b).dgMap (-a) (toShift P a)) (add_comm _ _))
    (by omega)

/-- The comparison $`P[a][b] \to P[a + b]`, inverse to {name}`TauCeti.DGTwistedObject.shiftAddHom`:
the shift by {lean}`b` of the comparison morphism $`P[a] \to P` followed by the comparison morphisms
$`P[b] \to P \to P[a + b]`. -/
noncomputable def shiftAddInv (a b : ℤ) :
    DGHom R 0 ((shiftFunctor R b).obj ((shiftFunctor R a).obj P))
      ((shiftFunctor R (a + b)).obj P) :=
  dgComp R ((shiftFunctor R b).dgMap a (fromShift P a))
    (dgComp R (fromShift P b) (toShift P (a + b)) rfl) (by omega)

/-- The comparison $`P[a + b] \to P[a][b]` is $`P[a + b] \to P \to P[b]` followed by the shift of
$`P \to P[a]`. -/
theorem shiftAddHom_def (a b : ℤ) :
    shiftAddHom P a b = dgComp R (fromShift P (a + b))
      (dgComp R (toShift P b) ((shiftFunctor R b).dgMap (-a) (toShift P a)) (add_comm _ _))
      (by omega) :=
  (rfl)

/-- The comparison $`P[a][b] \to P[a + b]` is the shift of $`P[a] \to P` followed by
$`P[b] \to P \to P[a + b]`. -/
theorem shiftAddInv_def (a b : ℤ) :
    shiftAddInv P a b = dgComp R ((shiftFunctor R b).dgMap a (fromShift P a))
      (dgComp R (fromShift P b) (toShift P (a + b)) rfl) (by omega) :=
  (rfl)

/-- Through $`P \to P[a] \to P[a][b]` instead, the comparison $`P[a + b] \to P[a][b]` acquires the
Koszul sign $`(-1)^{a \cdot b}`. -/
theorem shiftAddHom_eq_negOnePow_smul_dgComp (a b : ℤ) :
    shiftAddHom P a b = (a * b).negOnePow • dgComp R (fromShift P (a + b))
      (dgComp R (toShift P a) (toShift ((shiftFunctor R a).obj P) b) rfl) (by omega) := by
  rw [shiftAddHom_def, dgComp_toShift b (toShift P a) rfl, dgComp_units_smul]
  simp [smul_smul, mul_comm b a]

/-- Through $`P[a][b] \to P[a] \to P` instead, the comparison $`P[a][b] \to P[a + b]` acquires the
Koszul sign $`(-1)^{a \cdot b}`. -/
theorem shiftAddInv_eq_negOnePow_smul_dgComp (a b : ℤ) :
    shiftAddInv P a b = (a * b).negOnePow • dgComp R (fromShift ((shiftFunctor R a).obj P) b)
      (dgComp R (fromShift P a) (toShift P (a + b)) rfl) (by omega) := by
  rw [shiftAddInv_def, ← dgComp_assoc R _ _ _ rfl rfl (by omega), dgComp_fromShift b _ rfl,
    units_smul_dgComp, dgComp_assoc R _ _ _ _ rfl (by omega), mul_comm b a]

/-- The comparison $`P[a + b] \to P[a][b]` is closed. -/
@[simp↓]
theorem dgDifferential_shiftAddHom (a b : ℤ) : dgDifferential R 0 (shiftAddHom P a b) = 0 := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, map_zsmul_unit, dgDifferential_dgComp,
    dgDifferential_fromShift, dgDifferential_toShift, zero_dgComp, dgComp_zero, smul_zero,
    add_zero]

/-- The comparison $`P[a][b] \to P[a + b]` is closed. -/
@[simp↓]
theorem dgDifferential_shiftAddInv (a b : ℤ) : dgDifferential R 0 (shiftAddInv P a b) = 0 := by
  simp -proj only [shiftAddInv_eq_negOnePow_smul_dgComp, map_zsmul_unit, dgDifferential_dgComp,
    dgDifferential_fromShift, dgDifferential_toShift, zero_dgComp, dgComp_zero, smul_zero,
    add_zero]

/-- The comparisons $`P[a + b] \to P[a][b] \to P[a + b]` compose to the identity. -/
@[simp↓]
theorem dgComp_shiftAddHom_shiftAddInv (a b : ℤ) :
    dgComp R (shiftAddHom P a b) (shiftAddInv P a b) (add_zero 0) = dgId R _ := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, shiftAddInv_eq_negOnePow_smul_dgComp,
    units_smul_dgComp, dgComp_units_smul, smul_smul, Int.units_mul_self, one_smul,
    dgComp_assoc_eq_castDeg, dgComp_toShift_fromShift_assoc', dgComp_castDeg_eq_castDeg,
    castDeg_castDeg, dgComp_fromShift_toShift', castDeg_self]

/-- The comparisons $`P[a][b] \to P[a + b] \to P[a][b]` compose to the identity. -/
@[simp↓]
theorem dgComp_shiftAddInv_shiftAddHom (a b : ℤ) :
    dgComp R (shiftAddInv P a b) (shiftAddHom P a b) (add_zero 0) = dgId R _ := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, shiftAddInv_eq_negOnePow_smul_dgComp,
    units_smul_dgComp, dgComp_units_smul, smul_smul, Int.units_mul_self, one_smul,
    dgComp_assoc_eq_castDeg, dgComp_toShift_fromShift_assoc', dgComp_fromShift_toShift_assoc',
    dgComp_castDeg_eq_castDeg, castDeg_castDeg, dgComp_fromShift_toShift', castDeg_self]

variable {P} in
/-- *The comparison $`P[a + b] \to P[a][b]` is natural* in degree-zero morphisms
$`f : P \longrightarrow Q`. -/
theorem dgMap_dgComp_shiftAddHom {Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))}
    (a b : ℤ) (f : DGHom R 0 P Q) :
    dgComp R ((shiftFunctor R (a + b)).dgMap 0 f) (shiftAddHom Q a b) (add_zero 0) =
      dgComp R (shiftAddHom P a b)
        ((shiftFunctor R b).dgMap 0 ((shiftFunctor R a).dgMap 0 f)) (add_zero 0) := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, units_smul_dgComp, dgComp_units_smul,
    dgComp_assoc_eq_castDeg, dgMap_dgComp_fromShift_assoc', castDeg_castDeg,
    dgComp_castDeg_eq_castDeg, toShift_dgComp_dgMap_assoc', toShift_dgComp_dgMap]

/-- *Associativity of the comparisons*: $`P[a + b + c] \to P[a + b][c] \to P[a][b][c]` agrees with
$`P[a + b + c] \to P[a + (b + c)] \to P[a][b + c] \to P[a][b][c]`, whose first map is the comparison
$`P[a + b + c] \to P \to P[a + (b + c)]`. -/
theorem shiftAddHom_assoc (a b c : ℤ) :
    dgComp R (shiftAddHom P (a + b) c) ((shiftFunctor R c).dgMap 0 (shiftAddHom P a b))
        (add_zero 0) =
      dgComp R (dgComp R (fromShift P (a + b + c)) (toShift P (a + (b + c))) (by omega))
        (dgComp R (shiftAddHom P a (b + c)) (shiftAddHom ((shiftFunctor R a).obj P) b c)
          (add_zero 0)) (add_zero 0) := by
  rw [shiftAddHom_eq_negOnePow_smul_dgComp P (a + b) c]
  simp -proj only [units_smul_dgComp, dgComp_assoc_eq_castDeg, toShift_dgComp_dgMap,
    dgComp_castDeg_eq_castDeg, castDeg_castDeg]
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, units_smul_dgComp, dgComp_units_smul,
    smul_smul, dgComp_assoc_eq_castDeg, dgComp_toShift_fromShift_assoc', dgComp_castDeg_eq_castDeg,
    castDeg_castDeg, map_zsmul_unit]
  congr 1
  rw [← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  ring

/-- *Left unit law of the comparisons*: $`P[0 + n] \to P[0][n]` is the comparison
$`P[0 + n] \to P \to P[n]` followed by the shift by {lean}`n` of $`P \to P[0]`. -/
theorem shiftAddHom_zero_add (n : ℤ) :
    shiftAddHom P 0 n =
      dgComp R (dgComp R (fromShift P (0 + n)) (toShift P n) (by omega))
        ((shiftFunctor R n).dgMap 0 (toShift P 0)) (add_zero 0) := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, dgComp_assoc_eq_castDeg,
    toShift_dgComp_dgMap, dgComp_castDeg_eq_castDeg, castDeg_castDeg, zero_mul,
    Int.negOnePow_zero, one_smul]
  exact dgComp_eq_castDeg_dgComp R _ _ _

/-- *Right unit law of the comparisons*: $`P[n + 0] \to P[n][0]` is the comparison
$`P[n + 0] \to P \to P[n]` followed by $`P[n] \to P[n][0]`. -/
theorem shiftAddHom_add_zero (n : ℤ) :
    shiftAddHom P n 0 =
      dgComp R (dgComp R (fromShift P (n + 0)) (toShift P n) (by omega))
        (toShift ((shiftFunctor R n).obj P) 0) (add_zero 0) := by
  simp -proj only [shiftAddHom_eq_negOnePow_smul_dgComp, dgComp_assoc_eq_castDeg, mul_zero,
    Int.negOnePow_zero, one_smul]
  exact dgComp_eq_castDeg_dgComp R _ _ _

end comparison

/-! ### The commutation of shifts -/

section commutation

/-- The comparison $`P[a][b] \to P[b][a]`, a closed degree-zero isomorphism: the comparison
morphisms $`P[a][b] \to P[a] \to P \to P[b] \to P[b][a]`. -/
noncomputable def shiftCommHom (a b : ℤ) :
    DGHom R 0 ((shiftFunctor R b).obj ((shiftFunctor R a).obj P))
      ((shiftFunctor R a).obj ((shiftFunctor R b).obj P)) :=
  dgComp R (fromShift ((shiftFunctor R a).obj P) b)
    (dgComp R (fromShift P a)
      (dgComp R (toShift P b) (toShift ((shiftFunctor R b).obj P) a) rfl) rfl) (by omega)

/-- The comparison $`P[a][b] \to P[b][a]` is $`P[a][b] \to P[a] \to P \to P[b] \to P[b][a]`. -/
theorem shiftCommHom_def (a b : ℤ) :
    shiftCommHom P a b = dgComp R (fromShift ((shiftFunctor R a).obj P) b)
      (dgComp R (fromShift P a)
        (dgComp R (toShift P b) (toShift ((shiftFunctor R b).obj P) a) rfl) rfl) (by omega) :=
  (rfl)

/-- The comparison $`P[a][b] \to P[b][a]` is closed. -/
@[simp↓]
theorem dgDifferential_shiftCommHom (a b : ℤ) : dgDifferential R 0 (shiftCommHom P a b) = 0 := by
  simp -proj only [shiftCommHom_def, dgDifferential_dgComp, dgDifferential_fromShift,
    dgDifferential_toShift, zero_dgComp, dgComp_zero, smul_zero, add_zero]

/-- The comparisons $`P[a][b] \to P[b][a] \to P[a][b]` compose to the identity. -/
@[simp↓]
theorem dgComp_shiftCommHom_shiftCommHom (a b : ℤ) :
    dgComp R (shiftCommHom P a b) (shiftCommHom P b a) (add_zero 0) = dgId R _ := by
  simp -proj only [shiftCommHom_def, dgComp_assoc_eq_castDeg, dgComp_toShift_fromShift_assoc',
    dgComp_fromShift_toShift_assoc', dgComp_castDeg_eq_castDeg, castDeg_castDeg,
    dgComp_fromShift_toShift', castDeg_self]

/-- The comparisons $`P[a][b] \to P[b][a] \to P[a][b]` followed by {lean}`x` are {lean}`x`. -/
@[simp↓]
theorem dgComp_shiftCommHom_shiftCommHom_assoc (a b : ℤ)
    {Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} {m : ℤ}
    (x : DGHom R m ((shiftFunctor R b).obj ((shiftFunctor R a).obj P)) Z) :
    dgComp R (shiftCommHom P a b) (dgComp R (shiftCommHom P b a) x (zero_add m)) (zero_add m) =
      x := by
  rw [← dgComp_assoc R _ _ x (add_zero 0) (zero_add m) (by omega),
    dgComp_shiftCommHom_shiftCommHom, dgId_dgComp]

/-- A sign times the comparison $`P[a][b] \to P[b][a]`, followed by the same sign times the
comparison $`P[b][a] \to P[a][b]` and then {lean}`x`, is {lean}`x`. -/
theorem units_smul_dgComp_shiftCommHom_units_smul_dgComp_shiftCommHom (ε : ℤˣ) (a b : ℤ)
    {Z : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))} {m : ℤ}
    (x : DGHom R m ((shiftFunctor R b).obj ((shiftFunctor R a).obj P)) Z) :
    ε • dgComp R (shiftCommHom P a b) (ε • dgComp R (shiftCommHom P b a) x (zero_add m))
      (zero_add m) = x := by
  rw [dgComp_units_smul, smul_smul, Int.units_mul_self, one_smul,
    dgComp_shiftCommHom_shiftCommHom_assoc]

/-- The comparison $`P[a][b] \to P[b][a]` is the comparison $`P[a][b] \to P[a + b]`, followed by the
comparison $`P[a + b] \to P \to P[b + a]` and the comparison $`P[b + a] \to P[b][a]`. -/
theorem shiftCommHom_eq_dgComp_shiftAddInv (a b : ℤ) :
    shiftCommHom P a b = dgComp R (shiftAddInv P a b)
      (dgComp R (dgComp R (fromShift P (a + b)) (toShift P (b + a)) (by omega))
        (shiftAddHom P b a) (add_zero 0)) (add_zero 0) := by
  simp -proj only [shiftCommHom_def, shiftAddHom_eq_negOnePow_smul_dgComp,
    shiftAddInv_eq_negOnePow_smul_dgComp, units_smul_dgComp, dgComp_units_smul, map_zsmul_unit,
    smul_smul, mul_comm b a, Int.units_mul_self, one_smul, dgComp_assoc_eq_castDeg,
    dgComp_toShift_fromShift_assoc', dgComp_castDeg_eq_castDeg, castDeg_castDeg]
  exact dgComp_eq_castDeg_dgComp R _ _ _

/-- *The shift of a comparison morphism*: the shift by {lean}`b` of the comparison morphism
$`P[a] \to P` is $`(-1)^{a \cdot b}` times the comparison $`P[a][b] \to P[b][a]` followed by the
comparison morphism $`P[b][a] \to P[b]`. -/
theorem dgMap_fromShift (a b : ℤ) :
    (shiftFunctor R b).dgMap a (fromShift P a) =
      (a * b).negOnePow • dgComp R (shiftCommHom P a b)
        (fromShift ((shiftFunctor R b).obj P) a) (zero_add a) := by
  -- After composing with `P⟦b⟧ ⟶ P ⟶ P⟦b⟧`, the naturality of `P⟦b⟧ ⟶ P` applies to the shift
  -- of `P⟦a⟧ ⟶ P`.
  rw [← dgComp_dgId R ((shiftFunctor R b).dgMap a (fromShift P a)),
    ← dgComp_fromShift_toShift P b,
    ← dgComp_assoc R _ _ _ rfl (add_neg_cancel b) (by omega),
    dgComp_fromShift b (fromShift P a) rfl, units_smul_dgComp, mul_comm b a]
  congr 1
  simp -proj only [shiftCommHom_def, dgComp_assoc_eq_castDeg, dgComp_castDeg_eq_castDeg,
    castDeg_castDeg, dgComp_toShift_fromShift', dgComp_dgId_eq_castDeg]

/-- The comparison $`P[a][a] \to P[a][a]` exchanging two equal shifts is the identity. -/
@[simp↓]
theorem shiftCommHom_self (a : ℤ) : shiftCommHom P a a = dgId R _ := by
  simp -proj only [shiftCommHom_def, dgComp_fromShift_toShift_assoc', dgComp_castDeg_eq_castDeg,
    castDeg_castDeg, dgComp_fromShift_toShift', castDeg_self]

/-- *The shift of a comparison morphism by its own degree*: the shift by {lean}`a` of the comparison
morphism $`P[a] \to P` is $`(-1)^{a \cdot a}` times the comparison morphism $`P[a][a] \to P[a]`. -/
theorem dgMap_fromShift_self (a : ℤ) :
    (shiftFunctor R a).dgMap a (fromShift P a) =
      (a * a).negOnePow • fromShift ((shiftFunctor R a).obj P) a := by
  rw [dgMap_fromShift, shiftCommHom_self, dgId_dgComp]

end commutation

end DGTwistedObject

end TauCeti
