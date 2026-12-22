/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius on convolution points

Let $`H` be a bialgebra over $`\mathbb{Z}` and let $`A` be a commutative ring of exponential
characteristic $`p`. Post-composition with Mathlib's $`\operatorname{iterateFrobenius}(A, p, n)`
sends an $`A`-valued point, a $`\mathbb{Z}`-algebra homomorphism $`f \colon H \to A`, to the point
$`h \mapsto f(h)^{p^n}`. Functoriality of convolution makes this a monoid endomorphism of the
points represented by $`H`. When $`H` is a Hopf algebra, these convolution points form a group. If
$`H` is also commutative, they are the points of the affine group scheme $`\operatorname{Spec} H`.

This is the field-endomorphism part of the pinned Chevalley--Demazure interface: once a pinned
group's integral coordinate Hopf algebra is constructed,
{forward}`TauCeti.Bialgebra.iterateFrobeniusPoints` at $`p` and $`n` supplies the $`p^n`-power
endomorphism on its points over an algebraic closure. The construction itself
needs neither algebraic closedness nor finite type.

## Main definitions and results

* {forward}`TauCeti.Bialgebra.iterateFrobeniusPoints` is the induced monoid endomorphism on
  convolution points.
* {forward}`TauCeti.Bialgebra.iterateFrobeniusPoints_apply_apply` identifies its action with the
  $`p^n`-power map.
* {forward}`TauCeti.Bialgebra.iterateFrobeniusPoints_zero` identifies the zeroth iterate.
* {forward}`TauCeti.Bialgebra.iterateFrobeniusPoints_add` gives the iteration law.
* {forward}`TauCeti.Bialgebra.mapValue_comp_iterateFrobeniusPoints` proves naturality in the value
  algebra.

## Implementation notes

The construction post-composes with Mathlib's {name}`iterateFrobenius`, whose laws supply every
proof here, and reuses Tau Ceti's convolution-valued functor of points. Those laws are equalities of
ring homomorphisms, while {name}`AlgHom.mapValue` consumes $`\mathbb{Z}`-algebra homomorphisms; the
functoriality of {name}`RingHom.toIntAlgHom` that transports the one into the other lives in
{module}`TauCeti.Algebra.Algebra.Hom`.
-/

public section

open WithConv

namespace TauCeti

namespace Bialgebra

universe u v w

variable (p n : ℕ)
variable {H : Type u} [Semiring H] [_root_.Bialgebra ℤ H]
variable {A : Type v} [CommRing A] [ExpChar A p]

/-- The $`p^n`-power Frobenius endomorphism on the monoid of {lean}`A`-valued points represented by
the integral bialgebra {lean}`H`.

It post-composes a point with the iterated Frobenius of {lean}`A`, regarded as a
$`\mathbb{Z}`-algebra endomorphism. Frobenius is only a ring homomorphism, not an {lean}`A`-algebra
homomorphism; regarding it as its canonical $`\mathbb{Z}`-algebra homomorphism lets
{name}`AlgHom.mapValue` act at base $`\mathbb{Z}`. -/
noncomputable def iterateFrobeniusPoints :
    WithConv (H →ₐ[ℤ] A) →* WithConv (H →ₐ[ℤ] A) :=
  AlgHom.mapValue (iterateFrobenius A p n).toIntAlgHom

/-- Frobenius on points is post-composition with the iterated Frobenius of the value algebra. -/
theorem iterateFrobeniusPoints_apply (f : WithConv (H →ₐ[ℤ] A)) :
    iterateFrobeniusPoints p n f =
      toConv ((iterateFrobenius A p n).toIntAlgHom.comp f.ofConv) := by
  rw [iterateFrobeniusPoints, AlgHom.mapValue_apply]

/-- Pointwise, the {lean}`n`-fold Frobenius sends an {lean}`A`-valued point {lean}`f` to
$`h \mapsto f(h)^{p^n}`.

This is the simp-normal form of a value of {name}`iterateFrobeniusPoints`;
{name}`iterateFrobeniusPoints_apply` is deliberately not a {tactic}`simp` lemma, since rewriting
with it would leave the left-hand side at the implementation-level {name}`iterateFrobenius`
expression instead. -/
@[simp] theorem iterateFrobeniusPoints_apply_apply (f : WithConv (H →ₐ[ℤ] A)) (h : H) :
    (iterateFrobeniusPoints p n f).ofConv h = f.ofConv h ^ p ^ n := by
  rw [iterateFrobeniusPoints_apply, ofConv_toConv, AlgHom.comp_apply, RingHom.toIntAlgHom_apply,
    iterateFrobenius_def]

/-- The zeroth Frobenius iterate is the identity on points. -/
@[simp] theorem iterateFrobeniusPoints_zero :
    iterateFrobeniusPoints p 0 (H := H) (A := A) = MonoidHom.id _ := by
  rw [iterateFrobeniusPoints, iterateFrobenius_zero, RingHom.toIntAlgHom_id, AlgHom.mapValue_id]

/-- Frobenius iterates add under composition on the monoid of points. -/
theorem iterateFrobeniusPoints_add (m : ℕ) :
    iterateFrobeniusPoints p (n + m) (H := H) (A := A) =
      (iterateFrobeniusPoints p n).comp (iterateFrobeniusPoints p m) := by
  rw [iterateFrobeniusPoints, iterateFrobeniusPoints, iterateFrobeniusPoints,
    iterateFrobenius_add, RingHom.toIntAlgHom_comp, AlgHom.mapValue_comp]

variable {B : Type w} [CommRing B] [ExpChar B p]

/-- Naturality of Frobenius on points in the value algebra: Frobenius commutes with every
homomorphism {lean}`φ : A →ₐ[ℤ] B` into a value algebra of the same exponential characteristic
{lean}`p`, so post-composing a point by {lean}`φ` before or after applying the {lean}`n`-fold
Frobenius gives the same point. -/
theorem mapValue_comp_iterateFrobeniusPoints (φ : A →ₐ[ℤ] B) :
    (AlgHom.mapValue (H := H) φ).comp (iterateFrobeniusPoints p n (H := H) (A := A)) =
      (iterateFrobeniusPoints p n (H := H) (A := B)).comp (AlgHom.mapValue (H := H) φ) := by
  -- Mathlib's commuting square lives in `RingHom`; transport it along `RingHom.toIntAlgHom`.
  have hφ : φ.comp (iterateFrobenius A p n).toIntAlgHom =
      (iterateFrobenius B p n).toIntAlgHom.comp φ := by
    have h := congrArg RingHom.toIntAlgHom (φ.toRingHom.iterateFrobenius_comm p n)
    simpa only [RingHom.toIntAlgHom_comp, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_toIntAlgHom] using h
  rw [iterateFrobeniusPoints, iterateFrobeniusPoints, ← AlgHom.mapValue_comp,
    ← AlgHom.mapValue_comp, hφ]

end Bialgebra

end TauCeti
