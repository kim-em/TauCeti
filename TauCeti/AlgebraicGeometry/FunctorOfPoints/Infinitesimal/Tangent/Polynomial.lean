/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Family
public import TauCeti.LinearAlgebra.Charpoly.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Tangent polynomials of two maps at a point

Let $`k` be a field, $`W, Z : \operatorname{CommAlgCat}(k) \to \operatorname{Type}_v` functors,
$`c, u : W \longrightarrow Z` and $`y \in W(k)`. A point $`v \in W(k \oplus T^*)` of the trivial
square-zero extension by the dual of a finite-dimensional $`k`-vector space $`T` gives, for each
$`x \in T`, a point $`f x \in W(k[\varepsilon])` by evaluating $`T^* \to k` at $`x`; if $`v` lies
over $`y`, the $`f(x)` are tangent vectors at $`y`. A _tangent polynomial of rank $`d`_ of $`(c, u)`
at $`y` is a polynomial $`P` for which there exist $`T` of dimension $`d`, $`v` over $`y` and an
endomorphism $`A` of $`T` with $`x \mapsto c(f(x))` injective, $`u(f(x)) = c(f(A(x)))` and
$`P(t) = P(0) \cdot \det(1 - t(A))` for all $`t \in k`;
{forward (full := TauCeti.FunctorOfPoints.IsTangentPoly)}`IsTangentPoly` is stated over a field. In
the linear case this computes a Jacobian ratio: if $`c`, a $`k`-linear map from $`T` to $`V`, is
injective, $`\operatorname{finrank}(k, T) = \operatorname{finrank}(k, V)`, $`P (1) \ne 0` and
$`N \circ (c A - c) = t \cdot c A - c` for $`N : \operatorname{End} V`, then $`\det N = P(t) / P(1)`
({name (scope := "TauCeti.LinearAlgebra.Determinant.JacobianRatio")}`LinearMap.det_eq_eval_div_eval_one`).

## Main definitions and results

* {forward}`TauCeti.FunctorOfPoints.IsTangentPoly`,
  {forward (full := TauCeti.FunctorOfPoints.isTangentPoly_iff)}`isTangentPoly_iff`: tangent
  polynomials of rank $`d`.
* {forward (full := TauCeti.FunctorOfPoints.isTangentPoly_C_mul_projectiveCharpolyRev)}`isTangentPoly_C_mul_projectiveCharpolyRev`:
  tangent data give the tangent polynomials of $`A`.
* {forward (full := TauCeti.FunctorOfPoints.isTangentPoly_forgetSMul)}`isTangentPoly_forgetSMul`: on
  the affine line, $`(\operatorname{id}, \lambda \cdot)` has $`C(a) \cdot (1 - C(\lambda) \cdot X)`
  at $`0`.
* {forward (full := TauCeti.FunctorOfPoints.eq_zero_of_app_tangentFamily_eq)}`eq_zero_of_app_tangentFamily_eq`,
  {forward (full := TauCeti.FunctorOfPoints.tangentFamily_eq_of_app_eq)}`tangentFamily_eq_of_app_eq`:
  if $`\det (1 - A) \ne 0` (for instance $`P (1) \ne 0`), the only tangent vector $`f(x)` with
  $`c(f(x)) = u(f(x))` is $`f(0)`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
[grh/src/Lib/Cohomology/Etale/Basic.lean][Basic] ([New.Variety.IsTangentPoly][Basic-990]; the
coincidence lemmas adapt the linear step of the source's constancy lemma for coincident points):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
[Basic-990]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean#L990
-/

public section

open CategoryTheory CommAlgCat Function Module Polynomial

universe u v

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] {W Z : CommAlgCat.{u} k ⥤ Type v}

/-- {lean}`P` is a tangent polynomial of rank {lean}`d` of the maps $`c, u : W \longrightarrow Z` at
$`y \in W(k)`: there are a {lean}`d`-dimensional {lean}`k`-vector space $`T`, a point
$`v \in W(k \oplus T^*)` over {lean}`y`, whose tangent vectors
$`f(x) = \operatorname{tangentFamily}_W(v, x)` lie over {lean}`y`, and
$`A \in \operatorname{End} T`, with $`x \mapsto c(f(x))` injective, $`u(f(x)) = c(f(A(x)))` for all
$`x`, and $`P(t) = P(0) \cdot \det(1 - t(A))` for all $`t \in k`. -/
def IsTangentPoly (d : ℕ) (c u : W ⟶ Z) (y : W.obj (.of k k)) (P : k[X]) : Prop :=
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (_ : FiniteDimensional k T)
    (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (A : Module.End k T),
    finrank k T = d ∧ W.map (sqZeroExtFst _ _) v = y ∧
    Function.Injective (c.app _ ∘ W.tangentFamily v) ∧
    (∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) ∧
    ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det

variable {d : ℕ} {c u : W ⟶ Z} {y : W.obj (.of k k)}

/-- Unfolding {name}`IsTangentPoly` into its tangent data. -/
theorem isTangentPoly_iff {P : k[X]} : IsTangentPoly d c u y P ↔
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (_ : FiniteDimensional k T)
      (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (A : Module.End k T),
      finrank k T = d ∧ W.map (sqZeroExtFst _ _) v = y ∧
      Function.Injective (c.app _ ∘ W.tangentFamily v) ∧
      (∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) ∧
      ∀ t : k, P.eval t = P.eval 0 * (1 - t • A).det :=
  Iff.rfl

/-- Tangent data give tangent polynomials: if $`v \in W(k \oplus T^*)` lies over {lean}`y`,
{lean}`T` has dimension {lean}`d`, $`x \mapsto c(f(x))` is injective and $`u(f(x)) = c(f(A(x)))`,
then $`C(a) \cdot \det(1 - X(A))` is a tangent polynomial of rank {lean}`d` of $`(c, u)` at
{lean}`y`. -/
theorem isTangentPoly_C_mul_projectiveCharpolyRev {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T)))
    (A : Module.End k T) (hd : finrank k T = d) (hv : W.map (sqZeroExtFst _ _) v = y)
    (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x))) (a : k) :
    IsTangentPoly d c u y (C a * A.projectiveCharpolyRev) :=
  ⟨T, _, _, ‹_›, v, A, hd, hv, hc, hu, fun t ↦ by
    simp [LinearMap.eval_projectiveCharpolyRev, LinearMap.projectiveDet_eq_det]⟩

/-- *A tangent polynomial on the affine line*: for $`c = \operatorname{id}` and $`u = l \cdot` on
$`A \mapsto A`, at the point $`0`, {lean}`C a * (1 - C l * X)` is a tangent polynomial of rank $`1`.
-/
theorem isTangentPoly_forgetSMul (l a : k) :
    IsTangentPoly 1 (𝟙 _) (forgetSMul l) (0 : k) (C a * (1 - C l * X)) := by
  -- the witnesses are `T = k`, `v = (0, id) ∈ k ⊕ k*` and `A = l • id`
  let v : TrivSqZeroExt k (Dual k k) := TrivSqZeroExt.inr LinearMap.id
  have hf (x : k) : (forget _).tangentFamily v x = (TrivSqZeroExt.inr x : TrivSqZeroExt k k) := by
    simp [Functor.tangentFamily_def, sqZeroExtMap, v]
  have h := isTangentPoly_C_mul_projectiveCharpolyRev (c := 𝟙 _) (u := forgetSMul l)
    (y := (0 : k)) v (l • LinearMap.id) (finrank_self k) (by simp [sqZeroExtFst, v])
    (fun x y h ↦ TrivSqZeroExt.inr_injective (R := k) (by simpa [hf] using h))
    (fun x ↦ by simp [hf, smul_smul]) a
  rwa [LinearMap.projectiveCharpolyRev_smul_id, finrank_self, pow_one] at h

/-- *Coincident tangent vectors are trivial.* For tangent data $`(T, v, A)` with
$`\det (1 - A) \ne 0` (implied by $`P (1) \ne 0` for a tangent polynomial $`P` with these tangent
data), a tangent vector $`f(x)` with $`c(f(x)) = u(f(x))` has $`x = 0`. -/
theorem eq_zero_of_app_tangentFamily_eq {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] {v : W.obj (sqZeroExt (.of k k) (Dual k T))} {A : Module.End k T}
    (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x)))
    (hA : (1 - A).det ≠ 0) {x : T}
    (hx : c.app _ (W.tangentFamily v x) = u.app _ (W.tangentFamily v x)) : x = 0 := by
  -- a coincidence is fixed by `A`, and `1 - A` is injective
  have hxA : x = A x := hc (hx.trans (hu x))
  have hinj : Function.Injective (1 - A : Module.End k T) :=
    Module.End.isUnit_iff _ |>.1 ((LinearMap.isUnit_iff_isUnit_det _).2 hA.isUnit) |>.1
  exact hinj (by simp [← hxA])

/-- *Coincident tangent vectors are constant.* Under the hypotheses of
{name}`eq_zero_of_app_tangentFamily_eq`, a tangent vector $`f(x)` with $`c(f(x)) = u(f(x))` is the
image of the base point of {lean}`v` in $`W(k)`, included back into $`W(k[\varepsilon])`. -/
theorem tangentFamily_eq_of_app_eq {T : Type u} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] {v : W.obj (sqZeroExt (.of k k) (Dual k T))} {A : Module.End k T}
    (hc : Function.Injective (c.app _ ∘ W.tangentFamily v))
    (hu : ∀ x, u.app _ (W.tangentFamily v x) = c.app _ (W.tangentFamily v (A x)))
    (hA : (1 - A).det ≠ 0) {x : T}
    (hx : c.app _ (W.tangentFamily v x) = u.app _ (W.tangentFamily v x)) :
    W.tangentFamily v x = W.map (sqZeroExtInl _ _) (W.map (sqZeroExtFst _ _) v) := by
  rw [eq_zero_of_app_tangentFamily_eq hc hu hA hx, Functor.tangentFamily_zero]

end TauCeti.FunctorOfPoints
