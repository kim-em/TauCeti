/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating automorphism groups along a semilinear equivalence

Mathlib conjugates general linear groups with
{name (scope := "Mathlib.LinearAlgebra.GeneralLinearGroup.Basic")}`LinearMap.GeneralLinearGroup.congrLinearEquiv`,
a group isomorphism
$`\operatorname{GL}(R_1, M_1) \simeq_{*} \operatorname{GL}(R_2, M_2)`, and algebra automorphisms
with {name (scope := "Mathlib.Algebra.Algebra.Equiv")}`AlgEquiv.autCongr`. Groups of linear
automorphisms cut out by a structure they preserve — an orthogonal group, an isometry group — are
subgroups of $`M \simeq_{R} M` rather than of $`\operatorname{GL}(R, M)`, so what they need is the
same conjugation stated directly on the group of $`R`-linear automorphisms
$`M \simeq_{R} M`, which this file records as {forward}`LinearEquiv.autCongr`, the linear
counterpart of {name (scope := "Mathlib.Algebra.Algebra.Equiv")}`AlgEquiv.autCongr`.

Conjugation needs no more than a semilinear equivalence, which is the generality
{name (scope := "Mathlib.LinearAlgebra.GeneralLinearGroup.Basic")}`LinearMap.GeneralLinearGroup.congrLinearEquiv`
already supplies: a semilinear equivalence $`e : M_1 \simeq_{\sigma_{12}} M_2` carries
$`R_1`-automorphisms of $`M_1` to $`R_2`-automorphisms of $`M_2`, the scalars travelling along
$`\sigma_{12}`. The two inverse-pair assumptions give a round trip on each scalar ring —
$`\sigma_{21} \circ \sigma_{12}` is the identity on $`R_1` and $`\sigma_{12} \circ \sigma_{21}` the
identity on $`R_2` — and it is the latter that makes the conjugate $`R_2`-linear.

## Main definitions

* {forward}`LinearEquiv.autCongr`: conjugation by a semilinear equivalence
  $`e : M_1 \simeq_{\sigma_{12}} M_2`, as an isomorphism of groups between the $`R_1`-linear
  automorphisms of $`M_1` and the $`R_2`-linear automorphisms of $`M_2`,
  $`(M_1 \simeq_{R_1} M_1) \simeq_{*} (M_2 \simeq_{R_2} M_2)`.

## Main statements

* {forward}`LinearEquiv.autCongr_apply_apply`: conjugating $`f` by $`e` sends $`m` to
  $`e(f(e^{-1}(m)))`.
* {forward}`LinearEquiv.autCongr_refl`, {forward}`LinearEquiv.autCongr_symm` and
  {forward}`LinearEquiv.autCongr_trans'`: conjugation along the identity is the identity, the
  inverse of conjugation by $`e` is conjugation by {name}`LinearEquiv.symm` of $`e`, and conjugation
  is compatible with composition, as for
  {name (scope := "Mathlib.Algebra.Algebra.Equiv")}`AlgEquiv.autCongr`;
  {forward}`LinearEquiv.autCongr_trans` is the {tactic}`simp` form of the last for linear
  equivalences.
* {forward}`LinearEquiv.autCongr_apply` and {forward}`LinearEquiv.autCongr_symm_apply`: conjugation
  and its inverse as equalities of linear equivalences, for consumers that read the conjugate as a
  map rather than at a point.
-/

public section

namespace LinearEquiv

variable {R₁ R₂ R₃ M₁ M₂ M₃ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  [AddCommMonoid M₃] [Module R₃ M₃]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]

/-- Conjugation by a semilinear equivalence {lean}`e : M₁ ≃ₛₗ[σ₁₂] M₂`, as an isomorphism of
automorphism groups: $`f` is sent to $`e \circ f \circ e^{-1}`. It is the counterpart on
{lean}`M₁ ≃ₗ[R₁] M₁` of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.GeneralLinearGroup.Basic")}`LinearMap.GeneralLinearGroup.congrLinearEquiv`
on general linear groups. -/
def autCongr (e : M₁ ≃ₛₗ[σ₁₂] M₂) : (M₁ ≃ₗ[R₁] M₁) ≃* (M₂ ≃ₗ[R₂] M₂) where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_mul' f g := by ext; simp

/-- Conjugation by {lean}`e`, as an equality of linear equivalences: {lean}`autCongr e f` is
{lean}`f` precomposed with {lean}`e.symm` and postcomposed with {lean}`e`. Structural consumers —
determinants, traces, anything reading the conjugate as a map rather than at a point — want this
form. -/
-- Not `@[simp]`: the pointwise `autCongr_apply_apply` is the simp normal form here, and rewriting
-- `autCongr e f` to the composite first would leave that lemma unable to fire.
theorem autCongr_apply (e : M₁ ≃ₛₗ[σ₁₂] M₂) (f : M₁ ≃ₗ[R₁] M₁) :
    autCongr e f = (e.symm.trans f).trans e :=
  (rfl)

/-- Inverse conjugation by {lean}`e`, as an equality of linear equivalences:
{lean}`(autCongr e).symm g` is {lean}`g` precomposed with {lean}`e` and postcomposed with
{lean}`e.symm`. -/
theorem autCongr_symm_apply (e : M₁ ≃ₛₗ[σ₁₂] M₂) (g : M₂ ≃ₗ[R₂] M₂) :
    (autCongr e).symm g = (e.trans g).trans e.symm :=
  (rfl)

/-- Conjugating {lean}`f` by {lean}`e` sends {lean}`m` to {lean}`e (f (e.symm m))`. -/
@[simp]
theorem autCongr_apply_apply (e : M₁ ≃ₛₗ[σ₁₂] M₂) (f : M₁ ≃ₗ[R₁] M₁) (m : M₂) :
    autCongr e f m = e (f (e.symm m)) :=
  (rfl)

/-- Inverse conjugation by {lean}`e` sends {lean}`m` to {lean}`e.symm (g (e m))`. -/
-- Not `@[simp]`: `autCongr_symm` rewrites `(autCongr e).symm` to `autCongr e.symm`, after which
-- `autCongr_apply_apply` and `LinearEquiv.symm_symm` give the same right-hand side.
theorem autCongr_symm_apply_apply (e : M₁ ≃ₛₗ[σ₁₂] M₂) (g : M₂ ≃ₗ[R₂] M₂) (m : M₁) :
    (autCongr e).symm g m = e.symm (g (e m)) :=
  (rfl)

variable (R₁ M₁) in
/-- Conjugation along the identity is the identity. -/
@[simp]
theorem autCongr_refl : autCongr (refl R₁ M₁) = MulEquiv.refl (M₁ ≃ₗ[R₁] M₁) :=
  (rfl)

/-- The inverse of conjugation by {lean}`e` is conjugation by {lean}`e.symm`. -/
@[simp]
theorem autCongr_symm (e : M₁ ≃ₛₗ[σ₁₂] M₂) : (autCongr e).symm = autCongr e.symm :=
  (rfl)

/-- Conjugating by {lean}`e₁₂` and then by {lean}`e₂₃` is conjugating by their composite. For
semilinear equivalences, see {forward}`LinearEquiv.autCongr_trans'`. -/
@[simp]
theorem autCongr_trans {R N₁ N₂ N₃ : Type*} [Semiring R] [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid N₃] [Module R N₃]
    (e₁₂ : N₁ ≃ₗ[R] N₂) (e₂₃ : N₂ ≃ₗ[R] N₃) :
    (autCongr e₁₂).trans (autCongr e₂₃) = autCongr (e₁₂.trans e₂₃) :=
  (rfl)

/-- Conjugating by {lean}`e₁₂` and then by {lean}`e₂₃` is conjugating by their composite, for
semilinear equivalences. Not a {tactic}`simp` lemma, as {lean}`σ₁₃` and {lean}`σ₃₁` cannot be
inferred from the left-hand side; {name}`LinearEquiv.autCongr_trans` is the {tactic}`simp` form for
linear equivalences. -/
theorem autCongr_trans' {σ₂₃ : R₂ →+* R₃} {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁}
    [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
    [RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃]
    [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁]
    (e₁₂ : M₁ ≃ₛₗ[σ₁₂] M₂) (e₂₃ : M₂ ≃ₛₗ[σ₂₃] M₃) :
    (autCongr e₁₂).trans (autCongr e₂₃) = autCongr (e₁₂.trans e₂₃) :=
  (rfl)

end LinearEquiv
