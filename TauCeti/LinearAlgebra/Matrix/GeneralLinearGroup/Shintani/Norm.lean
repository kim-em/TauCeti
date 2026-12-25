/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Algebra.Group.End
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Shintani twisted norms in general linear groups

For an extension of fields $`k \subseteq k'` and a $`k`-algebra automorphism $`\sigma` of $`k'`, the
_Shintani norm_ of $`\delta \in \operatorname{GL}_n(k')` is the twisted norm
$`\operatorname{Nm}_{\sigma}(\delta) := \delta \cdot \sigma(\delta) \cdots \sigma^{\operatorname{ord}(\sigma) - 1}(\delta)`
({forward}`AlgEquiv.shintaniNorm`). Inside the semidirect product
$`\operatorname{GL}_n(k') \rtimes \operatorname{Aut}_k(k')`, it is realized by the
$`\operatorname{orderOf}(\sigma)`-th power
$`(\operatorname{inl}(\delta) \cdot \operatorname{inr}(\sigma))^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\operatorname{Nm}_{\sigma}(\delta))`,
and it transforms by conjugation under $`\sigma`-twisted conjugation on $`\operatorname{GL}_n(k')`.

## Main definitions

* {forward}`AlgEquiv.shintaniNorm`: the Shintani norm $`\operatorname{Nm}_{\sigma}(\delta)` of
  $`\delta \in \operatorname{GL}_n(k')` along a $`k`-algebra automorphism $`\sigma` of $`k'`.

## Main results

* {forward}`AlgEquiv.shintaniNorm_def`: unfolding {forward}`AlgEquiv.shintaniNorm` in terms of
  {name}`MonoidHom.twistedNorm`.
* {forward}`AlgEquiv.inl_mul_inr_pow_orderOf_eq_shintaniNorm`: realization as
  $`(\operatorname{inl}(\delta) \cdot \operatorname{inr}(\sigma))^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\operatorname{Nm}_{\sigma}(\delta))`
  in $`\operatorname{GL}_n(k') \rtimes \operatorname{Aut}_k(k')`.
* {forward}`AlgEquiv.shintaniNorm_twisted_conj`: covariance of {forward}`AlgEquiv.shintaniNorm`
  along σ under $`\sigma`-twisted conjugation.

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan *28* (1976), 396–414.
-/

public section

namespace AlgEquiv

open Matrix SemidirectProduct TauCeti

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- The _Shintani norm_
$`\operatorname{Nm}_{\sigma}(\delta) := \delta \cdot \sigma(\delta) \cdots \sigma^{\operatorname{ord}(\sigma) - 1}(\delta)`
of $`\delta \in \operatorname{GL}_n(k')` along {lean}`σ : k' ≃ₐ[k] k'`. -/
noncomputable def shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') : GL n k' :=
  MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ

/-- Unfolding lemma for {name}`AlgEquiv.shintaniNorm` in terms of {name}`MonoidHom.twistedNorm`. -/
theorem shintaniNorm_def (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    σ.shintaniNorm δ =
      MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ :=
  (rfl)

/-- Inside $`\operatorname{GL}_n(k') \rtimes \operatorname{Aut}_k(k')`,
{lean}`(inl δ * inr σ) ^ orderOf σ = inl (σ.shintaniNorm δ)`. -/
@[simp]
theorem inl_mul_inr_pow_orderOf_eq_shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    (inl δ * inr σ : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) ^ orderOf σ =
      inl (σ.shintaniNorm δ) := by
  rw [TauCeti.inl_mul_inr_pow, pow_orderOf_eq_one, map_one, mul_one, shintaniNorm_def]

/-- The Shintani norm of a {lean}`σ`-twisted conjugate of {lean}`δ` is conjugate to
{lean}`σ.shintaniNorm δ` in $`\operatorname{GL}_n(k')`. -/
theorem shintaniNorm_twisted_conj (σ : k' ≃ₐ[k] k') (g δ : GL n k') :
    σ.shintaniNorm (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      g * σ.shintaniNorm δ * g⁻¹ := by
  rw [shintaniNorm_def, shintaniNorm_def]
  simpa only [MonoidHom.iterate_mulAut_orderOf_apply, MulEquiv.coe_toMonoidHom] using
    MonoidHom.twistedNorm_mul_mul_inv_apply
      (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) g δ

end AlgEquiv
