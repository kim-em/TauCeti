/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Shintani.Norm
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Shintani lift and characterization of Shintani descent

For an extension of finite fields $`k \subseteq k'`, $`\Gamma = \operatorname{Gal}(k'/k)`, and
$`\sigma \in \Gamma` with fixed field $`k_0`, by {name}`AlgEquiv.exists_isConj_map_shintaniNorm` the
Shintani norm $`\operatorname{Nm}_{\sigma}(\delta)` ({name}`AlgEquiv.shintaniNorm`) of every
$`\delta \in \operatorname{GL}_n(k')` is conjugate in $`\operatorname{GL}_n(k')` to an element
$`\gamma \in \operatorname{GL}_n(k_0)`. By conjugacy descent
({name}`Matrix.GeneralLinearGroup.isConj_of_isConj_map`), this element $`\gamma` is unique up to
conjugacy in $`\operatorname{GL}_n(k_0)`, so for any $`X` in {name}`TauCeti.HallAlgebra` over $`k_0`
the _Shintani lift_ $`\operatorname{shintaniLift}_{\sigma}(h_{\sigma}, X, \delta) := X(\gamma)` (see
{forward}`AlgEquiv.shintaniLift`) is well-defined and independent of the choice of $`\gamma`.

A function $`\Psi` on {name}`TauCeti.HallAlgebra.GalSemidirect` of $`k`, $`k'`, $`n` invariant under
conjugation by $`\operatorname{GL}_n(k')` descends to $`X` over the coset of $`\sigma` if and only
if $`\Psi(\delta\sigma) = \operatorname{shintaniLift}_{\sigma}(h_{\sigma}, X, \delta)` (see
{forward}`AlgEquiv.shintaniLift`) for every $`\delta \in \operatorname{GL}_n(k')`.

## Main definitions

* {forward}`AlgEquiv.shintaniLift`: the Shintani lift
  $`\operatorname{Sh}_{\sigma}(X)(\delta) = X(\gamma_{\delta})` of $`X` along $`\sigma`.

## Main results

* {forward}`AlgEquiv.shintaniLift_eq_of_isConj`, {forward}`AlgEquiv.shintaniLift_eq_of_eq`,
  {forward}`AlgEquiv.shintaniLift_twisted_conj`: independence of
  $`\operatorname{Sh}_{\sigma}(X)(\delta)` from the chosen norm-class representative
  $`\gamma \in \operatorname{GL}_n(k_0)` and invariance under $`\sigma`-twisted conjugation.
* {forward}`AlgEquiv.shintaniLift_zero`, {forward}`AlgEquiv.shintaniLift_add`,
  {forward}`AlgEquiv.shintaniLift_smul`: $`\mathbb{C}`-linearity of
  $`X \mapsto \operatorname{shintaniLift}_{\sigma}(h_{\sigma}, X, \delta)`.
* {forward}`AlgEquiv.forall_pow_orderOf_eq_map_iff_forall_shintaniLift`,
  {forward}`TauCeti.HallAlgebra.descendsTo_iff_forall_shintaniLift`: characterization of coset
  descent and {name (full := TauCeti.HallAlgebra.DescendsTo)}`DescendsTo` in terms of
  {forward (full := AlgEquiv.shintaniLift)}`shintaniLift`.

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan *28* (1976), 396–414.

Extends {module}`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift`
(adapted from [src/Lib/LocalGL/Shintani/CosetDescent.lean][CosetDescent] of
[grh-lean](https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic PBC,
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]).

[CosetDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetDescent.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix SemidirectProduct TauCeti TauCeti.HallAlgebra

namespace AlgEquiv

section NormClasses

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n] [Finite k']

/-- The _Shintani lift_ $`\operatorname{Sh}_{\sigma}(X)(\delta) := X(\gamma_{\delta})` of $`X` in
{name}`TauCeti.HallAlgebra` over $`k_0` along $`\sigma \in \operatorname{Gal}(k'/k)` with fixed
field {lean}`k₀`, where $`\gamma_{\delta} \in \operatorname{GL}_n(k_0)` is any element whose image
in $`\operatorname{GL}_n(k')` is conjugate to $`\operatorname{Nm}_{\sigma}(\delta)`. -/
noncomputable def shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (δ : GL n k') : ℂ :=
  (X.toClassFunction n).val (σ.exists_isConj_map_shintaniNorm hσ δ).choose

/-- {lean}`σ.shintaniLift hσ X δ` evaluates {lean}`X` at any $`\gamma \in \operatorname{GL}_n(k_0)`
whose image in $`\operatorname{GL}_n(k')` is conjugate to $`\operatorname{Nm}_{\sigma}(\delta)`. -/
theorem shintaniLift_eq_of_isConj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : IsConj (γ.map (algebraMap k₀ k')) (σ.shintaniNorm δ)) :
    σ.shintaniLift hσ X δ = (X.toClassFunction n).val γ := by
  have : Module.Finite k₀ k' := Module.Finite.of_finite
  have hchoose := (σ.exists_isConj_map_shintaniNorm hσ δ).choose_spec
  exact ClassFunction.eq_of_isConj (X.toClassFunction n)
    (GeneralLinearGroup.isConj_of_isConj_map (hchoose.trans hγ.symm))

/-- If $`\operatorname{Nm}_{\sigma}(\delta)` is already the image of
$`\gamma \in \operatorname{GL}_n(k_0)`, then $`\operatorname{Sh}_{\sigma}(X)(\delta) = X(\gamma)`.
-/
theorem shintaniLift_eq_of_eq (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : σ.shintaniNorm δ = γ.map (algebraMap k₀ k')) :
    σ.shintaniLift hσ X δ = (X.toClassFunction n).val γ :=
  σ.shintaniLift_eq_of_isConj hσ X (hγ ▸ IsConj.refl _)

/-- The Shintani lift $`\operatorname{Sh}_{\sigma}(X)` is invariant under {lean}`σ`-twisted
conjugation on $`\operatorname{GL}_n(k')`. -/
theorem shintaniLift_twisted_conj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (g δ : GL n k') :
    σ.shintaniLift hσ X (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      σ.shintaniLift hσ X δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  rw [σ.shintaniLift_eq_of_isConj hσ X hγ]
  exact σ.shintaniLift_eq_of_isConj hσ X
    (by rw [σ.shintaniNorm_twisted_conj]; exact hγ.trans (isConj_iff.mpr ⟨g, rfl⟩))

/-- The Shintani lift of {lean}`0 : HallAlgebra k₀` vanishes everywhere. -/
@[simp]
theorem shintaniLift_zero (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    σ.shintaniLift hσ (0 : HallAlgebra k₀) δ = 0 := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ 0 hγ]

/-- The Shintani lift is additive in {lean}`X : HallAlgebra k₀`. -/
@[simp]
theorem shintaniLift_add (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X Y : HallAlgebra k₀) (δ : GL n k') :
    σ.shintaniLift hσ (X + Y) δ = σ.shintaniLift hσ X δ + σ.shintaniLift hσ Y δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ (X + Y) hγ, σ.shintaniLift_eq_of_isConj hσ X hγ,
    σ.shintaniLift_eq_of_isConj hσ Y hγ]

/-- The Shintani lift is $`\mathbb{C}`-homogeneous in {lean}`X : HallAlgebra k₀`. -/
@[simp]
theorem shintaniLift_smul (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (c : ℂ) (X : HallAlgebra k₀) (δ : GL n k') :
    σ.shintaniLift hσ (c • X) δ = c * σ.shintaniLift hσ X δ := by
  obtain ⟨γ, hγ⟩ := σ.exists_isConj_map_shintaniNorm hσ δ
  simp [σ.shintaniLift_eq_of_isConj hσ (c • X) hγ, σ.shintaniLift_eq_of_isConj hσ X hγ]

/-- A function {lean}`Ψ` on {lean}`GalSemidirect k k' n` invariant under conjugation by
$`\operatorname{GL}_n(k')` agrees with {lean}`X` at every $`s` over {lean}`σ` with
{lean}`fun (s : GalSemidirect k k' n) (γ : GL n k₀) => s ^ orderOf σ = inl (γ.map (algebraMap k₀ k'))`
if and only if
$`\Psi(\operatorname{inl}(\delta) \cdot \operatorname{inr}(\sigma)) = \operatorname{Sh}_{\sigma}(X)(\delta)`
for all $`\delta \in \operatorname{GL}_n(k')`. -/
theorem forall_pow_orderOf_eq_map_iff_forall_shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    (∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
      s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
      Ψ s = (X.toClassFunction n).val γ) ↔
      ∀ δ : GL n k', Ψ (inl δ * inr σ) = σ.shintaniLift hσ X δ := by
  constructor
  · intro hdesc δ
    obtain ⟨g, s₀, γ, hg, hs₀, hpow, hconj⟩ := σ.exists_conj_pow_orderOf_eq_map hσ δ
    rw [σ.shintaniLift_eq_of_isConj hσ X hconj, ← hg, hΨ]
    exact hdesc s₀ γ hs₀ hpow
  · intro hval s γ hs hpow
    have hs_eq : s = inl s.left * inr σ := by
      rw [← hs]; exact (SemidirectProduct.inl_left_mul_inr_right s).symm
    rw [hs_eq] at hpow ⊢
    rw [σ.inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
    rw [hval, σ.shintaniLift_eq_of_eq hσ X (SemidirectProduct.inl_injective hpow)]

end NormClasses

end AlgEquiv

namespace TauCeti.HallAlgebra

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n] [Finite k']

/-- A function {lean}`Ψ` on {lean}`GalSemidirect k k' n` invariant under conjugation by
$`\operatorname{GL}_n(k')` satisfies {lean}`DescendsTo Ψ X` if and only if
$`\Psi(\operatorname{inl}(\delta) \cdot \operatorname{inr}(\sigma)) = \operatorname{Sh}_{\sigma}(X)(\delta)`
for every $`\sigma` with fixed field {lean}`k₀` and every $`\delta \in \operatorname{GL}_n(k')`. -/
theorem descendsTo_iff_forall_shintaniLift {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    DescendsTo Ψ X ↔
      ∀ (σ : k' ≃ₐ[k] k') (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
        (δ : GL n k'), Ψ (inl δ * inr σ) = σ.shintaniLift hσ X δ := by
  rw [descendsTo_iff_forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦
    σ.forall_pow_orderOf_eq_map_iff_forall_shintaniLift hσ hΨ

end TauCeti.HallAlgebra
