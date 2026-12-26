/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Bilinear

import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.RepresentationTheory.Character.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# Filter-based character twists of period-admissible representations

For period invariants along an arbitrary filter $`l` on $`G` (covering both global admissibility
$`l = \top` and potential admissibility $`l = \mathcal{N} 1`), without requiring bijectivity of
{forward_lean (ns := Representation)}`periodComparisonFilter`:

* {forward}`Representation.periodComparisonFilter_surjective_of_smul_twist`: twisting an $`R`-linear
  representation $`\rho` by a scalar character $`\rho_{\mu}` preserves admissibility along $`l`.
* {forward}`Representation.mul_lsmul_baseChange_eq_of_smul_twist_of_periodComparisonFilter_surjective`,
  {forward}`Representation.eq_lsmul_baseChange_mul_of_smul_twist_of_periodComparisonFilter_surjective`,
  and {forward}`Representation.eval₂_eq_zero_of_smul_twist_of_periodComparisonFilter_surjective`:
  for $`B`-linear extensions $`\beta_{\mu}`, $`\beta`, $`\beta'` of $`\varphi \otimes f_{\mu}`,
  $`\varphi \otimes f`, $`\varphi \otimes f'` on $`\operatorname{periodInvariantsFilter}(B, E, l)`,
  if $`X - C(c)` annihilates $`\beta_{\mu}` and $`Q(c X)` annihilates $`\beta`, then
  $`\beta' = c \cdot \beta` and $`Q` annihilates $`\beta'`.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), Exp. III.
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Ch. 5.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/Characters.lean][Characters] (the source's admissibility-of-twist theorem,
the source's lemma that annihilating polynomials twist).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
-/

public section

open Filter Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace Representation

section FilterCharacterTwist

variable {F G : Type*} (B E : Type*) {R V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [AddCommGroup V] [Module F V] [CommRing R] [Algebra F R] [Module R V] [IsScalarTower F R V]
  {ρ_μ : Representation F G R} {ρ ρ' : Representation F G V} {μ : G → R}

/-- Admissibility along a filter {lean}`l`
({lean}`Function.Surjective (ρ.periodComparisonFilter B E l)`) passes from {lean}`ρ` and the scalar
character {lean}`ρ_μ` ($`\rho_{\mu}(g, a) = \mu(g) \cdot a`) to the twist {lean}`ρ'`
($`\rho' g v = \mu g \cdot \rho g v`). -/
theorem periodComparisonFilter_surjective_of_smul_twist (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ'.periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_bilinear B E l (Algebra.lsmul F F V).toLinearMap
    (lsmul_equivariant_of_smul_twist hμ hρR hρ') (fun v ↦ ⟨(1 : R) ⊗ₜ[F] v, by simp⟩)
    hsurj_μ hsurj

/-- For the twist $`\rho' = \mu \cdot \rho`, with {lean}`ρ_μ` and {lean}`ρ` admissible along
{lean}`l`, if {lean}`B`-linear extensions $`\beta_{\mu}, \beta, \beta'` agree with
$`\varphi \otimes f_{\mu}`, $`\varphi \otimes f`, $`\varphi \otimes f'` on
$`\operatorname{periodInvariantsFilter}(B, E, l)` and $`\beta_{\mu} (1 \otimes a) = 1 \otimes b`,
then {lean}`β' * (Algebra.lsmul F F V a).baseChange B = (Algebra.lsmul F F V b).baseChange B * β`.
-/
theorem mul_lsmul_baseChange_eq_of_smul_twist_of_periodComparisonFilter_surjective (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {a b : R}
    (hab : β_μ ((1 : B) ⊗ₜ[F] a) = (1 : B) ⊗ₜ[F] b) :
    β' * (Algebra.lsmul F F V a).baseChange B = (Algebra.lsmul F F V b).baseChange B * β := by
  have hcomp := liftBaseChange_compl₁₂_eq_compr₂_of_periodComparisonFilter_surjective B E l
    (Algebra.lsmul F F V).toLinearMap (lsmul_equivariant_of_smul_twist hμ hρR hρ')
    hsurj_μ hsurj φ f_μ f f' hf hβ_μ hβ hβ'
  refine LinearMap.ext fun x ↦ ?_
  have hx := (LinearMap.congr_fun₂ hcomp ((1 : B) ⊗ₜ[F] a) x).symm
  simpa [hab, mul_apply_eq_comp] using hx

/-- For the twist $`\rho' = \mu \cdot \rho`, with {lean}`ρ_μ` and {lean}`ρ` admissible along
{lean}`l`, if {lean}`B`-linear extensions $`\beta_{\mu}, \beta, \beta'` agree with
$`\varphi \otimes f_{\mu}`, $`\varphi \otimes f`, $`\varphi \otimes f'` on
$`\operatorname{periodInvariantsFilter}(B, E, l)` and $`\beta_{\mu} (1 \otimes 1) = 1 \otimes c`,
then {lean}`β' = (Algebra.lsmul F F V c).baseChange B * β`. -/
theorem eq_lsmul_baseChange_mul_of_smul_twist_of_periodComparisonFilter_surjective (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {c : R}
    (hc : β_μ ((1 : B) ⊗ₜ[F] (1 : R)) = (1 : B) ⊗ₜ[F] c) :
    β' = (Algebra.lsmul F F V c).baseChange B * β := by
  simpa [LinearMap.baseChange_one] using
    mul_lsmul_baseChange_eq_of_smul_twist_of_periodComparisonFilter_surjective B E l hμ hρR hρ'
      hsurj_μ hsurj φ f_μ f f' hf hβ_μ hβ hβ' hc

/-- For the twist $`\rho' = \mu \cdot \rho`, with {lean}`ρ_μ` and {lean}`ρ` admissible along
{lean}`l`, if {lean}`X - C c` annihilates {lean}`β_μ` on the character {lean}`ρ_μ` and
{lean}`Q.comp (C c * X)` annihilates {lean}`β` on {lean}`ρ`, then {lean}`Q` annihilates {lean}`β'`
on {lean}`ρ'`. -/
theorem eval₂_eq_zero_of_smul_twist_of_periodComparisonFilter_surjective (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {c : R} {Q : R[X]}
    (hkill_μ : (X - C c).eval₂
      ((Module.End.baseChangeHom F B R).comp (Algebra.lsmul F F R)).toRingHom β_μ = 0)
    (hkill : (Q.comp (C c * X)).eval₂
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom β = 0) :
    Q.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom β' = 0 := by
  have hβ_μ_eq : β_μ = (Algebra.lsmul F F R c).baseChange B := by
    rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hkill_μ
    exact hkill_μ.trans (LinearMap.baseChangeHom_apply F B R R _)
  have hpow (n : ℕ) : β' ^ n = (Algebra.lsmul F F V (c ^ n)).baseChange B * β ^ n := by
    induction n with
    | zero => simp [LinearMap.baseChange_one]
    | succ n ih =>
      have hstep := mul_lsmul_baseChange_eq_of_smul_twist_of_periodComparisonFilter_surjective B E l
        hμ hρR hρ' hsurj_μ hsurj φ f_μ f f' hf hβ_μ hβ hβ' (a := c ^ n) (b := c * c ^ n)
        (by simp [hβ_μ_eq])
      rw [pow_succ', ih, ← mul_assoc, hstep, mul_assoc, ← pow_succ', ← pow_succ']
  rw [← eval₂_comp_C_mul_X_of_pow_eq (c := c) (fun n ↦
    (hpow n).trans (congrArg (· * _) (LinearMap.baseChangeHom_apply F B V V _).symm)) Q, hkill]

end FilterCharacterTwist

end Representation
