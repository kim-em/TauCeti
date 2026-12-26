/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate
import scripts.DocRoles

set_option doc.verso true

/-!
# Single-coordinate uniformizer shifts on parahoric-fixed vectors for Iwahori exponents

Let $`K` be a valued field with valuation subring $`\mathcal{O}` and maximal ideal $`\mathfrak{m}`,
$`m` a finite linear order, and $`I_1 \subseteq \operatorname{GL}_m(K)` the image of
$`\operatorname{iwahoriOne}(m, \mathcal{O})`. Let $`\varpi : K^x` satisfy
$`\operatorname{valuation}_{\mathcal{O}}(\varpi) \le 1` and
$`\operatorname{valuation}_{\mathcal{O}}(x) \le \operatorname{valuation}_{\mathcal{O}}(\varpi)` for
every $`x : K` with $`\operatorname{valuation}_{\mathcal{O}}(x) < 1` (e.g. a uniformizer in the
discrete case).

For a smooth $`R`-linear representation $`\rho` of $`\operatorname{GL}_m(K)` and a pro-$`p` Iwahori
exponent $`\ell`, an $`R`-linear map from $`V` to $`W`, whose character $`\xi` on $`T^+` extends to
a monoid homomorphism $`\xi' : (m \to K^\times) \to R`, applying
{name}`Representation.IsExponent.map_apply_diagGL_mul_permutationGL` evaluates single-coordinate
shifts by $`\varpi^{-1}` and $`\varpi` on vectors fixed by congruence-$`1`
elements of $`\operatorname{parahoricSubgroup}(\tau, \mathfrak{m})`:

* {forward}`Representation.IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv`: if
  $`\tau m_0 \le \tau a` whenever $`\sigma m_0 < \sigma a` (e.g. $`P'_{m_0}` where
  $`\tau m_0 = \bot`), then $`\operatorname{permutationGL}(\sigma)` applied to
  $`\operatorname{diagonal}(\operatorname{mulSingle}(m_0, \varpi^{-1}))\, z` scales
  $`\mathcal{l}(\rho(\operatorname{permutationGL}(\sigma), z))` by
  $`\xi'(\operatorname{mulSingle}(\sigma m_0, \varpi^{-1}))`.
* {forward}`Representation.IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle`: if
  $`\tau b \le \tau r` whenever $`\sigma b < \sigma r`, then $`\operatorname{permutationGL}(\sigma)`
  applied to $`\operatorname{diagonal}(\operatorname{mulSingle}(r, \varpi))\, z` scales
  $`\mathcal{l}(\rho(\operatorname{permutationGL}(\sigma), z))` by
  $`\xi'(\operatorname{mulSingle}(\sigma r, \varpi))`.
* {forward}`Representation.IsExponent.map_apply_diagGL_mulSingle`: the $`\sigma = 1` case (e.g.
  $`P_{r+1}` with $`\tau a = \operatorname{toDual}(\max(a, r))`).
* {forward}`Representation.IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv_normalizedTorusChar`
  and {forward}`Representation.IsExponent.map_apply_diagGL_mulSingle_normalizedTorusChar`: explicit
  formulas when $`\xi'` is $`\operatorname{normalizedTorusChar}(\delta, \theta)`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups. I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, _Iwahori–Hecke algebras_, J. Ramanujan Math. Soc. *25*
  (2010), 113–145.
* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic
  PBC): the source's lemma on a swap applied to a single-coordinate diagonal shift in
  [src/Lib/LocalGL/Iwahori/SphericalExponents.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/SphericalExponents.lean)
  and the single-coordinate eigenvalue step of the source's partial Hecke operator lemma in
  [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean),
  generalized to any valued field, finite linear order $`m`, commutative ring $`R`, $`R`-module
  $`W`, arbitrary permutation $`\sigma`, and arbitrary parahoric weight $`\tau` satisfying the
  single-index comparison.
-/

public section

open Matrix TauCeti
open scoped Finset

namespace Representation

variable {R K Γ₀ V W m α : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] [LinearOrder α]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W} {τ : m → α} {z : V} {ϖ : Kˣ}
  (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))) hI
    ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
  (hz : ∀ g ∈ (TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal
      (Valued.v (R := K)).valuationSubring)).map (GeneralLinearGroup.map (algebraMap _ K)),
    (∀ i : m, (Valued.v (R := K)).valuationSubring.valuation ((g : Matrix m m K) i i - 1) < 1) →
    ρ g z = z)
  (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) ≤ 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))

include hℓ hz hϖ hϖ_max

section General

variable {ξ' : (m → Kˣ) →* R}
  (hξ : ∀ (t : m → Kˣ)
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
    ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩
        = ξ' t)

include hξ

/-- Evaluating a pro-$`p` Iwahori exponent on {lean}`ρ (permutationGL σ)` applied after
{lean}`ρ (GeneralLinearGroup.diagonal (Pi.mulSingle m₀ ϖ⁻¹))` on {lean}`z` fixed by congruence-$`1`
elements of $`\operatorname{parahoricSubgroup}(\tau, \mathfrak{m})`, when
$`\operatorname{valuation}_{\mathcal{O}}(\varpi) \le 1` is maximal among valuations $`< 1` and
$`\tau m_0 \le \tau a` whenever $`\sigma m_0 < \sigma a`. -/
theorem IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv
    (σ : Equiv.Perm m) (m₀ : m) (hτ : ∀ a : m, σ m₀ < σ a → τ m₀ ≤ τ a) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle m₀ ϖ⁻¹)) z)) =
      ξ' (Pi.mulSingle (σ m₀) ϖ⁻¹) • ℓ (ρ (TauCeti.permutationGL σ) z) := by
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL_mulSingle]
  refine hℓ.map_apply_diagGL_mul_permutationGL hξ hz σ (Pi.mulSingle (σ m₀) ϖ⁻¹) fun a b hlt ↦ ?_
  have hϖ_pos : 0 < (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) :=
    pos_iff_ne_zero.mpr (by simp)
  by_cases hb : b = m₀
  · subst hb; refine Or.inr ⟨hτ a hlt, fun x hx ↦ ?_⟩
    simpa [Pi.mulSingle_apply, hlt.ne', mul_inv_le_iff₀ hϖ_pos] using hϖ_max x hx
  · left; by_cases ha : a = m₀
    · subst ha
      simp [σ.injective.eq_iff, hb, (one_le_inv₀ hϖ_pos).mpr hϖ]
    · simp [σ.injective.eq_iff, ha, hb]

/-- Evaluating a pro-$`p` Iwahori exponent on {lean}`ρ (permutationGL σ)` applied after
{lean}`ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r ϖ))` on {lean}`z` fixed by congruence-$`1`
elements of $`\operatorname{parahoricSubgroup}(\tau, \mathfrak{m})`, when
$`\operatorname{valuation}_{\mathcal{O}}(\varpi) \le 1` is maximal among valuations $`< 1` and
$`\tau b \le \tau r` whenever $`\sigma b < \sigma r`. -/
theorem IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle
    (σ : Equiv.Perm m) (r : m) (hτ : ∀ b : m, σ b < σ r → τ b ≤ τ r) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r ϖ)) z)) =
      ξ' (Pi.mulSingle (σ r) ϖ) • ℓ (ρ (TauCeti.permutationGL σ) z) := by
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL_mulSingle]
  refine hℓ.map_apply_diagGL_mul_permutationGL hξ hz σ (Pi.mulSingle (σ r) ϖ) fun a b hlt ↦ ?_
  by_cases ha : a = r
  · subst ha; refine Or.inr ⟨hτ b hlt, fun x hx ↦ ?_⟩
    simpa [Pi.mulSingle_apply, hlt.ne] using hϖ_max x hx
  · left; by_cases hb : b = r
    · subst hb
      simpa [Pi.mulSingle_apply, σ.injective.eq_iff, ha] using hϖ
    · simp [σ.injective.eq_iff, ha, hb]

/-- Evaluating a pro-$`p` Iwahori exponent on {lean}`GeneralLinearGroup.diagonal (Pi.mulSingle r ϖ)`
applied to {lean}`z` fixed by congruence-$`1` elements of
$`\operatorname{parahoricSubgroup}(\tau, \mathfrak{m})`, when
$`\operatorname{valuation}_{\mathcal{O}}(\varpi) \le 1` is maximal among valuations $`< 1` and
$`\tau b \le \tau r` for all $`b < r`. -/
theorem IsExponent.map_apply_diagGL_mulSingle (r : m) (hτ : ∀ b : m, b < r → τ b ≤ τ r) :
    ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r ϖ)) z) = ξ' (Pi.mulSingle r ϖ) • ℓ z := by
  simpa using hℓ.map_apply_permutationGL_apply_diagGL_mulSingle hz hϖ hϖ_max hξ 1 r hτ

end General

section NormalizedTorusChar

variable (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
  (hξ : ∀ (t : m → Kˣ)
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
    ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
      ((TauCeti.normalizedTorusChar δ θ t : Rˣ) : R))

include hξ

/-- Specialization of {name}`IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv` to a
modulus-normalized torus character {lean}`TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv_normalizedTorusChar
    (σ : Equiv.Perm m) (m₀ : m) (hτ : ∀ a : m, σ m₀ < σ a → τ m₀ ≤ τ a) :
    ℓ (ρ (TauCeti.permutationGL σ) (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle m₀ ϖ⁻¹)) z)) =
      ((θ (σ m₀) ϖ⁻¹ * δ ϖ⁻¹ ^ #(Finset.univ.filter (σ m₀ < ·)) : Rˣ) : R) •
        ℓ (ρ (TauCeti.permutationGL σ) z) := by
  rw [hℓ.map_apply_permutationGL_apply_diagGL_mulSingle_inv hz hϖ hϖ_max
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ)) hξ σ m₀ hτ,
    MonoidHom.comp_apply, Units.coeHom_apply, TauCeti.normalizedTorusChar_mulSingle]

/-- Specialization of {name}`IsExponent.map_apply_diagGL_mulSingle` to a modulus-normalized torus
character {lean}`TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.map_apply_diagGL_mulSingle_normalizedTorusChar
    (r : m) (hτ : ∀ b : m, b < r → τ b ≤ τ r) :
    ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r ϖ)) z) =
      ((θ r ϖ * δ ϖ ^ #(Finset.univ.filter (r < ·)) : Rˣ) : R) • ℓ z := by
  rw [hℓ.map_apply_diagGL_mulSingle hz hϖ hϖ_max
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ)) hξ r hτ,
    MonoidHom.comp_apply, Units.coeHom_apply, TauCeti.normalizedTorusChar_mulSingle]

end NormalizedTorusChar

end Representation
