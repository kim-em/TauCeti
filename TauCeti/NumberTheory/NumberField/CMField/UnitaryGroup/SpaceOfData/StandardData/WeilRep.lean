/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.PadicNorm

set_option doc.verso true

/-!
# Stability of standard data under the finite Weil representation

Let $`W` be Weil data of a CM field $`E` containing primitive fourth and seventh roots of unity,
$`v` a valuation of $`\mathbb{C}`, $`\delta \in \mathcal{O}_E`, $`S` a set of finite places of
$`E`, and $`c \in \mathbb{C}`. If a finite adelic unitary point $`g \in G_f` has entries integral
outside $`S` (entries in
{name (full := IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles)}`sIntegralAdeles` of
$`\mathcal{O}_E`, $`E` and $`S`) and its inverse finite multiplier satisfies
$`v(\Delta_f(g^{-1})^{-1}) \le 1`, then the finite Weil operator
$`\omega_V(1, g)` maps the standard data $`\mathcal{D}(V, \delta)` into itself
({forward}`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData`).

When $`v` is the pullback of the ultrametric valuation of a normed $`\mathbb{Q}_p`-algebra field
$`F` along a ring homomorphism $`\iota : \mathbb{C} \to F` and $`S` is the set of places not above
$`p`, every $`g \in G_f` integral at the places above $`p` has
$`\|\iota(\Delta_f(g^{-1}))\| = 1` ({name}`TauCeti.WeilData.norm_map_finMultiplier_eq_one`), so
$`\omega_V(1, g)` stabilizes the standard data of level $`\delta` at $`p`
({forward}`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData_padic`).

## Main results

* {forward}`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData`: stability of
  {name (full := TauCeti.WeilData.standardData)}`standardData` under $`\omega_V(1, g)` for any
  valuation $`v`, any set of places $`S`, and $`g \in G_f` with entries in
  {name (full := IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles)}`sIntegralAdeles`
  of $`\mathcal{O}_E`, $`E` and $`S` and $`v(\Delta_f(g^{-1})^{-1}) \le 1`.
* {forward}`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData_padic`: stability of the
  $`p`-adic standard data under $`\omega_V(1, g)` for every $`g \in G_f` integral above $`p`.

## Provenance

Adapted from [New.Parameters.omega\_mem\_standardData][JetIntegrality-307] in
[grh/src/New/Derivatives/Vacuum/JetIntegrality.lean][JetIntegrality] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision [72fead1][grhlean-72fead1] (Apache
2.0, Copyright 2026 Anthropic, PBC), generalized from $`\mathbb{C}_p` to any valuation $`v` of
$`\mathbb{C}` and any ultrametric normed $`\mathbb{Q}_p`-algebra field $`F`, from
$`\delta \in \mathcal{O}_K` to $`\delta \in \mathcal{O}_E`, and from the integral vacuum to any
multiple of the vacuum.

[JetIntegrality]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/JetIntegrality.lean
[JetIntegrality-307]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/JetIntegrality.lean#L307
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- *Stability of standard data under the finite Weil representation.* For any valuation {lean}`v`
of $`\mathbb{C}`, if every entry of $`g \in G_f` is integral outside {lean}`S` and
$`v (\Delta_f(g^{-1})^{-1}) \le 1`, then $`\omega_V(1, g)` maps {lean}`W.standardData v s δ S c`
into itself. -/
theorem dataWeilRep_ofFinite_mem_standardData {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation ℂ Γ₀} {δ : 𝓞 E} {S : Set (HeightOneSpectrum (𝓞 E))} {c : ℂ}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : ∀ i j, ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ sIntegralAdeles (𝓞 E) E S)
    (hΔ : v (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ ≤ 1)
    {f : W.spaceOfData s} (hf : f ∈ W.standardData v s δ S c) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈ W.standardData v s δ S c := by
  have hsmul : ∀ {x : n → 𝔸ᶠ[E]}, x ∈ integralAfter (𝓞 E) E n δ S →
      g • x ∈ integralAfter (𝓞 E) E n δ S := fun hx ↦ by
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
    exact mulVec_mem_integralAfter hg hx
  let T : W.spaceOfData s →ₗ[v.valuationSubring] W.spaceOfData s :=
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)).toLinearMap.restrictScalars
      v.valuationSubring
  suffices hle : W.standardData v s δ S c ≤ (W.standardData v s δ S c).comap T from hle hf
  refine W.standardData_le_iff.2 fun x hx ↦ ?_
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
    W.dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum h₄ h₇ g x c
      (r := Quotient.out) fun q ↦ Quotient.out_eq q]
  refine W.smul_mem_standardData hΔ (W.finHeisenbergOp_mem_standardData (hsmul hx) ?_)
  exact finsum_induction (· ∈ W.standardData v s δ S c) (zero_mem _) (fun _ _ ↦ add_mem) fun q ↦
    W.finHeisenbergOp_smul_dataVacuum_mem_standardData
      (hsmul (piIntegralAdeles_le_integralAfter (𝓞 E) E n δ S q.out.property))

/-- *Stability of {lean}`p`-adic standard data under the finite Weil representation.* For a prime
{lean}`p`, an ultrametric normed $`\mathbb{Q}_p`-algebra field {lean}`F`, and {lean}`ι : ℂ →+* F`,
every finite unitary point $`g \in G_f` integral at the places above {lean}`p` stabilizes the
standard data of level {lean}`δ` at {lean}`p`. -/
theorem dataWeilRep_ofFinite_mem_standardData_padic {F : Type*} [NormedField F]
    [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    {δ : 𝓞 E} {c : ℂ} {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ w.asIdeal})
    {f : W.spaceOfData s}
    (hf : f ∈ W.standardData ((NormedField.valuation (K := F)).comap ι) s δ
      {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} c) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈
      W.standardData ((NormedField.valuation (K := F)).comap ι) s δ
        {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} c := by
  have hgM : ∀ i j, ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈
      sIntegralAdeles (𝓞 E) E {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} :=
    fun i j ↦ mem_sIntegralAdeles.2 fun w hw ↦
      finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn hg
        (not_not.1 hw) i j
  have hΔ : ((NormedField.valuation (K := F)).comap ι)
      (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ ≤ 1 := by
    have hnorm : ‖ι (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)‖₊ = 1 :=
      NNReal.coe_eq_one.1 <| W.norm_map_finMultiplier_eq_one p ι fun v hv i j ↦ by
        simpa only [Subgroup.coe_inv] using
          finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn
            (inv_mem hg) hv i j
    simp only [Valuation.comap_apply, NormedField.valuation_apply, map_inv₀, hnorm, inv_one,
      le_refl]
  exact W.dataWeilRep_ofFinite_mem_standardData h₄ h₇ hgM hΔ hf

end TauCeti.WeilData
