/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ContinuationAtOne
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic continuation and nonvanishing for CM norm-one base changes

Let $`E` be a CM field and $`\chi` an automorphic character of its norm-one torus $`U(1)` of nonzero
weight $`e \colon \operatorname{InfinitePlace}(E) \to \mathbb{Z}`. Its base change
$`\psi = \operatorname{ofNormOne}(\chi, h\chi) : y \mapsto \chi(y / \operatorname{conj}(y))` is a
unitary Hecke character ({name}`TauCeti.GlobalNumberFields.HeckeCharacter.shift_ofNormOne`) whose
complex angular frequency at each infinite place $`w` is $`2 \cdot e(w)`, so $`\psi^2` is nontrivial
on the norm-one idele class subgroup $`C_E^1`. Consequently, for every finite set $`S` of finite
places and every choice of uniformizers $`\varpi`, the partial Euler product $`L^S(s, \psi)`
continues holomorphically at $`s = 1` and does not vanish at $`s = 1` or on the half-line
$`[1, \infty)`.

## Main results

* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero)}`HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero`:
  analytic continuation and nonvanishing at $`s = 1` and on $`[1, \infty)` for the partial Euler
  product of the base change of a nonzero-weight character of $`U(1)`.

## Provenance

Corresponds to the base-change continuation and nonvanishing consequence of the source's lemma
that the base change of an automorphic character of given weight is a Hecke character of a given
type, and of the source's nonvanishing lemma for Euler products of Hecke characters of a given type
in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead102f][grhlean-72fead1]
(Apache 2.0, Copyright 2026 Anthropic, PBC), files
[src/Lib/ClassField/Avatar/HeckeBaseChange.lean][HeckeBaseChange] and
[src/Lib/ClassField/HeckeL/ContinuationAtOne.lean][ContinuationAtOne].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeBaseChange]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
[ContinuationAtOne]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
-/

public section
noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField Topology

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- *Analytic continuation and nonvanishing at $`s = 1` for a CM norm-one base change.* If {lean}`χ`
is an automorphic character of the norm-one torus of a CM field {lean}`E` of nonzero weight
$`e \ne 0`, then for every finite set {lean}`S` of finite places and every choice of uniformizers
{lean}`ϖ`, the partial Euler product $`L^S(s, \psi)` of $`\psi =` {lean}`ofNormOne χ hχ` continues
holomorphically at $`s = 1` and does not vanish at $`s = 1` or at any real $`s \ge 1`. -/
theorem exists_analyticAt_one_primeEulerProduct_ofNormOne_ne_zero
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (χ x : ℂ) = ∏ w, Completion.extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^
        e w)
    (hne : e ≠ 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = TauCeti.primeEulerProduct
          (Sᶜ.indicator fun v ↦ ((ofNormOne χ hχ).finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = TauCeti.primeEulerProduct
          (Sᶜ.indicator fun v ↦ ((ofNormOne χ hχ).finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 ≤ s → F s ≠ 0) := by
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace E, e w ≠ 0 := Function.ne_iff.mp hne
  have hfreq : (ofNormOne χ hχ).infinityType.complexAngularFrequency
      ⟨w, IsTotallyComplex.isComplex w⟩ ≠ 0 := by
    rw [infinityType_ofNormOne hχ he]
    exact mul_ne_zero two_ne_zero hw
  have hsq : ∃ c : IdeleClassGroup.normOne E, ofNormOne χ hχ c ^ 2 ≠ 1 :=
    exists_apply_pow_normOne_ne_one_of_complexAngularFrequency_ne_zero _ hfreq two_ne_zero
  exact exists_analyticAt_one_primeEulerProduct_ne_zero (shift_ofNormOne hχ) hsq hϖ hS

end TauCeti.GlobalNumberFields.HeckeCharacter
