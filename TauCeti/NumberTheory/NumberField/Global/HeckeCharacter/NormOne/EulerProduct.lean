/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler products of norm-one pullbacks under inversion

Let $`E` be a CM field, $`\chi` an automorphic character of its norm-one torus and $`\psi` the Hecke
character $`x \mapsto \chi(x / \operatorname{conj}(x))`
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOne`). Conjugation of ideles turns
$`x / \operatorname{conj}(x)` into its inverse, so the component of $`\psi` at the conjugate place
$`\operatorname{conj}(v)` is the inverse of the component at $`v`, read through the isomorphism
$`E_v \simeq E_{\operatorname{conj}(v)}`. Consider a set $`D` of finite places such that
* $`D` is stable under conjugation, and
* $`\psi` is unramified at every place of $`D`.

Then the Euler product over $`D` of the pullback of $`\chi^{-1}`, which is $`\psi^{-1}`, equals that
of $`\psi`: inversion exchanges the factors at $`v` and $`\operatorname{conj}(v)`, which both occur.
The uniformizers at which the components are evaluated may be chosen independently at each place,
conjugate places included. The identity is one of {name}`tprod` values and makes no convergence
claim.

In particular, for a set $`S` of finite places, take $`D = (S \cup \operatorname{conj}(S))^c`, so
that the products are the partial $`L`-functions omitting the factors at
$`S \cup \operatorname{conj}(S)`. If the tame part of $`\chi` is trivial off $`S`, then $`\psi` is
unramified on $`D`
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.conductorExponent_ofNormOne_eq_zero`).

## Main results

* {forward}`ContinuousMonoidHom.primeEulerProduct_finiteComponent_inv_ofNormOne`: the Euler product
  of $`\psi^{-1}` over a conjugation-stable set of unramified places equals that of $`\psi`.

The local input is {name}`ContinuousMonoidHom.finiteComponent_ofNormOne_conjPlace_eq_inv`, which
rests on
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Ideles.CM")}`IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion`
(conjugation of a local idele) and {name}`NumberField.IdeleGroup.ideleDivConj_complexConj_smul`.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proc. Int. Symp. Algebraic Number Theory, Tokyo–Nikko (1956).
* The symmetry [New.AutChar.HasWeight.L\_inv][HeckeBaseChange-161] in
  [grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean][HeckeBaseChange] of grh-lean at
  [72fead1][grhlean-72fead1] (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic, PBC), and the local transport identity [New.star\_locIdele][ArtinMap-72] at the same
  revision, which
  {name (scope := "TauCeti.NumberTheory.NumberField.Global.Ideles.CM")}`IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion`
  follows.
* Adapted from TauCeti PR #49210 by @sqrt-of-2
  (https://github.com/TauCetiProject/TauCeti/pull/49210).

[HeckeBaseChange]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeBaseChange-161]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean#L161
[ArtinMap-72]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Local/ArtinMap.lean#L72
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter

namespace ContinuousMonoidHom

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- *Inversion symmetry of norm-one Euler products.* Let $`\psi` be the pullback of a norm-one
character {lean}`χ`, {lean}`D` a set of finite places stable under conjugation at each of which
$`\psi` is unramified, and $`\pi v` a uniformizer of $`E_v` for $`v \in D`. Then the Euler product
over {lean}`D` of the pullback of $`\chi^{-1}`, which is $`\psi^{-1}`
({name}`ContinuousMonoidHom.ofNormOne_inv`), evaluated at the $`\pi v`, equals that of $`\psi`. -/
theorem primeEulerProduct_finiteComponent_inv_ofNormOne
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    (D : Set (HeightOneSpectrum (𝓞 E))) (hD : HeightOneSpectrum.conjPlace ⁻¹' D = D)
    (hu : ∀ v ∈ D, (ofNormOne χ hχ).conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hπ : ∀ v ∈ D, TauCeti.IsUniformizer (v.adicCompletion E) (π v)) (s : ℂ) :
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (((ofNormOne χ⁻¹ fun x hx ↦ by
          rw [inv_apply, hχ x hx, inv_one]).finiteComponent v (π v) :
        ℂˣ) : ℂ)) s =
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (((ofNormOne χ hχ).finiteComponent v (π v) : ℂˣ) : ℂ)) s := by
  rw [χ.ofNormOne_inv hχ]
  set ψ := ofNormOne χ hχ
  have hinv : Function.Involutive (HeightOneSpectrum.conjPlace (E := E)) :=
    HeightOneSpectrum.conjPlace_conjPlace
  rw [TauCeti.primeEulerProduct_def, TauCeti.primeEulerProduct_def,
    ← (Function.Involutive.toPerm _ hinv).tprod_eq (f := fun v ↦
      (1 - D.indicator (fun v ↦ ((ψ.finiteComponent v (π v) : ℂˣ) : ℂ)) v /
        (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹)]
  refine tprod_congr fun v ↦ ?_
  have hmem : v.conjPlace ∈ D ↔ v ∈ D := by rw [← Set.mem_preimage, hD]
  rw [Function.Involutive.coe_toPerm, HeightOneSpectrum.absNorm_asIdeal_conjPlace]
  by_cases hv : v ∈ D
  · have hvc := hmem.mpr hv
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvc, finiteComponent_inv_apply,
      ← finiteComponent_ofNormOne_conjPlace_eq_inv, ψ.finiteComponent_eq_of_valued_eq (hu _ hvc)]
    rw [Units.coe_map, v.conjPlace.isUniformizer_iff_valued_eq_exp_neg_one.mp (hπ _ hvc)]
    exact (HeightOneSpectrum.valued_adicCompletionCongr _ _).trans
      (v.isUniformizer_iff_valued_eq_exp_neg_one.mp (hπ v hv))
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (hmem.not.mpr hv)]

end ContinuousMonoidHom
