/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import Mathlib.Data.Set.Pointwise.Support
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Schwartz–Bruhat functions and boxes under $`\operatorname{GL}_n(\mathbb{A}_f)`

Let $`R` be a Dedekind domain with fraction field $`K`, $`\mathbb{A}_f` its finite adeles, $`S` a
set of finite places and $`B_S \subseteq \mathbb{A}_f^n` the box of the vectors integral at every
place of $`S`. For $`g \in \operatorname{GL}_n(\mathbb{A}_f)` let $`g_S` be the matrix equal to $`g`
at the places of $`S` and to $`1` elsewhere.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul`:
  $`x \mapsto \Psi(g x)` is Schwartz–Bruhat above $`S` when $`\Psi` is.
* {forward}`Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem`: for $`x` integral
  outside $`S`, $`g x \in B_S` exactly when $`g_S x` is integral.

## Attribution

{forward}`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul` is ported from the
source's lemma on composing a Schwartz–Bruhat function with matrix–vector multiplication in
[src/Lib/Weil/MixedModel/SchwartzBruhat.lean][SchwartzBruhat], and the integrality criterion is a
step of the proof of [New.Space.localInner\_boxIndicator\_mulVec][localInnerBox] in
[src/Lib/Weil/MixedModel/NamedData.lean][NamedData], of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[SchwartzBruhat]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/SchwartzBruhat.lean
[NamedData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/NamedData.lean
[localInnerBox]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/NamedData.lean#L149
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Function
open scoped Pointwise

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (HeightOneSpectrum R)}
  {f : (ι → FiniteAdeleRing R K) → ℂ}

/-- The composite $`x \mapsto f(g x)` of a Schwartz–Bruhat function above {lean}`S` with an
invertible matrix {lean}`g` over the finite adeles is Schwartz–Bruhat above {lean}`S`. -/
theorem IsSchwartzBruhatAbove.comp_smul (hf : IsSchwartzBruhatAbove S f)
    (g : GL ι (FiniteAdeleRing R K)) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) := by
  -- Every `h` commutes with the projection onto `S`, which is a scalar.
  have hproj (h : GL ι (FiniteAdeleRing R K)) (x : ι → FiniteAdeleRing R K) :
      projectPlaces S (h • x) = h • projectPlaces S x := by
    rw [projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  refine ⟨hf.isLocallyConstant.comp_continuous (continuous_const_smul g),
    fun x ↦ by rw [← hproj, hf.project_eq], ?_⟩
  -- The support of `x ↦ f(g x)` is `g⁻¹ • support f`.
  have hsupp : (support fun x ↦ f (g • x)) = g⁻¹ • support f := by
    simpa only [inv_inv] using support_comp_inv_smul g⁻¹ f
  rw [hsupp, Set.image_smul_comm _ _ _ (hproj g⁻¹)]
  exact hf.isCompact_image_support.smul g⁻¹

/-- *Integrality of a transformed vector at {lean}`S`.* For a vector {lean}`x` integral at every
place outside {lean}`S` and $`g \in \operatorname{GL}_n(\mathbb{A}_f)`, {lean}`g • x` is integral at
every place of {lean}`S` exactly when $`g_S x` is integral, where $`g_S` is {lean}`g` at the places
of {lean}`S` and $`1` elsewhere. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem
    (g : GL ι (FiniteAdeleRing R K)) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox (K := K) Sᶜ) :
    g • x ∈ integralBox S ↔ (isIdempotentElem_indicatorOne (K := K) S).cutGL g • x ∈
      piIntegralAdeles R K ι := by
  set he := isIdempotentElem_indicatorOne (K := K) S
  -- `g_S` agrees with `g` at the places of `S` and with `1` off `S`.
  have hS : projectPlaces S (he.cutGL g • x) = projectPlaces S (g • x) := by
    simp only [projectPlaces_eq_smul, Units.smul_def, Matrix.smul_eq_mulVec, ← mulVec_smul,
      he.val_cutGL_mulVec_smul]
  have hSc : projectPlaces Sᶜ (he.cutGL g • x) = projectPlaces Sᶜ x := by
    simp only [projectPlaces_eq_smul, ← one_sub_indicatorOne, Units.smul_def,
      Matrix.smul_eq_mulVec, ← mulVec_smul, he.val_cutGL_mulVec_one_sub_smul]
  have hmem {y : ι → FiniteAdeleRing R K} :
      y ∈ piIntegralAdeles R K ι ↔ y ∈ integralBox S ∧ y ∈ integralBox Sᶜ := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox_compl S, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [hmem, mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (he.cutGL g • x),
    mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (he.cutGL g • x), hS, hSc,
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (g • x),
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ x]
  exact (and_iff_left hx).symm

end IsDedekindDomain.FiniteAdeleRing
