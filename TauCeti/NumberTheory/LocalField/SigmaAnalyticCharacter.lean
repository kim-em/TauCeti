/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdditiveCharacter
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally $`\sigma`-analytic additive characters of a $`p`-adic field

Let $`K` be a finite extension of $`\mathbb{Q}_p` of degree $`d`, $`E` a field containing
$`\mathbb{Q}_p` as in {module}`TauCeti.NumberTheory.LocalField.AdditiveCharacter`, and
$`\sigma : K \to E` an embedding over $`\mathbb{Q}_p`. A continuous additive character
$`\psi : K^x \to E` is, near $`1`, the composite of the logarithm with its logarithmic derivative
$`\operatorname{addLogDeriv}(\psi) : K \to E`, a $`\mathbb{Q}_p`-linear map
({name}`TauCeti.addLogDeriv_eq_of_forall`). It is _locally $`\sigma`-analytic_ when this derivative
factors through $`\sigma`, that is, through $`\operatorname{Lie}(K^x) \otimes_{K,\sigma} E = E`:
when $`\operatorname{addLogDeriv}(\psi) = c \cdot \sigma` for some $`c \in E`, equivalently when
$`\operatorname{addLogDeriv}(\psi)(a x) = \sigma(a) \operatorname{addLogDeriv}(\psi)(x)` for all
$`a, x \in K`. These characters form the space $`\operatorname{Hom}_{\sigma}(K^x, E)`
({forward}`AlgHom.sigmaAnalyticAddHom` $`\sigma`), which contains the smooth characters, and

```
dim_E Hom_σ(Kˣ, E) = 2,
```

spanned by the valuation and by a character that is $`\sigma \circ \log` near $`1`
({forward}`AlgHom.finrank_sigmaAnalyticAddHom`). Distinct embeddings give spaces meeting exactly in
the smooth characters, and the images of the $`\operatorname{Hom}_{\sigma}(K^x, E)` in
$`\operatorname{Hom}(K^x, E) / \operatorname{Hom}_{\mathrm{sm}}(K^x, E) \cong \operatorname{Hom}_{\mathbb{Q}_p}(K, E)`
are independent, because distinct embeddings are $`E`-linearly independent. When $`E` receives all
$`d` embeddings of $`K`, these embeddings form an $`E`-basis of
$`\operatorname{Hom}_{\mathbb{Q}_p}(K, E)` and the $`\operatorname{Hom}_{\sigma}(K^x, E)` span
$`\operatorname{Hom}(K^x, E)`:

```
Hom(Kˣ, E) / Hom_sm(Kˣ, E) ≅ ⊕_σ Hom_σ(Kˣ, E) / Hom_sm(Kˣ, E).
```

For $`K = \mathbb{Q}_p` every continuous character is locally $`\sigma`-analytic, and conversely
$`\operatorname{Hom}_{\sigma}(K^x, E)` is everything only when $`d = 1`. Through
$`\psi \mapsto \delta(1 + \varepsilon \psi)`, these spaces parametrize the first-order deformations
of a locally algebraic character $`\delta` that stay locally algebraic at every embedding other than
$`\sigma`; through them extension groups of locally analytic representations of
$`\operatorname{GL}_n(K)` and deformation spaces of $`(\varphi, \Gamma)`-modules decompose over the
embeddings of $`K`. As in {module}`TauCeti.NumberTheory.LocalField.AdditiveCharacter`, analyticity
itself is not formalized: the condition on the logarithmic derivative is taken as the definition.

## Main definitions

* {forward}`AlgHom.sigmaAnalyticAddHom` $`\sigma`: the space $`\operatorname{Hom}_{\sigma}(K^x, E)`
  of locally $`\sigma`-analytic continuous additive characters.

## Main results

* {forward}`TauCeti.mem_sigmaAnalyticAddHom_iff`,
  {forward}`TauCeti.mem_sigmaAnalyticAddHom_iff_map_mul`: the two forms of the defining condition.
* {forward}`AlgHom.finrank_sigmaAnalyticAddHom`: $`\dim_E \operatorname{Hom}_{\sigma}(K^x, E) = 2`.
* {forward}`AlgHom.sigmaAnalyticAddHom_eq_top_iff`: every continuous character is locally
  $`\sigma`-analytic exactly when $`[K : \mathbb{Q}_p] = 1`.
* {forward}`TauCeti.sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom`,
  {forward}`TauCeti.sigmaAnalyticAddHom_le_sigmaAnalyticAddHom_iff`: for distinct embeddings the
  spaces meet in the smooth characters, and neither contains the other.
* {forward}`TauCeti.iSupIndep_map_addLogDeriv_sigmaAnalyticAddHom`,
  {forward}`TauCeti.iSup_sigmaAnalyticAddHom_eq_top`: the decomposition of
  $`\operatorname{Hom}(K^x, E)` modulo smooth characters over the embeddings.

## References

* Y. Ding, _p-adic Hodge parameters in the crystabelline representations of $`\operatorname{GL}_n`_,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.1.4.
-/

public section

noncomputable section

open Module TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  {E : Type*} [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E]

namespace AlgHom

/-- *Locally {lean}`σ`-analytic characters.* The space $`\operatorname{Hom}_{\sigma}(K^x, E)` of
continuous additive characters $`\psi : K^x \to E` whose logarithmic derivative factors through the
embedding $`\sigma : K \to E`, that is, is an {lean}`E`-multiple of {lean}`σ`. Near $`1` such a
character is $`c \cdot \sigma \circ \log`. -/
def sigmaAnalyticAddHom (σ : K →ₐ[ℚ_[p]] E) : Submodule E (continuousAddHom (Additive Kˣ) E E) :=
  (E ∙ σ.toLinearMap).comap (addLogDeriv p K E)

/-- $`\operatorname{Hom}_{\sigma}(K^x, E)` is the preimage under the logarithmic derivative of the
line spanned by {lean}`σ`. -/
theorem sigmaAnalyticAddHom_def (σ : K →ₐ[ℚ_[p]] E) :
    sigmaAnalyticAddHom σ = (E ∙ σ.toLinearMap).comap (addLogDeriv p K E) :=
  (rfl)

variable (σ : K →ₐ[ℚ_[p]] E)

/-- Smooth characters are locally {lean}`σ`-analytic. -/
theorem ker_addLogDeriv_le_sigmaAnalyticAddHom :
    LinearMap.ker (addLogDeriv p K E) ≤ sigmaAnalyticAddHom σ :=
  LinearMap.ker_le_comap _

/-- The logarithmic derivatives of the locally {lean}`σ`-analytic characters are exactly the
{lean}`E`-multiples of {lean}`σ`. -/
@[simp]
theorem map_addLogDeriv_sigmaAnalyticAddHom :
    (sigmaAnalyticAddHom σ).map (addLogDeriv p K E) = E ∙ σ.toLinearMap :=
  Submodule.map_comap_eq_of_surjective (addLogDeriv_surjective K E) _

/-- *$`\dim_E \operatorname{Hom}_{\sigma}(K^x, E) = 2`.* The locally {lean}`σ`-analytic characters
form a plane, spanned by the valuation and a character that is $`\sigma \circ \log` near $`1`. -/
theorem finrank_sigmaAnalyticAddHom : finrank E (sigmaAnalyticAddHom σ) = 2 := by
  have hσ : σ.toLinearMap ≠ 0 := fun h ↦ one_ne_zero (α := E) <| by
    simpa using LinearMap.congr_fun h (1 : K)
  rw [sigmaAnalyticAddHom_def, finrank_comap_addLogDeriv, finrank_span_singleton hσ]

/-- Every continuous character of $`K^x` is locally {lean}`σ`-analytic exactly when
$`K = \mathbb{Q}_p`, that is, when $`[K : \mathbb{Q}_p] = 1`. -/
theorem sigmaAnalyticAddHom_eq_top_iff : sigmaAnalyticAddHom σ = ⊤ ↔ finrank ℚ_[p] K = 1 := by
  have := finite_continuousAddHom_units p K E
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  · have h₂ := finrank_sigmaAnalyticAddHom σ
    rw [h, finrank_top, finrank_continuousAddHom_units p K E] at h₂
    omega
  · rw [finrank_sigmaAnalyticAddHom, finrank_continuousAddHom_units p K E, h]

end AlgHom

namespace TauCeti

variable {σ τ : K →ₐ[ℚ_[p]] E} {ψ : continuousAddHom (Additive Kˣ) E E}

/-- A continuous character is locally {lean}`σ`-analytic exactly when its logarithmic derivative is
an {lean}`E`-multiple of {lean}`σ`. -/
theorem mem_sigmaAnalyticAddHom_iff :
    ψ ∈ σ.sigmaAnalyticAddHom ↔ ∃ c : E, addLogDeriv p K E ψ = c • σ.toLinearMap := by
  rw [AlgHom.sigmaAnalyticAddHom_def, Submodule.mem_comap, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- A continuous character is locally {lean}`σ`-analytic exactly when its logarithmic derivative is
{lean}`σ`-semilinear,
$`\operatorname{addLogDeriv}(\psi)(a x) = \sigma(a) \operatorname{addLogDeriv}(\psi)(x)`: when it
factors through $`K \otimes_{K,\sigma} E`. -/
theorem mem_sigmaAnalyticAddHom_iff_map_mul :
    ψ ∈ σ.sigmaAnalyticAddHom ↔
      ∀ a x : K, addLogDeriv p K E ψ (a * x) = σ a * addLogDeriv p K E ψ x := by
  rw [mem_sigmaAnalyticAddHom_iff]
  refine ⟨fun ⟨c, hc⟩ a x ↦ ?_, fun h ↦ ⟨addLogDeriv p K E ψ 1, LinearMap.ext fun a ↦ ?_⟩⟩
  · simp only [hc, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul]
    ring
  · simpa [mul_comm] using h a 1

/-- For distinct embeddings $`\sigma \ne \tau`, the characters that are both locally
{lean}`σ`-analytic and locally {lean}`τ`-analytic are the smooth ones. -/
theorem sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom (h : σ ≠ τ) :
    σ.sigmaAnalyticAddHom ⊓ τ.sigmaAnalyticAddHom = LinearMap.ker (addLogDeriv p K E) := by
  rw [AlgHom.sigmaAnalyticAddHom_def, AlgHom.sigmaAnalyticAddHom_def, ← Submodule.comap_inf,
    disjoint_iff.mp ((linearIndependent_algHom_toLinearMap ℚ_[p] K E).iSupIndep_span_singleton
      |>.pairwiseDisjoint h), Submodule.comap_bot]

/-- The locally {lean}`σ`-analytic characters are locally {lean}`τ`-analytic only for
$`\sigma = \tau`: for $`\sigma \ne \tau` a character that is $`\sigma \circ \log` near $`1` is not
locally {lean}`τ`-analytic. -/
@[simp]
theorem sigmaAnalyticAddHom_le_sigmaAnalyticAddHom_iff :
    σ.sigmaAnalyticAddHom ≤ τ.sigmaAnalyticAddHom ↔ σ = τ := by
  refine ⟨fun hle ↦ by_contra fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have h₂ := σ.finrank_sigmaAnalyticAddHom
  rw [← inf_eq_left.mpr hle, sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom h,
    finrank_ker_addLogDeriv] at h₂
  omega

variable (p K E) in
/-- *Directness modulo smooth characters.* The logarithmic derivatives of the locally
$`\sigma`-analytic characters, for the different embeddings $`\sigma`, form independent subspaces of
$`\operatorname{Hom}_{\mathbb{Q}_p}(K, E) \cong \operatorname{Hom}(K^x, E) / \operatorname{Hom}_{\mathrm{sm}}(K^x, E)`.
-/
theorem iSupIndep_map_addLogDeriv_sigmaAnalyticAddHom :
    iSupIndep fun σ : K →ₐ[ℚ_[p]] E ↦ σ.sigmaAnalyticAddHom.map (addLogDeriv p K E) := by
  simp_rw [AlgHom.map_addLogDeriv_sigmaAnalyticAddHom]
  exact (linearIndependent_algHom_toLinearMap ℚ_[p] K E).iSupIndep_span_singleton

/-- *Decomposition over the embeddings.* When {lean}`E` receives all $`[K : \mathbb{Q}_p]`
embeddings of {lean}`K`, every continuous character of $`K^x` is a sum of locally $`\sigma`-analytic
characters for the various $`\sigma`. -/
theorem iSup_sigmaAnalyticAddHom_eq_top (hE : Nat.card (K →ₐ[ℚ_[p]] E) = finrank ℚ_[p] K) :
    ⨆ σ : K →ₐ[ℚ_[p]] E, σ.sigmaAnalyticAddHom = ⊤ := by
  have := Fintype.ofFinite (K →ₐ[ℚ_[p]] E)
  have hne : Nonempty (K →ₐ[ℚ_[p]] E) := Nat.card_pos_iff.mp (hE ▸ finrank_pos) |>.1
  -- The embeddings span `Hom_{ℚ_p}(K, E)`, and every `Hom_σ` contains the kernel of `addLogDeriv`.
  have htop : ⨆ σ : K →ₐ[ℚ_[p]] E, E ∙ σ.toLinearMap = ⊤ := by
    rw [← Submodule.span_range_eq_iSup]
    exact (linearIndependent_algHom_toLinearMap ℚ_[p] K E).span_eq_top_of_card_eq_finrank
      (by rw [← Nat.card_eq_fintype_card, hE, finrank_linearMap_self])
  rw [eq_top_iff, ← Submodule.comap_top (addLogDeriv p K E), ← htop]
  simp_rw [← AlgHom.map_addLogDeriv_sigmaAnalyticAddHom]
  rw [← Submodule.map_iSup, Submodule.comap_map_eq, sup_eq_left.mpr
    (hne.some.ker_addLogDeriv_le_sigmaAnalyticAddHom.trans (le_iSup _ hne.some))]

end TauCeti
