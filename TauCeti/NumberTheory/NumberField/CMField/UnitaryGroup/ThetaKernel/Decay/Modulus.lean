/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
import TauCeti.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rapid decay of theta kernels of a pair for data modulo an ideal

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, containing a primitive fourth and
a primitive seventh root of unity, $`S`, $`T` hermitian spaces with adelic frames of signs $`s` on
$`n` and $`s'` on $`n'`, $`a`, $`b` automorphic characters of $`U(1)` and $`\theta_{a,b}` the theta
kernel ({name}`TauCeti.WeilData.pairTheta`) of a bounded form $`\theta` invariant under the rational
vectors of $`\operatorname{Hom}(S, T)`, for instance a theta functional of
$`\operatorname{Hom}(S, T)`.

Let $`\mathfrak{m} \ne \mathcal{O}_E` be a conjugation-free modulus,
$`R_{\mathfrak{m}} = \hat{O} / \mathfrak{m} \hat{O}` its residues and $`\Psi` a function on
$`n' \times n` matrices over $`R_{\mathfrak{m}}`. If $`\Psi` is supported on matrices with a left
inverse, the theta kernel of the datum
$`v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac})` modulo $`\mathfrak{m}`
({name}`TauCeti.WeilData.modDatum`) decays rapidly in $`g`:
$`|\theta_{a,b}(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); g, h)| \operatorname{ht}(g)^N \le C M_M(v) \operatorname{ht}(h)^B`.
If $`\Psi` is supported on matrices whose transpose has a left inverse, it decays rapidly in $`h`
instead.

At a place $`w` dividing $`\mathfrak{m}`, the components at $`w` of a matrix $`y` at which the lift
of $`\Psi` does not vanish have a left inverse over $`E_w`
({name}`TauCeti.exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero`). So the decay of
theta kernels under support conditions applies to the evaluation $`\mathbb{A}_f \to E_w`.

## Main results

* {forward}`TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le`: rapid decay in $`g`
  for $`\Psi` supported on left invertible matrices.
* {forward}`TauCeti.WeilData.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose`: rapid
  decay in $`h` for $`\Psi` supported on matrices whose transpose is left invertible.

## Attribution

Ported from the source's decay lemma for the paired theta kernel of a datum modulo $`\mathfrak{m}`
and its variant for matrices with a right inverse in
[src/Lib/Weil/DualPair/KernelDecay.lean][KernelDecay] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the residues are taken in
$`\mathcal{O}_E / \mathfrak{m}` and $`\theta` is the theta functional of
$`\operatorname{Hom}(S, T)`; here the residues are taken in $`\hat{O} / \mathfrak{m} \hat{O}` and
$`\theta` is any bounded form invariant under the rational vectors.

[KernelDecay]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {𝔪 : Modulus E}

/-- *Rapid decay in $`g` for data modulo {lean}`𝔪` on left invertible matrices.* Let {lean}`θ` be a
bounded form invariant under the rational vectors of $`\operatorname{Hom}(S, T)`,
$`\mathfrak{m} \ne \mathcal{O}_E` a conjugation-free modulus and {lean}`Ψ` a function on
$`n' \times n` matrices over $`R_{\mathfrak{m}} = \hat{O} / \mathfrak{m} \hat{O}` such that
$`\Psi(y) \ne 0` only if $`y` has a left inverse. For every {lean}`N` there are $`B`, $`M`, $`C`
with
$`|\theta_{a,b}(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); g, h)| \operatorname{ht}_S(g)^N \le C M_M(v) \operatorname{ht}_T(h)^B`
for all $`g`, $`h` and all Fock vectors $`v` of finite moment $`M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖ * S.height g ^ N ≤
        C * (Fock.moment M v).toReal * T.height h ^ B := by
  -- Evaluate at a place `w` of `𝔪`: the lift of `Ψ` is supported on vectors whose components at
  -- `w` have a left inverse.
  obtain ⟨w, hw⟩ := h𝔪_ne
  obtain ⟨B, M, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_injective h₄ h₇ a b
    hθ (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)
    (fun _ ↦ exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero (Finset.mem_coe.2 hw)
      (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ)
    (W.dataVacuum_mem_finitePart _) N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

/-- *Rapid decay in $`h` for data modulo {lean}`𝔪` on matrices with left invertible transpose.* Let
{lean}`θ` be a bounded form invariant under the rational vectors of $`\operatorname{Hom}(S, T)`,
$`\mathfrak{m} \ne \mathcal{O}_E` a conjugation-free modulus and {lean}`Ψ` a function on
$`n' \times n` matrices over $`R_{\mathfrak{m}} = \hat{O} / \mathfrak{m} \hat{O}` such that
$`\Psi(y) \ne 0` only if $`y^T` has a left inverse. For every {lean}`N` there are $`B`, $`M`, $`C`
with
$`|\theta_{a,b}(v \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); g, h)| \operatorname{ht}_T(h)^N \le C M_M(v) \operatorname{ht}_S(g)^B`
for all $`g`, $`h` and all Fock vectors $`v` of finite moment $`M_M(v)`. -/
theorem exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose
    (hθ : ReproducingModel.IsLatticeInvariant (S.hom T).rationalVectors θ)
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * (of (Function.curry y))ᵀ = 1) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖ * T.height h ^ N ≤
        C * (Fock.moment M v).toReal * S.height g ^ B := by
  -- As for left invertible matrices, applied to `r ↦ Ψ(r ∘ swap)` at the transpose `y ∘ swap`.
  obtain ⟨w, hw⟩ := h𝔪_ne
  have hΨ_swap (r : n × n' → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)
      (hr : Ψ (r ∘ Prod.swap) ≠ 0) :
      ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
        L * of (Function.curry r) = 1 := by
    obtain ⟨L, hL⟩ := hΨ _ hr
    exact ⟨L, by rwa [transpose_of_curry_comp_swap] at hL⟩
  have h_onto : ∀ y : n' × n → 𝔸ᶠ[E],
      integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ y ≠ 0 →
        ∃ L : Matrix n' n (w.adicCompletion E),
          L * ((of (Function.curry y)).map (proj E w))ᵀ = 1 := fun y hy ↦ by
    rw [← integralBoxResidueLift_comp_equiv (Equiv.prodComm n n')] at hy
    simp only [Equiv.prodComm_symm, Equiv.coe_prodComm] at hy
    obtain ⟨L, hL⟩ := exists_mul_map_proj_eq_one_of_integralBoxResidueLift_ne_zero
      (Finset.mem_coe.2 hw) (Ideal.dvd_iff_le.1 ((Modulus.mem_support_iff 𝔪 w).1 hw)) hΨ_swap hy
    exact ⟨L, by rwa [← transpose_map, ← transpose_of_curry_comp_swap y, transpose_transpose]⟩
  obtain ⟨B, M, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_onto h₄ h₇ a b
    hθ (proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
    h𝔪.indicatorOne_support_mul_star_eq_zero
    (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ) h_onto
    (W.dataVacuum_mem_finitePart _) N
  refine ⟨B, M, C, fun v g h hv ↦ ?_⟩
  rw [modDatum_eq_realIntegrated]
  exact h_decay v g h hv

end WeilData

end TauCeti
