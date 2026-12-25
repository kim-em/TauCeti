/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.Old.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois conjugates of newforms

Let $`\sigma` be an automorphism of $`\mathbb{C}`, continuous or not. Every cusp form $`f` on
$`\Gamma_1(N)` has a conjugate: a cusp form on $`\Gamma_1(N)` whose diamond translates have the
$`q`-expansions of those of $`f` with $`\sigma` applied to every coefficient
({name}`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`). This file shows that the conjugate of a
newform is again a newform, of the same level and weight, with nebentypus $`\sigma \circ \chi`
(Diamond–Shurman, §6.5).

The conjugate of $`f \in S_k(N, \chi)` lies in $`S_k(N, \sigma \circ \chi)`, since $`\sigma` carries
the identity $`\langle d\rangle f = \chi(d) f` of $`q`-expansions to
$`\langle d\rangle g = \sigma(\chi(d)) g`. At every prime $`p`, the relation $`T_p f = c f` is
equivalent to a recurrence among the coefficients of $`f` whose only constants are $`\chi(p)` and
$`p^{k-1}`, so $`T_p g = \sigma(c) g` follows from it by applying $`\sigma`.

For a newform $`f` the conjugate $`g` is therefore a good Hecke eigenvector of
$`S_k(N, \sigma \circ \chi)` with $`a_1(g) = 1` and good eigenvalues $`\sigma(\lambda_p(f))`. Some
newform $`h` of a level $`M \mid N`, with nebentypus inducing $`\sigma \circ \chi`, has these good
eigenvalues
({name (full := HeckeRing.GL2.Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul)}`Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul`).
Conjugating $`h` back by $`\sigma^{-1}` and applying the same theorem at level $`M` produces a
newform of a level $`M' \mid M` with the good eigenvalues of $`f` and a nebentypus inducing $`\chi`,
so $`M' = N` by the divisor-level rigidity
{name (full := HeckeRing.GL2.Newform.level_eq_of_dvd_of_forall_prime_eigenvalue_eq)}`Newform.level_eq_of_dvd_of_forall_prime_eigenvalue_eq`,
hence $`M = N`. Finally $`g` is a good eigenvector of $`S_k(N, \chi_h)` with the eigenvalues of
$`h`, so $`g = a_1(g) \cdot h = h`
({name (full := HeckeRing.GL2.Newform.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul)}`Newform.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul`),
and every coefficient of $`h`, at the primes dividing the level included, is the conjugate of that
of $`f`.

Galois conjugation commutes with primitive twisting: if $`g` is the conjugate of $`f`, the primitive
twist of $`g` by $`\sigma \circ \psi` is the conjugate of the primitive twist of $`f` by $`\psi`.
Both are newforms with the same nebentypus, read at a common level, and the same eigenvalues at the
good primes, so they are equal by the uniqueness of primitive twists.

Forgetting the nebentypus, every automorphism of ℂ thus carries the positive-index Fourier
coefficients of a newform to those of a newform of the same level and weight; this weaker form is
also proved directly through the oldspace. For embeddings of its coefficient field into ℂ,
{forward}`HeckeRing.GL2.Newforms.Embedding.Realization` gives the unique such newform and the
induced nebentypus.

## Main results

* {forward}`HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`: the conjugate of a newform is
  a newform of the same level with nebentypus $`\sigma \circ \chi`.
* {forward}`HeckeRing.GL2.Newform.exists_newform_qExpansion_coeff_eq_map`: the positive-index
  coefficients of a newform, conjugated, are those of a newform of the same level and weight.
* {forward}`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_ringHomComp`: Galois conjugation
  commutes with primitive twisting.

## Provenance

The character-space argument, the oldspace argument and the Hecke recurrence follow David Kurniadi
Angdinata in [LeanBridge](https://github.com/CBirkbeck/LeanBridge), Apache-2.0, commit
[ac7c63720660][LeanBridge-ac7c637], in the files [GaloisAction/Gamma1.lean][Gamma1] and
[Newform/GaloisConjugateExists.lean][GaloisConjugateExists] under
LeanBridge/ForMathlib/NumberTheory/ModularForms.
Xiangmiao Yin adapted these proofs to the native newspace and coefficient-field API. We use the
diamond-compatible conjugation theorem on cusp forms at level Γ₁(N) from [David Roe’s
formalization](https://github.com/TauCetiProject/TauCeti/commit/65971fdc). For realization and
uniqueness, see also LeanBridge's [Newform/GaloisActionOnNewforms.lean][GaloisActionOnNewforms] and
[Newform/Embedding.lean][Embedding].

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §6.5.
* P. Deligne and J.-P. Serre, [_Formes modulaires de poids 1_](https://doi.org/10.24033/asens.1277),
  §2.7.

[LeanBridge-ac7c637]: https://github.com/CBirkbeck/LeanBridge/tree/ac7c63720660d7eb627d0436dbf087afd2a1bf5a
[Gamma1]: https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/GaloisAction/Gamma1.lean
[GaloisConjugateExists]: https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/GaloisConjugateExists.lean
[GaloisActionOnNewforms]: https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/GaloisActionOnNewforms.lean
[Embedding]: https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/Embedding.lean
-/

public section

open UpperHalfPlane TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Applying a complex automorphism to the Fourier coefficients of a newform yields a newform
of the same level and weight. -/
theorem exists_newform_qExpansion_coeff_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  obtain ⟨F, hd⟩ := f.toCuspForm.exists_qExpansion_diamondOpCusp_eq_map σ
  have hQ := qExpansion_eq_map_of_diamondOpCusp_eq_map hd
  have hχ := mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map (σ : ℂ →+* ℂ) f.mem_charSpace hd
  have hold : F ∉ cuspFormsOld N k := by
    intro hF
    obtain ⟨x, hx, hQx⟩ := exists_mem_cuspFormsOld_qExpansion_eq_map σ.symm hF
    have hcancel : qExpansion 1 x = qExpansion 1 f.toCuspForm := by
      rw [hQx, hQ, ← RingHom.comp_apply, ← PowerSeries.map_comp, RingEquiv.symm_comp]
      exact congrFun PowerSeries.map_id _
    have hxf := CuspForm.qExpansion_injective one_pos h1 hcancel
    exact f.ne_zero <| Submodule.disjoint_def.mp (disjoint_cuspFormsOld_cuspFormsNew N k) _
      (hxf ▸ hx) f.isNew
  let g := EigenformAwayFromLevel.ofForallPrime hχ
    (fun h ↦ hold (h ▸ Submodule.zero_mem _)) fun p hp _ ↦
      ⟨_, Subtype.ext <| (coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0
        k _ hp ⟨F, hχ⟩).trans <|
          (heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map f.mem_charSpace hQ hp _).mpr
            (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp)⟩
  have hg : g.toCuspForm = F := EigenformAwayFromLevel.ofForallPrime_toCuspForm _ _ _
  have hnew : g.toCuspForm ∈ cuspFormsNew N k :=
    g.conductor_eq_self_iff_mem_cuspFormsNew.mp <| by
      by_contra h
      exact hold (hg ▸ g.conductor_ne_self_iff_mem_cuspFormsOld.mp h)
  have hF₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1 := by simp [hg, hQ, f.isNorm]
  let G : Newform N k := ⟨g, hnew, hF₁⟩
  have hGF : G.toCuspForm = F := hg
  exact ⟨G, fun n ↦ by simp [hGF, hQ]⟩

/-- The conjugate $`G` of a newform {lean}`f` by {name}`σ` lies in $`S_k(N, \sigma \circ \chi)`, has
the $`q`-expansion of {lean}`f` with {name}`σ` applied to every coefficient, and is a good Hecke
eigenvector with the conjugated good eigenvalues of {lean}`f`. These good eigenvalues are those of a
newform of a level $`M \mid N` whose nebentypus induces $`\sigma \circ \chi`. -/
private theorem exists_conj_and_newform_eigenvalue_eq (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ G ∈ cuspFormCharSpace k ((Units.map σ.toMonoidHom).comp f.χ),
      qExpansion 1 G = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
        heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G = σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) • G) ∧
      ∃ (M : ℕ) (_ : NeZero M) (hM : M ∣ N) (h : Newform M k),
        h.χ.comp (ZMod.unitsMap hM) = (Units.map σ.toMonoidHom).comp f.χ ∧
        ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
          h.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM) =
            σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) := by
  obtain ⟨G, hGχ, hG⟩ := exists_mem_cuspFormCharSpace_qExpansion_eq_map f.mem_charSpace σ
  have hG₁ : (qExpansion 1 G).coeff 1 = 1 := by simp [hG]
  have hG0 : G ≠ 0 := fun h ↦ by simp [h, qExpansion_zero] at hG₁
  have hGeig (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) :
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G = σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) • G :=
    (heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map f.mem_charSpace hG hp _).mpr
      (f.heckeTCuspNat_eq_eigenvalue_smul hp hpN)
  exact ⟨G, hGχ, hG, hGeig,
    exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul hGχ hG0
      hGeig⟩

/-- *The Galois conjugate of a newform is a newform* (Diamond–Shurman, §6.5). For a newform
{lean}`f` of level {lean}`N`, weight {lean}`k` and nebentypus $`\chi`, and an automorphism {name}`σ`
of $`\mathbb{C}`, there is a newform $`g` of the same level and weight with nebentypus
$`\sigma \circ \chi` whose $`q`-expansion is that of {lean}`f` with {name}`σ` applied to every
coefficient. -/
theorem exists_χ_eq_and_qExpansion_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, g.χ = (Units.map σ.toMonoidHom).comp f.χ ∧
      qExpansion 1 g.toCuspForm = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) := by
  -- the conjugate `G` of `f` shares its good eigensystem with a newform `h` of level `M ∣ N`
  obtain ⟨G, hGχ, hG, hGeig, M, _, hMN, h, hhχ, hh⟩ := exists_conj_and_newform_eigenvalue_eq f σ
  -- conjugating `h` back by `σ⁻¹` gives a newform `h'` of level `M' ∣ M` with the eigenvalues of
  -- `f`
  obtain ⟨-, -, -, -, M', _, hM'M, h', hh'χ, hh'⟩ := exists_conj_and_newform_eigenvalue_eq h σ.symm
  -- the newform `h'` of level `M' ∣ N` shares the nebentypus and good eigensystem of `f`
  have hM'N : M' ∣ N := hM'M.trans hMN
  have hχ' : h'.χ.comp (ZMod.unitsMap hM'N) = f.χ := by
    ext u
    have hu : (h.χ (ZMod.unitsMap hMN u) : ℂ) = σ (f.χ u) := by simpa using congr(($hhχ u : ℂ))
    simpa [← ZMod.unitsMap_comp hM'M hMN, hu] using congr(($hh'χ (ZMod.unitsMap hMN u) : ℂ))
  have hM' : M' = N := f.level_eq_of_dvd_of_forall_prime_eigenvalue_eq h'.toEigenformAwayFromLevel
    (ne_of_eq_of_ne h'.isNorm one_ne_zero) hM'N hχ' fun p hp hpN ↦ by
      rw [hh' p hp (hpN.coprime_dvd_right hMN), hh p hp hpN, RingEquiv.symm_apply_apply]
  obtain rfl : M = N := Nat.dvd_antisymm hMN (hM' ▸ hM'M)
  -- at level `N`, the conjugate `G` is the multiple `a₁(G) • h = h` of `h`
  rw [ZMod.unitsMap_self, MonoidHom.comp_id] at hhχ
  have hGh := h.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul (hhχ ▸ hGχ)
    fun p hp hpN ↦ by rw [hh p hp hpN, hGeig p hp hpN]
  have hG₁ : (qExpansion 1 G).coeff 1 = 1 := by simp [hG]
  rw [hG₁, one_smul] at hGh
  exact ⟨h, hhχ, by rw [← hGh, hG]⟩

/-- *Galois conjugation commutes with primitive twisting.* Let {name}`σ` be an automorphism of
$`\mathbb{C}` and {lean}`g` a newform whose coefficients are the conjugates by {name}`σ` of those of
{lean}`f`. Then the coefficients of the primitive twist of {lean}`g` by $`\sigma \circ \psi` are the
conjugates by {name}`σ` of those of the primitive twist of {lean}`f` by {lean}`ψ`. -/
theorem qExpansion_coeff_primitiveTwist_ringHomComp {M : ℕ} [NeZero M] {R : ℕ} [NeZero R]
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (σ : ℂ ≃+* ℂ) (g : Newform R k)
    (hg : ∀ n : ℕ+,
      (qExpansion 1 g.toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n))
    (n : ℕ) :
    (qExpansion 1 (g.primitiveTwist (ψ.ringHomComp σ)).toCuspForm).coeff n =
      σ ((qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff n) := by
  obtain ⟨G, hGχ, hG⟩ := (f.primitiveTwist ψ).exists_χ_eq_and_qExpansion_eq_map σ
  obtain ⟨F, hFχ, hF⟩ := f.exists_χ_eq_and_qExpansion_eq_map σ
  -- compare at the level `L = P R N M`, with `P` the level of the primitive twist of `f`
  set P := f.primitiveTwistLevel ψ
  have hPL : P ∣ P * R * N * M := Dvd.intro (R * N * M) (by ring)
  have hRL : R ∣ P * R * N * M := Dvd.intro (P * N * M) (by ring)
  have hNL : N ∣ P * R * N * M := Dvd.intro (P * R * M) (by ring)
  have hML : M ∣ P * R * N * M := Dvd.intro_left _ rfl
  -- the nebentypus of `g` is that of `F = f^σ`, namely `σ ∘ χ_f`
  have hgF : g.χ.comp (ZMod.unitsMap hRL) = F.χ.comp (ZMod.unitsMap hNL) :=
    χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq g F hRL hNL (S := ∅) fun n _ _ ↦ by
      rw [hg n, hF, PowerSeries.coeff_map, RingHom.coe_coe]
  have hχ : G.χ.comp (ZMod.unitsMap hPL) = g.χ.comp (ZMod.unitsMap hRL) *
      ((ψ.ringHomComp σ).toUnitHom.comp (ZMod.unitsMap hML)) ^ 2 := by
    rw [hGχ, MonoidHom.comp_assoc, primitiveTwist_χ_comp_unitsMap f ψ hPL hNL hML, hgF, hFχ]
    ext u
    simp
  have hprime (p : ℕ) (hp : p.Prime) (hpL : p.Coprime (P * R * N * M)) :
      (qExpansion 1 G.toCuspForm).coeff p =
        ψ.ringHomComp σ p * (qExpansion 1 g.toCuspForm).coeff p := by
    rw [hG, PowerSeries.coeff_map, qExpansion_coeff_primitiveTwist f ψ hp
      (hpL.coprime_dvd_right hNL) (hpL.coprime_dvd_right hML)]
    have := hg ⟨p, hp.pos⟩
    simp only [PNat.mk_coe] at this
    simp [this]
  obtain ⟨-, hcoe⟩ := g.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    (ψ.ringHomComp σ) G hPL hRL hML hχ (S := ∅) fun p hp hpL _ ↦ hprime p hp hpL
  rw [← hcoe, hG, PowerSeries.coeff_map, RingHom.coe_coe]

end HeckeRing.GL2.Newform
