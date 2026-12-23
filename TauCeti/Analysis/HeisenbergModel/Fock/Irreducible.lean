/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation
import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
import scripts.DocRoles

set_option doc.verso true

/-!
# The Heisenberg representation of the Bargmann space is irreducible

Let $`\mathcal{B}` be the Bargmann space of entire functions on $`\iota \to \mathbb{C}`
({name}`TauCeti.Fock.bargmannSpace`) and $`\mathfrak{b} : \mathcal{F}(\varepsilon) \to \mathcal{B}`
the Bargmann map ({name}`TauCeti.Fock.bargmannL2`). Let $`\mathcal{H}` be the completion of the Fock
space $`\mathcal{F}(\varepsilon)` for $`\langle \cdot, \cdot \rangle`, with the embedding
$`j : \mathcal{F}(\varepsilon) \to \mathcal{H}`, its Heisenberg representation
$`\varrho_{\mathcal{H}}` ({name}`TauCeti.ReproducingModel.hilbertHeisenbergRep`) and its Weil
representation $`\omega_{\mathcal{H}}` ({name}`TauCeti.ReproducingModel.hilbertWeilRep`), and let
$`U : \mathcal{H} \simeq \mathcal{B}` be the unitary isomorphism that extends $`\mathfrak{b}`
({name}`TauCeti.Fock.bargmannUnitary`).

The Heisenberg representation $`\varrho_{\mathcal{B}}` of $`\mathcal{B}`
({name}`TauCeti.Fock.bargmannHeisenbergRep`) is the transport of $`\varrho_{\mathcal{H}}` along
$`U`, so $`\varrho_{\mathcal{B}}(y) U = U \varrho_{\mathcal{H}}(y)`
({name}`TauCeti.Fock.bargmannHeisenbergRep_bargmannUnitary`), and the Weil operators
$`\omega_{\mathcal{B}}(u)`, $`u \in U(\varepsilon)` ({name}`TauCeti.Fock.bargmannWeilRep`), satisfy
$`\omega_{\mathcal{B}}(u) U = U \omega_{\mathcal{H}}(u)`
({name}`TauCeti.Fock.bargmannWeilRep_bargmannUnitary`). The constant function $`\mathfrak{b} e = 1`
is a vacuum vector of $`\varrho_{\mathcal{B}}`:
$`\langle \mathfrak{b} e, \varrho_{\mathcal{B}}(y) (\mathfrak{b} e) \rangle = e(y)` for the Gaussian
$`e(y) = \exp(-|y|^2 / 2)` ({name}`TauCeti.Fock.inner_bargmannL2_vacuum_bargmannHeisenbergRep`).
This file shows:

* _Schur's lemma_: a bounded operator $`T` of $`\mathcal{B}` that commutes with every
  $`\varrho_{\mathcal{B}}(y)` is the scalar $`\langle \mathfrak{b} e, T (\mathfrak{b} e) \rangle`.
  So $`\varrho_{\mathcal{B}}` is irreducible, in the sense that its commutant consists of scalars.
* The Weil operator $`\omega_{\mathcal{B}}(u)` is the only bounded operator $`A` of $`\mathcal{B}`
  with $`A \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) A` for every $`y` and
  $`\langle \mathfrak{b} e, A (\mathfrak{b} e) \rangle = \det(u_{--})^{-1}`, where $`u_{--}` is the
  block of $`u` on the coordinates of sign $`-1`.

## Main results

* {forward}`TauCeti.Fock.eq_smul_one_of_commute_bargmannHeisenbergRep`: Schur's lemma on
  $`\mathcal{B}`.
* {forward}`TauCeti.Fock.eq_bargmannWeilRep_iff`: $`\omega_{\mathcal{B}}(u)` is the only bounded
  operator $`A` of $`\mathcal{B}` with
  $`A \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) A` for every $`y` and
  $`\langle \mathfrak{b} e, A (\mathfrak{b} e) \rangle = \det(u_{--})^{-1}`.

## References

* The Bargmann space, the map $`\mathfrak{b}` and the operators $`\varrho_{\mathcal{B}}` and
  $`\omega_{\mathcal{B}}` are those of the modules
  {module}`TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace` and
  {module}`TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation`; the completion
  $`\mathcal{H}`, its representations and Schur's lemma on $`\mathcal{H}` are those of
  {module}`TauCeti.Analysis.HeisenbergModel.CompletionRepresentation`, and the uniqueness of the
  Weil operators of a representation with a vacuum vector is that of
  {module}`TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`.
-/

public noncomputable section

open scoped InnerProductSpace

namespace TauCeti.Fock

open ReproducingModel HeisenbergDatum.Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Schur's lemma -/

/-- *Schur's lemma on the Bargmann space*: a bounded operator {lean}`T` of $`\mathcal{B}` that
commutes with every Heisenberg operator $`\varrho_{\mathcal{B}}(y)` is the scalar
$`\langle \mathfrak{b} e, T (\mathfrak{b} e) \rangle`, where $`\mathfrak{b} e` is the constant
function $`1`. -/
theorem eq_smul_one_of_commute_bargmannHeisenbergRep (T : bargmannSpace ι →L[ℂ] bargmannSpace ι)
    (hT : ∀ y, Commute T (bargmannHeisenbergRep ε y)) :
    T = ⟪bargmannL2 ε (vacuum : FockSpace ε), T (bargmannL2 ε vacuum)⟫_ℂ • 1 := by
  -- `U⁻¹ T U` commutes with every `ϱ_ℋ(y)`, so it is a scalar by Schur's lemma on `ℋ`.
  have h := eq_smul_one_of_commute_hilbertHeisenbergRep
    ((bargmannUnitary ε).symm.conjStarAlgEquiv T) fun y ↦ by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have hTy := congr($((hT y).eq) (bargmannUnitary ε f))
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        bargmannHeisenbergRep_bargmannUnitary] at hTy
      simp [ContinuousLinearMap.mul_def, hTy]
  -- So `T (U f) = U (U⁻¹ T U f) = c • U f`, with `c = ⟪j e, U⁻¹ T U (j e)⟫ = ⟪𝔟 e, T (𝔟 e)⟫`.
  refine ContinuousLinearMap.ext fun g ↦ ?_
  obtain ⟨f, rfl⟩ := (bargmannUnitary ε).surjective g
  have hf := congr(bargmannUnitary ε ($h f))
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_eq_flip,
    bargmannUnitary_toHilbertCompletion] at hf
  simpa using hf

/-! ### Uniqueness of the Weil operators -/

/-- *Uniqueness of the Weil operators of the Bargmann space*: a bounded operator {lean}`A` of
$`\mathcal{B}` is the Weil operator $`\omega_{\mathcal{B}}(u)` if and only if
$`A \varrho_{\mathcal{B}}(y) = \varrho_{\mathcal{B}}(u \cdot y) A` for every $`y` and
$`\langle \mathfrak{b} e, A (\mathfrak{b} e) \rangle = \det(u_{--})^{-1}`, where $`\mathfrak{b} e`
is the constant function $`1` and $`u_{--}` is the block of {lean}`u` on the coordinates of sign
$`-1`. -/
theorem eq_bargmannWeilRep_iff {u : unitaryGroup ε} {A : bargmannSpace ι →L[ℂ] bargmannSpace ι} :
    A = bargmannWeilRep ε u ↔
      (∀ y f, A (bargmannHeisenbergRep ε y f) = bargmannHeisenbergRep ε (u • y) (A f)) ∧
        ⟪bargmannL2 ε (vacuum : FockSpace ε), A (bargmannL2 ε vacuum)⟫_ℂ =
          (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  -- `𝔟 e` is a vacuum vector of `ϱ_ℬ` and its commutant consists of scalars, so this is the
  -- uniqueness of the Weil operators of a representation with a vacuum vector.
  have hξ := inner_bargmannL2_vacuum_bargmannHeisenbergRep (ε := ε)
  have hϱ (T : bargmannSpace ι →L[ℂ] bargmannSpace ι)
      (hT : ∀ y, Commute T (bargmannHeisenbergRep ε y)) : ∃ c : ℂ, T = c • 1 :=
    ⟨_, eq_smul_one_of_commute_bargmannHeisenbergRep T hT⟩
  -- The unitary isomorphism `ℋ ≃ ℬ` of the vacuum vector `𝔟 e` is `U`.
  have hV : (bargmannHeisenbergRep ε).vacuumEquiv (measure ι) hξ hϱ = bargmannUnitary ε := by
    have h := (bargmannHeisenbergRep ε).eq_vacuumIsometry_of_intertwines hξ
      (μ := measure ι) (T := (bargmannUnitary ε : _ →L[ℂ] bargmannSpace ι)) (by simp) (by simp)
    exact LinearIsometryEquiv.ext fun f ↦ by simpa using congr($h f).symm
  -- `ω_ℬ(u) = U ω_ℋ(u) U⁻¹`.
  have hω : (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) =
      (bargmannUnitary ε).conjStarAlgEquiv
        (hilbertWeilRep (multiplier ε) cocycle_multiplier u) := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    obtain ⟨f, rfl⟩ := (bargmannUnitary ε).surjective g
    simp
  rw [hω, ← hV, eq_conjStarAlgEquiv_hilbertWeilRep_iff]
  simp [multiplier_apply]

end TauCeti.Fock
