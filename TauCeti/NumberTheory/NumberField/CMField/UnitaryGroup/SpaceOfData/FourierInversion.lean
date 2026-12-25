/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.EntireTheta
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FourierInversion
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier inversion on the standard space of data

Let $`E` be a CM field with CM type $`\Phi` and Weil data $`W = (j, \alpha, \upsilon)`, and let $`n`
be a finite index set. In this file, for any finite-integral $`\delta \in E` with
$`\delta \cdot \operatorname{star}(\delta) = N` and any entire function $`F` on
$`\mathbb{C}^{\Phi \times n}` fixed by the signed translations along
$`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, the scaled function
$`N^{\#(\operatorname{InfinitePlace}(E) \times n)} \cdot F` is expanded as a finite linear
combination of translates $`T_{-y_i} G` of any nonzero
$`G \in \operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))` (giving a finite expansion of
$`F` itself when $`N \ne 0`). In
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.EntireTheta`, for any
continuous linear form $`\theta` on {name}`TauCeti.WeilData.spaceOfData` of $`W` at
$`(1 : n \to \mathbb{Z}^\times)` with values in $`\mathbb{C}` invariant under the rational vectors
of the standard space, $`\operatorname{entireTheta}(W, \theta)` intertwines
$`\varrho(\operatorname{finVec}(\alpha^{-1}(\gamma)))` with $`T_{-\gamma}` and
$`\varrho_f(\alpha^{-1} \gamma)` with $`S_{-\gamma}`, and sends {name}`TauCeti.WeilData.dataVacuum`
of $`W` at $`1` into $`\operatorname{thetaSpace}(\operatorname{thetaDatum}(W, n))`.

Combining these two results transfers Fourier inversion from functions on
$`\mathbb{C}^{\Phi \times n}` to vectors in the standard space of data
$`\operatorname{spaceOfData}(W, 1)`:

* {forward}`TauCeti.WeilData.exists_smul_dataVacuum_eq_sum_finHeisenbergOp`: for representative
  systems $`y` of
  $`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and
  $`\gamma` of $`\mathfrak{a}_0^n / \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, if
  $`\operatorname{entireThetaHom}(W, \theta)` is injective and $`\Theta_{\varphi}` is entire and
  fixed by the signed translations along $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`,
  there are $`c : Y \to \mathbb{C}` with
  $`c(i) \cdot \mathrm{vac} = \sum_j \varrho_f(\alpha^{-1} \gamma_j)(\varrho(\operatorname{finVec}(-\alpha^{-1} y_i))\, \varphi)`
  and
  $`\sum_i c(i) \cdot \varrho(\operatorname{finVec}(\alpha^{-1} y_i))\, \mathrm{vac} = N^r \cdot \varphi`,
  where $`r = \#(\operatorname{InfinitePlace}(E) \times n)`.
* {forward}`TauCeti.WeilData.exists_mem_finitePart_entireTheta_eq`: for any nonzero $`\delta : E`
  and $`\Theta_{\mathrm{vac}} \ne 0`, every entire function $`F` fixed by the signed translations
  along $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n` equals $`\Theta_{\varphi}` for some
  $`\varphi` in {name}`TauCeti.WeilData.finitePart` of $`W` at $`1`.
* {forward}`TauCeti.WeilData.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp`: existential form
  indexed by {forward_lean}`Fin (N ^ r)` producing $`y, \gamma` with
  $`\delta \cdot y i \in \mathfrak{a}_0^n`, $`\gamma j \in \mathfrak{a}_0^n`, and $`c` satisfying
  the two Fourier inversion identities.

## Provenance

Adapted from the source's Fourier inversion theorem, the source's theorem that every theta function
is an entire theta, and the source's existence theorem for Fourier coefficients in
[grh/src/Lib/Weil/Construction/FourierInversion.lean][FourierInversion] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache
2.0, Copyright 2026 Anthropic, PBC). Here $`\theta` is an arbitrary lattice-invariant continuous
linear form (with $`\Theta_{\mathrm{vac}} \ne 0` or $`\operatorname{entireThetaHom}(W, \theta)`
injective) rather than a fixed theta functional,
{forward (full := TauCeti.WeilData.exists_mem_finitePart_entireTheta_eq)}`exists_mem_finitePart_entireTheta_eq`
holds for any nonzero $`\delta : E`, and the existential inversion theorem is indexed directly by
$`\operatorname{Fin}(N^{\#(\operatorname{InfinitePlace}(E) \times n)})` without requiring
$`N \ne 0`.

## References

* D. Mumford, _Tata Lectures on Theta I_, Birkhäuser (1983).
* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[FourierInversion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FourierInversion.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- *Fourier inversion on the standard space of data*: for $`\delta \in E` finite-integral with
{lean}`δ * star δ = N`, finite systems of representatives {lean}`y` of
$`\delta^{-1} \mathfrak{a}_0^n / (\delta^{-1} \mathfrak{a}_0^n \cap \mathfrak{a}_0^n)` and {lean}`γ`
of $`\mathfrak{a}_0^n / \operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, and a lattice-invariant
form {lean}`θ` with {lean}`W.entireThetaHom θ` injective, if $`\Theta_{\varphi}` is entire and fixed
by the signed translations along $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, then there
are $`c : Y \to \mathbb{C}` with
$`c(i) \cdot \mathrm{vac} = \sum_j \varrho_f(\alpha^{-1} \gamma_j)(\varrho(\operatorname{finVec}(-\alpha^{-1} y_i))\, \varphi)`
for all $`i` and
$`\sum_i c(i) \cdot \varrho(\operatorname{finVec}(\alpha^{-1} y_i))\, \mathrm{vac} = N^{\#(\operatorname{InfinitePlace}(E) \times n)} \cdot \varphi`.
-/
theorem exists_smul_dataVacuum_eq_sum_finHeisenbergOp
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ))
    {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {φ : W.spaceOfData 1} (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • W.dataVacuum 1 =
        ∑ j : Γ, W.finHeisenbergOp 1 (W.finImage (γ j : n → E))
          (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-(y i : n → E)))) φ)) ∧
      ∑ i : Y, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i : n → E)))
          (W.dataVacuum 1) =
        ((N ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) • φ := by
  have hvac_ne : W.entireTheta θ (W.dataVacuum 1) ≠ 0 := by
    rw [← entireThetaHom_apply]
    exact (map_ne_zero_iff (W.entireThetaHom θ) hinj).2 (W.dataVacuum_ne_zero 1)
  obtain ⟨c, havg, hinv⟩ := W.exists_smul_eq_sum_semichar_smul_twistedTranslate hδ hN hy hγ
    (W.entireTheta_dataVacuum_mem_thetaSpace hθ) hvac_ne hφ_diff hφ_inv
  refine ⟨c, fun i ↦ hinj ?_, hinj ?_⟩
  · simp only [map_sum, map_smul, entireThetaHom_apply, W.entireTheta_finHeisenbergOp_finImage hθ,
      W.entireTheta_dataHeisenbergRep_finVec_finImage hθ, map_neg, neg_neg]
    simpa only [map_neg] using havg i
  · simp only [map_sum, map_smul, entireThetaHom_apply,
      W.entireTheta_dataHeisenbergRep_finVec_finImage hθ]
    simpa only [map_neg] using hinv

/-- *Every sublattice theta function comes from the finite part*: for any nonzero $`\delta : E` and
a lattice-invariant form {lean}`θ` with $`\Theta_{\mathrm{vac}} \ne 0`, every entire function
{lean}`F` on $`\mathbb{C}^{\Phi \times n}` fixed by the signed translations along
$`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n` equals
$`\operatorname{entireTheta}(W, \theta, \varphi)` for some $`\varphi` in
{name}`TauCeti.WeilData.finitePart` of $`W` at $`1`. -/
theorem exists_mem_finitePart_entireTheta_eq
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {δ : E} (hδ : δ ≠ 0)
    {F : (InfinitePlace E × n → ℂ) → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F) :
    ∃ φ ∈ W.finitePart 1, W.entireTheta θ φ = F := by
  obtain ⟨m, hm_ne, hq_adele⟩ :=
    NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles
      (algebraMap E 𝔸ᶠ[E] (star δ)⁻¹)
  rw [← map_natCast (algebraMap E 𝔸ᶠ[E]), ← map_mul] at hq_adele
  have hm_adele : algebraMap E 𝔸ᶠ[E] (m : E) ∈ integralAdeles (𝓞 E) E := by
    rw [map_natCast]
    exact natCast_mem _ m
  have hN_ne : m * m ≠ 0 := mul_ne_zero hm_ne hm_ne
  have hN : (m : E) * star (m : E) = ((m * m : ℕ) : E) := by simp
  have hF_inv' : ∀ z ∈ star (m : E) • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) F = F := by
    intro z hz
    refine hF_inv z ?_
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨((m : E) * (star δ)⁻¹) • v,
        W.smul_idealLattice_le hq_adele (Submodule.smul_mem_pointwise_smul v _ _ hv), ?_⟩
    rw [smul_smul, mul_left_comm, mul_inv_cancel₀ (star_ne_zero.2 hδ), mul_one, star_natCast]
  obtain ⟨y, γ, hy, hγ⟩ := W.exists_fin_bijective_quotient_idealLattice (n := n) hm_adele
    (pow_ne_zero _ hN_ne) hN
  obtain ⟨c, -, hinv⟩ := W.exists_smul_eq_sum_semichar_smul_twistedTranslate hm_adele hN hy hγ
    (W.entireTheta_dataVacuum_mem_thetaSpace hθ) hne hF_diff hF_inv'
  have hpow : (((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ hN_ne)
  refine ⟨(((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ)⁻¹ •
      ∑ i, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i : n → E))) (W.dataVacuum 1),
    ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    rw [W.dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
    exact Submodule.smul_mem _ _ (W.finHeisenbergOp_vacuum_mem_finitePart 1 _)
  · rw [← entireThetaHom_apply, map_smul, map_sum]
    simp only [map_smul, entireThetaHom_apply, W.entireTheta_dataHeisenbergRep_finVec_finImage hθ]
    simpa only [map_neg, inv_smul_smul₀ hpow] using congrArg
      ((((m * m) ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ)⁻¹ • ·) hinv

/-- *Existential Fourier inversion on the standard space of data*: for $`\delta \in E`
finite-integral with {lean}`δ * star δ = N` and a lattice-invariant form {lean}`θ` with
{lean}`W.entireThetaHom θ` injective, if $`\Theta_{\varphi}` is entire and fixed by the signed
translations along $`\operatorname{star}(\delta) \cdot \mathfrak{a}_0^n`, then there are families
$`y, \gamma : \operatorname{Fin}(N^r) \to n \to E` and scalars
$`c : \operatorname{Fin}(N^r) \to \mathbb{C}` (where
$`r = \#(\operatorname{InfinitePlace}(E) \times n)`) with $`\delta \cdot y i \in \mathfrak{a}_0^n`,
$`\gamma j \in \mathfrak{a}_0^n`,
$`c(i) \cdot \mathrm{vac} = \sum_j \varrho_f(\alpha^{-1} \gamma_j)(\varrho(\operatorname{finVec}(-\alpha^{-1} y_i))\, \varphi)`,
and
$`\sum_i c(i) \cdot \varrho(\operatorname{finVec}(\alpha^{-1} y_i))\, \mathrm{vac} = N^r \cdot \varphi`.
-/
theorem exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ))
    {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {φ : W.spaceOfData 1} (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ) :
    ∃ (y γ : Fin (N ^ Fintype.card (InfinitePlace E × n)) → n → E)
      (c : Fin (N ^ Fintype.card (InfinitePlace E × n)) → ℂ),
      (∀ i, δ • y i ∈ W.idealLattice n) ∧
      (∀ j, γ j ∈ W.idealLattice n) ∧
      (∀ i, c i • W.dataVacuum 1 =
        ∑ j, W.finHeisenbergOp 1 (W.finImage (γ j))
          (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-y i))) φ)) ∧
      ∑ i, c i • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y i))) (W.dataVacuum 1) =
        ((N ^ Fintype.card (InfinitePlace E × n) : ℕ) : ℂ) • φ := by
  rcases eq_or_ne (N ^ Fintype.card (InfinitePlace E × n)) 0 with hpow | hpow
  · have : IsEmpty (Fin (N ^ Fintype.card (InfinitePlace E × n))) := by
      rw [hpow]; infer_instance
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, hpow, Nat.cast_zero, zero_smul]⟩
  · obtain ⟨y, γ, hy, hγ⟩ := W.exists_fin_bijective_quotient_idealLattice (n := n) hδ hpow hN
    obtain ⟨c, havg, hinv⟩ :=
      W.exists_smul_dataVacuum_eq_sum_finHeisenbergOp hθ hinj hδ hN hy hγ hφ_diff hφ_inv
    refine ⟨fun i ↦ (y i : n → E), fun j ↦ (γ j : n → E), c, fun i ↦ ?_,
      fun j ↦ (Submodule.mem_toAddSubgroup _).mp (γ j).property, havg, hinv⟩
    rcases eq_or_ne δ 0 with rfl | hδ_ne
    · simp
    · have hyi : (y i : n → E) ∈ δ⁻¹ • (W.idealLattice n : Set (n → E)) := by
        have hmem := (Submodule.mem_toAddSubgroup _).mp (y i).property
        rwa [← SetLike.mem_coe, Submodule.coe_pointwise_smul] at hmem
      exact SetLike.mem_coe.mp ((Set.mem_inv_smul_set_iff₀ hδ_ne _ _).mp hyi)

end TauCeti.WeilData
