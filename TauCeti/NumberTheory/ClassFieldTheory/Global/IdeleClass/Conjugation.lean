/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation equivariance of the global Artin map on finite ideles

Let $`K` be a number field, $`\sigma : K \simeq_{+*} K` a ring automorphism of $`K`, and
$`\rho : \operatorname{AlgebraicClosure}(K) \simeq_{+*} \operatorname{AlgebraicClosure}(K)` a ring
automorphism extending $`\sigma`. Conjugation $`g \mapsto \rho \circ g \circ \rho^{-1}`
({name}`RingEquiv.algAutCongr` applied to σ, ρ and hρ) is a continuous group automorphism of
{name}`Field.absoluteGaloisGroup` of $`K` ({name}`RingEquiv.algAutCongrContinuousMulEquiv` applied
to σ, ρ and hρ), hence induces a continuous automorphism (its
{name}`ContinuousMulEquiv.topologicalAbelianizationCongr`) of $`G_K^{\mathrm{ab}}` =
{name}`Field.absoluteGaloisGroupAbelianization` of $`K`. Meanwhile $`\sigma` transports the finite
adeles via {name}`TauCeti.GlobalNumberFields.finiteAdeleEquiv` applied to K, K and σ, acting on the
finite ideles by {name}`Units.map`.

This file proves that the global Artin map on finite ideles $`\operatorname{Art}_K` =
{name}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap` of $`K` is equivariant for these two actions
({forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv)}`finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`):

```
Art_K(σ(a)) = (Art_K(a))^ρ   for every finite idele a ∈ 𝔸_{K,f}^×.
```

In particular, for a CM field $`E` and any ring automorphism $`c` of
$`\operatorname{AlgebraicClosure}(E)` extending $`\operatorname{complexConj}(E)`,
$`\operatorname{Art}_E(\operatorname{star}(a)) = (\operatorname{Art}_E(a))^c`
({forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star)}`finiteIdeleArtinMap_star`),
so if $`g \in G_E` represents $`\operatorname{Art}_E(a)`, then $`g^c` represents
$`\operatorname{Art}_E(\operatorname{star}(a))`
({forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq)}`finiteIdeleArtinMap_star_of_mk_eq`).

## Proof

By
{name (full := TauCeti.ClassFieldTheory.eq_of_forall_decompositionRestrict_eq)}`eq_of_forall_decompositionRestrict_eq`
it suffices to check that both sides have the same restriction to every finite abelian Galois
extension $`L/K`. Pulling $`L` back along $`\rho^{-1}` gives a finite abelian Galois extension
$`L_0/K` with a compatible isomorphism $`eL : L_0 \simeq_{+*} L`. Both sides yield continuous
homomorphisms from $`\mathbb{A}_{K,f}^\times` to $`\operatorname{Gal}(L/K)^{ab}` killing
$`K_+^\times` (since $`\sigma` preserves total positivity) and agreeing on every uniformizer at
every finite place $`v` unramified in $`L_0` whose $`\sigma`-image is unramified in $`L`: on such
uniformizers $`\operatorname{Art}_K` restricts to the inverse of arithmetic Frobenius, and
{name}`RingEquiv.isArithFrobAt_algAutCongr` transports Frobenius along $`(\sigma, eL)`. Applying
{name}`NumberField.eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer` to the kernel of
their quotient closes the layer.

## Main results

* {forward}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`: equivariance of
  $`\operatorname{finiteIdeleArtinMap}(K)` under any ring automorphism of $`K`.
* {forward}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq`:
  representative form of equivariance.
* {forward}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star` and
  {forward}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq`: specialization to complex
  conjugation on a CM field.

## Provenance

The CM specialization
{forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star)}`finiteIdeleArtinMap_star` and
{forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq)}`finiteIdeleArtinMap_star_of_mk_eq`
adapts the source's theorem [New.artinMap\_star][CMSplittingCharacters-781] in
[grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean][CMSplittingCharacters] of grh-lean
({url}`https://github.com/lsernau/grh-lean`, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). The general-$`\sigma` equivariance theorem
({forward (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv)}`finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`)
goes further than that source.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §5.
* J. Tate, _Global class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VII, §5.

[CMSplittingCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean
[CMSplittingCharacters-781]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean#L781
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace NumberField.IsCMField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

/-! # Equivariance of {name}`finiteIdeleArtinMap` under field automorphisms -/

section Equivariance

variable {K : Type} [Field K] [NumberField K]

/-- At a finite place {lean}`v` unramified in {lean}`L₀` whose {lean}`σ`-image is unramified in
{lean}`L`, the two restrictions of the Artin map agree on every uniformizer {lean}`π` concentrated
at {lean}`v`. -/
private theorem decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion_equiv
    (σ : K ≃+* K) (L₀ L : Type) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [NumberField L₀] [NumberField L] [FiniteDimensional K L₀] [FiniteDimensional K L]
    [Normal K L₀] [Normal K L]
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (v : HeightOneSpectrum (𝓞 K))
    (hv₀ : ∀ Q₀ : {Q₀ : HeightOneSpectrum (𝓞 L₀) // Q₀.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) Q₀.val.asIdeal)
    (hw₁ : ∀ Q : {Q : HeightOneSpectrum (𝓞 L) //
        Q.asIdeal.LiesOver (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v).asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) Q.val.asIdeal)
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    decompositionRestrict K K L
        (finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom
          (unitsOfAdicCompletion K v π))) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr
        (decompositionRestrict K K L₀ (finiteIdeleArtinMap K (unitsOfAdicCompletion K v π))) := by
  have : IsGalois K L₀ := {}; have : IsGalois K L := {}
  set w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v
  have := v.isMaximal
  obtain ⟨Q₀, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L₀)))
  let w₀ : HeightOneSpectrum (𝓞 L₀) :=
    ⟨Q₀, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) w₀.asIdeal := hv₀ ⟨w₀, inferInstance⟩
  obtain ⟨τ₀, hτ₀⟩ := NumberField.exists_isArithFrobAt K w₀.asIdeal w₀.ne_bot
  let Q : Ideal (𝓞 L) :=
    Q₀.comap ((NumberField.RingOfIntegers.mapRingEquiv eL).symm : 𝓞 L →+* 𝓞 L₀)
  have hQ_over : Q.LiesOver w.asIdeal :=
    ⟨by rw [RingEquiv.under_comap_mapRingEquiv_symm σ eL heL, ← Ideal.over_def Q₀ v.asIdeal,
      ← asIdeal_equivOfRingEquiv]⟩
  let wL : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) wL.asIdeal := hw₁ ⟨wL, hQ_over⟩
  have hτ : IsArithFrobAt (𝓞 K) (RingEquiv.algAutCongr σ eL heL τ₀) wL.asIdeal :=
    RingEquiv.isArithFrobAt_algAutCongr σ eL heL hτ₀
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hπw : IsUniformizer (w.adicCompletion K)
      (Units.map (adicCompletionCongr v w σ (σ.valuation_equivOfRingEquiv v)).toMonoidHom π) :=
    (isUniformizer_unitsMap_adicCompletionCongr_iff v w σ (σ.valuation_equivOfRingEquiv v)).mpr hπ
  rw [unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion σ (σ.valuation_equivOfRingEquiv v),
    decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
    decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
    localArtinAt_eq_of_isArithFrobAt w wL hτ, localArtinAt_eq_of_isArithFrobAt v w₀ hτ₀,
    (isUniformizer_def _).mp hπw, (isUniformizer_def π).mp hπ]
  simp [Group.abelianizationCongr_of]

/-- Layerwise conjugation equivariance of {name}`finiteIdeleArtinMap` for two finite normal
extensions $`L_0, L` related by a compatible ring equivalence {lean}`eL : L₀ ≃+* L`. -/
private theorem decompositionRestrict_finiteIdeleArtinMap_unitsMap_eq
    (σ : K ≃+* K) (L₀ L : Type) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [FiniteDimensional K L₀] [FiniteDimensional K L] [Normal K L₀] [Normal K L]
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    decompositionRestrict K K L
        (finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a)) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr
        (decompositionRestrict K K L₀ (finiteIdeleArtinMap K a)) := by
  classical
  have : NumberField L₀ := .of_module_finite K L₀; have : NumberField L := .of_module_finite K L
  have : IsGalois K L₀ := {}; have : IsGalois K L := {}
  let φ₁ := ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)).comp
    (Units.map (finiteAdeleEquiv K K σ).toMonoidHom)
  let φ₂ := (RingEquiv.algAutCongr σ eL heL).abelianizationCongr.toMonoidHom.comp
    ((decompositionRestrict K K L₀).comp (finiteIdeleArtinMap K))
  let ψ := φ₁ * φ₂⁻¹
  have hψ (x : (FiniteAdeleRing (𝓞 K) K)ˣ) : x ∈ ψ.ker ↔ φ₁ x = φ₂ x := by
    simp [ψ, mul_inv_eq_one]
  have hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    let _ : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
    let _ : TopologicalSpace (Group.Abelianization Gal(L₀/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L₀/K)) := ⟨rfl⟩
    exact (isOpen_discrete ({1} : Set (Group.Abelianization Gal(L/K)))).preimage <|
      ((continuous_decompositionRestrict_comp_finiteIdeleArtinMap K L).comp
        (Continuous.units_map _ (continuous_finiteAdeleEquiv K K σ))).mul
      ((continuous_of_discreteTopology (α := Group.Abelianization Gal(L₀/K))).comp
        (continuous_decompositionRestrict_comp_finiteIdeleArtinMap K L₀)).inv
  have hψ_pos : totallyPositiveUnits ≤ ψ.ker.comap (unitEmbedding (𝓞 K) K) := fun x hx ↦ by
    have hσx : IsTotallyPositive ((Units.map σ.toMonoidHom x : Kˣ) : K) := by
      simpa using IsTotallyPositive.map σ.toRingHom (mem_totallyPositiveUnits.mp hx)
    rw [Subgroup.mem_comap, hψ]
    simp only [φ₁, φ₂, MonoidHom.comp_apply, unitsMap_finiteAdeleEquiv_unitEmbedding,
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive hσx,
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive (mem_totallyPositiveUnits.mp hx),
      map_one]
  have hfin₀ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L₀)
  have hfin₁ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hfin₀.toFinset ∪ hfin₁.toFinset.image (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).symm
  have hψ_top : ψ.ker = ⊤ :=
    eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer hψ_open hψ_pos S fun v hv ↦ by
      let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      obtain ⟨π, hπ⟩ := exists_isUniformizer (v.adicCompletion K)
      exact ⟨π, hπ, (hψ _).mpr <|
        decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion_equiv σ L₀ L eL heL v
          (by simpa using fun h ↦ hv (Finset.mem_union_left _ h))
          (by simpa using fun h ↦ hv (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨_, h, Equiv.symm_apply_apply _ v⟩))) hπ⟩
  exact (hψ a).mp (hψ_top.symm ▸ Subgroup.mem_top a)

/-- *Conjugation equivariance of {name}`finiteIdeleArtinMap`.* Let {lean}`K` be a number field,
{lean}`σ : K ≃+* K` a ring automorphism, and {lean}`ρ : AlgebraicClosure K ≃+* AlgebraicClosure K`
extending {lean}`σ`. Then {lean}`finiteIdeleArtinMap K` intertwines the action of {lean}`σ` on
finite ideles with conjugation by {lean}`ρ` on {lean}`Field.absoluteGaloisGroupAbelianization K`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a) =
      (RingEquiv.algAutCongrContinuousMulEquiv σ ρ hρ).topologicalAbelianizationCongr
        (finiteIdeleArtinMap K a) := by
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  let j : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have hρ' := RingEquiv.symm_apply_algebraMap_of_compat hρ
  have : IsAbelianGalois K j.fieldRange := IsAbelianGalois.of_equiv_equiv (RingEquiv.refl K)
    j.equivFieldRange.toRingEquiv (RingHom.ext fun c ↦ (j.equivFieldRange.commutes c).symm)
  have : FiniteDimensional K j.fieldRange := Module.Finite.equiv j.equivFieldRange.toLinearEquiv
  let L₀ := ρ.symm.mapIntermediateField σ.symm hρ' j.fieldRange
  let eL : L₀ ≃+* L := (ρ.symm.intermediateFieldMap σ.symm hρ' j.fieldRange).symm.trans
    j.equivFieldRange.symm.toRingEquiv
  have heL (c : K) : eL (algebraMap K L₀ c) = algebraMap K L (σ c) := by
    dsimp only [eL]
    rw [RingEquiv.trans_apply, RingEquiv.symm_apply_algebraMap_of_compat
      (RingEquiv.intermediateFieldMap_algebraMap ρ.symm σ.symm hρ' j.fieldRange),
      RingEquiv.symm_symm]
    exact j.equivFieldRange.symm.commutes (σ c)
  rw [decompositionRestrict_topologicalAbelianizationCongr_algAutCongr σ ρ hρ L₀ L eL heL]
  exact decompositionRestrict_finiteIdeleArtinMap_unitsMap_eq σ L₀ L eL heL a

/-- *Representative form of conjugation equivariance for {name}`finiteIdeleArtinMap`.* If
$`g \in G_K` represents $`\operatorname{Art}_K(a)`, then $`g^{\rho} = \rho \circ g \circ \rho^{-1}`
represents $`\operatorname{Art}_K(\sigma(a))`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    {a : (FiniteAdeleRing (𝓞 K) K)ˣ} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = finiteIdeleArtinMap K a) :
    (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) =
      finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a) :=
  ((RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk σ ρ hρ g).symm.trans
    (congrArg _ hg)).trans (finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv σ ρ hρ a).symm

end Equivariance

/-! # Complex conjugation on a CM field -/

section CMField

open scoped NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- *Complex conjugation equivariance of {name}`finiteIdeleArtinMap` for a CM field.* For any ring
automorphism {lean}`c` of {lean}`AlgebraicClosure E` restricting to {lean}`complexConj E` and every
finite idele $`a \in \mathbb{A}_{E,f}^\times`,
$`\operatorname{Art}_E(\operatorname{star}(a)) = (\operatorname{Art}_E(a))^c`. -/
theorem finiteIdeleArtinMap_star
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (a : (𝔸ᶠ[E])ˣ) :
    finiteIdeleArtinMap E (star a) =
      ContinuousMulEquiv.topologicalAbelianizationCongr
        (RingEquiv.algAutCongrContinuousMulEquiv (complexConj E).toRingEquiv c hc)
        (finiteIdeleArtinMap E a) := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv (complexConj E).toRingEquiv c hc a

/-- *Representative form of {name}`finiteIdeleArtinMap_star`.* If $`g \in G_E` represents
$`\operatorname{Art}_E(a)`, then $`g^c = c \circ g \circ c^{-1}` represents
$`\operatorname{Art}_E(\operatorname{star}(a))`. -/
theorem finiteIdeleArtinMap_star_of_mk_eq
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {a : (𝔸ᶠ[E])ˣ} {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E a) :
    (QuotientGroup.mk (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) :
        Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E (star a) := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq (complexConj E).toRingEquiv c hc hg

end CMField

end TauCeti.ClassFieldTheory
