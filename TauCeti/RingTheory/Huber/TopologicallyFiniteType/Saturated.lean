/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Huber.CompleteRankOneBase.Basic
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.FinitePresentation
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module

import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Analysis.Normed.Module.StrictGenerators
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Huber.CompleteRankOneBase.FractionRing
import TauCeti.RingTheory.Huber.Restricted.Adic
import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Adic
import TauCeti.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Submodule
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
import TauCeti.Topology.Algebra.Ring.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# Saturated submodules, Artin–Rees, and adhesiveness over complete rank-one bases

Let $`O` be a valuation domain carrying {name}`TauCeti.Huber.IsCompleteRankOneBase` for $`O`
with pseudouniformiser $`\varpi`. Even when $`O` is non-noetherian (such as
$`\mathcal{O}_{\mathbb{C}_p}`), its valued fraction field $`K = O[1/\varpi]` is a complete
nonarchimedean field of rank one, and the completed restricted power-series algebra
$`P = O\langle\xi_1, \ldots, \xi_n\rangle` is isomorphic to the closed Gauss unit ball of the
noetherian Tate algebra $`T = K\langle\xi_1, \ldots, \xi_n\rangle`, with $`T \cong P[1/\varpi]`.

Every submodule of a finite free $`T`-module $`\iota \to T` admits a finite set of norm-one strict
generators ({name}`Submodule.exists_finset_norm_eq_one_isRestricted_subring`). Clearing denominators
of those generators by a single power $`\varpi^k` yields a simultaneous uniform approximation lemma
for arbitrary $`P`-submodules of $`\iota \to P`, from which all module-theoretic finiteness and
topological properties of algebras presented over $`O\langle\xi_1, \ldots, \xi_n\rangle` follow
(Bosch–Lütkebohmert I, §1, Proposition 1.1(c), Lemma 1.2, and Corollary 1.4; Fujiwara–Kato, Ch. 0,
§8.5, Proposition 8.5.3).

## Main results

* *Noetherian generic fibre*: for any quotient $`A` of $`O\langle\xi_1, \ldots, \xi_n\rangle`, the
  localisation $`A[1/\varpi]` ({name}`Localization.Away` at the image of $`\varpi` in $`A`) is
  noetherian ({forward}`TauCeti.Huber.isNoetherianRing_localization_away_of_surjective`).
* *Artin–Rees, subspace topology, and strictness*: for any finite $`A`-module $`E` and any
  $`A`-submodule $`M \le E` (not necessarily finitely generated or saturated), there exists
  $`k : \mathbb{N}` such that $`M \sqcap ((\varpi)^{m + k} \cdot \top) \le (\varpi)^m \cdot M` for
  all $`m : \mathbb{N}` ({forward}`TauCeti.Huber.exists_inf_pow_smul_le_of_surjective`).
  Consequently the $`\varpi`-adic topology on $`M` coincides with the subspace topology induced from
  $`E` ({forward}`TauCeti.Huber.isEmbedding_subtype_adicModuleTopology_of_surjective`), and every
  $`A`-linear map into $`E` is strict for the $`\varpi`-adic module topologies
  ({forward}`TauCeti.Huber.isStrictMap_adicModuleTopology_of_surjective`).
* *Finite generation of $`\varpi`-saturated submodules*: every $`\varpi`-saturated $`A`-submodule
  $`M` of a finite $`A`-module $`E` (including any finite free $`A`-module) — that is, $`M`
  satisfying $`\forall x \in E,\ \varpi \cdot x \in M \to x \in M`, equivalently $`E / M` having no
  $`\varpi`-torsion — is finitely generated
  ({forward}`TauCeti.Huber.fg_of_forall_smul_mem_of_surjective`).
* *Adhesiveness ($`\varpi`-power torsion and finite presentation)*: for every finite $`A`-module
  $`E`, the $`\varpi`-primary torsion submodule
  {name}`Ideal.primaryComponent` of $`E` at the ideal of $`A` spanned by $`\varpi` is
  $`\varpi`-saturated, hence finitely generated
  ({forward}`TauCeti.Huber.fg_primaryComponent_of_surjective`) and annihilated by a single power of
  $`\varpi`
  ({forward}`TauCeti.Huber.exists_pow_smul_eq_zero_primaryComponent_of_surjective`). Every finite
  $`A`-module without $`\varpi`-torsion is finitely presented over $`A`
  ({forward}`TauCeti.Huber.finitePresentation_of_torsionBy_eq_bot_of_surjective`), and for an
  arbitrary finite $`A`-module $`E` the torsion-free quotient $`E / E[\varpi^{\infty}]` is finitely
  presented ({forward}`TauCeti.Huber.finitePresentation_quotient_primaryComponent_of_surjective`).
* *Adic completeness and closedness*: inside a $`\varpi`-adically separated finite $`A`-module $`E`,
  every finitely generated submodule $`M` is closed in $`E` and $`E / M` is $`\varpi`-adically
  complete ({forward}`TauCeti.Huber.isClosed_adicModuleTopology_of_fg_of_surjective`,
  {forward}`TauCeti.Huber.isAdicComplete_quotient_of_fg_of_surjective`), building on the general
  $`I`-adic precompleteness of quotients of $`O\langle\xi_1, \ldots, \xi_n\rangle` in
  {module}`TauCeti.RingTheory.Huber.TopologicallyFiniteType.Adic`. In particular, every algebra $`A`
  topologically of finite presentation over $`O` is automatically $`\varpi`-adically separated and
  complete ({forward}`TauCeti.Huber.IsTopologicallyFinitePresentation.isAdicComplete`), as is every
  finitely presented $`A`-module
  ({forward}`TauCeti.Huber.IsTopologicallyFinitePresentation.isAdicComplete_of_finitePresentation`).

The core theorems take a surjective $`O`-algebra homomorphism $`\pi` from
$`O\langle\xi_1, \ldots, \xi_n\rangle` to $`A` (over $`O`) and require no topology on $`A`;
specializations are provided both for {name}`TauCeti.Huber.IsStrictlyTopologicallyFiniteType` and
for {name}`TauCeti.Huber.IsTopologicallyFinitePresentation`.

## References

* S. Bosch and W. Lütkebohmert, _Formal and rigid geometry. I. Rigid spaces_, Math. Ann. 295
  (1993), §1, Proposition 1.1(c), Lemma 1.2, and Corollary 1.4.
* S. Bosch, _Lectures on Formal and Rigid Geometry_, Lecture Notes in Math. 2105, Springer, 2014,
  §7.3, Corollary 6, Lemma 7, and Proposition 8.
* K. Fujiwara and F. Kato, _Foundations of Rigid Geometry I_, Ch. 0, §8.5, Proposition 8.5.3.
-/

public section

namespace TauCeti.Huber

/-! ### Unit-ball comparison with Tate algebras -/

section TateBridge

universe u v

open scoped Valued

variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [TopologicalSpace O]
  [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]

/-- The valued fraction field {lean}`WithVal (ValuationRing.valuation O (FractionRing O))` used
internally to realise $`O\langle\xi_1, \ldots, \xi_n\rangle` as the closed Gauss unit ball of a Tate
algebra. -/
private abbrev ValuedFractionField (O : Type u) [CommRing O] [IsDomain O] [ValuationRing O] :
    Type u :=
  WithVal (ValuationRing.valuation O (FractionRing O))

include ϖ

omit [NonarchimedeanRing O] in
/-- Identify {lean}`O` as a topological ring with the {name}`NormedField.valuation` integer subring
of {lean}`ValuedFractionField O`. -/
private theorem exists_normedIntegerEquiv
    [(Valued.v (R := ValuedFractionField O)).RankOne] :
    ∃ e₀ : O ≃+* (NormedField.valuation (K := ValuedFractionField O)).integer,
      Continuous e₀ ∧ Continuous e₀.symm ∧
      CompleteSpace (NormedField.valuation (K := ValuedFractionField O)).integer ∧
      ∀ a : O, ((e₀ a : (NormedField.valuation (K := ValuedFractionField O)).integer) :
        ValuedFractionField O) = algebraMap O (ValuedFractionField O) a := by
  have : CompleteSpace (ValuedFractionField O) :=
    IsCompleteRankOneBase.completeSpace_withVal ϖ (FractionRing O)
  let OK : Subring (ValuedFractionField O) :=
    (NormedField.valuation (K := ValuedFractionField O)).integer
  have hOK : (Valued.v : Valuation (ValuedFractionField O) _).integer = OK :=
    Subring.ext fun x ↦ by
      rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, NormedField.valuation_apply,
        ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Valued.toNormedField.norm_le_one_iff]
  have hcomp : CompleteSpace OK :=
    hOK ▸ (inferInstance : CompleteSpace (Valued.v : Valuation (ValuedFractionField O) _).integer)
  let e₀ : O ≃+* OK :=
    (ValuationRing.equivIntegerWithVal O (FractionRing O)).trans
      (RingEquiv.subringCongr hOK)
  exact ⟨e₀, (Continuous.subtype_mk continuous_subtypeVal _).comp
      (IsCompleteRankOneBase.continuous_equivIntegerWithVal ϖ _),
    (IsCompleteRankOneBase.continuous_equivIntegerWithVal_symm ϖ _).comp
      (Continuous.subtype_mk continuous_subtypeVal _),
    hcomp, fun a ↦ by simp [e₀]⟩

/-- Identify $`O\langle\xi_1, \ldots, \xi_n\rangle` with the closed Gauss unit ball of the Tate
algebra over {lean}`ValuedFractionField O`, matching {name}`algebraMap` on constants. -/
private theorem exists_unitClosedBallEquiv (n : ℕ)
    [(Valued.v (R := ValuedFractionField O)).RankOne] :
    ∃ e : restrictedMvPowerSeriesCompletion n O ≃+*
        Subring.unitClosedBall
          (MvPowerSeries.IsRestricted.subring (R := ValuedFractionField O) (fun _ : Fin n ↦ 1)),
      ∀ a : O,
        ((e (algebraMap O _ a) :
          Subring.unitClosedBall
            (MvPowerSeries.IsRestricted.subring (R := ValuedFractionField O)
              (fun _ : Fin n ↦ 1))) :
          MvPowerSeries.IsRestricted.subring (R := ValuedFractionField O) (fun _ : Fin n ↦ 1)) =
        algebraMap (ValuedFractionField O) _ (algebraMap O (ValuedFractionField O) a) := by
  have : CompleteSpace (ValuedFractionField O) :=
    IsCompleteRankOneBase.completeSpace_withVal ϖ (FractionRing O)
  let OK : Subring (ValuedFractionField O) :=
    (NormedField.valuation (K := ValuedFractionField O)).integer
  obtain ⟨e₀, he₀, he₀_symm, hcomp, he₀_coe⟩ := exists_normedIntegerEquiv ϖ
  have : CompleteSpace OK := hcomp
  set e₁ : restrictedMvPowerSeriesCompletion n O ≃+* restrictedMvPowerSeriesCompletion n OK :=
    weightedMapCompletionEquiv e₀ he₀ he₀_symm isWeightFamily_one_weight isWeightFamily_one_weight
      (fun _ ↦ by simp) (fun _ ↦ by simp) with he₁_def
  set e₂ : restrictedMvPowerSeriesCompletion n OK ≃+*
      MvPowerSeries.IsRestricted.subring (R := OK) (fun _ : Fin n ↦ 1) :=
    restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := OK) with he₂_def
  refine ⟨(e₁.trans e₂).trans
    (TauCeti.MvPowerSeries.restrictedIntegerEquiv (σ := Fin n) (K := ValuedFractionField O)),
    fun a ↦ ?_⟩
  have he₁₂ : e₂ (e₁ (algebraMap O (restrictedMvPowerSeriesCompletion n O) a)) =
      algebraMap OK _ (e₀ a) := by
    rw [algebraMap_completion_weightedRestrictedSubring_apply, he₁_def,
      weightedMapCompletionEquiv_apply, weightedMapCompletion_coe (φ := (e₀ : O →+* OK)) he₀,
      weightedMap_weightedC (φ := (e₀ : O →+* OK)) he₀, he₂_def,
      restrictedMvPowerSeriesCompletionGaussEquiv_coe, restrictedMvPowerSeriesGaussEquiv_weightedC,
      RingHom.coe_coe]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, he₁₂]
  apply Subtype.ext; ext ν
  rw [TauCeti.MvPowerSeries.coeff_restrictedIntegerEquiv,
    MvPowerSeries.coe_algebraMap_isRestrictedSubring,
    MvPowerSeries.coe_algebraMap_isRestrictedSubring, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> [exact he₀_coe a; rfl]

/-- Core bridge from $`P = O\langle\xi_1, \ldots, \xi_n\rangle` into a noetherian normed
$`P`-algebra $`T` (the Gauss-normed Tate algebra over {lean}`ValuedFractionField O`):
{name}`algebraMap` from $`P` to $`T` is injective with range the closed unit ball of $`T`, realising
$`T` as $`P[1/\varpi]`, together with strict norm-one generation for submodules of finite free
$`T`-modules. Packaging this avoids leaking the non-canonical {name}`Valuation.RankOne` choice
outside private proofs. -/
private theorem exists_tate_bridge (n : ℕ) :
    ∃ (T : Type u) (_ : NormedCommRing T) (_ : IsUltrametricDist T) (_ : IsNoetherianRing T)
      (_ : Algebra (restrictedMvPowerSeriesCompletion n O) T),
      Function.Injective (algebraMap (restrictedMvPowerSeriesCompletion n O) T) ∧
      (∀ f : T, f ∈ Set.range (algebraMap (restrictedMvPowerSeriesCompletion n O) T) ↔ ‖f‖ ≤ 1) ∧
      IsLocalization.Away (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ) T ∧
      (∀ {ι : Type v} [Fintype ι] (N : Submodule T (ι → T)),
        ∃ F : Finset (ι → T), (∀ x ∈ F, x ∈ N ∧ ‖x‖ = 1) ∧
          ∀ y ∈ N, ∃ a : (ι → T) → T, y = ∑ x ∈ F, a x • x ∧ ∀ x ∈ F, ‖a x‖ ≤ ‖y‖) := by
  let _ : (Valued.v (R := ValuedFractionField O)).RankOne :=
    Classical.choice (IsCompleteRankOneBase.nonempty_rankOne_withVal ϖ (FractionRing O))
  have : CompleteSpace (ValuedFractionField O) :=
    IsCompleteRankOneBase.completeSpace_withVal ϖ (FractionRing O)
  obtain ⟨e, he_alg⟩ := exists_unitClosedBallEquiv ϖ n
  set T := MvPowerSeries.IsRestricted.subring (R := ValuedFractionField O) (fun _ : Fin n ↦ 1)
  let _ : Algebra (restrictedMvPowerSeriesCompletion n O) T :=
    ((Subring.unitClosedBall T).subtype.comp e.toRingHom).toAlgebra
  have halg (p : restrictedMvPowerSeriesCompletion n O) :
      algebraMap (restrictedMvPowerSeriesCompletion n O) T p = (e p : T) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, Subring.coe_subtype,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hj_range (f : T) :
      f ∈ Set.range (algebraMap (restrictedMvPowerSeriesCompletion n O) T) ↔ ‖f‖ ≤ 1 := by
    rw [← Subring.mem_unitClosedBall]
    refine ⟨by rintro ⟨p, rfl⟩; rw [halg]; exact (e p).property, fun hf ↦ ⟨e.symm ⟨f, hf⟩, ?_⟩⟩
    rw [halg, RingEquiv.apply_symm_apply]
  have hϖF : algebraMap O (FractionRing O) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr
      (IsCompleteRankOneBase.ne_zero (ϖ := ϖ))
  have hϖK : algebraMap O (ValuedFractionField O) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (WithVal.algebraMap_right_injective _
      (IsFractionRing.injective O (FractionRing O)))).mpr (IsCompleteRankOneBase.ne_zero (ϖ := ϖ))
  have hjϖ_unit : IsUnit ((e (algebraMap O _ ϖ) : Subring.unitClosedBall T) : T) := by
    rw [he_alg]
    exact (IsUnit.mk0 _ hϖK).map (algebraMap (ValuedFractionField O) T)
  have hϖT1 : ‖((e (algebraMap O _ ϖ) : Subring.unitClosedBall T) : T)‖ < 1 := by
    rw [he_alg, MvPowerSeries.norm_algebraMap_isRestrictedSubring,
      Valued.toNormedField.norm_lt_one_iff]
    refine lt_of_le_of_ne ((ValuationRing.integers O (FractionRing O)).map_le_one ϖ) fun h1 ↦
      IsCompleteRankOneBase.not_isUnit (O := O) (ϖ := ϖ)
        ((ValuationRing.integers O (FractionRing O)).isUnit_of_one
          (isUnit_iff_ne_zero.mpr hϖF) h1)
  have : IsLocalization.Away (e (algebraMap O _ ϖ)) T :=
    (Subring.unitClosedBall T).isLocalizationAway_of_isOpen (Subring.isOpen_unitClosedBall T)
      (e (algebraMap O _ ϖ))
      (TauCeti.MvPowerSeries.isTopologicallyNilpotent_iff_norm_lt_one.mpr hϖT1) hjϖ_unit
  exact ⟨T, inferInstance, inferInstance,
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring
      (K := ValuedFractionField O) (c := fun _ : Fin n ↦ 1),
    inferInstance, Subtype.val_injective.comp e.injective, hj_range,
    IsLocalization.of_ringEquiv_left e (Submonoid.map_powers e _) halg,
    fun N ↦ N.exists_finset_norm_eq_one_isRestricted_subring⟩

end TateBridge

private theorem ideal_span_algebraMap_eq_map {O B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] (ϖ : O) :
    Ideal.span {algebraMap O B ϖ} = (Ideal.span {ϖ}).map (algebraMap O B) := by
  rw [Ideal.map_span, Set.image_singleton]

/-! ### Generic-fibre noetherianity -/

section CompleteRankOneBase

variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [TopologicalSpace O]
  [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]

include ϖ

/-- Over a complete rank-one valuation base {lean}`O` with pseudouniformiser {lean}`ϖ`, the generic
fibre $`O\langle\xi_1, \ldots, \xi_n\rangle[1/\varpi]` is a noetherian ring. -/
theorem isNoetherianRing_localization_away_restrictedMvPowerSeriesCompletion (n : ℕ) :
    IsNoetherianRing (Localization.Away
      (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ)) := by
  -- Fix the universe parameter `v` of the discarded `ι`-indexed strict-generation field to `0`.
  obtain ⟨T, _, _, _, _, _, _, hloc, _⟩ := exists_tate_bridge.{_, 0} ϖ n
  have : IsLocalization.Away (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ) T := hloc
  exact isNoetherianRing_of_ringEquiv T
    (IsLocalization.algEquiv
      (Submonoid.powers (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ)) T
      (Localization.Away (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ))).toRingEquiv

/-- For any {lean}`O`-algebra {lean}`A` receiving a surjective {lean}`O`-algebra homomorphism from
$`O\langle\xi_1, \ldots, \xi_n\rangle`, the generic fibre $`A[1/\varpi]` is noetherian. -/
theorem isNoetherianRing_localization_away_of_surjective {A : Type*} [CommRing A] [Algebra O A]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π) :
    IsNoetherianRing (Localization.Away (algebraMap O A ϖ)) := by
  have := isNoetherianRing_localization_away_restrictedMvPowerSeriesCompletion ϖ n
  have : IsLocalization.Away (π (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ))
      (Localization.Away (algebraMap O A ϖ)) := by
    rw [π.commutes ϖ]
    infer_instance
  exact isNoetherianRing_of_surjective _ _
    (IsLocalization.Away.mapₐ
      (Localization.Away (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ))
      (Localization.Away (algebraMap O A ϖ)) π
      (algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ)).toRingHom
    (IsLocalization.Away.mapₐ_surjective_of_surjective _ hπ)

/-- If {lean}`A` is strictly topologically of finite type over a complete rank-one valuation base
{lean}`O`, its generic fibre $`A[1/\varpi]` is noetherian. -/
theorem IsStrictlyTopologicallyFiniteType.isNoetherianRing_localization_away
    {A : Type*} [CommRing A] [TopologicalSpace A] [Algebra O A]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A)) :
    IsNoetherianRing (Localization.Away (algebraMap O A ϖ)) := by
  obtain ⟨n, π, hπ⟩ := h.exists_surjective_algHom
  exact isNoetherianRing_localization_away_of_surjective ϖ hπ

/-- If {lean}`A` is topologically of finite presentation over a complete rank-one valuation base
{lean}`O`, its generic fibre $`A[1/\varpi]` is noetherian. -/
theorem IsTopologicallyFinitePresentation.isNoetherianRing_localization_away
    {A : Type*} [CommRing A] [Algebra O A] (h : IsTopologicallyFinitePresentation O A) :
    IsNoetherianRing (Localization.Away (algebraMap O A ϖ)) := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact isNoetherianRing_localization_away_of_surjective ϖ hπ

/-! ### Uniform approximation in finite free modules over $`O\langle\xi_1, \ldots, \xi_n\rangle` -/

/-- *Simultaneous integral generator lemma over $`O\langle\xi_1, \ldots, \xi_n\rangle`.* Let
$`P = O\langle\xi_1, \ldots, \xi_n\rangle` and {lean}`ι` be a finite index type. For ANY
$`P`-submodule {lean}`M` of $`\iota \to P` (not assumed saturated or finitely generated), there
exist a finite set $`G \subseteq \iota \to P` and $`k : \mathbb{N}` such that:
1. $`(\varpi^k) \cdot g \in M` for every $`g \in G`, and
2. every $`v : \iota \to P` with $`(\varpi^r) \cdot v \in M` for some $`r : \mathbb{N}` is a
   $`P`-linear combination of $`G`. -/
private theorem exists_finset_pow_smul_mem_and_eq_sum {n : ℕ} {ι : Type*} [Finite ι]
    (M : Submodule (restrictedMvPowerSeriesCompletion n O)
      (ι → restrictedMvPowerSeriesCompletion n O)) :
    ∃ (G : Finset (ι → restrictedMvPowerSeriesCompletion n O)) (k : ℕ),
      (∀ g ∈ G, (ϖ ^ k) • g ∈ M) ∧
      ∀ (r : ℕ) (v : ι → restrictedMvPowerSeriesCompletion n O),
        (ϖ ^ r) • v ∈ M →
          ∃ p : (ι → restrictedMvPowerSeriesCompletion n O) →
            restrictedMvPowerSeriesCompletion n O, v = ∑ g ∈ G, p g • g := by
  let _ := Fintype.ofFinite ι
  set P := restrictedMvPowerSeriesCompletion n O
  obtain ⟨T, _, _, _, _, hj_inj, hj_range, _, hstrict⟩ := exists_tate_bridge ϖ n
  let J : (ι → P) →ₗ[P] (ι → T) :=
    { toFun u i := algebraMap P T (u i)
      map_add' _ _ := funext fun _ ↦ map_add (algebraMap P T) _ _
      map_smul' _ _ := funext fun _ ↦ by simp [Algebra.smul_def] }
  have hJ_inj : Function.Injective J := fun _ _ h ↦ funext fun i ↦ hj_inj (congrFun h i)
  have hJ_range (w : ι → T) : w ∈ Set.range J ↔ ‖w‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    refine ⟨by rintro ⟨u, rfl⟩ i; exact (hj_range (algebraMap P T (u i))).mp ⟨u i, rfl⟩,
      fun hw ↦ ?_⟩
    choose u hu using fun i ↦ (hj_range (w i)).mpr (hw i)
    exact ⟨u, funext hu⟩
  let N : Submodule T (ι → T) := Submodule.span T (J '' (M : Set (ι → P)))
  have hN : ∃ F : Finset (ι → T), (∀ x ∈ F, x ∈ N ∧ ‖x‖ ≤ 1) ∧
      ∀ y ∈ N, ∃ a : (ι → T) → T, y = ∑ x ∈ F, a x • x ∧ ∀ x ∈ F, ‖a x‖ ≤ ‖y‖ := by
    obtain ⟨F, hF1, hFgen⟩ := hstrict N
    exact ⟨F, fun x hx ↦ ⟨(hF1 x hx).1, (hF1 x hx).2.le⟩, hFgen⟩
  obtain ⟨G, hGN, hGsum⟩ := N.exists_finset_subset_preimage_and_eq_sum_smul hJ_inj
    (fun a ha ↦ (hj_range a).mpr ha) hJ_range hN
  have hG_clear (g : G) : ∃ s : ℕ, (ϖ ^ s) • g.val ∈ M := by
    obtain ⟨a, ha, hs⟩ :=
      (J.apply_mem_span_image_iff_exists_smul_mem_span hJ_inj
        (Submonoid.powers (algebraMap O P ϖ))).mp (hGN g.val g.property)
    obtain ⟨s, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ha
    rw [M.span_eq, ← map_pow, algebraMap_smul] at hs
    exact ⟨s, hs⟩
  choose s₀ hs₀ using hG_clear
  let k : ℕ := Finset.univ.sup s₀
  refine ⟨G, k, fun g hg ↦ ?_, fun r v hv ↦ hGsum v ?_⟩
  · have hsplit :
        (ϖ ^ k) • g = algebraMap O P ϖ ^ (k - s₀ ⟨g, hg⟩) • ((ϖ ^ s₀ ⟨g, hg⟩) • g) := by
      rw [← map_pow, algebraMap_smul, ← mul_smul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ (⟨g, hg⟩ : G)))]
    exact hsplit ▸ M.smul_mem _ (hs₀ ⟨g, hg⟩)
  · refine (J.apply_mem_span_image_iff_exists_smul_mem_span hJ_inj
        (Submonoid.powers (algebraMap O P ϖ))).mpr
      ⟨algebraMap O P ϖ ^ r, (Submonoid.mem_powers_iff _ _).mpr ⟨r, rfl⟩, ?_⟩
    rwa [M.span_eq, ← map_pow, algebraMap_smul]

/-! ### Artin–Rees, subspace $`\varpi`-adic topology, and strictness -/

/-- *Artin–Rees over $`O\langle\xi_1, \ldots, \xi_n\rangle` on finite products.* Every submodule
{lean}`M` of $`\iota \to O\langle\xi_1, \ldots, \xi_n\rangle` ({lean}`ι` finite) satisfies a uniform
Artin–Rees bound for $`(\varpi)`. -/
theorem exists_inf_pow_smul_le_pi_restrictedMvPowerSeriesCompletion {n : ℕ} {ι : Type*} [Finite ι]
    (M : Submodule (restrictedMvPowerSeriesCompletion n O)
      (ι → restrictedMvPowerSeriesCompletion n O)) :
    ∃ k : ℕ, ∀ m : ℕ,
      M ⊓ (Ideal.span {algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ} ^ (m + k) • ⊤) ≤
        Ideal.span {algebraMap O (restrictedMvPowerSeriesCompletion n O) ϖ} ^ m • M := by
  set P := restrictedMvPowerSeriesCompletion n O
  set ϖP := algebraMap O P ϖ
  obtain ⟨G, k, hGk, hGsum⟩ := exists_finset_pow_smul_mem_and_eq_sum ϖ M
  refine ⟨k, fun m u ⟨huM, huPow⟩ ↦ ?_⟩
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, SetLike.mem_coe,
    Submodule.mem_smul_pointwise_iff_exists] at huPow
  obtain ⟨v, -, rfl⟩ := huPow
  have hvM : (ϖ ^ (m + k)) • v ∈ M := by
    rwa [← algebraMap_smul P, map_pow]
  obtain ⟨p, rfl⟩ := hGsum (m + k) v hvM
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Finset.smul_sum]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  have hterm : ϖP ^ (m + k) • (p g • g) = ϖP ^ m • (p g • ((ϖ ^ k) • g)) := by
    rw [← algebraMap_smul P (ϖ ^ k) g, map_pow, smul_smul, smul_smul, smul_smul,
      pow_add, mul_right_comm (ϖP ^ m) (ϖP ^ k) (p g)]
  rw [hterm]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (M.smul_mem (p g) (hGk g hg))

/-- *Artin–Rees for submodules of finite modules over quotients of
$`O\langle\xi_1, \ldots, \xi_n\rangle`* (Bosch–Lütkebohmert I, Lemma 1.2(a); Bosch 2014, §7.3, Lemma
7(ii)). Let $`\pi` from $`O\langle\xi_1, \ldots, \xi_n\rangle` to $`A` (over $`O`) be surjective and
{lean}`E` be a finite {lean}`A`-module. Every {lean}`A`-submodule {lean}`M` of {lean}`E` (not
assumed finitely generated or saturated) satisfies
$`M \sqcap ((\varpi)^{m + k} \cdot \top) \le (\varpi)^m \cdot M` for some $`k : \mathbb{N}` and all
$`m : \mathbb{N}`. -/
theorem exists_inf_pow_smul_le_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π)
    (M : Submodule A E) :
    ∃ k : ℕ, ∀ m : ℕ,
      M ⊓ (Ideal.span {algebraMap O A ϖ} ^ (m + k) • ⊤) ≤
        Ideal.span {algebraMap O A ϖ} ^ m • M := by
  set P := restrictedMvPowerSeriesCompletion n O
  let _ : Algebra P A := π.toRingHom.toAlgebra
  let _ : Module P E := Module.compHom E π.toRingHom
  have : IsScalarTower P A E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite P E :=
    ⟨by simpa only [Submodule.restrictScalars_top] using
      (Module.Finite.fg_top (R := A) (M := E)).restrictScalars_of_surjective hπ⟩
  obtain ⟨r, qP, hqP⟩ := Module.Finite.exists_fin' P E
  set M' : Submodule P (Fin r → P) := (M.restrictScalars P).comap qP with hM'_def
  obtain ⟨k, hk⟩ := exists_inf_pow_smul_le_pi_restrictedMvPowerSeriesCompletion ϖ M'
  have hq_pow (j : ℕ) (u : Fin r → P) :
      qP (algebraMap O P ϖ ^ j • u) = algebraMap O A ϖ ^ j • qP u := by
    rw [map_smul, ← algebraMap_smul A, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_pow, π.commutes ϖ]
  refine ⟨k, fun m x ⟨hxM, hxPow⟩ ↦ ?_⟩
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, SetLike.mem_coe,
    Submodule.mem_smul_pointwise_iff_exists] at hxPow
  obtain ⟨y, -, rfl⟩ := hxPow
  obtain ⟨v, rfl⟩ := hqP y
  have hv_mem : algebraMap O P ϖ ^ (m + k) • v ∈
      M' ⊓ (Ideal.span {algebraMap O P ϖ} ^ (m + k) • ⊤) :=
    Submodule.mem_inf.mpr ⟨by
      rw [hM'_def, Submodule.mem_comap, Submodule.restrictScalars_mem, hq_pow]; exact hxM, by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top⟩
  have hv_in := hk m hv_mem
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hv_in ⊢
  rw [← hq_pow]
  rw [Submodule.mem_smul_pointwise_iff_exists] at hv_in
  obtain ⟨w, hwM', hwEq⟩ := hv_in
  rw [← hwEq, hq_pow]
  rw [hM'_def, Submodule.mem_comap, Submodule.restrictScalars_mem] at hwM'
  exact Submodule.smul_mem_pointwise_smul _ _ _ hwM'

/-- The {lean}`ϖ`-adic topology on any submodule {lean}`M` of a finite module {lean}`E` over a
quotient {lean}`A` of $`O\langle\xi_1, \ldots, \xi_n\rangle` equals the subspace topology induced
from {lean}`E` (Bosch–Lütkebohmert I, Lemma 1.2(a)).
-/
theorem isEmbedding_subtype_adicModuleTopology_of_surjective {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A}
    (hπ : Function.Surjective π) (M : Submodule A E) :
    @Topology.IsEmbedding M E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology M)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) M.subtype :=
  M.isEmbedding_subtype_adicModuleTopology_of_exists_inf_pow_smul_le _
    (exists_inf_pow_smul_le_of_surjective ϖ hπ M)

/-- Every {lean}`A`-linear map from an arbitrary {lean}`A`-module {lean}`F` into a finite
{lean}`A`-module {lean}`E` over a quotient {lean}`A` of $`O\langle\xi_1, \ldots, \xi_n\rangle` is
strict for the {lean}`ϖ`-adic module topologies. -/
theorem isStrictMap_adicModuleTopology_of_surjective {A F E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup F] [Module A F] [AddCommGroup E] [Module A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A}
    (hπ : Function.Surjective π) (f : F →ₗ[A] E) :
    @Topology.IsStrictMap F E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology F)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) f :=
  f.isStrictMap_adicModuleTopology_of_isEmbedding _
    (isEmbedding_subtype_adicModuleTopology_of_surjective ϖ hπ (LinearMap.range f))

/-- Artin–Rees for submodules of finite modules over an algebra strictly topologically of finite
type over {lean}`O`. -/
theorem IsStrictlyTopologicallyFiniteType.exists_inf_pow_smul_le {A E : Type*} [CommRing A]
    [TopologicalSpace A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A)) (M : Submodule A E) :
    ∃ k : ℕ, ∀ m : ℕ,
      M ⊓ (Ideal.span {algebraMap O A ϖ} ^ (m + k) • ⊤) ≤
        Ideal.span {algebraMap O A ϖ} ^ m • M := by
  obtain ⟨n, π, hπ⟩ := h.exists_surjective_algHom
  exact exists_inf_pow_smul_le_of_surjective ϖ hπ M

/-- Subspace {lean}`ϖ`-adic topology for submodules of finite modules over an algebra strictly
topologically of finite type over {lean}`O`. -/
theorem IsStrictlyTopologicallyFiniteType.isEmbedding_subtype_adicModuleTopology {A E : Type*}
    [CommRing A] [TopologicalSpace A] [Algebra O A] [AddCommGroup E] [Module A E]
    [Module.Finite A E] (h : IsStrictlyTopologicallyFiniteType (algebraMap O A))
    (M : Submodule A E) :
    @Topology.IsEmbedding M E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology M)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) M.subtype :=
  M.isEmbedding_subtype_adicModuleTopology_of_exists_inf_pow_smul_le _
    (h.exists_inf_pow_smul_le ϖ M)

/-- Strictness of linear maps into finite modules over an algebra strictly topologically of finite
type over {lean}`O`. -/
theorem IsStrictlyTopologicallyFiniteType.isStrictMap_adicModuleTopology {A F E : Type*}
    [CommRing A] [TopologicalSpace A] [Algebra O A] [AddCommGroup F] [Module A F]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A)) (f : F →ₗ[A] E) :
    @Topology.IsStrictMap F E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology F)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) f :=
  f.isStrictMap_adicModuleTopology_of_isEmbedding _
    (h.isEmbedding_subtype_adicModuleTopology ϖ (LinearMap.range f))

/-- Artin–Rees for submodules of finite modules over an algebra topologically of finite
presentation over {lean}`O`. -/
theorem IsTopologicallyFinitePresentation.exists_inf_pow_smul_le {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsTopologicallyFinitePresentation O A) (M : Submodule A E) :
    ∃ k : ℕ, ∀ m : ℕ,
      M ⊓ (Ideal.span {algebraMap O A ϖ} ^ (m + k) • ⊤) ≤
        Ideal.span {algebraMap O A ϖ} ^ m • M := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact exists_inf_pow_smul_le_of_surjective ϖ hπ M

/-- Subspace {lean}`ϖ`-adic topology for submodules of finite modules over an algebra topologically
of finite presentation over {lean}`O`. -/
theorem IsTopologicallyFinitePresentation.isEmbedding_subtype_adicModuleTopology {A E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsTopologicallyFinitePresentation O A) (M : Submodule A E) :
    @Topology.IsEmbedding M E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology M)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) M.subtype :=
  M.isEmbedding_subtype_adicModuleTopology_of_exists_inf_pow_smul_le _
    (h.exists_inf_pow_smul_le ϖ M)

/-- Strictness of linear maps into finite modules over an algebra topologically of finite
presentation over {lean}`O`. -/
theorem IsTopologicallyFinitePresentation.isStrictMap_adicModuleTopology {A F E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup F] [Module A F] [AddCommGroup E] [Module A E]
    [Module.Finite A E] (h : IsTopologicallyFinitePresentation O A) (f : F →ₗ[A] E) :
    @Topology.IsStrictMap F E
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology F)
      ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) f :=
  f.isStrictMap_adicModuleTopology_of_isEmbedding _
    (h.isEmbedding_subtype_adicModuleTopology ϖ (LinearMap.range f))

/-! ### Finite generation of $`\varpi`-saturated submodules and adhesiveness -/

/-- *Saturated submodules of finite free modules over $`O\langle\xi_1, \ldots, \xi_n\rangle` are
finitely generated.* -/
theorem fg_of_forall_smul_mem_pi_restrictedMvPowerSeriesCompletion {n : ℕ} {ι : Type*} [Finite ι]
    {M : Submodule (restrictedMvPowerSeriesCompletion n O)
      (ι → restrictedMvPowerSeriesCompletion n O)}
    (hsat : ∀ u : ι → restrictedMvPowerSeriesCompletion n O, ϖ • u ∈ M → u ∈ M) :
    M.FG := by
  obtain ⟨G, k, hGk, hGsum⟩ := exists_finset_pow_smul_mem_and_eq_sum ϖ M
  have hpow := (M.forall_pow_smul_mem_iff_forall_smul_mem ϖ).mpr hsat
  refine ⟨G, le_antisymm ?_ fun u hu ↦ ?_⟩
  · exact Submodule.span_le.mpr fun g hg ↦ hpow k g (hGk g hg)
  · obtain ⟨p, rfl⟩ := hGsum 0 u (by simpa only [pow_zero, one_smul] using hu)
    exact Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ (p g) (Submodule.subset_span hg)

/-- *Saturated submodules of finite modules over quotients of $`O\langle\xi_1, \ldots, \xi_n\rangle`
are finitely generated* (Bosch–Lütkebohmert I, Lemma 1.2(c); Bosch 2014, §7.3, Lemma 7(i)). Let
{lean}`A` be a quotient of $`O\langle\xi_1, \ldots, \xi_n\rangle` and {lean}`E` be a finite
{lean}`A`-module (for instance any finite free {lean}`A`-module). Every {lean}`A`-submodule
$`M \le E` satisfying {lean}`∀ x : E, ϖ • x ∈ M → x ∈ M` is finitely generated. -/
theorem fg_of_forall_smul_mem_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module O E] [IsScalarTower O A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π)
    {M : Submodule A E} (hsat : ∀ x : E, ϖ • x ∈ M → x ∈ M) :
    M.FG := by
  set P := restrictedMvPowerSeriesCompletion n O
  let _ : Algebra P A := π.toRingHom.toAlgebra
  let _ : Module P E := Module.compHom E π.toRingHom
  have : IsScalarTower P A E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower O P E := IsScalarTower.of_algebraMap_smul fun a x ↦ by
    rw [← algebraMap_smul A, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, π.commutes, algebraMap_smul]
  have : Module.Finite P E :=
    ⟨by simpa only [Submodule.restrictScalars_top] using
      (Module.Finite.fg_top (R := A) (M := E)).restrictScalars_of_surjective hπ⟩
  obtain ⟨r, qP, hqP⟩ := Module.Finite.exists_fin' P E
  set M' : Submodule P (Fin r → P) := (M.restrictScalars P).comap qP with hM'_def
  have hM'_sat (u : Fin r → P) (hu : ϖ • u ∈ M') : u ∈ M' := by
    rw [hM'_def, Submodule.mem_comap, Submodule.restrictScalars_mem] at hu ⊢
    apply hsat
    rwa [← algebraMap_smul P ϖ u, map_smul, algebraMap_smul] at hu
  have hM' : M'.FG := fg_of_forall_smul_mem_pi_restrictedMvPowerSeriesCompletion ϖ hM'_sat
  exact (Submodule.map_comap_eq_of_surjective hqP (M.restrictScalars P) ▸
    hM'.map qP).of_restrictScalars P

/-- *Saturated submodules of finite modules over strictly topologically finite type
{lean}`O`-algebras are finitely generated* (including all finite free modules). -/
theorem IsStrictlyTopologicallyFiniteType.fg_of_forall_smul_mem {A E : Type*} [CommRing A]
    [TopologicalSpace A] [Algebra O A] [AddCommGroup E] [Module A E] [Module O E]
    [IsScalarTower O A E] [Module.Finite A E]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A)) {M : Submodule A E}
    (hsat : ∀ x : E, ϖ • x ∈ M → x ∈ M) :
    M.FG := by
  obtain ⟨n, π, hπ⟩ := h.exists_surjective_algHom
  exact fg_of_forall_smul_mem_of_surjective ϖ hπ hsat

/-- *Saturated submodules of finite modules over algebras topologically of finite presentation
are finitely generated* (including all finite free modules). -/
theorem IsTopologicallyFinitePresentation.fg_of_forall_smul_mem {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module O E] [IsScalarTower O A E]
    [Module.Finite A E] (h : IsTopologicallyFinitePresentation O A) {M : Submodule A E}
    (hsat : ∀ x : E, ϖ • x ∈ M → x ∈ M) :
    M.FG := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact fg_of_forall_smul_mem_of_surjective ϖ hπ hsat

/-- *Finiteness of {lean}`ϖ`-power torsion (adhesiveness).* Over any quotient {lean}`A` of
$`O\langle\xi_1, \ldots, \xi_n\rangle`, the $`(\varpi)`-primary torsion submodule
$`E[\varpi^{\infty}]` of a finite {lean}`A`-module {lean}`E` is finitely generated
(Bosch–Lütkebohmert I, Lemma 1.2(c); Fujiwara–Kato, Ch. 0, Proposition 8.5.3). -/
theorem fg_primaryComponent_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π) :
    ((Ideal.span {algebraMap O A ϖ}).primaryComponent E).FG := by
  let _ : Module O E := Module.compHom E (algebraMap O A)
  have : IsScalarTower O A E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine fg_of_forall_smul_mem_of_surjective ϖ hπ fun x hx ↦ ?_
  rw [Ideal.mem_primaryComponent_span_singleton_iff] at hx ⊢
  obtain ⟨m, hm⟩ := hx
  refine ⟨m + 1, ?_⟩
  rw [pow_succ, mul_smul, algebraMap_smul A ϖ x]
  exact hm

/-- *Bounded {lean}`ϖ`-power torsion.* Over any quotient {lean}`A` of
$`O\langle\xi_1, \ldots, \xi_n\rangle`, the $`(\varpi)`-primary torsion of a finite {lean}`A`-module
{lean}`E` is annihilated by a single power of {lean}`ϖ`. -/
theorem exists_pow_smul_eq_zero_primaryComponent_of_surjective {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module O E] [IsScalarTower O A E]
    [Module.Finite A E] {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A}
    (hπ : Function.Surjective π) :
    ∃ k : ℕ, ∀ x ∈ (Ideal.span {algebraMap O A ϖ}).primaryComponent E, (ϖ ^ k) • x = 0 := by
  obtain ⟨k, hk⟩ :=
    (Ideal.span {algebraMap O A ϖ}).exists_le_torsionBySet_pow_of_le_primaryComponent
      (fg_primaryComponent_of_surjective (E := E) ϖ hπ) le_rfl
  refine ⟨k, fun x hx ↦ ?_⟩
  have hmem := (Submodule.mem_torsionBySet_iff _ _).mp (hk hx)
    ⟨algebraMap O A ϖ ^ k, Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k⟩
  simpa only [← map_pow, algebraMap_smul] using hmem

/-- *Finite {lean}`ϖ`-torsion-free modules are finitely presented* (Bosch–Lütkebohmert I, Lemma
1.2(c)). Over any quotient {lean}`A` of $`O\langle\xi_1, \ldots, \xi_n\rangle`, every finite
{lean}`A`-module {lean}`E` with no {lean}`ϖ`-torsion is finitely presented over {lean}`A`. -/
theorem finitePresentation_of_torsionBy_eq_bot_of_surjective {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module O E] [IsScalarTower O A E]
    [Module.Finite A E] {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A}
    (hπ : Function.Surjective π) (htors : Submodule.torsionBy O E ϖ = ⊥) :
    Module.FinitePresentation A E := by
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin' A E
  refine Module.finitePresentation_of_surjective q hq ?_
  refine fg_of_forall_smul_mem_of_surjective ϖ hπ fun u hu ↦ ?_
  rw [LinearMap.mem_ker] at hu ⊢
  have hqu : q u ∈ Submodule.torsionBy O E ϖ := by
    rw [Submodule.mem_torsionBy_iff, ← algebraMap_smul A, ← map_smul, algebraMap_smul, hu]
  exact (Submodule.mem_bot _).mp (htors ▸ hqu)

/-- For any finite module {lean}`E` over a quotient {lean}`A` of
$`O\langle\xi_1, \ldots, \xi_n\rangle`, the quotient of {lean}`E` by its {lean}`ϖ`-primary torsion
submodule $`E[\varpi^{\infty}]` is finitely presented over {lean}`A`. -/
theorem finitePresentation_quotient_primaryComponent_of_surjective {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    {n : ℕ} {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π) :
    Module.FinitePresentation A (E ⧸ (Ideal.span {algebraMap O A ϖ}).primaryComponent E) := by
  let _ : Module O E := Module.compHom E (algebraMap O A)
  have : IsScalarTower O A E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  set P₀ := (Ideal.span {algebraMap O A ϖ}).primaryComponent E
  have hprim : (Ideal.span {algebraMap O A ϖ}).primaryComponent (E ⧸ P₀) = ⊥ :=
    Ideal.primaryComponent_quotient_primaryComponent (Submodule.fg_span_singleton _)
  have htors : Submodule.torsionBy O (E ⧸ P₀) ϖ = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_torsionBy_iff] at hq
    have hq' : q ∈ (Ideal.span {algebraMap O A ϖ}).primaryComponent (E ⧸ P₀) := by
      rw [Ideal.mem_primaryComponent_span_singleton_iff]
      exact ⟨1, by simpa only [pow_one, algebraMap_smul] using hq⟩
    rwa [hprim] at hq'
  exact finitePresentation_of_torsionBy_eq_bot_of_surjective ϖ hπ htors

/-- Finiteness of $`(\varpi)`-primary torsion over an algebra strictly topologically of finite type.
-/
theorem IsStrictlyTopologicallyFiniteType.fg_primaryComponent {A E : Type*} [CommRing A]
    [TopologicalSpace A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A)) :
    ((Ideal.span {algebraMap O A ϖ}).primaryComponent E).FG := by
  obtain ⟨n, π, hπ⟩ := h.exists_surjective_algHom
  exact fg_primaryComponent_of_surjective ϖ hπ

/-- Finiteness of $`(\varpi)`-primary torsion over an algebra topologically of finite presentation.
-/
theorem IsTopologicallyFinitePresentation.fg_primaryComponent {A E : Type*} [CommRing A]
    [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsTopologicallyFinitePresentation O A) :
    ((Ideal.span {algebraMap O A ϖ}).primaryComponent E).FG := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact fg_primaryComponent_of_surjective ϖ hπ

/-- Finite {lean}`ϖ`-torsion-free modules over an algebra strictly topologically of finite type are
finitely presented. -/
theorem IsStrictlyTopologicallyFiniteType.finitePresentation_of_torsionBy_eq_bot {A E : Type*}
    [CommRing A] [TopologicalSpace A] [Algebra O A] [AddCommGroup E] [Module A E] [Module O E]
    [IsScalarTower O A E] [Module.Finite A E]
    (h : IsStrictlyTopologicallyFiniteType (algebraMap O A))
    (htors : Submodule.torsionBy O E ϖ = ⊥) :
    Module.FinitePresentation A E := by
  obtain ⟨n, π, hπ⟩ := h.exists_surjective_algHom
  exact finitePresentation_of_torsionBy_eq_bot_of_surjective ϖ hπ htors

/-- Finite {lean}`ϖ`-torsion-free modules over an algebra topologically of finite presentation are
finitely presented. -/
theorem IsTopologicallyFinitePresentation.finitePresentation_of_torsionBy_eq_bot {A E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module O E] [IsScalarTower O A E]
    [Module.Finite A E] (h : IsTopologicallyFinitePresentation O A)
    (htors : Submodule.torsionBy O E ϖ = ⊥) :
    Module.FinitePresentation A E := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact finitePresentation_of_torsionBy_eq_bot_of_surjective ϖ hπ htors

/-- Over an algebra topologically of finite presentation, the quotient of any finite module by its
{lean}`ϖ`-primary torsion is finitely presented. -/
theorem IsTopologicallyFinitePresentation.finitePresentation_quotient_primaryComponent
    {A E : Type*} [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (h : IsTopologicallyFinitePresentation O A) :
    Module.FinitePresentation A (E ⧸ (Ideal.span {algebraMap O A ϖ}).primaryComponent E) := by
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact finitePresentation_quotient_primaryComponent_of_surjective ϖ hπ

/-! ### Adic completeness and closedness -/

omit [IsDomain O] [ValuationRing O] in
private theorem isPrecomplete_span_module_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module.Finite A E] {n : ℕ}
    {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π) :
    IsPrecomplete (Ideal.span {algebraMap O A ϖ}) E := by
  rw [ideal_span_algebraMap_eq_map]
  exact isPrecomplete_module_of_surjective (IsCompleteRankOneBase.isAdic (O := O) (ϖ := ϖ))
    (Submodule.fg_span_singleton ϖ) hπ

/-- *Finitely generated submodules of separated finite modules are closed* (Bosch–Lütkebohmert I,
Lemma 1.2(b)). In a {lean}`ϖ`-adically separated finite module {lean}`E` over a quotient {lean}`A`
of $`O\langle\xi_1, \ldots, \xi_n\rangle`, every finitely generated submodule {lean}`M` is closed
for the {lean}`ϖ`-adic module topology on {lean}`E`. -/
theorem isClosed_adicModuleTopology_of_fg_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [IsHausdorff (Ideal.span {algebraMap O A ϖ}) E] {n : ℕ}
    {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π)
    {M : Submodule A E} (hM : M.FG) :
    @IsClosed E ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) (M : Set E) := by
  have : Module.Finite A M := Module.Finite.iff_fg.mpr hM
  have : IsPrecomplete (Ideal.span {algebraMap O A ϖ}) M :=
    isPrecomplete_span_module_of_surjective ϖ hπ
  exact M.isClosed_adicModuleTopology_of_exists_inf_pow_smul_le _
    (exists_inf_pow_smul_le_of_surjective ϖ hπ M)

/-- If {lean}`M` is a finitely generated submodule of a {lean}`ϖ`-adically separated finite module
{lean}`E` over a quotient {lean}`A` of $`O\langle\xi_1, \ldots, \xi_n\rangle`, then $`E / M` is
{lean}`ϖ`-adically separated and complete. -/
theorem isAdicComplete_quotient_of_fg_of_surjective {A E : Type*} [CommRing A] [Algebra O A]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [IsHausdorff (Ideal.span {algebraMap O A ϖ}) E] {n : ℕ}
    {π : restrictedMvPowerSeriesCompletion n O →ₐ[O] A} (hπ : Function.Surjective π)
    {M : Submodule A E} (hM : M.FG) :
    IsAdicComplete (Ideal.span {algebraMap O A ϖ}) (E ⧸ M) where
  toIsHausdorff := M.isHausdorff_quotient_of_isClosed_adicModuleTopology _
    (isClosed_adicModuleTopology_of_fg_of_surjective ϖ hπ hM)
  toIsPrecomplete := isPrecomplete_span_module_of_surjective ϖ hπ

/-- *Algebras topologically of finite presentation are {lean}`ϖ`-adically separated and complete*
(Bosch–Lütkebohmert I, Proposition 1.1(c)). Because the presentation ideal in
$`O\langle\xi_1, \ldots, \xi_n\rangle` is finitely generated, it is closed for the {lean}`ϖ`-adic
topology without assuming {lean}`A` separated in advance. -/
theorem IsTopologicallyFinitePresentation.isAdicComplete {A : Type*} [CommRing A] [Algebra O A]
    (h : IsTopologicallyFinitePresentation O A) :
    IsAdicComplete (Ideal.span {algebraMap O A ϖ}) A := by
  obtain ⟨n, π, hπ, hker⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  set P := restrictedMvPowerSeriesCompletion n O
  have : IsAdicComplete (Ideal.span {algebraMap O P ϖ}) P := by
    rw [ideal_span_algebraMap_eq_map]
    exact isAdicComplete_restrictedMvPowerSeriesCompletion n
      (IsCompleteRankOneBase.isAdic (O := O) (ϖ := ϖ)) (Submodule.fg_span_singleton ϖ)
  have hQ : IsAdicComplete (Ideal.span {algebraMap O P ϖ}) (P ⧸ RingHom.ker π.toRingHom) :=
    isAdicComplete_quotient_of_fg_of_surjective ϖ (π := AlgHom.id O P) Function.surjective_id hker
  let e : (P ⧸ RingHom.ker π.toRingHom) ≃+* A := RingHom.quotientKerEquivOfSurjective hπ
  have hQ' : IsAdicComplete
      ((Ideal.span {algebraMap O P ϖ}).map (Ideal.Quotient.mk (RingHom.ker π.toRingHom)))
      (P ⧸ RingHom.ker π.toRingHom) :=
    (IsAdicComplete.map_algebraMap_iff (Ideal.span {algebraMap O P ϖ}) _).mpr hQ
  have hmap : ((Ideal.span {algebraMap O P ϖ}).map
      (Ideal.Quotient.mk (RingHom.ker π.toRingHom))).map e =
        Ideal.span {algebraMap O A ϖ} := by
    rw [← e.toRingHom_eq_coe, Ideal.map_map]
    have hcomp : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker π.toRingHom)) = π.toRingHom :=
      RingHom.ext fun _ ↦ rfl
    rw [hcomp, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (π.commutes ϖ)
  rw [← hmap]
  exact (IsAdicComplete.congr_ringEquiv _ e).mpr hQ'

/-- *Finitely presented modules over an algebra topologically of finite presentation are
{lean}`ϖ`-adically separated and complete* (Bosch–Lütkebohmert I, Corollary 1.4). -/
theorem IsTopologicallyFinitePresentation.isAdicComplete_of_finitePresentation {A E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.FinitePresentation A E]
    (h : IsTopologicallyFinitePresentation O A) :
    IsAdicComplete (Ideal.span {algebraMap O A ϖ}) E := by
  have := h.isAdicComplete ϖ
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin' A E
  have hker : (LinearMap.ker q).FG := Module.FinitePresentation.fg_ker q hq
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  have hQ : IsAdicComplete (Ideal.span {algebraMap O A ϖ}) ((Fin r → A) ⧸ LinearMap.ker q) :=
    isAdicComplete_quotient_of_fg_of_surjective ϖ hπ hker
  let eqv := q.quotKerEquivOfSurjective hq
  exact
    { toIsHausdorff := IsHausdorff.of_injective _ eqv.symm.toLinearMap eqv.symm.injective
      toIsPrecomplete := IsPrecomplete.of_surjective _ eqv.toLinearMap eqv.surjective }

/-- Every finitely generated submodule of a finitely presented module over an algebra topologically
of finite presentation is {lean}`ϖ`-adically separated and complete. -/
theorem IsTopologicallyFinitePresentation.isAdicComplete_submodule_of_fg {A E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.FinitePresentation A E]
    (h : IsTopologicallyFinitePresentation O A) {M : Submodule A E} (hM : M.FG) :
    IsAdicComplete (Ideal.span {algebraMap O A ϖ}) M := by
  have := h.isAdicComplete_of_finitePresentation (E := E) ϖ
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  rw [ideal_span_algebraMap_eq_map] at this ⊢
  exact isAdicComplete_submodule_of_fg_of_surjective
    (IsCompleteRankOneBase.isAdic (O := O) (ϖ := ϖ)) (Submodule.fg_span_singleton ϖ) hπ hM

/-- Every finitely generated submodule of a finitely presented module over an algebra topologically
of finite presentation is closed for the {lean}`ϖ`-adic module topology. -/
theorem IsTopologicallyFinitePresentation.isClosed_adicModuleTopology_of_fg {A E : Type*}
    [CommRing A] [Algebra O A] [AddCommGroup E] [Module A E] [Module.FinitePresentation A E]
    (h : IsTopologicallyFinitePresentation O A) {M : Submodule A E} (hM : M.FG) :
    @IsClosed E ((Ideal.span {algebraMap O A ϖ}).adicModuleTopology E) (M : Set E) := by
  have := h.isAdicComplete_of_finitePresentation (E := E) ϖ
  obtain ⟨n, π, hπ, -⟩ := (isTopologicallyFinitePresentation_iff O A).mp h
  exact isClosed_adicModuleTopology_of_fg_of_surjective ϖ hπ hM

end CompleteRankOneBase

end TauCeti.Huber

