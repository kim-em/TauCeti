/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
public import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral algebraic modular forms

Let $`j : \mathbb{C} \to F` be an embedding into an ultrametric normed field over $`\mathbb{Q}_p`,
for instance $`\mathbb{C} \to \mathbb{C}_p`, and let $`\mathcal{O} \subseteq \mathbb{C}` be the
valuation ring $`\{z \mid \lVert j(z) \rVert \le 1\}` ({name}`RingHom.integralScalarSubring`). On
the standard definite hermitian space of a CM field $`E` with a CM type $`\Phi`, a form of the
weight $`(\mu, e)` is integral at a base point $`d` if for every finite adelic point $`g` its value
$`\varphi(g)` has Weyl gauge at most $`1` at $`g \cdot d`. The gauge reads finite adelic points
through the embeddings $`j \circ \operatorname{conj} \circ \Phi_{\tau}`, because the weight
representation acts through the conjugates of the components $`\Phi_{\tau}`.

At a level that is integral at the primes induced by these embeddings, a form is integral at $`1`
exactly when the coordinates of its values at integral representatives of the classes lie in
$`\mathcal{O}`. Such representatives always exist
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn")}`TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`).

{name (scope := "TauCeti.RepresentationTheory.Coinduced.Integral.At")}`Representation.coindIntegralAt`
is the same condition for a coefficient space with an action of the finite adelic group itself. The
gauge needs no such action, so $`j` need not be surjective here.

## Main definitions

* {forward}`TauCeti.CMType.integralFormsAt`: the $`\mathcal{O}`-module of coinduced functions of
  gauge at most $`1` at a base point.
* {forward}`TauCeti.CMType.integralFormsOfLevel`: the $`\mathcal{O}`-module of forms of a level of
  gauge at most $`1` at the base point $`1`.

## Main results

* {forward}`TauCeti.CMType.coords_coefficientRep_schurWeightRep_standard`: rational points act on
  coordinates through the conjugates of the embeddings of the CM type.
* {forward}`TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep`: integrality is tested on the
  coordinates of the values at integral representatives.

## Provenance

This follows the source's gauge bound predicate and [New.integralFormsAt][PAdicGauge-176] of
[grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean][PAdicGauge] and
[New.Data.integralSourceForms][MarkedPrimes-74] of
[grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes], in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[PAdicGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean
[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
[PAdicGauge-176]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L176
[MarkedPrimes-74]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L74
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- A rational point of the standard space acts on the coordinates of the weight $`(\mu, e)` by the
matrix of {name}`TauCeti.DualWeylModule.prodSchurRep` at its images under the conjugates of the
embeddings of the CM type. -/
theorem coords_coefficientRep_schurWeightRep_standard (γ : unitaryGroupOf (X).gram)
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ((X).coefficientRep ρ γ ξ).coords =
      (prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
        GeneralLinearGroup.map (ComplexEmbedding.conjugate (Φ.embedding τ))
          (γ : GL (Fin n) E)).val *ᵥ ξ.coords := by
  rw [FramedHermitianSpace.coefficientRep_apply, coords_schurWeightRep_apply]
  congr 3
  funext τ
  ext a b
  simp [GeneralLinearGroup.map_apply, FramedHermitianSpace.coe_infiniteRationalEmbedding,
    ComplexEmbedding.conjugate_coe_eq]

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
-- The primes of `E` induced by the embeddings `σ τ`.
local notation "𝔓" => Set.range fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

/-- The $`\mathcal{O}`-module of the coinduced functions $`\varphi` of the weight $`(\mu, e)` that
are integral at the base point {lean}`d`: for every finite adelic point $`g`, the value
$`\varphi(g)` has gauge at most $`1` at $`g \cdot d`. -/
noncomputable def integralFormsAt (d : finiteAdelicUnitaryGroup E (Fin n)) :
    Submodule 𝒪 (coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)) where
  carrier := {φ | ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d)
    (φ.val g).coords ≤ 1}
  zero_mem' g := by simp
  add_mem' hφ hψ g := by
    simpa using (isNonarchimedean_weylGauge _ _ _).trans (max_le (hφ g) (hψ g))
  smul_mem' a φ hφ g := by
    rw [← algebraMap_smul ℂ a φ, Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul,
      weylGauge_smul, Algebra.algebraMap_ofSubsemiring_apply]
    exact (mul_le_of_le_one_left (apply_nonneg _ _)
      (RingHom.mem_integralScalarSubring.1 a.property)).trans (hφ g)

/-- A coinduced function is integral at {lean}`d` exactly when its value at every $`g` has gauge at
most $`1` at $`g \cdot d`. -/
@[simp]
theorem mem_integralFormsAt {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    φ ∈ Φ.integralFormsAt μ e p j d ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d) (φ.val g).coords ≤ 1 :=
  Iff.rfl

variable (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))

/-- The $`\mathcal{O}`-module of the *integral forms* of weight $`(\mu, e)`, level {lean}`K` and
trivial character: those of gauge at most $`1` at the base point $`1`. -/
noncomputable def integralFormsOfLevel :
    Submodule 𝒪 ((X).algebraicModularFormsOfLevel ρ K 1) :=
  (Φ.integralFormsAt μ e p j 1).comap
    (((X).algebraicModularFormsOfLevel ρ K 1).subtype.restrictScalars 𝒪)

variable {K}

/-- A form is integral exactly when its value at every finite adelic point $`g` has gauge at most
$`1` at $`g`. -/
@[simp]
theorem mem_integralFormsOfLevel {φ : (X).algebraicModularFormsOfLevel ρ K 1} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords ≤ 1 := by
  simp [integralFormsOfLevel]

local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n))) K

/-- Let the level {lean}`K` be integral at the primes that the embeddings induce. Then a form is
integral exactly when its values at representatives integral at these primes have coordinates in
$`\mathcal{O}`. -/
theorem mem_integralFormsOfLevel_iff_forall_rep {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hKp : K ≤ integralOn E (Fin n) 𝔓)
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n) 𝔓)
    {φ : (X).algebraicModularFormsOfLevel ρ K 1} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 := by
  simp only [RingHom.mem_integralScalarSubring]
  have hrep (q : Classes) := weylGauge_padicComponents_le_one_iff p σ (j := j) (μ := μ) (e := e)
    (hcp q) (φ.val.val (c q)).coords
  rw [mem_integralFormsOfLevel]
  refine ⟨fun h q ↦ (hrep q).1 (h (c q)), fun h g ↦ ?_⟩
  -- The gauge of the value is constant on the class `Γ c(q) K` of `g`.
  rw [← (X).finiteRationalEmbedding_classRationalPart_mul_rep_mul K hc g,
    (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 φ.property).2, MonoidHom.one_apply, one_smul,
    mem_coindV.1 φ.val.property, coords_coefficientRep_schurWeightRep_standard,
    weylGauge_padicComponents_mul p σ _ (hKp (Subtype.property _)),
    weylGauge_padicComponents_finiteRationalEmbedding_mul]
  exact (hrep _).2 (h _)

end TauCeti.CMType
