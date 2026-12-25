/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gauge
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic components and the Weyl gauge of a finite adelic unitary point

Let $`\sigma \tau : E \to F` be a family of embeddings of a CM field into a normed field over
$`\mathbb{Q}_p`. Each of them extends to the finite adeles of $`E` through the completion at the
prime above $`p` that it induces, so a finite adelic unitary point $`g` has a matrix over $`F` for
each $`\tau`. This file defines this homomorphism and evaluates the Weyl gauge
{name}`TauCeti.DualWeylModule.weylGauge` along it.

A rational point of the standard space is read through the embeddings themselves, and a point is
read at $`\tau` in the invertible matrices over the closed unit ball of $`F` exactly when it is
integral at the prime that $`\sigma \tau` induces. Hence the gauge does not change when a rational
point moves both the point and the vector, or when the point is multiplied on the right by a point
integral above $`p`; and at a point integral above $`p` the gauge is at most $`1` exactly when all
coordinates have norm at most $`1`.

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.padicComponents`: a finite adelic unitary point read at
  each embedding of a family.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.padicComponents_finiteRationalEmbedding_standard`: the
  components of a rational point of the standard space.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.padicComponents_mem_range_iff`: the points with
  integral components.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_finiteRationalEmbedding_mul`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_mul`: invariance of the gauge
  under rational points and under points integral above $`p`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_le_one_iff`: gauge at most
  $`1` at a point integral above $`p`.

## Provenance

This follows the adelic homomorphism in the source's New.weylGauge, and the source's
New.integralAbove, of
[src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean][SmoothAlgebraicForms], and the source's
lemma New.adeleExtension\_mem\_intGL, the source's lemma New.weylGauge\_embFin, the source's lemma
New.weylGauge\_mul\_of\_mem\_integralAbove and the source's lemma New.weylGauge\_le\_one\_iff of
[src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean][PAdicGauge], in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[SmoothAlgebraicForms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean
[PAdicGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F)

/-- A finite adelic unitary point read at each embedding $`\sigma \tau` of a family. -/
noncomputable def padicComponents : finiteAdelicUnitaryGroup E ι →* T → GL ι F :=
  MonoidHom.pi fun τ ↦ (GeneralLinearGroup.map ((σ τ).finiteAdeleRingExtension p)).comp
    (finiteAdelicUnitaryGroup E ι).subtype

/-- The component at {lean}`τ` is the entrywise image under the adelic extension of {lean}`σ τ`. -/
theorem padicComponents_apply (g : finiteAdelicUnitaryGroup E ι) (τ : T) :
    padicComponents p σ g τ =
      GeneralLinearGroup.map ((σ τ).finiteAdeleRingExtension p) g.val :=
  (rfl)

/-- Rational points of the standard space are read through the embeddings themselves. -/
@[simp]
theorem padicComponents_finiteRationalEmbedding_standard
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E ι).gram) (τ : T) :
    padicComponents p σ ((FramedHermitianSpace.standard E ι).finiteRationalEmbedding γ) τ =
      GeneralLinearGroup.map (σ τ) (γ : GL ι E) := by
  rw [padicComponents_apply, FramedHermitianSpace.coe_finiteRationalEmbedding]
  ext i j
  simp

/-- The component at {lean}`τ` is an invertible matrix over the closed unit ball exactly when the
point is integral at the prime that {lean}`σ τ` induces. -/
theorem padicComponents_mem_range_iff [IsUltrametricDist F] (g : finiteAdelicUnitaryGroup E ι)
    (τ : T) :
    padicComponents p σ g τ ∈
        (GeneralLinearGroup.map (n := ι) (Subring.unitClosedBall F).subtype).range ↔
      proj E ι ((σ τ).padicPrime p) g ∈ (GeneralLinearGroup.map (n := ι)
        (((σ τ).padicPrime p).adicCompletionIntegers E).subtype).range := by
  rw [padicComponents_apply, RingHom.map_finiteAdeleRingExtension_mem_range_iff, proj_eq_map]

/-- A point integral at all primes above {lean}`p` is integral at the primes that the embeddings
induce. -/
theorem integralOn_above_le_integralOn_range_padicPrime {F : Type*} [NormedDivisionRing F]
    [NormedAlgebra ℚ_[p] F] (σ : T → E →+* F) :
    integralOn E ι {w | (p : 𝓞 E) ∈ w.asIdeal} ≤
      integralOn E ι (Set.range fun τ ↦ (σ τ).padicPrime p) :=
  integralOn_antitone (Set.range_subset_iff.2 fun τ ↦ (σ τ).natCast_p_mem_padicPrime p)

variable {S : Type*} [CommRing S] {j : S →+* F} [Fintype T] [DecidableEq T] {n : ℕ}
  {μ : T → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {e : T → ℤ}

/-- The gauge is unchanged by right multiplication by a point integral at the primes that the
embeddings induce, in particular by a point integral above {lean}`p`. -/
theorem weylGauge_padicComponents_mul (g : finiteAdelicUnitaryGroup E (Fin n))
    {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) (Set.range fun τ ↦ (σ τ).padicPrime p)) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * k) =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  choose u hu using fun τ ↦
    (padicComponents_mem_range_iff p σ k τ).2 (mem_integralOn_iff.1 hk _ ⟨τ, rfl⟩)
  exact weylGauge_mul_of_integral (N := fun _ ↦ n) g u hu

/-- At a point integral at the primes that the embeddings induce, in particular at a point integral
above {lean}`p`, gauge at most $`1` means integral coordinates. -/
theorem weylGauge_padicComponents_le_one_iff {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) (Set.range fun τ ↦ (σ τ).padicPrime p))
    (ξ : (∀ τ, BoundedSSYT n (μ τ)) → S) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) k ξ ≤ 1 ↔ ∀ A, ‖j (ξ A)‖ ≤ 1 := by
  rw [← one_mul k, weylGauge_padicComponents_mul p σ 1 hk, weylGauge_one_apply,
    pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Function.comp_apply]

/-- Let the embeddings factor as $`j \circ \varphi \tau` through the coefficient ring. Then the
gauge is unchanged when a rational point of the standard space moves both the point and the vector,
the vector through the maps $`\varphi \tau`. For another frame $`x` the point would act through
$`x^{-1} \cdot \gamma \cdot x`. -/
theorem weylGauge_padicComponents_finiteRationalEmbedding_mul (φ : T → E →+* S)
    (g : finiteAdelicUnitaryGroup E (Fin n))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram)
    (ξ : (∀ τ, BoundedSSYT n (μ τ)) → S) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p fun τ ↦ j.comp (φ τ))
        ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ * g)
        ((prodSchurRep (N := fun _ ↦ n) μ e
          fun τ ↦ GeneralLinearGroup.map (φ τ) (γ : GL (Fin n) E)).val *ᵥ ξ) =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p fun τ ↦ j.comp (φ τ)) g ξ := by
  have h : padicComponents p (fun τ ↦ j.comp (φ τ))
      ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ) =
        fun τ ↦ GeneralLinearGroup.map j (GeneralLinearGroup.map (φ τ) (γ : GL (Fin n) E)) := by
    funext τ
    rw [padicComponents_finiteRationalEmbedding_standard, GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply]
  refine weylGauge_mul_apply_of_comp_eq (N := fun _ ↦ n) _ g ?_
  rw [h, prodSchurRep_map (N := fun _ ↦ n), GeneralLinearGroup.val_map_apply]
  exact funext fun A ↦ RingHom.map_mulVec j _ ξ A

end TauCeti.finiteAdelicUnitaryGroup
