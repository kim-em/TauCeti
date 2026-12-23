/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity
import scripts.DocRoles

set_option doc.verso true

/-!
# Global reciprocity for isogeny Selmer groups

For an isogeny $`\varphi : E_1 \to E_2` of elliptic curves over a number field $`K` and its dual
$`\hat{\varphi} : E_2 \to E_1`, global reciprocity for the isogeny Weil cup product (in
{name}`TauCeti.Isogeny`:
{name (full := TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero)}`sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero`
and
{name (full := TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero)}`sum_ringEquivCongr_localTateKerWeilPairing_eq_zero`)
turns local orthogonality of the Selmer conditions into global orthogonality between $`S`-relaxed
$`\varphi`-Selmer classes and $`S`-relaxed $`\hat{\varphi}`-Selmer classes:

Specialised to the $`S`-relaxed $`\varphi`- and $`\hat{\varphi}`-Selmer structures, every
$`S`-relaxed $`\varphi`-Selmer class pairs to zero summed over $`S` with every $`S`-relaxed
$`\hat{\varphi}`-Selmer class
({forward}`TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt`),
and in particular with every unrelaxed class in $`\operatorname{Sel}_{\hat{\varphi}}(E_2/K)` — see
{forward (full := TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup)}`sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup`
in {name}`TauCeti.Isogeny`. For a single finite place $`v_0`, any
$`\{\operatorname{inl}(v_0)\}`-relaxed $`\varphi`-Selmer class is locally orthogonal at $`v_0` to
every $`\{\operatorname{inl}(v_0)\}`-relaxed $`\hat{\varphi}`-Selmer class and every class in
$`\operatorname{Sel}_{\hat{\varphi}}(E_2/K)`
({forward}`TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton`
and
{forward (full := TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton_of_mem_selmerGroup)}`localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton_of_mem_selmerGroup`).

This is the global reciprocity half of the Poitou–Tate / Greenberg–Wiles comparison between
$`\operatorname{Sel}_{\varphi}(E_1/K)` and $`\operatorname{Sel}_{\hat{\varphi}}(E_2/K)` used in
Cassels' theorem on the isogeny invariance of the Birch–Swinnerton-Dyer quotient.

## Main results

* {forward}`TauCeti.Isogeny.mem_selmerGroup_relaxedAt_iff`: membership in the $`S`-relaxed
  $`\varphi`-Selmer group via vanishing of {name (full := WeierstrassCurve.pointRes)}`pointRes` at
  finite places outside $`S` and at infinite places.
* {forward}`TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt`,
  {forward}`TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt`,
  {forward}`TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton`,
  and their specializations to $`\operatorname{Sel}_{\hat{\varphi}}(E_2/K)`
  ({forward}`TauCeti.Isogeny.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup`,
  {forward}`TauCeti.Isogeny.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup`
  and
  {forward}`TauCeti.Isogeny.localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton_of_mem_selmerGroup`):
  global orthogonality of $`S`-relaxed $`\varphi`-Selmer classes against $`S`-relaxed and unrelaxed
  $`\hat{\varphi}`-Selmer classes.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
* J. S. Milne, _Arithmetic Duality Theorems_, second edition, I, §4.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.7.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open Hom (ofIsogeny)

/-! ### Global orthogonality of relaxed $`\varphi`- and $`\hat{\varphi}`-Selmer groups -/

section NumberField

variable {K : Type*} [Field K] [NumberField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- An {lean}`S`-relaxed {lean}`φ`-Selmer class is precisely a class in $`H^1(K, E_1[\varphi])`
whose image under {name}`pointRes` after pushing forward to $`E_1` vanishes at every finite place
outside {lean}`S` and at every infinite place. -/
theorem mem_selmerGroup_relaxedAt_iff
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup ↔
      (∀ v ∉ S, W₁.pointRes (τ (.inl v))
        (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0) ∧
      (∀ w : InfinitePlace K, W₁.pointRes (τ (.inr w))
        (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology a) = 0) := by
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
  simp only [selmerStructure_localization, selmerStructure_localCondition,
    mem_localKummerCondition_iff, pointRes_kerCoeffIncl]
  refine ⟨fun h ↦ ⟨fun v hv ↦ h (.inl v) (by simpa using hv), fun w ↦ h (.inr w) (by simp)⟩, ?_⟩
  rintro ⟨hv, hw⟩ (v | w) hp
  · exact hv v (by simpa using hp)
  · exact hw w

end NumberField

section Global

variable {K : Type} [Field K] [NumberField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *Global Selmer reciprocity in $`\mathbb{Q}/\mathbb{Z}`.* If {lean}`a` belongs to the
{lean}`S`-relaxed {lean}`φ`-Selmer group and {lean}`b` belongs to the {lean}`S`-relaxed
$`\hat{\varphi}`-Selmer group (local conditions relaxed at the finite places in {lean}`S` and kept
outside {lean}`S` and at every infinite place), then the sum over $`v \in S` of their
$`\mathbb{Q}/\mathbb{Z}`-valued local Tate pairings vanishes. -/
theorem sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup)
    (hb : b ∈ ((φ.dual.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup) :
    ∑ v ∈ S,
      ZMod.toRatAddCircle (φ.baseChange (v.adicCompletion K)).degree
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ (.inl v)) a) (φ.dualKerRes (τ (.inl v)) b)) = 0 := by
  have ha' := (φ.mem_selmerGroup_relaxedAt_iff τ S).1 ha
  have hb' := (φ.dual.mem_selmerGroup_relaxedAt_iff τ S).1 hb
  exact φ.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero a b
    (fun v ↦ τ (.inl v)) (fun w ↦ τ (.inr w)) S ha'.1 hb'.1 ha'.2 hb'.2

/-- *Global Selmer reciprocity in $`\mathbb{Q}/\mathbb{Z}` against
$`\operatorname{Sel}_{\hat{\varphi}}`.* If {lean}`a` belongs to the {lean}`S`-relaxed
{lean}`φ`-Selmer group and {lean}`b ∈ φ.dual.selmerGroup τ`, then the sum over $`v \in S` of their
$`\mathbb{Q}/\mathbb{Z}`-valued local Tate pairings vanishes. -/
theorem
  sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup)
    (hb : b ∈ φ.dual.selmerGroup τ) :
    ∑ v ∈ S,
      ZMod.toRatAddCircle (φ.baseChange (v.adicCompletion K)).degree
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ (.inl v)) a) (φ.dualKerRes (τ (.inl v)) b)) = 0 :=
  φ.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt τ S ha
    (φ.dual.selmerGroup_le_selmerGroup_relaxedAt τ _ hb)

/-- *Global Selmer reciprocity in $`\mathbb{Z}/(\deg \varphi)\mathbb{Z}`.* If {lean}`a` belongs to
the {lean}`S`-relaxed {lean}`φ`-Selmer group and {lean}`b` belongs to the {lean}`S`-relaxed
$`\hat{\varphi}`-Selmer group, then the sum over $`v \in S` of their local Tate pairings in
{lean}`ZMod φ.degree` vanishes. -/
theorem sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup)
    (hb : b ∈ ((φ.dual.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup) :
    ∑ v ∈ S,
      ZMod.ringEquivCongr (φ.degree_baseChange (K := v.adicCompletion K))
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ (.inl v)) a) (φ.dualKerRes (τ (.inl v)) b)) = 0 :=
  have ha' := (φ.mem_selmerGroup_relaxedAt_iff τ S).1 ha
  have hb' := (φ.dual.mem_selmerGroup_relaxedAt_iff τ S).1 hb
  φ.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero a b
    (fun v ↦ τ (.inl v)) (fun w ↦ τ (.inr w)) S ha'.1 hb'.1 ha'.2 hb'.2

/-- *Global Selmer reciprocity in $`\mathbb{Z}/(\deg \varphi)\mathbb{Z}` against
$`\operatorname{Sel}_{\hat{\varphi}}`.* If {lean}`a` belongs to the {lean}`S`-relaxed
{lean}`φ`-Selmer group and {lean}`b ∈ φ.dual.selmerGroup τ`, then the sum over $`v \in S` of their
local Tate pairings in {lean}`ZMod φ.degree` vanishes. -/
theorem
  sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_of_mem_selmerGroup
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))).selmerGroup)
    (hb : b ∈ φ.dual.selmerGroup τ) :
    ∑ v ∈ S,
      ZMod.ringEquivCongr (φ.degree_baseChange (K := v.adicCompletion K))
        ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
          (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
          (φ.kerRes (τ (.inl v)) a) (φ.dualKerRes (τ (.inl v)) b)) = 0 :=
  φ.sum_ringEquivCongr_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt τ S ha
    (φ.dual.selmerGroup_le_selmerGroup_relaxedAt τ _ hb)

/-- *Single-place Selmer orthogonality.* Two global classes $`a \in H^1(K, E_1[\varphi])` and
$`b \in H^1(K, E_2[\hat{\varphi}])` satisfying their respective local Selmer conditions at every
place except possibly a single finite place {lean}`v₀` are locally orthogonal at {lean}`v₀`. -/
theorem localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (v₀ : HeightOneSpectrum (𝓞 K))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt {Sum.inl v₀}).selmerGroup)
    (hb : b ∈ ((φ.dual.selmerStructure τ).relaxedAt {Sum.inl v₀}).selmerGroup) :
    (φ.baseChange (v₀.adicCompletion K)).localTateKerWeilPairing
      (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v₀.adicCompletion K)).degree_ne_zero)
      (φ.kerRes (τ (.inl v₀)) a) (φ.dualKerRes (τ (.inl v₀)) b) = 0 := by
  have ha' : a ∈ ((φ.selmerStructure τ).relaxedAt
      (Sum.inl '' (({v₀} : Finset (HeightOneSpectrum (𝓞 K))) :
        Set (HeightOneSpectrum (𝓞 K))))).selmerGroup := by
    simpa using ha
  have hb' : b ∈ ((φ.dual.selmerStructure τ).relaxedAt
      (Sum.inl '' (({v₀} : Finset (HeightOneSpectrum (𝓞 K))) :
        Set (HeightOneSpectrum (𝓞 K))))).selmerGroup := by
    simpa using hb
  have hsum :=
    φ.sum_toRatAddCircle_localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt τ {v₀}
      ha' hb'
  rw [Finset.sum_singleton] at hsum
  exact (ZMod.toRatAddCircle_eq_zero _).mp hsum

/-- *Single-place Selmer orthogonality against $`\operatorname{Sel}_{\hat{\varphi}}`.* A global
class $`a \in H^1(K, E_1[\varphi])` satisfying its local Selmer conditions everywhere except
possibly at {lean}`v₀` is locally orthogonal at {lean}`v₀` to every class
{lean}`b ∈ φ.dual.selmerGroup τ`. -/
theorem localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton_of_mem_selmerGroup
    (τ : ∀ p : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure p.Completion)
    (v₀ : HeightOneSpectrum (𝓞 K))
    {a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    {b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (ha : a ∈ ((φ.selmerStructure τ).relaxedAt {Sum.inl v₀}).selmerGroup)
    (hb : b ∈ φ.dual.selmerGroup τ) :
    (φ.baseChange (v₀.adicCompletion K)).localTateKerWeilPairing
      (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v₀.adicCompletion K)).degree_ne_zero)
      (φ.kerRes (τ (.inl v₀)) a) (φ.dualKerRes (τ (.inl v₀)) b) = 0 :=
  φ.localTateKerWeilPairing_eq_zero_of_mem_selmerGroup_relaxedAt_singleton τ v₀ ha
    (φ.dual.selmerGroup_le_selmerGroup_relaxedAt τ _ hb)

end Global

end TauCeti.Isogeny

end
