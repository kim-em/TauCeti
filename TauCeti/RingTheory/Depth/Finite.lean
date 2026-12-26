/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Finiteness.Action
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.LocalRing.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Depth along a finite ring map

Let $`R` be a Noetherian local ring with maximal ideal $`\mathfrak{m}`, let $`S` be a finite
$`R`-algebra and let $`N` be a finite $`S`-module. The depth of $`N` as an $`R`-module, that is its
$`\mathfrak{m}`-depth, is the minimum of the depths of the localizations $`N_{\mathfrak{n}}` over
the maximal ideals $`\mathfrak{n}` of $`S` (Stacks, Lemma 10.72.11 (0AUK)). So a lower bound on the
depth over the local ring $`R` is the same as the same lower bound at every closed point of the
semi-local scheme $`\operatorname{Spec} S`. For instance, if $`R` has depth at least two and $`S` is
free over $`R`, then every localization of $`S` at a maximal ideal has depth at least two.

## Main results

* {forward}`IsLocalRing.depth_eq_zero_iff_exists_isMaximal`: $`N` has depth zero over $`R` if and
  only if some localization $`N_{\mathfrak{n}}` at a maximal ideal of $`S` has depth zero; this
  holds for every $`S`-module $`N`.
* {forward}`IsLocalRing.le_depth_iff_forall_isMaximal`: $`n \le \operatorname{depth}(N)` over $`R`
  if and only if $`n \le \operatorname{depth}(N_{\mathfrak{n}})` for every maximal ideal
  $`\mathfrak{n}` of $`S`.
* {forward}`IsLocalRing.depth_eq_iInf_localization_maximal`: the depth of $`N` over $`R` is the
  infimum of the depths of the localizations $`N_{\mathfrak{n}}` (Stacks, Lemma 10.72.11 (0AUK)).
* {forward}`TauCeti.depth_eq_depth_of_restrictScalars_finite`: restriction of scalars preserves
  depth for a module finite over the local base.

## Proof

The maximal ideals of $`S` are the primes lying over $`\mathfrak{m}`, because $`S` is integral over
$`R`. So $`\mathfrak{m}` is an associated prime of $`N` over $`R` if and only if some maximal ideal
of $`S` is an associated prime of $`N` over $`S`, which gives the case of depth zero. Otherwise some
$`x \in \mathfrak{m}` is $`N`-regular, and dividing by $`x` lowers both the depth over $`R` and
every depth $`\operatorname{depth}(N_{\mathfrak{n}})` by exactly one, which gives the general case
by induction.

For a nonzero module finite over $`R`, its annihilator quotient of $`S` is again local and is finite
over $`R` by {name}`Module.isNoetherian_quotient_annihilator`. The finite-map and surjective depth
comparisons then give the restriction-of-scalars equality. The zero module has infinite depth
over both rings.

## References

* [Stacks Project, Lemma 10.72.11](https://stacks.math.columbia.edu/tag/0AUK)
-/

public section

universe u v w

open IsLocalRing Pointwise

namespace IsLocalRing

section Semilocal

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
  [Module.Finite R S]

variable [IsNoetherianRing R] [Small.{w} R] {N : Type w} [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

/-- Let {lean}`S` be a finite algebra over a Noetherian local ring {lean}`R` and {lean}`N` an
{lean}`S`-module. Then {lean}`N` has depth zero over {lean}`R` if and only if its localization at
some maximal ideal of {lean}`S` has depth zero. -/
theorem depth_eq_zero_iff_exists_isMaximal :
    depth (ModuleCat.of R N) = 0 ↔ ∃ (𝔫 : Ideal S) (_ : 𝔫.IsMaximal),
      depth (ModuleCat.of (Localization.AtPrime 𝔫) (LocalizedModule 𝔫.primeCompl N)) = 0 := by
  have : IsNoetherianRing S := .of_finite R S
  rw [Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (IsNoetherian.noetherian _)]
  refine ⟨fun h ↦ ?_, fun ⟨𝔫, _, h𝔫⟩ ↦ ?_⟩
  · obtain ⟨𝔫, h𝔫, hcomap⟩ := IsAssociatedPrime.exists_isAssociatedPrime_comap_eq (S := S) h
    have := h𝔫.isPrime
    -- `𝔫` lies over the maximal ideal of `R`, so it is maximal since `S` is integral over `R`.
    have : 𝔫.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) 𝔫
      (by rw [Ideal.under_def, hcomap]; exact maximalIdeal.isMaximal R)
    exact ⟨𝔫, this, (Ideal.FG.depth_localizedModule_eq_zero_iff (IsNoetherian.noetherian 𝔫)).2 h𝔫⟩
  · have hass :=
      (Ideal.FG.depth_localizedModule_eq_zero_iff (M := N) (IsNoetherian.noetherian 𝔫)).1 h𝔫
    exact Ideal.comap_eq_maximalIdeal_of_isIntegral (R := R) 𝔫 ▸ IsAssociatedPrime.comap hass

variable [Module.Finite S N]

/-- The localizations $`N_{\mathfrak{n}}` at maximal ideals, for a finite {lean}`S`-module
{lean}`N`, and the {lean}`R`-module {lean}`N` satisfy the same lower bounds
$`n \le \operatorname{depth}` for natural numbers {lean}`n`. -/
private theorem natCast_le_depth_iff (n : ℕ) :
    (n : ℕ∞) ≤ depth (ModuleCat.of R N) ↔ ∀ (𝔫 : Ideal S) [𝔫.IsMaximal],
      (n : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime 𝔫)
        (LocalizedModule 𝔫.primeCompl N)) := by
  induction n generalizing N with
  | zero => simp
  | succ n ih =>
    have : IsNoetherianRing S := .of_finite R S
    have : Module.Finite R N := .trans S N
    by_cases h0 : depth (ModuleCat.of R N) = 0
    · -- Both sides fail: some localization at a maximal ideal has depth zero too.
      obtain ⟨𝔫, _, h𝔫⟩ := depth_eq_zero_iff_exists_isMaximal (S := S).1 h0
      rw [h0]
      exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd (h𝔫 ▸ h 𝔫) (by simp)⟩
    -- Otherwise the maximal ideal of `R` contains an `N`-regular element `x`.
    obtain ⟨x, hx, reg⟩ := exists_isSMulRegular_of_depth_ne_zero h0
    let y := algebraMap R S x
    have regS : IsSMulRegular N y := fun a b hab ↦ reg (by simpa [y] using hab)
    -- Dividing by `x` over `R` and by its image `y` over `S` give the same `R`-module.
    have hquot : x • (⊤ : Submodule R N) = (y • (⊤ : Submodule S N)).restrictScalars R := by
      ext z
      simp [y, Submodule.mem_smul_pointwise_iff_exists]
    let e : QuotSMulTop x N ≃ₗ[R] QuotSMulTop y N :=
      Submodule.quotEquivOfEq _ _ hquot ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv R _
    -- Both depths drop by exactly one, so the bound `n + 1` becomes the bound `n` on `N ⧸ y N`.
    have hR := depth_quotSMulTop_succ_eq_depth reg hx
    rw [depth_eq_of_linearEquiv e] at hR
    rw [← hR, Nat.cast_succ, ENat.add_le_add_iff_right ENat.one_ne_top,
      @ih (QuotSMulTop y N) _ _ _ _ _]
    refine forall_congr' fun 𝔫 ↦ forall_congr' fun _ ↦ ?_
    have hy : y ∈ 𝔫 := by
      rw [← Ideal.mem_comap, Ideal.comap_eq_maximalIdeal_of_isIntegral]
      exact hx
    rw [← TauCeti.depth_localizedModule_quotSMulTop_add_one regS 𝔫 hy,
      ENat.add_le_add_iff_right ENat.one_ne_top]

/-- Let {lean}`S` be a finite algebra over a Noetherian local ring {lean}`R` and {lean}`N` a finite
{lean}`S`-module. A lower bound holds for the depth of {lean}`N` over {lean}`R` if and only if it
holds for the depth of the localization of {lean}`N` at every maximal ideal of {lean}`S`. -/
theorem le_depth_iff_forall_isMaximal (n : ℕ∞) :
    n ≤ depth (ModuleCat.of R N) ↔ ∀ (𝔫 : Ideal S) [𝔫.IsMaximal],
      n ≤ depth (ModuleCat.of (Localization.AtPrime 𝔫) (LocalizedModule 𝔫.primeCompl N)) := by
  refine ⟨fun h 𝔫 _ ↦ ENat.forall_natCast_le_iff_le.1 fun k hk ↦
    (natCast_le_depth_iff k).1 (hk.trans h) 𝔫, fun h ↦ ENat.forall_natCast_le_iff_le.1 fun k hk ↦
      (natCast_le_depth_iff k).2 fun 𝔫 _ ↦ hk.trans (h 𝔫)⟩

/-- *Depth along a finite ring map.* Let {lean}`S` be a finite algebra over a Noetherian local ring
{lean}`R` and {lean}`N` a finite {lean}`S`-module. The depth of {lean}`N` as an {lean}`R`-module is
the infimum of the depths of its localizations at the maximal ideals of {lean}`S`. -/
@[stacks 0AUK]
theorem depth_eq_iInf_localization_maximal :
    depth (ModuleCat.of R N) = ⨅ 𝔫 : MaximalSpectrum S,
      depth (ModuleCat.of (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl N)) :=
  eq_of_forall_le_iff fun n ↦ by
    rw [le_depth_iff_forall_isMaximal (S := S), le_iInf_iff]
    exact ⟨fun h 𝔫 ↦ h 𝔫.asIdeal, fun h 𝔫 _ ↦ h ⟨𝔫, ‹_›⟩⟩

end Semilocal

end IsLocalRing

namespace TauCeti

/-- Let {lean}`S` be a local {lean}`R`-algebra over a Noetherian local ring {lean}`R`. An
{lean}`S`-module {lean}`M` that is finite over {lean}`R` by restriction of scalars has equal depths
over {lean}`R` and {lean}`S`, without assuming that {lean}`S` is finite over {lean}`R`.
{name}`IsLocalRing.depth_eq_depth_of_surjective` identifies the depths over {lean}`S` and over
{lean}`S ⧸ Module.annihilator S M`. -/
theorem depth_eq_depth_of_restrictScalars_finite {R : Type u} {S : Type v} {M : Type w}
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [Small.{w} R] [Small.{w} S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite R M] :
    depth (ModuleCat.of R M) = depth (ModuleCat.of S M) := by
  cases subsingleton_or_nontrivial M
  · rw [depth_eq_top_of_subsingleton, depth_eq_top_of_subsingleton]
  let B := S ⧸ Module.annihilator S M
  have hAnn : Module.annihilator S M ≠ ⊤ :=
    fun h ↦ (not_subsingleton M) (Module.annihilator_eq_top_iff.mp h)
  have hSurj : Function.Surjective (algebraMap S B) := by
    simpa only [B, Ideal.Quotient.algebraMap_eq] using
      (Ideal.Quotient.mk_surjective (I := Module.annihilator S M))
  have : IsLocalRing B := isLocalRing_quotient hAnn
  let torsion := Module.isTorsionBySet_annihilator S M
  let : Module B M := torsion.module
  have : IsScalarTower S B M := torsion.isScalarTower
  have : IsScalarTower R B M := .to₁₃₄ R S B M
  have : IsNoetherian R B := Module.isNoetherian_quotient_annihilator R S M
  have : Module.Finite R B := inferInstance
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite R B M
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  calc
    depth (ModuleCat.of R M) = depth (ModuleCat.of B M) :=
      (depth_eq_iInf_localization_maximal (R := R) (S := B) (N := M)).trans
        (depth_eq_iInf_localization_maximal (R := B) (S := B) (N := M)).symm
    _ = depth (ModuleCat.of S M) := (depth_eq_depth_of_surjective hSurj).symm

end TauCeti
