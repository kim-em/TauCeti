/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Map
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the HKR maps

For a homomorphism $`f \colon A \to A'` of commutative $`R`-algebras, the antisymmetrization map
$`\varepsilon_n \colon \bigwedge_A^n \Omega_{A/R} \to \operatorname{HH}_n(A/R)` and the HKR
projection $`\pi_n` are natural: the map induced by $`f` on normalized Hochschild homology sends
$`\varepsilon_n \omega` to $`\varepsilon_n(f^* \omega)`, where $`f^*` is the pullback of
differential forms, and $`\pi_n` intertwines the map induced on chains with $`f^*`.

## Main results

* {forward}`TauCeti.normalizedHochschildChains.map_antisymmetrizedChain`,
  {forward}`TauCeti.normalizedHochschildChains.homologyMap_antisymmetrizedClass`: naturality of the
  antisymmetrized chains and classes.
* {forward}`TauCeti.normalizedHochschildChains.homologyMap_hkrAntisymmetrization`: naturality of
  $`\varepsilon_n`.
* {forward}`TauCeti.normalizedHochschildChains.hkrProjection_map`,
  {forward}`TauCeti.normalizedHochschildChains.hkrHomologyProjection_homologyMap`: naturality of
  $`\pi_n`.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v w

section Chains

variable {R : Type u} {A : Type v} {A' : Type w} [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] (f : A →ₐ[R] A')

/-- The map induced by {lean}`f` sends the antisymmetrized chain of $`a_0, a_1, \ldots, a_n` to that
of $`f a_0, f a_1, \ldots, f a_n`. -/
@[simp]
theorem map_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    map f n (antisymmetrizedChain R A n a₀ a) = antisymmetrizedChain R A' n (f a₀) (f ∘ a) := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_tensor, Fin.comp_cons, comp_assoc]

/-- *Naturality of the HKR projection* on chains: $`\pi_n(f(x)) = f^*(\pi_n(x))`. -/
@[simp]
theorem hkrProjection_map (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrProjection R A' n (map f n x) = TauCeti.DeRham.pullback f n (hkrProjection R A n x) := by
  have h : hkrProjection R A' n ∘ₗ map f n =
      TauCeti.DeRham.pullbackLinear f n ∘ₗ hkrProjection R A n := by
    apply hom_ext
    intro a
    simp only [LinearMap.comp_apply, map_tensor, hkrProjection_tensor,
      TauCeti.DeRham.pullbackLinear_apply, map_smulₛₗ, RingHom.coe_coe,
      TauCeti.DeRham.pullback_ιMulti, KaehlerDifferential.mapSemilinear_D, Function.comp_def]
  have hx := LinearMap.congr_fun h x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.DeRham.pullbackLinear_apply] at hx

end Chains

section Complex

variable {R : Type u} {A A' : Type v} [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] (f : A →ₐ[R] A')

/-- The map induced by {lean}`f` on homology sends $`\varepsilon(a_0; a_1, \ldots, a_n)` to
$`\varepsilon(f(a_0); f(a_1), \ldots, f(a_n))`.
-/
@[simp]
theorem homologyMap_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    homologyMap f n (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A' n (f a₀) (f ∘ a) := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply]
  refine homologyMap_homologyπ_of_chain f ?_
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, map_antisymmetrizedChain]

/-- *Naturality of the antisymmetrization map*: the map induced by {lean}`f` on Hochschild homology
sends $`\varepsilon_n \omega` to $`\varepsilon_n(f^* \omega)`. -/
@[simp]
theorem homologyMap_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    homologyMap f n (hkrAntisymmetrization R A n ω) =
      hkrAntisymmetrization R A' n (TauCeti.DeRham.pullback f n ω) := by
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add ω η hω hη => rw [map_add, map_add, hω, hη, map_add, map_add]
  | elem a₀ a =>
    rw [TauCeti.DeRham.pullback_elementary, TauCeti.DeRham.elementary_def,
      TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      hkrAntisymmetrization_smul_ιMulti, homologyMap_antisymmetrizedClass]

/-- *Naturality of the HKR projection* on homology: $`\pi_n(f(h)) = f^*(\pi_n(h))`. -/
@[simp]
theorem hkrHomologyProjection_homologyMap (n : ℕ) (h : (chainComplex R A).homology n) :
    hkrHomologyProjection R A' n (homologyMap f n h) =
      TauCeti.DeRham.pullback f n (hkrHomologyProjection R A n h) := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n h
  rw [homologyMap_homologyπ, hkrHomologyProjection_homologyπ, hkrHomologyProjection_homologyπ,
    iCycles_cyclesMap_chainMap, hkrProjection_map]

end Complex

end TauCeti.normalizedHochschildChains
