/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Period comparison and invariant bijectivity via two-way or range-factoring maps

Given two period rings $`B_0, B` linked by $`G`-equivariant $`F`-algebra maps in both directions
($`\iota`, an $`F`-algebra map from $`B_0` to $`B`, $`\psi`, an $`F`-algebra map from $`B` to
$`B_0`), or by an injective $`G`-equivariant $`\iota`, an $`F`-algebra map from $`B_0` to $`B` and a
$`G`-equivariant $`\varphi`, an $`F`-algebra endomorphism of $`B` with
{forward_lean}`Set.range φ ⊆ Set.range ι` (such as $`B_{\mathrm{cris}} \hookrightarrow B_{\max}` and
Frobenius):
* Surjectivity of {forward_lean (ns := Representation)}`periodComparison` transfers both ways with
  no finiteness, continuity, or injectivity of $`\varphi`; for regular $`B_0`, bijectivity for
  $`B_0` equals surjectivity for $`B`.
* When $`E_0` is a field, $`\iota` is injective and $`E_0`-linear, $`\psi`/$`\varphi` is injective
  and $`\sigma`-semilinear over a surjective ring endomorphism $`\sigma` of $`E_0`, and
  $`\operatorname{periodInvariants}_\rho(B_0, E_0)` is finite-dimensional over $`E_0`,
  {name (full := Representation.periodInvariantsMap)}`periodInvariantsMap` is bijective and yields
  {forward (full := Representation.periodInvariantsEquivOfRangeSubset)}`periodInvariantsEquivOfRangeSubset`.

## Provenance
Original formalization with no external formal source; the invariant-bijectivity argument
abstracts Caruso, Theorem 4.3.6 into Tau Ceti's {name}`Representation.periodInvariants` framework.

## References
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5.
* X. Caruso, _An introduction to p-adic period rings_ (2019), Theorem 4.3.6.
-/

public section

open Module TensorProduct
open scoped TensorProduct
namespace Representation

variable {F G B₀ B V : Type*} [Field F] [Monoid G]
  [CommRing B₀] [Algebra F B₀] [MulSemiringAction G B₀] [SMulCommClass G F B₀]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

section RangeSubset
variable (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
  (hrange : Set.range φ ⊆ Set.range ι) (ρ : Representation F G V)
include hι_inj hι hφ hrange

/-- Surjectivity of {name}`periodComparison` is equivalent for {lean}`B₀` and {lean}`B` whenever an
injective {lean}`G`-equivariant {lean}`ι : B₀ →ₐ[F] B` has {lean}`Set.range φ ⊆ Set.range ι` for a
{lean}`G`-equivariant {lean}`φ : B →ₐ[F] B` (no finiteness, continuity, or injectivity of {lean}`φ`
assumed). -/
theorem periodComparison_surjective_iff_of_range_subset (E₀ E : Type*) [CommSemiring E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] :
    Function.Surjective (ρ.periodComparison B₀ E₀) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  obtain ⟨ψ, -, hψ⟩ := AlgHom.exists_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact periodComparison_surjective_iff_of_algHom ρ ι hι E₀ E ψ hψ

/-- For regular {lean}`B₀`, bijectivity of {lean}`ρ.periodComparison B₀ E₀` is equivalent to
surjectivity of {lean}`ρ.periodComparison B E` under a range-factoring endomorphism {lean}`φ`. -/
theorem periodComparison_bijective_iff_surjective_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  obtain ⟨ψ, -, hψ⟩ := AlgHom.exists_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact periodComparison_bijective_iff_surjective_of_algHom ρ ι hι E h₀ ψ hψ

/-- For regular {lean}`B₀` and {lean}`B`, admissibility is equivalent under a range-factoring
{lean}`φ`. -/
theorem periodComparison_bijective_iff_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔
      Function.Bijective (ρ.periodComparison B E) := by
  obtain ⟨ψ, -, hψ⟩ := AlgHom.exists_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact periodComparison_bijective_iff_of_algHom ρ ι hι h₀ h ψ hψ

end RangeSubset

section InvariantsBijective
variable (E₀ : Type*) [Field E₀]
  [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
  [Algebra E₀ B] [SMulCommClass F E₀ B] [SMulCommClass G E₀ B]
  (ρ : Representation F G V) [Module.Finite E₀ (ρ.periodInvariants B₀ E₀)]
  (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (hιE : ∀ e : E₀, ι (algebraMap E₀ B₀ e) = algebraMap E₀ B e) (σ : E₀ →+* E₀)
  [RingHomSurjective σ]
include hι_inj

/-- If {lean}`ι : B₀ →ₐ[F] B` is injective, {lean}`G`-equivariant, and {lean}`E₀`-linear,
{lean}`ψ : B →ₐ[F] B₀` is injective, {lean}`G`-equivariant, and {lean}`σ`-semilinear over a
surjective ring endomorphism {lean}`σ : E₀ →+* E₀`, and {lean}`ρ.periodInvariants B₀ E₀` is
finite-dimensional over {lean}`E₀`, then {name}`periodInvariantsMap` is bijective. -/
theorem periodInvariantsMap_bijective_of_algHom_semilinear (ψ : B →ₐ[F] B₀)
    (hψ_inj : Function.Injective ψ) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
    (hψσ : ∀ e : E₀, ψ (algebraMap E₀ B e) = algebraMap E₀ B₀ (σ e)) :
    Function.Bijective (periodInvariantsMap ρ ι hι (RingHom.id E₀) hιE) :=
  LinearMap.bijective_of_injective_of_injectiveₛₗ
    (M := ρ.periodInvariants B₀ E₀) (N := ρ.periodInvariants B E₀)
    (periodInvariantsMap ρ ι hι (RingHom.id E₀) hιE)
    (periodInvariantsMap_injective ρ ι hι (RingHom.id E₀) hιE hι_inj)
    (periodInvariantsMap ρ ψ hψ σ hψσ)
    (periodInvariantsMap_injective ρ ψ hψ σ hψσ hψ_inj)

/-- Range-factoring form of {name}`periodInvariantsMap_bijective_of_algHom_semilinear`: an injective
{lean}`G`-equivariant {lean}`σ`-semilinear endomorphism {lean}`φ : B →ₐ[F] B` with
{lean}`Set.range φ ⊆ Set.range ι` makes {name}`periodInvariantsMap` bijective. -/
theorem periodInvariantsMap_bijective_of_range_subset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) :
    Function.Bijective (periodInvariantsMap ρ ι hι (RingHom.id E₀) hιE) := by
  obtain ⟨ψ, hιψ, hψ⟩ := AlgHom.exists_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact periodInvariantsMap_bijective_of_algHom_semilinear E₀ ρ ι hι_inj hι hιE σ ψ
    (fun _ _ h ↦ hφ_inj (by rw [← hιψ, ← hιψ, h])) hψ
    (fun e ↦ hι_inj (by rw [hιψ, hφσ, hιE]))

/-- The {lean}`E₀`-linear equivalence
{lean}`ρ.periodInvariants B₀ E₀ ≃ₗ[E₀] ρ.periodInvariants B E₀` induced by an injective
{lean}`E₀`-linear {lean}`ι` and an injective {lean}`σ`-semilinear endomorphism {lean}`φ` with
{lean}`Set.range φ ⊆ Set.range ι`. -/
noncomputable def periodInvariantsEquivOfRangeSubset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) :
    ρ.periodInvariants B₀ E₀ ≃ₗ[E₀] ρ.periodInvariants B E₀ :=
  LinearEquiv.ofBijective (periodInvariantsMap ρ ι hι (RingHom.id E₀) hιE)
    (periodInvariantsMap_bijective_of_range_subset E₀ ρ ι hι_inj hι hιE σ φ hφ_inj hφ hφσ hrange)

/-- Underlying value of {name}`periodInvariantsEquivOfRangeSubset`. -/
@[simp]
theorem coe_periodInvariantsEquivOfRangeSubset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) (x : ρ.periodInvariants B₀ E₀) :
    (periodInvariantsEquivOfRangeSubset E₀ ρ ι hι_inj hι hιE σ φ hφ_inj hφ hφσ hrange x :
      B ⊗[F] V) = ι.toLinearMap.rTensor V x.val :=
  coe_periodInvariantsMap ρ ι hι (RingHom.id E₀) hιE x

end InvariantsBijective

end Representation
