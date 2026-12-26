/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.EndomorphismComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattice spanning and dimension criteria for period admissibility

For a scalar tower $`R \to F \to B` (such as $`\mathbb{Z}_p \to \mathbb{Q}_p \to B_{\max}`), an
$`R`-representation $`\rho_T` on a lattice $`T`, and an $`F`-representation $`\rho_V` on $`V`
equipped with an equivariant rationalization equivalence (a {name}`Representation.Equiv` from the
base change {name}`Representation.baseChange` of $`\rho_T` to $`F` to $`\rho_V`), this file
combines scalar-tower cancellation ({module}`TauCeti.RepresentationTheory.PeriodRing.BaseChange`)
with {module}`TauCeti.RepresentationTheory.PeriodRing.EndomorphismComparison` and Fontaine's
dimension criterion
({name (full := Representation.periodComparison_bijective_iff)}`periodComparison_bijective_iff`) to
obtain lattice-form $`B`-spanning and {name}`Module.finrank` criteria for $`B_0`-admissibility of
$`V`, under two-way $`G`-equivariant maps or a range-factoring endomorphism
($`B_{\mathrm{cris}} \hookrightarrow B_{\max}` and Frobenius).

## Main results

* {forward}`Representation.periodComparison_bijective_iff_span_eq_top_of_algHom_of_equiv_baseChange`:
  for regular $`B_0` linked to $`B` by two-way $`G`-equivariant $`F`-algebra maps, the period
  comparison map of $`\rho_V` for $`B_0` and $`E_0` is bijective iff the period invariants of
  $`\rho_T` for $`B` and $`E` spans $`B \otimes_{R} T`.
* {forward}`Representation.periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange`:
  same under an injective $`G`-equivariant $`\iota`, an $`F`-algebra map from $`B_0` to $`B`, and a
  $`G`-equivariant $`\varphi`, an $`F`-algebra endomorphism of $`B`, with
  {forward_lean}`Set.range φ ⊆ Set.range ι`.
* {forward}`Representation.finrank_periodInvariants_eq_iff_span_eq_top_of_range_subset_of_equiv_baseChange`:
  finite-dimensional {name}`Module.finrank` version of the range-factoring lattice spanning
  criterion.

## Provenance

Original formalization with no external formal source; formalizes the lattice spanning and
dimension criteria for admissibility (abstracting Caruso, Theorem 4.3.6).

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5.
* X. Caruso, _An introduction to p-adic period rings_ (2019), Theorem 4.3.6.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section SpanCriterion

variable {R F G B₀ B T V : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [CommRing B₀] [Algebra F B₀] [CommRing B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
  [AddCommMonoid T] [Module R T] [AddCommGroup V] [Module F V]
  {E₀ : Type*} (E : Type*) [Field E₀] [Algebra E₀ B₀] [SMulCommClass F E₀ B₀]
  [CommSemiring E] [Algebra E B] [SMulCommClass R E B] [SMulCommClass F E B]

section Monoid

variable [Monoid G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- Lattice spanning criterion under two-way {lean}`G`-equivariant maps: if
{lean}`(ρT.baseChange F).Equiv ρV`, then {lean}`ρV.periodComparison B₀ E₀` is bijective iff
{lean}`ρT.periodInvariants B E` spans $`B \otimes_{R} T`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_algHom_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    (ψ : B →ₐ[F] B₀) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (periodComparison_bijective_iff_of_equiv B₀ E₀ e).symm.trans <|
    (periodComparison_bijective_iff_surjective_of_algHom (ρT.baseChange F) ι hι E h₀ ψ hψ).trans
      (periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower F B E ρT)

/-- Lattice spanning criterion under a range-factoring endomorphism {lean}`φ : B →ₐ[F] B`: if
{lean}`(ρT.baseChange F).Equiv ρV`, then {lean}`ρV.periodComparison B₀ E₀` is bijective iff
{lean}`ρT.periodInvariants B E` spans $`B \otimes_{R} T` over {lean}`B`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (periodComparison_bijective_iff_of_equiv B₀ E₀ e).symm.trans <|
    (periodComparison_bijective_iff_surjective_of_range_subset ι hι_inj hι φ hφ hrange
      (ρT.baseChange F) E₀ E h₀).trans
      (periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower F B E ρT)

end Monoid

section Finrank

variable [Group G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B] [SMulCommClass G E B]
  [FiniteDimensional F V]

/-- Finite-dimensional lattice spanning criterion under a range-factoring endomorphism
{lean}`φ : B →ₐ[F] B`: if {lean}`(ρT.baseChange F).Equiv ρV`, then
$`\dim_{E_0} D_{B_0}(V) = \dim_F V` iff {lean}`ρT.periodInvariants B E` spans $`B \otimes_{R} T`
over {lean}`B`. -/
theorem finrank_periodInvariants_eq_iff_span_eq_top_of_range_subset_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    finrank E₀ (ρV.periodInvariants B₀ E₀) = finrank F V ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (ρV.periodComparison_bijective_iff h₀).symm.trans
    (periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange E ι hι_inj hι
      φ hφ hrange h₀ e)

end Finrank

end SpanCriterion

end Representation
