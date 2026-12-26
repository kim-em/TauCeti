/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import Mathlib.RingTheory.Flat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Left exactness of period invariants and admissibility of subrepresentations

For a regular period ring $`B` with field of invariants $`E` ({name}`TauCeti.IsRegularPeriodRing`),
Fontaine's functor $`D_B(V) = (B \otimes_{F} V)^G` ({name}`Representation.periodInvariants`) is left
exact on $`0 \to V_1 \to V_2 \to V_3`. Combined with $`\dim_E D_B(V) \le \dim_F V` and
{name}`Representation.periodComparison_bijective_iff`, this yields closure of $`B`-admissibility
under subrepresentations and exactness of $`D_B` on short exact sequences of admissible
representations.

## Main results

* {forward}`Representation.periodInvariants.exact`: $`D_B` is left exact on
  $`0 \to V_1 \to V_2 \to V_3`.
* {forward}`Representation.finrank_range_periodInvariants_map_add`: rank-nullity identity for
  $`D_B`.
* {forward}`Representation.finrank_periodInvariants_eq_and_map_surjective`: in a short exact
  sequence $`0 \to V_1 \to V_2 \to V_3 \to 0` with $`\dim_E D_B(V_2) = \dim_F V_2`, both $`V_1` and
  $`V_3` also attain $`\dim_E D_B = \dim_F` and $`D_B(V_2) \to D_B(V_3)` is surjective.
* {forward}`Representation.periodInvariants.map_surjective_of_periodComparison_bijective`: $`D_B`
  preserves surjectivity from a finite-dimensional $`B`-admissible representation.
* {forward}`Representation.periodComparison_bijective_of_injective`: subrepresentations of
  finite-dimensional $`B`-admissible representations are $`B`-admissible.

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Section 5.
* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, Chapter 2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Crystalline/Regularity.lean][Regularity]
  (the source's lemma that a jointly injective family gives admissibility).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Regularity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Regularity.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B : Type*) (E : Type*) {V₁ V₂ V₃ : Type*} [Field F] [CommRing B]
  [Algebra F B] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]

section Monoid

variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}

section CommSemiring

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- $`D_B` is left exact: if $`f : V_1 \to V_2` is injective and {lean}`Function.Exact f g`, then
{name}`Function.Exact` holds for $`D_B(f)` and $`D_B(g)`. -/
theorem periodInvariants.exact (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (periodInvariants.map B E f) (periodInvariants.map B E g) := by
  have hbase_inj : Function.Injective (f.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf_inj
  have hbase_exact : Function.Exact (f.toLinearMap.baseChange B) (g.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_exact B hfg
  intro x
  simp only [Set.mem_range, Subtype.ext_iff, periodInvariants.coe_map, ZeroMemClass.coe_zero]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ hbase_exact.apply_apply_eq_zero y⟩
  obtain ⟨y, hy⟩ := (hbase_exact x).mp hx
  refine ⟨⟨y, (mem_periodInvariants_iff ρ₁).mpr fun γ ↦ hbase_inj ?_⟩, hy⟩
  rw [← periodAction_baseChange f, hy, (mem_periodInvariants_iff ρ₂).mp x.prop γ]

end CommSemiring

section Field

variable {B E} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Rank-nullity identity for $`D_B` along an exact sequence $`0 \to V_1 \to V_2 \to V_3` with
{lean}`V₂` finite-dimensional over a regular period ring. -/
theorem finrank_range_periodInvariants_map_add [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B) (f : ρ₁.IntertwiningMap ρ₂)
    (g : ρ₂.IntertwiningMap ρ₃) (hf_inj : Function.Injective f) (hfg : Function.Exact f g) :
    finrank E (LinearMap.range (periodInvariants.map B E g)) +
      finrank E (ρ₁.periodInvariants B E) = finrank E (ρ₂.periodInvariants B E) := by
  have := ρ₂.finiteDimensional_periodInvariants h
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := E) (V := ρ₂.periodInvariants B E)
    (V₂ := ρ₃.periodInvariants B E) (periodInvariants.map B E g)
  rwa [LinearMap.exact_iff.mp (periodInvariants.exact B E f g hf_inj hfg),
    LinearMap.finrank_range_of_inj (periodInvariants.map_injective B E f hf_inj)] at h1

/-- In a short exact sequence $`0 \to V_1 \to V_2 \to V_3 \to 0` with {lean}`V₂` finite-dimensional
and $`\dim_E D_B(V_2) = \dim_F V_2`, both {lean}`V₁` and {lean}`V₃` also attain
$`\dim_E D_B = \dim_F`, and the induced map $`D_B(V_2) \to D_B(V_3)` is surjective. -/
theorem finrank_periodInvariants_eq_and_map_surjective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : finrank E (ρ₂.periodInvariants B E) = finrank F V₂)
    (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g)
    (hg_surj : Function.Surjective g) :
    finrank E (ρ₁.periodInvariants B E) = finrank F V₁ ∧
      finrank E (ρ₃.periodInvariants B E) = finrank F V₃ ∧
      Function.Surjective (periodInvariants.map B E g) := by
  have := FiniteDimensional.of_injective f.toLinearMap hf_inj
  have := FiniteDimensional.of_surjective g.toLinearMap hg_surj
  have := ρ₃.finiteDimensional_periodInvariants h
  have := finrank_range_periodInvariants_map_add h f g hf_inj hfg
  have := Submodule.finrank_le (LinearMap.range (periodInvariants.map B E g))
  have := ρ₁.finrank_periodInvariants_le h
  have := ρ₃.finrank_periodInvariants_le h
  have hdim := LinearMap.finrank_range_add_finrank_ker g.toLinearMap
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, LinearMap.exact_iff.mp hfg,
    LinearMap.finrank_range_of_inj hf_inj] at hdim
  refine ⟨by omega, by omega, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (K := E) (V := ρ₃.periodInvariants B E) (by omega))⟩

/-- If $`g : V_2 \to V_3` is a surjective intertwining map from a finite-dimensional
{lean}`B`-admissible representation, then the induced map $`D_B(V_2) \to D_B(V_3)` is surjective. -/
theorem periodInvariants.map_surjective_of_periodComparison_bijective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (g : ρ₂.IntertwiningMap ρ₃) (hg_surj : Function.Surjective g) :
    Function.Surjective (periodInvariants.map B E g) := by
  have := h.isDomain
  let i : g.ker.toRepresentation.IntertwiningMap ρ₂ :=
    { toLinearMap := g.ker.toSubmodule.subtype
      isIntertwining' _ := by ext _; rfl }
  have hig : Function.Exact i g := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hdim₂ := ρ₂.finrank_periodInvariants_eq_of_periodComparison_bijective h₂
  exact (finrank_periodInvariants_eq_and_map_surjective h hdim₂ i g
    (Submodule.injective_subtype _) hig hg_surj).right.right

end Field

end Monoid

section Group

variable {B E} [Group G] [MulSemiringAction G B] [SMulCommClass G F B]
  [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}

/-- Every representation embedding equivariantly into a finite-dimensional {lean}`B`-admissible
representation is {lean}`B`-admissible. -/
theorem periodComparison_bijective_of_injective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (f : ρ₁.IntertwiningMap ρ₂) (hf_inj : Function.Injective f) :
    Function.Bijective (ρ₁.periodComparison B E) := by
  have := FiniteDimensional.of_injective f.toLinearMap hf_inj
  let q : ρ₂.IntertwiningMap f.range.quotient :=
    { toLinearMap := f.range.toSubmodule.mkQ
      isIntertwining' g := by ext v; exact (Subrepresentation.quotient_apply_mk f.range g v).symm }
  have hfq : Function.Exact f q :=
    LinearMap.exact_iff.mpr (Submodule.ker_mkQ f.range.toSubmodule)
  exact (ρ₁.periodComparison_bijective_iff h).mpr
    (finrank_periodInvariants_eq_and_map_surjective h
      ((ρ₂.periodComparison_bijective_iff h).mp h₂) f q hf_inj hfq
      (Submodule.mkQ_surjective f.range.toSubmodule)).left

end Group

end Representation
