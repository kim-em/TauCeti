/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of derived-complete functor cohomology from a short exact reduction sequence

For an arbitrary derived $`I`-complete ring $`S` and $`a \in I`, lifting {name}`Module.Finite` from
the quotient $`M / a \cdot M` to a derived $`I`-complete $`S`-module $`M` is given by
{name}`TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`.

This file applies that lifting to functor cohomology with a short exact reduction sequence
$`0 \to \Phi \xrightarrow{a} \Phi \xrightarrow{q} G \to 0` ({name}`TauCeti.ModShortExact` of $`a`
and $`q`): the reduction map $`\operatorname{Ext}^n(N, \Phi) \to \operatorname{Ext}^n(N, G)` has
kernel $`a \cdot \top`, so finiteness of $`\operatorname{Ext}^n(N, G)` implies finiteness of
$`\operatorname{Ext}^n(N, \Phi) / a \cdot \top`, and hence $`\operatorname{Ext}^n(N, \Phi)` is a
finite $`S`-module ({forward}`TauCeti.ModShortExact.finite_extWithAction`). Specializing to
$`S = \mathbb{Z}_p` and $`a = p` yields $`\mathbb{Z}_p`-finiteness of
$`\operatorname{Ext}^n(N, \Phi)` ({forward}`TauCeti.ModShortExact.finite_extWithAction_padicInt`);
$`\mathbb{Q}_p`-finite-dimensionality of
$`\mathbb{Q}_p \otimes_{\mathbb{Z}_p} \operatorname{Ext}^n(N, \Phi)` then follows directly from
Mathlib's {name}`Module.Finite.base_change`.

## References

* Adapted from the source's ℓ-adic cohomology finiteness lemma in
  [src/Lib/Cohomology/Etale/EllAdicCohomology.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/Etale/EllAdicCohomology.lean)
  and the source's p-adic cohomology finiteness lemma in
  [src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean][ComparisonTheorem] of grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC).

[ComparisonTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory Abelian TauCeti.Abelian
open scoped Pointwise

universe t w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

section General

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {S : Type w} [CommRing S] {I : Ideal S} {Φ : C ⥤ ModuleCat.{w} S}
  {N G : C ⥤ AddCommGrpCat.{w}} {a : S} {q : Functor.moduleCoeff Φ ⟶ G} {n : ℕ}

/-- *Finiteness lifting for derived-complete functor cohomology.* If
$`0 \to \Phi \xrightarrow{a} \Phi \xrightarrow{q} G \to 0` is a short exact reduction sequence
({lean}`ModShortExact a q`) with $`a \in I`, both {lean}`S` and $`\operatorname{Ext}^n(N, \Phi)` are
derived {lean}`I`-complete, and $`\operatorname{Ext}^n(N, G)` is finite, then
$`\operatorname{Ext}^n(N, \Phi)` is a finitely generated {lean}`S`-module. For an arbitrary
{lean}`S`-module $`M` where $`M / a \cdot M` is finitely generated (not necessarily a finite set),
see {name}`TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`. -/
theorem ModShortExact.finite_extWithAction (hq : ModShortExact a q) (ha : a ∈ I)
    (hS : IsDerivedComplete I S)
    (hH : IsDerivedComplete I (ExtWithAction (Functor.moduleScalarAction Φ) N n))
    (hfin : Finite (Ext.{t} N G n)) :
    Module.Finite S (ExtWithAction (Functor.moduleScalarAction Φ) N n) := by
  let M := ExtWithAction (Functor.moduleScalarAction Φ) N n
  let ψ : (M ⧸ a • (⊤ : Submodule S M)) → Ext.{t} N G n :=
    fun x ↦ (ExtWithAction.toExt _ x.out).comp (Ext.mk₀ q) (add_zero n)
  have hψ : Function.Injective ψ := fun x y hxy ↦ by
    have hzero : (ExtWithAction.toExt _ (x.out - y.out)).comp (Ext.mk₀ q) (add_zero n) = 0 := by
      rw [map_sub, Ext.sub_comp, sub_eq_zero]
      exact hxy
    obtain ⟨z, hz⟩ := hq.exists_smul_eq_of_comp_mk₀_eq_zero _ hzero
    have hmem : x.out - y.out ∈ a • (⊤ : Submodule S M) :=
      hz ▸ Submodule.smul_mem_pointwise_smul z a _ Submodule.mem_top
    rw [← Submodule.Quotient.mk_out x, ← Submodule.Quotient.mk_out y]
    exact (Submodule.Quotient.eq _).mpr hmem
  have : Finite (M ⧸ a • (⊤ : Submodule S M)) := Finite.of_injective ψ hψ
  exact hS.finite_of_finite_quotient_smul hH ha Module.Finite.of_finite

end General

section Padic

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{0})] {p : ℕ} [Fact p.Prime] {Φp : C ⥤ ModuleCat.{0} ℤ_[p]}
  {Np Gp : C ⥤ AddCommGrpCat.{0}} {qp : Functor.moduleCoeff Φp ⟶ Gp} {n : ℕ}

/-- If $`0 \to \Phi_p \xrightarrow{p} \Phi_p \xrightarrow{q_p} G_p \to 0` is a short exact reduction
sequence ({lean}`ModShortExact (p : ℤ_[p]) qp`), $`\operatorname{Ext}^n(N_p, \Phi_p)` is derived
{lean}`p`-complete, and $`\operatorname{Ext}^n(N_p, G_p)` is finite, then
$`\operatorname{Ext}^n(N_p, \Phi_p)` is a finitely generated $`\mathbb{Z}_p`-module. -/
theorem ModShortExact.finite_extWithAction_padicInt
    (hq : ModShortExact (p : ℤ_[p]) qp)
    (hH : IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      (ExtWithAction (Functor.moduleScalarAction Φp) Np n))
    (hfin : Finite (Ext.{t} Np Gp n)) :
    Module.Finite ℤ_[p] (ExtWithAction (Functor.moduleScalarAction Φp) Np n) :=
  hq.finite_extWithAction (Ideal.subset_span rfl)
    (IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(p : ℤ_[p])}) (M := ℤ_[p])) hH hfin

end Padic

end TauCeti
