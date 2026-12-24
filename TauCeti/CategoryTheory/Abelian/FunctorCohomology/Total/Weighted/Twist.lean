/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic

import TauCeti.Algebra.Homology.Ext.YonedaPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Endofunctor twists of weighted Ext comparison maps

In {module}`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic`, a comparison
$`(\varphi, \beta)` with a functor $`\varphi : C' \to C` and
$`\beta : \varphi \ggg F \longrightarrow F'`, a source map
$`\alpha : N' \longrightarrow \varphi \ggg N`, a degree-$`d` class
$`\kappa : \operatorname{Ext} F' F' d`, and $`\pi : F' \longrightarrow S` define the weighted
comparison map $`\operatorname{weightedExtComparison}(\varphi, \beta, \kappa, \pi, \alpha, h, q)`,
an additive homomorphism from $`\operatorname{Ext}(N, F, q)` to $`\operatorname{TotalExt}(N', S)`.

This file establishes how an endofunctor twist $`(T', \gamma_S, \tau_{N'})` on $`C'` interacts with
{name}`CategoryTheory.Functor.weightedExtComparison` and with a second comparison
$`(\psi, \gamma, \delta)` from a base category $`D` to $`C'`: when $`T'` lifts a base endofunctor
$`T_D` along $`e : \psi \ggg T_D \longrightarrow T' \ggg \psi`, twists $`\varphi` via
$`\sigma : \varphi \longrightarrow T' \ggg \varphi` into a scaling $`s_{F'}` followed by
$`\mathrm{tw}_{F'}`, leaves $`(of d \kappa)^h \gg mk_0 \pi` invariant, and $`s_{F'}` scales
$`\kappa` with weight $`h`, any class $`\xi : \operatorname{TotalExt}(M, G)` whose image under
$`\operatorname{totalExtComparison}(\psi, \gamma, \delta)` agrees with
$`\operatorname{weightedExtComparison}(\varphi, \beta, \kappa, \pi, \alpha, h, q, x)` satisfies a
weight-$`h` twist identity after applying
$`\operatorname{totalExtComparison}(\psi, \gamma, \delta)`.

## Main results

* {forward}`CategoryTheory.Functor.totalExtComparison_weightedExtComparison_twist`: twisting
  $`\operatorname{weightedExtComparison}(\varphi, \beta, \kappa, \pi, \alpha, h, q, x)` along
  $`(T', \gamma_S, \tau_{N'})` scales it on the right by $`\operatorname{mk}_0(t_S)` and
  $`(\operatorname{mk}_0(m_S))^h`.
* {forward}`CategoryTheory.Functor.totalExtComparison_twist_eq_of_weightedExtComparison_eq`,
  {forward}`CategoryTheory.Functor.totalExtComparison_twist_eq_comp_pow_of_weightedExtComparison_eq`:
  weight-$`h` twist identities for any class $`\xi : \operatorname{TotalExt}(M, G)` whose comparison
  image agrees with
  $`\operatorname{weightedExtComparison}(\varphi, \beta, \kappa, \pi, \alpha, h, q, x)`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean)
(the source's theorem on the Galois twist of the Hodge–Tate map).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor

section WeightedTwist

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N : C ⥤ AddCommGrpCat.{w}} {F' S N' : C' ⥤ AddCommGrpCat.{w}}
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {d : ℕ} (κ : Ext.{t'} F' F' d) (π : F' ⟶ S)

/-- *Endofunctor twist of a weighted Ext comparison map.* If {lean}`T' : C' ⥤ C'` twists
$`(\varphi, \beta, \alpha)` via {lean}`σ : φ ⟶ T' ⋙ φ` into $`s_{F'} \gg \mathrm{tw}_{F'}`, leaves
$`(of d \kappa)^h \gg mk_0 \pi` invariant along $`(T', \gamma_S, \mathrm{tw}_{F'})`, and $`s_{F'}`
scales {lean}`κ` by a commuting $`m_{F'}` intertwining {lean}`π` with $`t_S` and $`m_S`, then
twisting {lean}`weightedExtComparison φ β κ π α h q x` along $`(T', \gamma_S, \tau_{N'})` scales it
on the right by $`\operatorname{mk}_0(t_S)` and $`(\operatorname{mk}_0(m_S))^h`. -/
theorem totalExtComparison_weightedExtComparison_twist (α : N' ⟶ φ ⋙ N)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {t_S m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π ≫ t_S) (hmπ : m_F' ≫ π = π ≫ m_S)
    (x : Ext.{t} N F q) :
    totalExtComparison T' γ_S τ_N' (weightedExtComparison φ β κ π α h q x) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ t_S))
        ((TotalExt.mk₀ m_S) ^ h) := by
  let y := totalExtComparison φ β α (DirectSum.of _ q x)
  let u := TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)
  have htw : TotalExt.comp (TotalExt.mk₀ τ_N')
      (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') y) =
      TotalExt.comp y (TotalExt.mk₀ (s_F' ≫ tw_F')) :=
    totalExtComparison_twist φ β α T' σ τ_N' (s_F' ≫ tw_F') hβ hα (DirectSum.of _ q x)
  calc totalExtComparison T' γ_S τ_N' (weightedExtComparison φ β κ π α h q x)
      = TotalExt.comp
          (TotalExt.comp (TotalExt.mk₀ τ_N')
            (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') y))
          (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj T') u)
            (TotalExt.mk₀ γ_S)) := by
        simp only [totalExtComparison_apply, weightedExtComparison_apply, TotalExt.map_comp,
          TotalExt.comp_assoc, y, u]
    _ = TotalExt.comp (TotalExt.comp y (TotalExt.mk₀ s_F'))
          (totalExtComparison T' γ_S tw_F' u) := by
        rw [htw, ← TotalExt.mk₀_comp_mk₀, totalExtComparison_apply]
        simp only [TotalExt.comp_assoc]
    _ = TotalExt.comp y (TotalExt.comp (TotalExt.mk₀ s_F') u) := by
        rw [hκ_tw, TotalExt.comp_assoc]
    _ = TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ t_S))
          ((TotalExt.mk₀ m_S) ^ h) := by
        rw [weightedExtComparison_apply,
          TotalExt.comp_pow_comp_eq_pow_comp_comp_pow hsκ hmκ
            (by rw [TotalExt.mk₀_comp_mk₀, hsπ, ← TotalExt.mk₀_comp_mk₀])
            (by rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, hmπ]) h]
        simp only [TotalExt.comp_assoc, y]

/-- *Weight-{lean}`h` twist identity for a lifted class.* If {lean}`ξ : TotalExt M G` has the same
image under {lean}`totalExtComparison ψ γ δ` as {lean}`weightedExtComparison φ β κ π α h q x`, and
$`(T_D, \gamma_G, \tau_M)` lifts along {lean}`e : ψ ⋙ T_D ⟶ T' ⋙ ψ` to a twist
$`(T', \gamma_S, \tau_N')` scaling {name}`weightedExtComparison` by {lean}`t_S` and $`m_S^h`, then
pulling {lean}`ξ` back along $`(T_D, \gamma_G, \tau_M)` has the same image under
{lean}`totalExtComparison ψ γ δ` as scaling {lean}`totalExtComparison ψ γ δ ξ` by {lean}`t_S` and
$`m_S^h`. -/
theorem totalExtComparison_twist_eq_of_weightedExtComparison_eq
    {D : Type u''} [Category.{v''} D] [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {G M : D ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    (T_D : D ⥤ D) (γ_G : T_D ⋙ G ⟶ G) (τ_M : M ⟶ T_D ⋙ M)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (e : ψ ⋙ T_D ⟶ T' ⋙ ψ)
    (hγ : whiskerRight e G ≫ T'.whiskerLeft γ ≫ γ_S = ψ.whiskerLeft γ_G ≫ γ)
    (hδ : δ ≫ ψ.whiskerLeft τ_M ≫ whiskerRight e M = τ_N' ≫ T'.whiskerLeft δ)
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {t_S m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π ≫ t_S) (hmπ : m_F' ≫ π = π ≫ m_S)
    {x : Ext.{t} N F q} {ξ : TotalExt.{t''} M G}
    (hξ : weightedExtComparison φ β κ π α h q x = totalExtComparison ψ γ δ ξ) :
    totalExtComparison ψ γ δ (totalExtComparison T_D γ_G τ_M ξ) =
      TotalExt.comp (TotalExt.comp (totalExtComparison ψ γ δ ξ) (TotalExt.mk₀ t_S))
        ((TotalExt.mk₀ m_S) ^ h) := by
  rw [totalExtComparison_comm_of_natTrans ψ γ δ T_D γ_G τ_M T' γ_S τ_N' e hγ hδ ξ, ← hξ,
    totalExtComparison_weightedExtComparison_twist φ β κ π α T' γ_S τ_N' σ tw_F' hβ hα hκ_tw
      hsκ hmκ hsπ hmπ x]

/-- Specialization of {name}`totalExtComparison_twist_eq_of_weightedExtComparison_eq` when
$`s_F' \gg \pi = \pi` and {lean}`m_S` lifts to $`m_G : G \longrightarrow G` along {lean}`γ`: the
twist of {lean}`ξ` has the same image under {lean}`totalExtComparison ψ γ δ` as
{lean}`TotalExt.comp ξ ((TotalExt.mk₀ m_G) ^ h)`. -/
theorem totalExtComparison_twist_eq_comp_pow_of_weightedExtComparison_eq
    {D : Type u''} [Category.{v''} D] [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {G M : D ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ D) (γ : ψ ⋙ G ⟶ S) (δ : N' ⟶ ψ ⋙ M)
    (T_D : D ⥤ D) (γ_G : T_D ⋙ G ⟶ G) (τ_M : M ⟶ T_D ⋙ M)
    (T' : C' ⥤ C') (γ_S : T' ⋙ S ⟶ S) (τ_N' : N' ⟶ T' ⋙ N')
    (e : ψ ⋙ T_D ⟶ T' ⋙ ψ)
    (hγ : whiskerRight e G ≫ T'.whiskerLeft γ ≫ γ_S = ψ.whiskerLeft γ_G ≫ γ)
    (hδ : δ ≫ ψ.whiskerLeft τ_M ≫ whiskerRight e M = τ_N' ≫ T'.whiskerLeft δ)
    (σ : φ ⟶ T' ⋙ φ) (tw_F' : F' ⟶ T' ⋙ F') {s_F' m_F' : F' ⟶ F'} {m_G : G ⟶ G} {m_S : S ⟶ S}
    (hβ : whiskerRight σ F ≫ T'.whiskerLeft β = β ≫ (s_F' ≫ tw_F'))
    (hα : τ_N' ≫ T'.whiskerLeft α = α ≫ whiskerRight σ N)
    {h q : ℕ}
    (hκ_tw : totalExtComparison T' γ_S tw_F'
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) =
      TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π))
    (hsκ : TotalExt.comp (TotalExt.mk₀ s_F') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ s_F')) (TotalExt.mk₀ m_F'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ m_F'))
    (hsπ : s_F' ≫ π = π) (hmπ : m_F' ≫ π = π ≫ m_S) (hmγ : ψ.whiskerLeft m_G ≫ γ = γ ≫ m_S)
    {x : Ext.{t} N F q} {ξ : TotalExt.{t''} M G}
    (hξ : weightedExtComparison φ β κ π α h q x = totalExtComparison ψ γ δ ξ) :
    totalExtComparison ψ γ δ (totalExtComparison T_D γ_G τ_M ξ) =
      totalExtComparison ψ γ δ (TotalExt.comp ξ ((TotalExt.mk₀ m_G) ^ h)) := by
  rw [totalExtComparison_twist_eq_of_weightedExtComparison_eq φ β κ π α ψ γ δ T_D γ_G τ_M
      T' γ_S τ_N' e hγ hδ σ tw_F' hβ hα hκ_tw hsκ hmκ (hsπ.trans (Category.comp_id π).symm) hmπ hξ,
    TotalExt.comp_mk₀_id, totalExtComparison_comp_mk₀_pow ψ γ δ hmγ h ξ]

end WeightedTwist

end CategoryTheory.Functor
