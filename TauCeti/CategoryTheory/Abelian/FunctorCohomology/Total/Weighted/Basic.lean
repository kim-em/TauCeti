/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

import TauCeti.Algebra.Homology.Ext.YonedaPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Yoneda-power-weighted comparison maps on total Ext groups of functors

Given a comparison $`(\varphi, \beta)` with $`\varphi : C' \to C` and
$`\beta : F \circ \varphi \longrightarrow F'`, a source map
$`\alpha : N' \longrightarrow N \circ \varphi`, a degree-$`d` endomorphism class
$`\kappa : \operatorname{Ext} F' F' d`, and $`\pi : F' \longrightarrow S`, the _weighted Ext
comparison map_
$`\operatorname{weightedExtComparison}(\varphi, \beta, \kappa, \pi, \alpha, h, q) :
\operatorname{Ext} N F q \to_{+} \operatorname{TotalExt} N' S`
({forward}`CategoryTheory.Functor.weightedExtComparison`) composes
$`x \mapsto \operatorname{totalExtComparison}(\varphi, \beta, \alpha)(\operatorname{of}_q x)`
({name}`CategoryTheory.Functor.totalExtComparison`) with $`(\operatorname{of}_d \kappa)^h` and
$`\operatorname{mk}_0 \pi` ({name}`CategoryTheory.Abelian.TotalExt.mk₀`).

* {forward (full := CategoryTheory.Functor.weightedExtComparison_apply)}`weightedExtComparison_apply`,
  {forward (full := CategoryTheory.Functor.weightedExtComparison_eq_of)}`weightedExtComparison_eq_of`:
  unfolding and degree-$`(q + h \cdot d)` homogeneity.
* {forward (full := CategoryTheory.Functor.mk₀_comp_weightedExtComparison)}`mk₀_comp_weightedExtComparison`:
  source naturality.
* {forward (full := CategoryTheory.Functor.weightedExtComparison_scale_of_totalExtComparison_eq)}`weightedExtComparison_scale_of_totalExtComparison_eq`,
  {forward (full := CategoryTheory.Functor.weightedExtComparison_scale)}`weightedExtComparison_scale`,
  {forward (full := CategoryTheory.Functor.weightedExtComparison_scale_whiskerRight)}`weightedExtComparison_scale_whiskerRight`,
  {forward (full := CategoryTheory.Functor.weightedExtComparison_comp_mk₀)}`weightedExtComparison_comp_mk₀`:
  general weight-$`h` scaling law (allowing $`\pi \circ sF' = tS \circ \pi`) and its coefficient,
  site-endomorphism, and commuting-endomorphism specializations.
* {forward (full := CategoryTheory.Functor.existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective)}`existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective`:
  unique degree-$`(q + h \cdot d)` lifting along a bijective comparison into $`S`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicComparison/HodgeTate/Map.lean][Map]
({name (scope := "TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap")}`New.Variety.hodgeTateMap`,
[New.Variety.hodgeTateMap\_map][Map-437],
{name (scope := "TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap")}`New.Variety.hodgeTateMap_scale`,
the source's injectivity lemma for restriction to pairs, the source's lifting lemma for the
Hodge–Tate map along a bijective pair restriction).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Map]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean
[Map-437]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean#L437
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N M : C ⥤ AddCommGrpCat.{w}} {F' S N' M' : C' ⥤ AddCommGrpCat.{w}}
  (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {d : ℕ} (κ : Ext.{t'} F' F' d) (π : F' ⟶ S)

/-- The _weighted Ext comparison map_ {lean}`Ext N F q →+ TotalExt N' S`, composing
{lean}`fun x ↦ totalExtComparison φ β α (DirectSum.of (Ext N F) q x)` with
{lean}`(DirectSum.of _ d κ) ^ h` and $`mk_0 \pi`. -/
noncomputable def weightedExtComparison (α : N' ⟶ φ ⋙ N) (h q : ℕ) :
    Ext.{t} N F q →+ TotalExt.{t'} N' S :=
  (TotalExt.comp.flip (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h)
      (TotalExt.mk₀ π))).comp
    ((totalExtComparison φ β α).comp (DirectSum.of (Ext.{t} N F) q))

/-- Unfolding lemma for {name}`weightedExtComparison`. -/
theorem weightedExtComparison_apply (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q x =
      TotalExt.comp (totalExtComparison φ β α (DirectSum.of _ q x))
        (TotalExt.comp ((DirectSum.of _ d κ : TotalExt.{t'} F' F') ^ h) (TotalExt.mk₀ π)) := by rfl

/-- {lean}`weightedExtComparison φ β κ π α h q x` is homogeneous of degree $`q + h \cdot d`. -/
@[simp]
theorem weightedExtComparison_eq_of (α : N' ⟶ φ ⋙ N) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q x =
      DirectSum.of _ (q + h • d)
        ((extComparison φ β α q x).comp
          ((GradedMonoid.GMonoid.gnpow h κ).comp (Ext.mk₀ π) rfl) (by rw [add_zero])) := by
  rw [weightedExtComparison_apply, totalExtComparison_of, TotalExt.comp_of_pow_of,
    TotalExt.comp_of_of _ _ (by rw [add_zero])]

/-- Weighted Ext comparison maps are natural in the source. -/
theorem mk₀_comp_weightedExtComparison {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N}
    {b : M' ⟶ φ ⋙ M} (hab : a' ≫ a = b ≫ φ.whiskerLeft γ) (h q : ℕ) (x : Ext.{t} N F q) :
    TotalExt.comp (TotalExt.mk₀ a') (weightedExtComparison φ β κ π a h q x) =
      weightedExtComparison φ β κ π b h q ((Ext.mk₀ γ).comp x (zero_add q)) := by
  rw [weightedExtComparison_apply, weightedExtComparison_apply, ← TotalExt.comp_assoc,
    mk₀_comp_totalExtComparison φ β hab, TotalExt.comp_of_of (Ext.mk₀ γ) x (zero_add q)]

/-- *General weight-{lean}`h` scaling law for {name}`weightedExtComparison`.* If {lean}`x'` has the
same comparison image as {lean}`x` pushed forward by {lean}`sF'`, {lean}`sF'` twists {lean}`κ` by a
commuting {lean}`mF'`, {lean}`sF' ≫ π = π ≫ tS`, and {lean}`mF' ≫ π = π ≫ mS`, then
{lean}`weightedExtComparison φ β κ π α h q x'` equals {lean}`weightedExtComparison φ β κ π α h q x`
followed by {lean}`TotalExt.mk₀ tS` and {lean}`(TotalExt.mk₀ mS) ^ h`. -/
theorem weightedExtComparison_scale_of_totalExtComparison_eq (α : N' ⟶ φ ⋙ N)
    {sF' mF' : F' ⟶ F'} {tS mS : S ⟶ S} {h q : ℕ} {x x' : Ext.{t} N F q}
    (hx : totalExtComparison φ β α (DirectSum.of _ q x') =
      TotalExt.comp (totalExtComparison φ β α (DirectSum.of _ q x)) (TotalExt.mk₀ sF'))
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) :
    weightedExtComparison φ β κ π α h q x' =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) := by
  rw [weightedExtComparison_apply, weightedExtComparison_apply, hx, TotalExt.comp_assoc,
    TotalExt.comp_pow_comp_eq_pow_comp_comp_pow hsκ hmκ
      (by rw [TotalExt.mk₀_comp_mk₀, hsπ, ← TotalExt.mk₀_comp_mk₀])
      (by rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, hmπ]) h]
  simp only [TotalExt.comp_assoc]

/-- Weight-{lean}`h` scaling law for {name}`weightedExtComparison` under a coefficient endomorphism
{lean}`sF : F ⟶ F` intertwining with {lean}`sF'` along {lean}`β`. -/
theorem weightedExtComparison_scale (α : N' ⟶ φ ⋙ N) {sF : F ⟶ F} {sF' mF' : F' ⟶ F'}
    {tS mS : S ⟶ S} (hβ : φ.whiskerLeft sF ≫ β = β ≫ sF')
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q (x.comp (Ext.mk₀ sF) (add_zero q)) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) :=
  weightedExtComparison_scale_of_totalExtComparison_eq φ β κ π α
    (by rw [← TotalExt.comp_of_of x (Ext.mk₀ sF) (add_zero q), totalExtComparison_comp_mk₀ φ hβ])
    hsκ hmκ hsπ hmπ

/-- Equivariance of {name}`weightedExtComparison` for coefficient endomorphisms intertwining
{lean}`β`, commuting with {lean}`κ`, and intertwining {lean}`π`. -/
theorem weightedExtComparison_comp_mk₀ (α : N' ⟶ φ ⋙ N) {tF : F ⟶ F} {tF' : F' ⟶ F'} {tS : S ⟶ S}
    (hβ : φ.whiskerLeft tF ≫ β = β ≫ tF')
    (hκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ tF'))
    (hπ : tF' ≫ π = π ≫ tS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q (x.comp (Ext.mk₀ tF) (add_zero q)) =
      TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS) := by
  have hsκ : TotalExt.comp (TotalExt.mk₀ tF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ tF'))
        (TotalExt.mk₀ (𝟙 F')) := by
    rw [TotalExt.comp_mk₀_id, ← TotalExt.mul_eq_comp, ← TotalExt.mul_eq_comp, hκ.eq]
  have hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ (𝟙 F')) := by
    rw [← TotalExt.one_eq_mk₀_id]; exact Commute.one_right _
  have hscale := weightedExtComparison_scale φ β κ π α (mS := 𝟙 S) hβ hsκ hmκ hπ (by simp) h q x
  rwa [← TotalExt.one_eq_mk₀_id, one_pow, TotalExt.one_eq_mk₀_id, TotalExt.comp_mk₀_id] at hscale

/-- Weight-{lean}`h` scaling law for a site endomorphism $`\tau : 𝟭 C \longrightarrow 𝟭 C`: pulling
{lean}`x` back along {lean}`whiskerRight τ N` scales {lean}`weightedExtComparison φ β κ π α h q x`
on the right by {lean}`TotalExt.mk₀ tS` and {lean}`(TotalExt.mk₀ mS) ^ h`. -/
theorem weightedExtComparison_scale_whiskerRight (α : N' ⟶ φ ⋙ N) (τ : 𝟭 C ⟶ 𝟭 C)
    {sF' mF' : F' ⟶ F'} {tS mS : S ⟶ S} (hβ : φ.whiskerLeft (whiskerRight τ F) ≫ β = β ≫ sF')
    (hsκ : TotalExt.comp (TotalExt.mk₀ sF') (DirectSum.of _ d κ) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ d κ) (TotalExt.mk₀ sF')) (TotalExt.mk₀ mF'))
    (hmκ : Commute (DirectSum.of _ d κ : TotalExt.{t'} F' F') (TotalExt.mk₀ mF'))
    (hsπ : sF' ≫ π = π ≫ tS) (hmπ : mF' ≫ π = π ≫ mS) (h q : ℕ) (x : Ext.{t} N F q) :
    weightedExtComparison φ β κ π α h q ((Ext.mk₀ (whiskerRight τ N)).comp x (zero_add q)) =
      TotalExt.comp (TotalExt.comp (weightedExtComparison φ β κ π α h q x) (TotalExt.mk₀ tS))
        ((TotalExt.mk₀ mS) ^ h) := by
  refine weightedExtComparison_scale_of_totalExtComparison_eq φ β κ π α ?_ hsκ hmκ hsπ hmπ
  calc _ = totalExtComparison φ β α (TotalExt.comp (TotalExt.mk₀ (whiskerRight τ N : N ⟶ N))
            (DirectSum.of (Ext.{t} N F) q x)) :=
        congrArg (totalExtComparison φ β α)
          (TotalExt.comp_of_of (X := N) (Y := N) (Z := F) (Ext.mk₀ (whiskerRight τ N)) x
            (zero_add q)).symm
    _ = totalExtComparison φ β (α ≫ φ.whiskerLeft (whiskerRight τ N : N ⟶ N))
          (DirectSum.of (Ext.{t} N F) q x) := by
        simpa only [TotalExt.mk₀_id_comp] using
          (mk₀_comp_totalExtComparison φ β (a' := 𝟙 N')
            (a := α ≫ φ.whiskerLeft (whiskerRight τ N : N ⟶ N))
            (γ := (whiskerRight τ N : N ⟶ N)) (Category.id_comp _)
            (DirectSum.of (Ext.{t} N F) q x)).symm
    _ = TotalExt.comp (totalExtComparison φ β α (DirectSum.of (Ext.{t} N F) q x))
          (TotalExt.mk₀ sF') :=
        totalExtComparison_comp_whiskerRight (φ.whiskerLeft τ) β β sF'
          (NatTrans.ext (funext fun c ↦ congrArg (fun f ↦ f.app c) hβ)) α _

/-- *Unique lifting along a bijective comparison.* If a comparison $`(\psi, \gamma, \delta)` into
{lean}`S` induces a bijection {lean}`extComparison ψ γ δ (q + h • d)`, then every
{lean}`weightedExtComparison φ β κ π α h q x` equals
{lean}`(totalExtComparison ψ γ δ).comp (DirectSum.of (Ext N₀ G₀) (q + h • d))` applied to a unique
class in {lean}`Ext N₀ G₀ (q + h • d)`.
-/
theorem existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective
    {C₀ : Type u''} [Category.{v''} C₀] [HasExt.{t''} (C₀ ⥤ AddCommGrpCat.{w})]
    {G₀ N₀ : C₀ ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ C₀) (γ : ψ ⋙ G₀ ⟶ S) (δ : N' ⟶ ψ ⋙ N₀) (h q : ℕ)
    (hψ : Function.Bijective (extComparison ψ γ δ (q + h • d))) (x : Ext.{t} N F q) :
    ∃! ξ : Ext.{t''} N₀ G₀ (q + h • d),
      weightedExtComparison φ β κ π α h q x =
        totalExtComparison ψ γ δ (DirectSum.of _ (q + h • d) ξ) := by
  obtain ⟨ξ, hξ⟩ := hψ.2
    ((extComparison φ β α q x).comp
      ((GradedMonoid.GMonoid.gnpow h κ).comp (Ext.mk₀ π) rfl) (by rw [add_zero]))
  refine ⟨ξ, ?_, fun ξ' hξ' ↦ hψ.1 ?_⟩
  · dsimp only; rw [weightedExtComparison_eq_of, totalExtComparison_of, hξ]
  · rw [hξ]
    exact DirectSum.of_injective (q + h • d)
      (by rw [← totalExtComparison_of, ← hξ', weightedExtComparison_eq_of])

end CategoryTheory.Functor
