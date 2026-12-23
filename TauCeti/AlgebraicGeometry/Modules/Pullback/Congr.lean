/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of modules along equal morphisms and commutative squares

Morphisms of schemes along which modules are pulled back are often equal only propositionally, for
instance when they are composites written in two ways, and the comparison
{name (full := AlgebraicGeometry.Scheme.Modules.pullbackCongr)}`Scheme.Modules.pullbackCongr`
between the pullbacks along equal morphisms then appears in equations between composites of pullback
comparisons. This file records coherences between
{name (full := AlgebraicGeometry.Scheme.Modules.pullbackCongr)}`Scheme.Modules.pullbackCongr`, the
composition isomorphisms
{name (full := AlgebraicGeometry.Scheme.Modules.pullbackComp)}`Scheme.Modules.pullbackComp` and the
comparisons
{name (full := AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq)}`Scheme.Modules.pullbackCompIsoOfCommSq`
of commutative squares, in the forms used to transport a compatibility of morphisms of modules from
one presentation of the morphisms of schemes to another. They are used to glue modules level by
level along the levels of an open cover of an adic thickening system.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_inv_app_comp_map_comp`:
  the two ways of pulling a morphism back around a commutative square agree.
* {forward}`AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackCongr_hom_app_comp_comp_of_commSq`
  and
  {forward}`AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackCongr_hom_app_comp_comp_of_comp_eq`:
  transport of a compatibility of morphisms of modules along equalities of morphisms of schemes.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- A coherence of the composition isomorphisms of pullback around a commutative square
$`l_i \gg a' = a \gg l_j` whose composites with morphisms {lean}`Lᵢ` and {lean}`Lⱼ` to {lean}`Y` are
written as {lean}`Gᵢ` and {lean}`Gⱼ`: pulling a morphism $`r : L_j^* M \longrightarrow N` back to
{lean}`Aᵢ` along either side of the square gives the same morphism. -/
lemma pullbackCongr_hom_app_comp_pullbackComp_inv_app_comp_map_comp
    {Aᵢ Aⱼ Bᵢ Bⱼ Y : Scheme.{u}} {a : Aᵢ ⟶ Aⱼ} {a' : Bᵢ ⟶ Bⱼ} {lᵢ : Aᵢ ⟶ Bᵢ} {lⱼ : Aⱼ ⟶ Bⱼ}
    {Lᵢ : Bᵢ ⟶ Y} {Lⱼ : Bⱼ ⟶ Y} {Gᵢ : Aᵢ ⟶ Y} {Gⱼ : Aⱼ ⟶ Y} (nat : lᵢ ≫ a' = a ≫ lⱼ)
    (v : a' ≫ Lⱼ = Lᵢ) (eᵢ : Gᵢ = lᵢ ≫ Lᵢ) (eⱼ : Gⱼ = lⱼ ≫ Lⱼ)
    {M : Y.Modules} {N : Bⱼ.Modules} (r : (pullback Lⱼ).obj M ⟶ N) :
    (pullbackCongr eᵢ).hom.app M ≫ (pullbackComp lᵢ Lᵢ).inv.app M ≫
        (pullback lᵢ).map ((pullbackCongr v).inv.app M ≫
          (pullbackComp a' Lⱼ).inv.app M ≫ (pullback a').map r) ≫
        (pullbackCompIsoOfCommSq ⟨nat⟩).hom.app N =
      (pullbackCongr (by rw [eᵢ, eⱼ, ← Category.assoc, ← nat, Category.assoc, v] :
          a ≫ Gⱼ = Gᵢ)).inv.app M ≫ (pullbackComp a Gⱼ).inv.app M ≫
        (pullback a).map ((pullbackCongr eⱼ).hom.app M ≫
          (pullbackComp lⱼ Lⱼ).inv.app M ≫ (pullback lⱼ).map r) := by
  -- Pullback along equal morphisms commutes with the composition isomorphisms.
  have key {A : Scheme.{u}} {p q : A ⟶ Bⱼ} (h : p = q) :
      (pullbackComp p Lⱼ).inv.app M ≫ (pullback p).map r ≫ (pullbackCongr h).hom.app N =
        eqToHom (by rw [h]) ≫ (pullbackComp q Lⱼ).inv.app M ≫ (pullback q).map r := by
    subst h
    simp [pullbackCongr]
  subst eᵢ eⱼ v
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    ← Functor.comp_map, ← Functor.comp_map,
    ← (pullbackComp lᵢ a').inv.naturality_assoc,
    ← (pullbackComp a lⱼ).inv.naturality, Iso.inv_hom_id_app_assoc]
  have := key nat
  simp only [pullbackCongr] at this
  rw [reassoc_of% this]
  simp

/-- Transport of a compatibility of morphisms of modules around a commutative square
$`l \gg b = a \gg r` along equalities $`a = a'` and $`b = b'`: if pulling {lean}`τ` back along
{lean}`a'` and following it by {lean}`ρ₀` agrees with pulling {lean}`ρ₁` back along {lean}`l` and
following it by {lean}`t`, then the same holds after replacing {lean}`a'` and {lean}`b'` by
{lean}`a` and {lean}`b`. -/
lemma pullback_map_pullbackCongr_hom_app_comp_comp_of_commSq {P₀ P₁ Q₀ Q₁ : Scheme.{u}}
    {l : P₀ ⟶ P₁} {r : Q₀ ⟶ Q₁} {a a' : P₀ ⟶ Q₀} {b b' : P₁ ⟶ Q₁} (ha : a = a') (hb : b = b')
    (w : l ≫ b = a ≫ r) {M₁ : Q₁.Modules} {M₀ : Q₀.Modules}
    {N₁ : P₁.Modules} {N₀ : P₀.Modules} (τ : (pullback r).obj M₁ ⟶ M₀)
    (ρ₁ : (pullback b').obj M₁ ⟶ N₁) (ρ₀ : (pullback a').obj M₀ ⟶ N₀)
    (t : (pullback l).obj N₁ ⟶ N₀)
    (h : (pullback a').map τ ≫ ρ₀ =
      (pullbackComp a' r).hom.app M₁ ≫
        (pullbackCongr (by rw [← ha, ← hb, w] : a' ≫ r = l ≫ b')).hom.app M₁ ≫
        (pullbackComp l b').inv.app M₁ ≫ (pullback l).map ρ₁ ≫ t) :
    (pullback l).map ((pullbackCongr hb).hom.app M₁ ≫ ρ₁) ≫ t =
      ((pullbackCompIsoOfCommSq ⟨w⟩).hom.app M₁ ≫ (pullback a).map τ) ≫
        (pullbackCongr ha).hom.app M₀ ≫ ρ₀ := by
  subst ha hb
  simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc, h, pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_app_assoc]
  simp

/-- Transport of a factorization $`\rho_i = (a^* \rho_j) \gg \psi` of morphisms out of pullbacks of
{lean}`M` along $`\mathcal{l}_i = a \gg \mathcal{l}_j` to morphisms $`f_j = \mathcal{l}_j` and
$`f_i = \mathcal{l}_i` equal to them. -/
lemma pullback_map_pullbackCongr_hom_app_comp_comp_of_comp_eq {A B Y : Scheme.{u}} {a : A ⟶ B}
    {fⱼ ℓⱼ : B ⟶ Y} {fᵢ ℓᵢ : A ⟶ Y} (hⱼ : fⱼ = ℓⱼ) (hᵢ : fᵢ = ℓᵢ) (v : a ≫ ℓⱼ = ℓᵢ)
    {M : Y.Modules} {Nⱼ : B.Modules} {Nᵢ : A.Modules}
    (ρⱼ : (pullback ℓⱼ).obj M ⟶ Nⱼ) (ρᵢ : (pullback ℓᵢ).obj M ⟶ Nᵢ)
    (ψ : (pullback a).obj Nⱼ ⟶ Nᵢ)
    (h : ρᵢ = (pullbackCongr v).inv.app M ≫ (pullbackComp a ℓⱼ).inv.app M ≫
      (pullback a).map ρⱼ ≫ ψ) :
    (pullback a).map ((pullbackCongr hⱼ).hom.app M ≫ ρⱼ) ≫ ψ =
      (pullbackComp a fⱼ).hom.app M ≫
        (pullbackCongr (by rw [hⱼ, hᵢ, v] : a ≫ fⱼ = fᵢ)).hom.app M ≫
        (pullbackCongr hᵢ).hom.app M ≫ ρᵢ := by
  subst hⱼ hᵢ h
  simp [pullbackCongr]

end AlgebraicGeometry.Scheme.Modules
