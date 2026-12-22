/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules over a finite product of rings

Let $`\pi_i : C \to B_i` be a finite family of maps of commutative rings exhibiting $`C` as the
product $`\prod B_i`, that is with the ring homomorphism {name}`RingHom.pi` of the $`\pi_i`,
$`C \to \prod_i B_i`, bijective. Then a $`C`-module $`M` is the product of its extensions of
scalars: $`m \mapsto (1 \otimes m)_i` is a bijection
$`M \to \prod_i B_i \otimes_C M` ({forward}`ModuleCat.bijective_pi_extendScalars_one_tmul`). It is
the splitting {name}`TensorProduct.equivPiOfBijective` along the isomorphism $`C \cong \prod_i B_i`,
$`c \mapsto (c \cdot 1)_i`.

Consequently the functor $`M \mapsto (B_i \otimes_C M)_i` from $`C`-modules to families of
$`B_i`-modules is an equivalence of categories
({forward}`ModuleCat.isEquivalence_pi'ExtendScalars`). A family $`(N_i)` comes from the $`C`-module
{forward_lean}`∀ i, Nᵢ`, on which $`C` acts through the $`\pi_i`. This is the algebraic form of the
statement that quasi-coherent modules on a finite disjoint union of affine schemes are families of
quasi-coherent modules on the pieces.

## Main declarations

* {forward}`ModuleCat.bijective_pi_extendScalars_one_tmul`: $`m \mapsto (1 \otimes m)_i` is
  bijective.
* {forward}`ModuleCat.fullyFaithfulPi'ExtendScalars`: $`M \mapsto (B_i \otimes_C M)_i` is fully
  faithful.
* {forward}`ModuleCat.isEquivalence_pi'ExtendScalars`: it is an equivalence of categories.
-/

public section

universe w u

open CategoryTheory
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

variable {ι : Type w} {C : Type u} [CommRing C] {B : ι → Type u} [∀ i, CommRing (B i)]
  {π : ∀ i, C →+* B i}

/-- If $`\pi_i : C \to B_i` is a finite family exhibiting {lean}`C` as the product of the $`B_i`,
then every {lean}`C`-module {lean}`M` is the product of its extensions of scalars along the
$`\pi_i`: the map $`m \mapsto (1 \otimes m)_i` from {lean}`M` to $`\prod_i B_i \otimes_C M` is
bijective. -/
theorem bijective_pi_extendScalars_one_tmul [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    Function.Bijective fun (m : M) (i : ι) ↦
      ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M) := by
  -- The unit of `Bᵢ`, viewed in the `C`-module `Bᵢ` on which `C` acts through `πᵢ`.
  let b (i : ι) : (restrictScalars (π i)).obj (of (B i) (B i)) := (1 : B i)
  -- `c • 1 = πᵢ c * 1`, so `c ↦ (c • 1)ᵢ` is `RingHom.pi π`.
  have h1 : ⇑(RingHom.pi π) = fun (c : C) (i : ι) ↦ c • b i :=
    funext fun c ↦ funext fun i ↦ (mul_one (π i c)).symm
  let u := TensorProduct.equivPiOfBijective M b (h1 ▸ hπ)
  have hu : ⇑u = fun (m : M) (i : ι) ↦ ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M) :=
    funext fun m ↦ funext fun i ↦ TensorProduct.equivPiOfBijective_apply _ _ m i
  exact hu ▸ u.bijective

/-- The bijection $`m \mapsto (1 \otimes m)_i` of
{name}`ModuleCat.bijective_pi_extendScalars_one_tmul`, as a linear equivalence from {lean}`M` to the
product of the restrictions of scalars of $`B_i \otimes_C M`. Its components are the units of the
adjunctions between extension and restriction of scalars. -/
noncomputable def piExtendScalarsLinearEquiv [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    M ≃ₗ[C] ∀ i, (restrictScalars (π i)).obj ((extendScalars (π i)).obj M) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).unit.app M).hom)
    (by
      have h : (fun (m : M) (i : ι) ↦ ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M)) =
          ⇑(LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).unit.app M).hom) :=
        funext fun m ↦ funext fun i ↦ (extendRestrictScalarsAdj_unit_app_apply (π i) M m).symm
      exact h ▸ bijective_pi_extendScalars_one_tmul hπ M)

@[simp]
lemma piExtendScalarsLinearEquiv_apply [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) (m : M) (i : ι) :
    piExtendScalarsLinearEquiv hπ M m i = (1 : B i) ⊗ₜ[C, π i] m :=
  extendRestrictScalarsAdj_unit_app_apply (π i) M m

variable (π) in
/-- The functor sending a {lean}`C`-module $`M` to the family of its extensions of scalars
$`B_i \otimes_C M` along a family of ring maps $`\pi_i : C \to B_i`. -/
noncomputable abbrev pi'ExtendScalars : ModuleCat.{max u w} C ⥤ ∀ i, ModuleCat.{max u w} (B i) :=
  Functor.pi' fun i ↦ extendScalars (π i)

/-- If $`\pi_i : C \to B_i` is a finite family exhibiting {lean}`C` as the product of the $`B_i`,
then $`M \mapsto (B_i \otimes_C M)_i` is fully faithful: a family of $`B_i`-linear maps
$`B_i \otimes_C M \longrightarrow B_i \otimes_C M'` is the family of extensions of scalars of a
unique {lean}`C`-linear map $`M \longrightarrow M'`. -/
noncomputable def fullyFaithfulPi'ExtendScalars [Finite ι]
    (hπ : Function.Bijective (RingHom.pi π)) : (pi'ExtendScalars π).FullyFaithful where
  preimage {M M'} g := ofHom ((piExtendScalarsLinearEquiv hπ M').symm.toLinearMap ∘ₗ
    LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).homEquiv _ _ (g i)).hom)
  map_preimage {M M'} g := by
    funext i
    refine ExtendScalars.hom_ext fun m ↦ ?_
    exact congrFun ((piExtendScalarsLinearEquiv hπ M').apply_symm_apply
      (fun i ↦ ((extendRestrictScalarsAdj (π i)).homEquiv _ _ (g i)).hom m)) i
  preimage_map {M M'} φ := by
    ext m
    refine (piExtendScalarsLinearEquiv hπ M').symm_apply_eq.2 (funext fun i ↦ ?_)
    -- Both sides are `1 ⊗ φ m`, by the definitions of the unit and of `homEquiv`.
    exact (ExtendScalars.map_tmul (π i) φ 1 m).symm

/-- If $`\pi_i : C \to B_i` is a finite family exhibiting {lean}`C` as the product of the $`B_i`,
then extension of scalars along the $`\pi_i` is an equivalence between {lean}`C`-modules and
families of $`B_i`-modules. -/
theorem isEquivalence_pi'ExtendScalars [Finite ι] (hπ : Function.Bijective (RingHom.pi π)) :
    (pi'ExtendScalars π).IsEquivalence := by
  have hff := fullyFaithfulPi'ExtendScalars hπ
  have := hff.full
  have := hff.faithful
  have : (pi'ExtendScalars π).EssSurj := ⟨fun N ↦ by
    -- The family `(Nᵢ)` comes from the `C`-module `∀ i, Nᵢ`.
    let P : ModuleCat.{max u w} C := of C (∀ i, (restrictScalars (π i)).obj (N i))
    -- The component at `i`: project to `Nᵢ`, then multiply out `Bᵢ ⊗_C Nᵢ → Nᵢ`.
    let v (i : ι) : (extendScalars (π i)).obj P ⟶ N i :=
      (extendScalars (π i)).map (ofHom (LinearMap.proj (R := C)
        (φ := fun j ↦ ↑((restrictScalars (π j)).obj (N j))) i)) ≫
        (extendRestrictScalarsAdj (π i)).counit.app (N i)
    have hv (x : P) (i : ι) : v i (piExtendScalarsLinearEquiv hπ P x i) = x i :=
      extendRestrictScalarsAdj_counit_app_apply_one_tmul (π i) (N i) (x i)
    -- `Pi.map v` inverts the bijection `P ≅ ∀ i, Bᵢ ⊗_C P`, so each `v i` is bijective.
    have hmap : Pi.map (fun i ↦ ⇑(v i)) = (piExtendScalarsLinearEquiv hπ P).symm := by
      funext t
      obtain ⟨x, rfl⟩ := (piExtendScalarsLinearEquiv hπ P).surjective t
      rw [LinearEquiv.symm_apply_apply]
      exact funext (hv x)
    have hbij (i : ι) : Function.Bijective (v i) := by
      classical
      refine ⟨Pi.map_injective.mp (hmap ▸ (piExtendScalarsLinearEquiv hπ P).symm.injective) i,
        fun n ↦ ⟨piExtendScalarsLinearEquiv hπ P (Pi.single i n) i, (hv (Pi.single i n) i).trans
        (Pi.single_eq_same (M := fun j ↦ ↑((restrictScalars (π j)).obj (N j))) i n)⟩⟩
    exact ⟨P, ⟨Pi.isoMk fun i ↦ (LinearEquiv.ofBijective (v i).hom (hbij i)).toModuleIso⟩⟩⟩
  exact { }

end ModuleCat
