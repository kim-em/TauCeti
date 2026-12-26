/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists of period invariants and admissibility by scalar characters

If $`\chi : G \to F` admits a period unit $`u \in B^x` ($`g \cdot u = \chi(g) \cdot u`, e.g.
Fontaine's cyclotomic period $`t \in B_{\mathrm{cris}}^\times`) and
$`\sigma g v = \chi g \cdot \rho g v`, multiplication by $`u^{-1}` intertwines the diagonal actions
on $`B \otimes_{F} V`, induces $`D_B(\rho) \simeq_{E} D_B(\sigma)`
({forward (full := Representation.periodInvariantsTwist)}`periodInvariantsTwist`), and preserves
bijectivity of Fontaine's comparison map. Scalar-character representations with a period unit
(including integer powers $`\chi^c`) are $`B`-admissible for every regular period ring.

## Main definitions and results

* {forward}`Representation.periodAction_smul_of_twist`,
  {forward}`Representation.periodAction_smul_inv_of_twist`,
  {forward}`Representation.periodInvariantsTwist`,
  {forward}`Representation.coe_periodInvariantsTwist`,
  {forward}`Representation.coe_periodInvariantsTwist_symm`
* {forward}`Representation.periodComparison_lTensor_periodInvariantsTwist`,
  {forward}`Representation.periodComparison_bijective_iff_of_twist`,
  {forward}`Representation.periodComparison_bijective_iff_of_zpow_twist`,
  {forward}`Representation.periodComparison_surjective_of_smul`,
  {forward}`Representation.periodComparison_bijective_of_smul`,
  {forward}`Representation.periodComparison_bijective_of_zpow_smul`

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5;
  J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, Chapter 2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/Crystalline/Basic.lean][Basic] (the source's Tate-twist admissibility
  lemma New.Period.IsAdmissible.tate_twist, the source's lemma
  New.Period.isAdmissible_of_cyclotomicGp_zpow on integer powers of the cyclotomic character).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Basic.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G B V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- Multiplication by {lean}`u` intertwines {lean}`σ.periodAction B g` with
{lean}`ρ.periodAction B g`. -/
theorem periodAction_smul_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : B}
    (hu : ∀ g : G, g • u = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B g (u • x) = u • σ.periodAction B g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [smul_tmul', periodAction_tmul, smul_mul', hu g, hσ g v, tmul_smul,
      ← algebraMap_smul B (χ g), smul_eq_mul]; rw [mul_left_comm u, mul_assoc]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- Multiplication by $`u^{-1}` intertwines {lean}`ρ.periodAction B g` with
{lean}`σ.periodAction B g`. -/
theorem periodAction_smul_inv_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) (g : G) (x : B ⊗[F] V) :
    σ.periodAction B g ((u⁻¹ : Bˣ) • x) = (u⁻¹ : Bˣ) • ρ.periodAction B g x := by
  have h := periodAction_smul_of_twist ρ σ hu hσ g ((u⁻¹ : Bˣ) • x)
  rw [← Units.smul_def, smul_inv_smul] at h
  rw [← inv_smul_smul u (σ.periodAction B g _), Units.smul_def u, ← h]

section Invariants
variable (B) (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
  [SMulCommClass G E B]
section TwistEquiv
variable (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
  (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
  (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v)

/-- Multiplication by $`u^{-1}` gives an {lean}`E`-linear equivalence
$`D_B(\rho) \simeq_{E} D_B(\sigma)`. -/
def periodInvariantsTwist : ρ.periodInvariants B E ≃ₗ[E] σ.periodInvariants B E where
  toFun x := ⟨(u⁻¹ : Bˣ) • (x : B ⊗[F] V), σ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_smul_inv_of_twist ρ σ hu hσ, ρ.mem_periodInvariants_iff.mp x.property g]⟩
  invFun y := ⟨(u : Bˣ) • (y : B ⊗[F] V), ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [Units.smul_def, periodAction_smul_of_twist ρ σ hu hσ,
      σ.mem_periodInvariants_iff.mp y.property g]⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' e _ := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← algebraMap_smul B e,
      Units.smul_def, smul_smul]; rw [mul_comm (u⁻¹ : Bˣ).val])
  left_inv x := Subtype.ext (smul_inv_smul u (x : B ⊗[F] V))
  right_inv y := Subtype.ext (inv_smul_smul u (y : B ⊗[F] V))

variable {B E}

@[simp] theorem coe_periodInvariantsTwist (x : ρ.periodInvariants B E) :
    (periodInvariantsTwist B E ρ σ hu hσ x : B ⊗[F] V) = (u⁻¹ : Bˣ) • (x : B ⊗[F] V) := by rfl

@[simp] theorem coe_periodInvariantsTwist_symm (y : σ.periodInvariants B E) :
    ((periodInvariantsTwist B E ρ σ hu hσ).symm y : B ⊗[F] V) = (u : Bˣ) • (y : B ⊗[F] V) := by rfl

/-- {name}`periodInvariantsTwist` intertwines the comparison maps of {lean}`ρ` and {lean}`σ`. -/
theorem periodComparison_lTensor_periodInvariantsTwist (z : B ⊗[E] ρ.periodInvariants B E) :
    σ.periodComparison B E ((periodInvariantsTwist B E ρ σ hu hσ).toLinearMap.lTensor B z) =
      (u⁻¹ : Bˣ) • ρ.periodComparison B E z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, periodComparison_tmul,
      coe_periodInvariantsTwist, Units.smul_def, smul_smul]; rw [mul_comm b]
  | add x y hx hy => simp [map_add, smul_add, hx, hy]

end TwistEquiv
variable {B E}

/-- Twisting by a character with a period unit preserves bijectivity of the comparison map. -/
theorem periodComparison_bijective_iff_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) :
    Function.Bijective (σ.periodComparison B E) ↔ Function.Bijective (ρ.periodComparison B E) := by
  let e := LinearEquiv.lTensor B (periodInvariantsTwist B E ρ σ hu hσ)
  have hcomp : σ.periodComparison B E ∘ e =
      (MulAction.toPerm (u⁻¹ : Bˣ)) ∘ ρ.periodComparison B E :=
    funext fun z ↦ by
      dsimp only [e, Function.comp_apply]
      rw [MulAction.toPerm_apply, ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_lTensor]
      exact periodComparison_lTensor_periodInvariantsTwist ρ σ hu hσ z
  rw [← Function.Bijective.of_comp_iff _ e.bijective, hcomp,
    Function.Bijective.of_comp_iff' (MulAction.toPerm (u⁻¹ : Bˣ)).bijective]

/-- Twisting by $`\chi^c` preserves bijectivity of Fontaine's comparison map. -/
theorem periodComparison_bijective_iff_of_zpow_twist (ρ σ : Representation F G V) {χ : G → Fˣ}
    {t : Bˣ} (ht : ∀ g : G, g • (t : B) = algebraMap F B (χ g : F) * t) (c : ℤ)
    (hσ : ∀ (g : G) (v : V), σ g v = ((χ g ^ c : Fˣ) : F) • ρ g v) :
    Function.Bijective (σ.periodComparison B E) ↔ Function.Bijective (ρ.periodComparison B E) :=
  periodComparison_bijective_iff_of_twist ρ σ
    (fun g ↦ TauCeti.smul_val_zpow_eq_map_zpow_mul (algebraMap F B).toMonoidHom (ht g) c) hσ

/-- A scalar-character representation admitting a period unit has a surjective comparison map. -/
theorem periodComparison_surjective_of_smul (ρ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hρ : ∀ (g : G) (v : V), ρ g v = χ g • v) :
    Function.Surjective (ρ.periodComparison B E) := fun x ↦ by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    have hinv : (u⁻¹ : Bˣ) • ((1 : B) ⊗ₜ[F] v) ∈ ρ.periodInvariants B E :=
      ρ.mem_periodInvariants_iff.mpr fun g ↦ by
        rw [periodAction_smul_inv_of_twist (1 : Representation F G V) ρ hu (by simpa using hρ),
          periodAction_tmul, smul_one, MonoidHom.one_apply, one_apply_eq_self]
    refine ⟨(b * (u : B)) ⊗ₜ ⟨(u⁻¹ : Bˣ) • ((1 : B) ⊗ₜ[F] v), hinv⟩, ?_⟩
    simp only [periodComparison_tmul, Units.smul_def, mul_assoc, Units.mul_inv, mul_one,
      smul_tmul', smul_eq_mul]
  | add _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨a + c, map_add _ a c⟩

end Invariants

/-- For a regular period ring {lean}`B`, a scalar-character representation with a period unit is
{lean}`B`-admissible. -/
theorem periodComparison_bijective_of_smul {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B]
    [SMulCommClass G E B] (ρ : Representation F G V) (h : TauCeti.IsRegularPeriodRing F E G B)
    {χ : G → F} {u : Bˣ} (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hρ : ∀ (g : G) (v : V), ρ g v = χ g • v) : Function.Bijective (ρ.periodComparison B E) :=
  ⟨ρ.periodComparison_injective h, periodComparison_surjective_of_smul ρ hu hρ⟩

/-- For a regular period ring {lean}`B`, a representation acting through $`\chi^c` is
{lean}`B`-admissible. -/
theorem periodComparison_bijective_of_zpow_smul {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) {χ : G → Fˣ} {t : Bˣ}
    (ht : ∀ g : G, g • (t : B) = algebraMap F B (χ g : F) * t) (c : ℤ)
    (hρ : ∀ (g : G) (v : V), ρ g v = ((χ g ^ c : Fˣ) : F) • v) :
    Function.Bijective (ρ.periodComparison B E) :=
  periodComparison_bijective_of_smul ρ h
    (fun g ↦ TauCeti.smul_val_zpow_eq_map_zpow_mul (algebraMap F B).toMonoidHom (ht g) c) hρ

end Representation
