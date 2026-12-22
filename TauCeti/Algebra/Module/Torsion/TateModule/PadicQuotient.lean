/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate module of $`\mathbb{Q}_p / \mathbb{Z}_p`

The $`p^n`-torsion of $`\mathbb{Q}_p / \mathbb{Z}_p` is a cyclic group of order $`p^n`: since
multiplication by $`p^n` is bijective on $`\mathbb{Q}_p`, the connecting isomorphism
{name}`TauCeti.torsionByδEquiv` of
$`0 \to \mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p / \mathbb{Z}_p \to 0` identifies it with
$`\mathbb{Z}_p / p^n \mathbb{Z}_p`. So for a finite index type $`\iota` the $`p^n`-torsion of
$`(\mathbb{Q}_p / \mathbb{Z}_p)^{\iota}` has $`(p^n)^{\#\iota}` elements, and the finite-rank
criterion {name}`TauCeti.TateModule.nonempty_linearEquiv_of_natCard` identifies the $`p`-adic Tate
module of $`(\mathbb{Q}_p / \mathbb{Z}_p)^{\iota}` with $`\mathbb{Z}_p^{\iota}`. This is the model
computation for the Tate term of the completion exact sequence of a group whose $`p`-primary torsion
is divisible of finite corank.

Throughout, $`\mathbb{Q}_p / \mathbb{Z}_p` is the quotient of $`\mathbb{Q}_p` by its unit
$`\mathbb{Z}_p`-submodule $`1`, the image of $`\mathbb{Z}_p`.

## Main results

* {forward}`TauCeti.TateModule.natCard_tateModuleLevel_padicQuotient`:
  $`(\mathbb{Q}_p / \mathbb{Z}_p)[p^n]` has $`p^n` elements.
* {forward}`TauCeti.TateModule.nonempty_linearEquiv_pi_padicQuotient`:
  $`T_p ((\mathbb{Q}_p / \mathbb{Z}_p)^{\iota}) \simeq \mathbb{Z}_p^{\iota}` for finite $`\iota`.
* {forward}`TauCeti.TateModule.nonempty_linearEquiv_padicQuotient`:
  $`T_p (\mathbb{Q}_p / \mathbb{Z}_p) \simeq \mathbb{Z}_p`.
-/

public section

noncomputable section

open scoped Pointwise

namespace TauCeti

namespace TateModule

variable (p : ℕ) [hp : Fact p.Prime]

/-- *The $`p^n`-torsion of $`\mathbb{Q}_p / \mathbb{Z}_p` has $`p^n` elements.* It is
$`\mathbb{Z}_p / p^n \mathbb{Z}_p` by the connecting isomorphism of
$`0 \to \mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p / \mathbb{Z}_p \to 0`. -/
theorem natCard_tateModuleLevel_padicQuotient (n : ℕ) :
    Nat.card (TateModuleLevel p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) n) = p ^ n := by
  -- multiplication by `p ^ n` is bijective on `ℚ_p`
  have hr : Function.Bijective fun x : ℚ_[p] ↦ (p : ℤ_[p]) ^ n • x := by
    simpa only [Algebra.smul_def, map_pow, map_natCast] using
      mulLeft_bijective₀ ((p : ℚ_[p]) ^ n) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  -- the image `1` of `ℤ_p` in `ℚ_p` is a copy of `ℤ_p`
  let e : ℤ_[p] ≃ₗ[ℤ_[p]] (1 : Submodule ℤ_[p] ℚ_[p]) :=
    (Submodule.oneEquivOfInjective (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])).symm
  have hspan : (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] ℤ_[p]) = Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [← Nat.card_zmod (p ^ n)]
  refine Nat.card_congr <| (Equiv.subtypeEquivRight fun x ↦ ?_).trans <|
    (torsionByδEquiv _ (LinearMap.exact_subtype_mkQ 1) (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) hr).toEquiv.trans <|
    (QuotSMulTop.congr _ e).symm.toEquiv.trans <|
    (Submodule.quotEquivOfEq _ _ hspan).toEquiv.trans (PadicInt.quotientSpanPowEquivZMod n).toEquiv
  rw [AddSubgroup.torsionBy.nsmul_iff, Submodule.mem_torsionBy_iff, ← Nat.cast_smul_eq_nsmul ℤ_[p],
    Nat.cast_pow]

/-- *$`T_p ((\mathbb{Q}_p / \mathbb{Z}_p)^{\iota}) \simeq \mathbb{Z}_p^{\iota}`* for a finite index
type {lean}`ι`. This result only asserts that an isomorphism exists. -/
theorem nonempty_linearEquiv_pi_padicQuotient (ι : Type*) [Finite ι] :
    Nonempty (TateModule p (ι → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ≃ₗ[ℤ_[p]] (ι → ℤ_[p])) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_natCard (p := p) (r := Nat.card ι) fun n ↦ by
    rw [Nat.card_congr (AddSubgroup.torsionByPiEquiv
        (fun _ : ι ↦ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) _).toEquiv, Nat.card_fun,
      natCard_tateModuleLevel_padicQuotient]
  exact ⟨e.trans (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] (Finite.equivFin ι))⟩

/-- *$`T_p (\mathbb{Q}_p / \mathbb{Z}_p) \simeq \mathbb{Z}_p`.* This result only asserts that an
isomorphism exists. -/
theorem nonempty_linearEquiv_padicQuotient :
    Nonempty (TateModule p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_natCard (p := p) (r := 1) fun n ↦ by
    rw [natCard_tateModuleLevel_padicQuotient, pow_one]
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) ℤ_[p] ℤ_[p])⟩

end TateModule

end TauCeti
