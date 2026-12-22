/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal elementary-2 quotient of a free abelian group

For a finite-rank free $`\mathbb{Z}`-module $`A`, the multiplicative group
{forward_lean}`Multiplicative A` has maximal elementary-2 quotient of cardinality
$`2^{\operatorname{rank}}`: squaring is doubling, and $`A / 2A` is an $`\mathbb{F}_2`-vector space
with basis the reduction of any $`\mathbb{Z}`-basis. Correspondingly the 2-rank of
{forward_lean}`Multiplicative A` is exactly the $`\mathbb{Z}`-rank of $`A`.

This is the free building block complementing the finite cyclic one of
{module -checked}`TauCeti.Algebra.Group.ElementaryTwoQuotient.Cyclic`: through a product
decomposition of a finitely generated abelian group, the two together compute its number of square
classes. For the unit group of a number field, Dirichlet's unit theorem gives a free part
$`\operatorname{Fin}(\operatorname{rank}) \to \mathbb{Z}`, which contributes
$`2^{\operatorname{rank}}` square classes of units.

The counting itself is Mathlib's {name}`ModN.natCard_eq` ($`|A/nA| = n^{\operatorname{rank}}` for a
free finite-rank $`\mathbb{Z}`-module); this file transports it along the identification of
{forward_lean}`Additive (Multiplicative A)` with $`A`.

## Main results

* {forward}`TauCeti.card_elementaryTwoQuotient_multiplicative`:
  $`|\operatorname{Multiplicative}(A) / \operatorname{Multiplicative}(A)^2| = 2^{\operatorname{finrank}(\mathbb{Z}, A)}`,
  with the corresponding {name}`Finite` instance (the group is infinite for positive rank, so the
  generic instance does not apply in general).
* {forward}`TauCeti.twoRank_multiplicative`: the 2-rank of {forward_lean}`Multiplicative A` is
  $`\operatorname{finrank}(\mathbb{Z}, A)`.
-/

public section

namespace TauCeti

variable (A : Type*) [AddCommGroup A]

/-- The doubling submodule of {lean}`Additive (Multiplicative A)` corresponds to the doubling
submodule of {lean}`A` under the canonical identification, the compatibility fact needed to
transport the {name}`ModN` model of the elementary-2 quotient. Kept private to the file. -/
private theorem map_range_lsmul_two_additiveMultiplicative :
    (LinearMap.range (LinearMap.lsmul ℤ (Additive (Multiplicative A)) ((2 : ℕ) : ℤ))).map
        ((AddEquiv.additiveMultiplicative A).toIntLinearEquiv :
          Additive (Multiplicative A) →ₗ[ℤ] A) =
      LinearMap.range (LinearMap.lsmul ℤ A ((2 : ℕ) : ℤ)) := by
  rw [← LinearMap.range_comp]
  have hcomp : ((AddEquiv.additiveMultiplicative A).toIntLinearEquiv :
        Additive (Multiplicative A) →ₗ[ℤ] A) ∘ₗ
          LinearMap.lsmul ℤ (Additive (Multiplicative A)) ((2 : ℕ) : ℤ) =
      LinearMap.lsmul ℤ A ((2 : ℕ) : ℤ) ∘ₗ
        ((AddEquiv.additiveMultiplicative A).toIntLinearEquiv :
          Additive (Multiplicative A) →ₗ[ℤ] A) := by
    ext x
    simp only [Nat.cast_ofNat, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      AddEquiv.coe_toIntLinearEquiv, Function.comp_apply, LinearMap.lsmul_apply,
      AddEquiv.additiveMultiplicative_apply, toMul_zsmul, zpow_ofNat, toAdd_pow]
    exact (natCast_zsmul (Multiplicative.toAdd (Additive.toMul x)) 2).symm
  rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

/-- The elementary-2 quotient of {lean}`Multiplicative A` is $`\mathbb{F}_2`-linearly equivalent to
$`A / 2A`, by transporting along the identification of {lean}`Additive (Multiplicative A)` with
{lean}`A`. Kept private to the file. -/
private theorem nonempty_linearEquiv_modN :
    Nonempty (ElementaryTwoQuotient (Multiplicative A) ≃ₗ[ZMod 2] ModN A 2) :=
  let e := (Submodule.Quotient.equiv _ _ (AddEquiv.additiveMultiplicative A).toIntLinearEquiv
    (map_range_lsmul_two_additiveMultiplicative A)).toAddEquiv
  ⟨{ e with map_smul' := ZMod.map_smul e.toAddMonoidHom }⟩

variable [Module.Free ℤ A] [Module.Finite ℤ A]

/-- *A finite-rank free abelian group has $`2^{\operatorname{rank}}` square classes.* For a free
$`\mathbb{Z}`-module {lean}`A` of finite rank, the maximal elementary-2 quotient of
{lean}`Multiplicative A` has cardinality {lean}`2 ^ Module.finrank ℤ A`. This is Mathlib's
{name}`ModN.natCard_eq` transported along the identification of {lean}`Additive (Multiplicative A)`
with {lean}`A`. -/
theorem card_elementaryTwoQuotient_multiplicative :
    Nat.card (ElementaryTwoQuotient (Multiplicative A)) = 2 ^ Module.finrank ℤ A := by
  calc
    Nat.card (ElementaryTwoQuotient (Multiplicative A))
        = Nat.card (ModN A 2) :=
          Nat.card_congr (nonempty_linearEquiv_modN A).some.toEquiv
    _ = 2 ^ Module.finrank ℤ A := ModN.natCard_eq A 2

/-- The elementary-2 quotient of a finite-rank free abelian group is finite. The group is infinite
for positive rank, so the generic $`\operatorname{Finite}(G) \to \operatorname{Finite}(G/G^2)`
instance does not apply in general; this instance lets consumers combine the free factor with the
{name}`twoRank`-level product and divisibility lemmas. -/
instance : Finite (ElementaryTwoQuotient (Multiplicative A)) :=
  Nat.finite_of_card_ne_zero (by simp [card_elementaryTwoQuotient_multiplicative])

omit [Module.Finite ℤ A] in
/-- The 2-rank of a free abelian group is its rank:
{lean}`twoRank (Multiplicative A) = Module.finrank ℤ A`. For a free group of infinite rank both
sides are $`0` by the convention of {name}`Module.finrank`. -/
theorem twoRank_multiplicative : twoRank (Multiplicative A) = Module.finrank ℤ A := by
  rw [twoRank_def, (nonempty_linearEquiv_modN A).some.finrank_eq,
    Module.finrank_eq_nat_card_basis (ModN.basis (n := 2) (Module.Free.chooseBasis ℤ A)),
    Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis ℤ A)]

end TauCeti
