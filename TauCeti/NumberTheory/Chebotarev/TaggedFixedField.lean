/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.NumberTheory.Cyclotomic.FixedField
public import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import scripts.DocRoles

set_option doc.verso true

/-!
# The tagged fixed fields are cyclotomic

$`M / K` is Galois with $`\operatorname{Gal}(M/K)` split by
{name}`IsCyclotomicExtension.galEquivProd` as
$`\operatorname{Gal}(L/K) \times (\mathbb{Z}/m\mathbb{Z})^\times`, the second factor being the
cyclotomic character on the $`m`-th roots of unity. A _tag_ is a pair $`(\sigma, \tau)` in that
product. This file shows that when the tag satisfies
$`\operatorname{orderOf}(\sigma) \mid \operatorname{orderOf}(\tau)`, the field fixed by the cyclic
subgroup the tag generates has $`M` as an $`m`-th cyclotomic extension.

## Main results

* {forward}`TauCeti.fixedField_zpowers_isCyclotomicExtension`: for a tag $`(\sigma, \tau)` with
  $`\operatorname{orderOf}(\sigma) \mid \operatorname{orderOf}(\tau)`,
  $`M / \operatorname{fixedField}(\langle (\sigma, \tau) \rangle)` is an $`m`-th cyclotomic
  extension.
* {forward}`TauCeti.card_algEquiv_fixedField_zpowers_eq_orderOf`: $`M` has
  $`\operatorname{orderOf}(\tau)` automorphisms over that fixed field.

## References

The result is due to the Birkbeck--Brasca Chebotarev development,
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0), at
commit [55a89985d47a3befcf6069aca1da250ff088b5c7][chebotarevdensity-55a8998]. There it is two
private declarations in [CebotarevDensity/Abelian.lean][Abelian]: the source's private lemma
asserting that the compositum is cyclotomic over the fixed field, which assumes the meet is trivial,
and the source's auxiliary lemma showing that the meet of the generated subgroup with the fixing
subgroup is trivial, which supplies that hypothesis. The source combines them at their call site
rather than stating a single theorem. The hypothesis taken here is
$`\operatorname{orderOf}(\sigma) \mid \operatorname{orderOf}(\tau)`, where the source asks for
$`\#\operatorname{Gal}(L/K) \mid \operatorname{orderOf}(\tau)`.

[chebotarevdensity-55a8998]: https://github.com/CBirkbeck/chebotarev-density/tree/55a89985d47a3befcf6069aca1da250ff088b5c7
[Abelian]: https://github.com/CBirkbeck/chebotarev-density/blob/55a89985d47a3befcf6069aca1da250ff088b5c7/CebotarevDensity/Abelian.lean
-/

public section

open IntermediateField IsCyclotomicExtension
open scoped NumberField

namespace TauCeti

variable (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L]
  (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]

/-- *The tagged fixed field carries the cyclotomic extension.* For a tag $`(\sigma, \tau)` in the
splitting {lean}`Gal(M/K) ≃ Gal(L/K) × (ZMod m)ˣ` whose first component's order divides the
second's, {lean}`M` is an {lean}`m`-th cyclotomic extension of the field fixed by the cyclic
subgroup the tag generates.

The divisibility is what makes the tag's cyclic subgroup meet the fixer of $`K(\mu_m)` trivially,
which is the hypothesis the general criterion needs. -/
theorem fixedField_zpowers_isCyclotomicExtension
    (hcop : ((NumberField.discr L).natAbs).Coprime m) {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    (σ : Gal(L/K)) (τ : (ZMod m)ˣ) (hστ : orderOf σ ∣ orderOf τ) :
    IsCyclotomicExtension {m}
      (fixedField (Subgroup.zpowers ((galEquivProd K L M m hcop hζ).symm (σ, τ)))) M := by
  have : FiniteDimensional L M := finiteDimensional {m} L M
  have : FiniteDimensional K M := FiniteDimensional.trans K L M
  have : IsGalois K M := isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  refine hζ.fixedField_isCyclotomicExtension_of_inf_fixingSubgroup_eq_bot _ ?_
  rw [hζ.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow,
    ker_autToPow_eq_comap_galEquivProd K L M m hcop hζ]
  set e := galEquivProd K L M m hcop hζ
  refine Subgroup.map_injective (f := e.toMonoidHom) e.injective ?_
  rw [Subgroup.map_inf _ _ _ e.injective, MonoidHom.map_zpowers,
    Subgroup.map_comap_eq_self_of_surjective e.surjective, Subgroup.map_bot,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact Subgroup.zpowers_inf_top_prod_bot_eq_bot_iff.mpr hστ

/-- *The automorphism group of {lean}`M` over the tagged fixed field has order {lean}`orderOf τ`.*
Under the same divisibility, the cyclic group cut out by the tag has order {lean}`orderOf τ`.

The count depends only on the tag's second component: the first contributes nothing once
{lean}`orderOf σ ∣ orderOf τ`. -/
-- Not a `simp` lemma, for the reason recorded on `AlgEquiv.card_algEquiv_fixedField_zpowers`:
-- `simpNF` cannot normalise the left-hand side, because synthesising `Fintype` for the
-- automorphism group times out.
theorem card_algEquiv_fixedField_zpowers_eq_orderOf
    (hcop : ((NumberField.discr L).natAbs).Coprime m) {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    (σ : Gal(L/K)) (τ : (ZMod m)ˣ) (hστ : orderOf σ ∣ orderOf τ) :
    Nat.card (M ≃ₐ[fixedField
        (Subgroup.zpowers ((galEquivProd K L M m hcop hζ).symm (σ, τ)))] M) = orderOf τ := by
  have : FiniteDimensional L M := finiteDimensional {m} L M
  have : FiniteDimensional K M := FiniteDimensional.trans K L M
  set e := galEquivProd K L M m hcop hζ
  rw [AlgEquiv.card_algEquiv_fixedField_zpowers,
    ← orderOf_injective e.toMonoidHom e.injective, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, Prod.orderOf, Nat.lcm_comm, Nat.lcm_eq_left hστ]

end TauCeti
