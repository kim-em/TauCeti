/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed field of a subgroup meeting the cyclotomic fixers trivially

If $`M` contains a primitive $`m`-th root of unity and a subgroup $`H \le \operatorname{Gal}(M/K)`
meets $`\operatorname{Gal}(M/K(\mu_m))` trivially, then $`M` is an $`m`-th cyclotomic extension of
the fixed field $`M^H`.

Only the subgroup $`H` is assumed finite; $`M / K` need not be finite or Galois. The root of unity
enters as a hypothesis rather than through an ambient cyclotomic tower, so no separately quantified
intermediate field or cyclotomic tower appears among the arguments — the fixed field itself is of
course an {name}`IntermediateField` of $`M / K`,
being the base of the conclusion.

Nothing here needs $`H` to be cyclic. The Chebotarev application takes
$`H = \langle (\sigma, \tau) \rangle` (the {name}`Subgroup.zpowers` of a pair), but the argument
is the Galois correspondence and uses neither a generator nor cyclicity.

## Main results

* {forward}`IsPrimitiveRoot.fixedField_isCyclotomicExtension_of_inf_fixingSubgroup_eq_bot`

## Provenance

The proof is adapted from the private [compositum\_isCyclotomic\_over\_fixedField][Abelian-410] in
[CebotarevDensity/Abelian.lean][Abelian] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d].
That version is stated for a cyclic subgroup over a tower $`K \subseteq L \subseteq M` of number
fields; the hypotheses here are weaker.

[Abelian]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/Abelian.lean
[Abelian-410]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/Abelian.lean#L410
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

open IntermediateField

/-- *The fixed field of {lean}`H` carries the cyclotomic extension*, whenever {lean}`H` meets the
fixers of $`K(\mu_m)` trivially.

The trivial meet says exactly that $`M^H` and $`K(\mu_m)` generate {lean}`M`, so adjoining a
primitive root to $`M^H` recovers all of {lean}`M`. -/
theorem IsPrimitiveRoot.fixedField_isCyclotomicExtension_of_inf_fixingSubgroup_eq_bot
    {K M : Type*} [Field K] [Field M] [Algebra K M]
    {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m) (H : Subgroup (M ≃ₐ[K] M)) [Finite H]
    (hmeet : H ⊓ (adjoin K {b : M | b ^ m = 1}).fixingSubgroup = ⊥) :
    IsCyclotomicExtension {m} (fixedField H) M := by
  set F : IntermediateField K M := fixedField H
  set Kμ : IntermediateField K M := adjoin K {b : M | b ^ m = 1}
  have hadjζ : adjoin K {ζ} = Kμ := hζ.adjoin_singleton_eq_adjoin_nth_roots
  -- a trivial meet of fixing subgroups is a sup equal to `⊤`
  have htop : F ⊔ Kμ = ⊤ := (H.fixedField_sup_eq_top_iff Kμ).mpr hmeet
  -- hence `ζ` generates `M` over `F`
  have htopF : adjoin F {ζ} = ⊤ := by
    apply restrictScalars_injective K
    rw [restrictScalars_adjoin_eq_sup, hadjζ, htop, restrictScalars_top]
  have : Algebra.IsIntegral F M := Algebra.IsIntegral.of_finite F M
  have hcyc : IsCyclotomicExtension {m} F (adjoin F {ζ}) :=
    IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension (K := F) hζ
  rw [htopF] at hcyc
  exact IsCyclotomicExtension.equiv (S := {m}) (A := F) (f := topEquiv)
