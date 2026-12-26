/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RepresentationTheory.SymmetricAlgebra.FaithfulImage
import TauCeti.RingTheory.Invariant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of a symmetric algebra over its invariants

Let $`\rho` be a faithful representation of a group $`G` on a module $`M`, acting on the symmetric
algebra $`\operatorname{Sym} M` through {name}`Representation.symmetricAlgebraMulSemiringAction`.
The induced action on $`\operatorname{Sym} M` is again faithful, since $`\operatorname{Sym} M`
contains $`M` in degree one
({name}`Representation.faithfulSMul_symmetricAlgebraMulSemiringAction_iff`), and its fixed
subalgebra is the invariant subalgebra $`\operatorname{Sym}(M)^G` by definition. So $`G` is a Galois
group of $`\operatorname{Sym} M` over $`\operatorname{Sym}(M)^G` in the sense of Mathlib's
{name}`IsGaloisGroup`, and Mathlib's Galois theory for {name}`IsGaloisGroup` applies to it.

Over a domain $`R` with $`M` free, $`\operatorname{Sym} M` is a domain, and for a finite group the
extension of fraction fields
$`\operatorname{Frac}(\operatorname{Sym} M) / \operatorname{Frac}(\operatorname{Sym}(M)^G)` is
Galois with group $`G`. Taking $`M = V^*` with the contragredient action, this is the extension
$`K(V) / K(V)^G` of rational functions on $`V` and its invariant subfield. Two consequences of the
Galois correspondence are recorded:

* for a subgroup $`H`, the elements of $`G` fixing every $`H`-invariant polynomial are exactly the
  elements of $`H`. When $`H` is normal, this says that $`G / H` acts faithfully on
  $`\operatorname{Sym}(M)^H`, that is, on the intermediate quotient $`V/H` in $`V \to V/H \to V/G`;
* the rank of $`\operatorname{Sym} M` over $`\operatorname{Sym}(M)^G`, the generic degree of the
  quotient map $`V \to V/G`, is $`|G|`.

A faithful action on $`V` gives a faithful contragredient action on $`V^*` by
{name (scope := "TauCeti.RepresentationTheory.Dual")}`Representation.dual_injective_iff`, so these
statements apply to polynomial functions on $`V`.

## Main results

* {forward}`Representation.isGaloisGroup_symmetricAlgebraInvariants`: for faithful $`\rho`, $`G` is
  a Galois group of $`\operatorname{Sym} M` over $`\operatorname{Sym}(M)^G`.
* {forward}`Representation.isGaloisGroup_fractionRing_symmetricAlgebraInvariants`: for finite $`G`
  and $`\operatorname{Sym} M` a domain, it is the Galois group of the extension of fraction fields.
* {forward}`Representation.fixingSubgroup_symmetricAlgebraInvariants_comp_subtype`: the subgroup of
  $`G` fixing the invariants of a subgroup $`H` is $`H`.
* {forward}`Representation.finrank_symmetricAlgebraInvariants`: $`\operatorname{Sym} M` has rank
  $`|G|` over $`\operatorname{Sym}(M)^G`.
* {forward}`Representation.isGalois_fractionRing_symmetricAlgebraInvariants`: for finite $`G` and
  $`\operatorname{Sym} M` a domain,
  $`\operatorname{Frac}(\operatorname{Sym} M) / \operatorname{Frac}(\operatorname{Sym}(M)^G)` is
  Galois, with no faithfulness assumption.
* {forward}`Representation.finrank_fractionRing_symmetricAlgebraInvariants`: for finite $`G`,
  faithful $`\rho` and $`\operatorname{Sym} M` a domain, this extension has degree $`|G|`.
* {forward}`Representation.faithfulSMul_quotient_symmetricAlgebra`: for a finite normal subgroup
  $`H`, the quotient $`G / H` acts faithfully on the $`H`-invariants.

## References

* E. Artin, _Galois Theory_, Notre Dame Mathematical Lectures 2 (1942), for the fixed-field
  theorem behind the Galois correspondence of a finite group of automorphisms.
* R. Kane, _Reflection Groups and Invariant Theory_, CMS Books in Mathematics, Springer (2001).
* L. Smith, _Polynomial Invariants of Finite Groups_, A K Peters (1995), Chapter 1, for the
  fraction field of the invariant ring as the invariant subfield of the rational functions.
* The Galois theory used here is Mathlib's {name}`IsGaloisGroup` API (Thomas Browning), in
  {module}`Mathlib.RingTheory.IsGaloisGroup.Defs` and
  {module}`Mathlib.FieldTheory.Galois.IsGaloisGroup`.
-/

public section

open TauCeti.SymmetricAlgebra

namespace Representation

section Group

variable {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- For a faithful representation {lean}`ρ`, the group {lean}`G` is a Galois group of {lean}`Sym M`
over the invariant subalgebra $`\operatorname{Sym}(M)^G`: it acts faithfully on {lean}`Sym M` with
fixed subalgebra $`\operatorname{Sym}(M)^G`. -/
theorem isGaloisGroup_symmetricAlgebraInvariants (hρ : Function.Injective ρ) :
    letI := ρ.symmetricAlgebraMulSemiringAction
    IsGaloisGroup G ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  { faithful := ρ.faithfulSMul_symmetricAlgebraMulSemiringAction_iff.2 hρ
    commutes := ρ.symmetricAlgebraInvariants_eq_fixedPoints ▸ inferInstance
    isInvariant := ρ.isInvariant_symmetricAlgebraInvariants }

end Group

section IsDomain

variable {R G M : Type*} [CommRing R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M) [Finite G] [IsDomain (SymmetricAlgebra R M)]

attribute [local instance] FractionRing.liftAlgebra in
/-- For a faithful representation {lean}`ρ` of a finite group {lean}`G` with {lean}`Sym M` a domain,
the fraction field of {lean}`Sym M` is Galois over the fraction field of $`\operatorname{Sym}(M)^G`
with Galois group {lean}`G`. This applies to free modules over a domain, where {lean}`Sym M` is a
domain. For $`M = V^*` this is the extension $`K(V) / K(V)^G` of rational functions on $`V`. -/
theorem isGaloisGroup_fractionRing_symmetricAlgebraInvariants (hρ : Function.Injective ρ) :
    letI := ρ.symmetricAlgebraMulSemiringAction
    letI := IsFractionRing.mulSemiringAction G (SymmetricAlgebra R M)
      (FractionRing (SymmetricAlgebra R M))
    IsGaloisGroup G (FractionRing ρ.symmetricAlgebraInvariants)
      (FractionRing (SymmetricAlgebra R M)) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  letI := IsFractionRing.mulSemiringAction G (SymmetricAlgebra R M)
    (FractionRing (SymmetricAlgebra R M))
  haveI := ρ.isGaloisGroup_symmetricAlgebraInvariants hρ
  IsGaloisGroup.to_isFractionRing G ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M)
    (FractionRing ρ.symmetricAlgebraInvariants) (FractionRing (SymmetricAlgebra R M))

attribute [local instance] FractionRing.liftAlgebra in
/-- For a representation of a finite group with {lean}`Sym M` a domain, the field of rational
functions $`\operatorname{Frac}(\operatorname{Sym} M)` is a Galois extension of the field
$`\operatorname{Frac}(\operatorname{Sym}(M)^G)` of invariant rational functions. No faithfulness is
needed: {lean}`ρ` factors through a faithful representation of $`G / \ker \rho` with the same
invariant subalgebra. -/
theorem isGalois_fractionRing_symmetricAlgebraInvariants :
    IsGalois (FractionRing ρ.symmetricAlgebraInvariants)
      (FractionRing (SymmetricAlgebra R M)) := by
  let Q := G ⧸ MonoidHom.ker ρ
  let ρ' : Representation R Q M := ρ.ofQuotient ρ.ker
  have hρ' : Function.Injective ρ' := (ρ.injective_ofQuotient_iff ρ.ker).mpr rfl
  have h := ρ.symmetricAlgebraInvariants_ofQuotient ρ.ker
  rw [← h]
  let := ρ'.symmetricAlgebraMulSemiringAction
  let := IsFractionRing.mulSemiringAction Q (SymmetricAlgebra R M)
    (FractionRing (SymmetricAlgebra R M))
  have := ρ'.isGaloisGroup_fractionRing_symmetricAlgebraInvariants hρ'
  exact IsGaloisGroup.isGalois Q _ _

attribute [local instance] FractionRing.liftAlgebra in
/-- For a faithful representation of a finite group with {lean}`Sym M` a domain, the field of
rational functions $`\operatorname{Frac}(\operatorname{Sym} M)` has degree $`|G|` over the field
$`\operatorname{Frac}(\operatorname{Sym}(M)^G)` of invariant rational functions. -/
theorem finrank_fractionRing_symmetricAlgebraInvariants (hρ : Function.Injective ρ) :
    Module.finrank (FractionRing ρ.symmetricAlgebraInvariants)
      (FractionRing (SymmetricAlgebra R M)) = Nat.card G := by
  let := ρ.symmetricAlgebraMulSemiringAction
  let := IsFractionRing.mulSemiringAction G (SymmetricAlgebra R M)
    (FractionRing (SymmetricAlgebra R M))
  have := ρ.isGaloisGroup_fractionRing_symmetricAlgebraInvariants hρ
  exact (IsGaloisGroup.card_eq_finrank G _ _).symm

omit [Finite G] in
/-- For a faithful representation of a group with {lean}`Sym M` a domain and a finite normal
subgroup {lean}`H`, the quotient $`G / H` acts faithfully on the subalgebra of {lean}`H`-invariants,
with its action $`g \cdot p` through any representative $`g`. Here the {lean}`H`-invariants are
Mathlib's {name}`FixedPoints.subalgebra` for the restricted action, which carries Mathlib's action
of $`G / H`; it is {lean}`symmetricAlgebraInvariants (ρ.comp H.subtype)` by
{name}`Representation.symmetricAlgebraInvariants_comp_subtype`. Geometrically, for $`M = V^*`, the
residual action of $`G / H` on the quotient $`V/H` is faithful. -/
theorem faithfulSMul_quotient_symmetricAlgebra (hρ : Function.Injective ρ) (H : Subgroup G)
    [H.Normal] [Finite H] :
    letI := ρ.symmetricAlgebraMulSemiringAction
    haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
    FaithfulSMul (G ⧸ H) (FixedPoints.subalgebra R (SymmetricAlgebra R M) H) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  haveI := ρ.faithfulSMul_symmetricAlgebraMulSemiringAction_iff.2 hρ
  inferInstance

end IsDomain

section Domain

variable {R G M : Type*} [CommRing R] [IsDomain R] [Group G] [AddCommGroup M] [Module R M]
  [Module.Free R M]
variable (ρ : Representation R G M)

/-- For a faithful representation {lean}`ρ` of a finite group {lean}`G` on a free module over a
domain, the elements of {lean}`G` fixing every polynomial invariant of a subgroup {lean}`H` are
exactly the elements of {lean}`H`. For normal {lean}`H`, this says that $`G / H` acts faithfully on
$`\operatorname{Sym}(M)^H`. -/
theorem fixingSubgroup_symmetricAlgebraInvariants_comp_subtype [Finite G]
    (hρ : Function.Injective ρ) (H : Subgroup G) :
    letI := ρ.symmetricAlgebraMulSemiringAction
    fixingSubgroup G
        (Representation.symmetricAlgebraInvariants (ρ.comp H.subtype) :
          Set (SymmetricAlgebra R M)) = H := by
  let := ρ.symmetricAlgebraMulSemiringAction
  have := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  have := ρ.isGaloisGroup_symmetricAlgebraInvariants hρ
  have : FaithfulSMul G (SymmetricAlgebra R M) :=
    ρ.faithfulSMul_symmetricAlgebraMulSemiringAction_iff.2 hρ
  -- `H` is a Galois group of `Sym M` over its fixed points, which are the invariants of `H`.
  have : IsGaloisGroup H (FixedPoints.subalgebra R (SymmetricAlgebra R M) H)
      (SymmetricAlgebra R M) :=
    { faithful := inferInstance
      commutes := inferInstance
      isInvariant := inferInstance }
  rw [ρ.symmetricAlgebraInvariants_comp_subtype H]
  simpa using IsGaloisGroup.fixingSubgroup_range_algebraMap G ρ.symmetricAlgebraInvariants
    (FixedPoints.subalgebra R (SymmetricAlgebra R M) H) (SymmetricAlgebra R M) H

/-- For a faithful representation {lean}`ρ` of a finite group {lean}`G` on a free module over a
domain, {lean}`Sym M` has rank $`|G|` over the invariant subalgebra $`\operatorname{Sym}(M)^G`: this
is the degree of the extension of fraction fields. -/
theorem finrank_symmetricAlgebraInvariants [Finite G] (hρ : Function.Injective ρ) :
    Module.finrank ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M) = Nat.card G := by
  let := ρ.symmetricAlgebraMulSemiringAction
  have := ρ.isGaloisGroup_symmetricAlgebraInvariants hρ
  exact (IsGaloisGroup.card_eq_finrank' G _ _).symm

end Domain

end Representation
