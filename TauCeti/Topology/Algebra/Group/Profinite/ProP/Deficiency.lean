/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# The deficiency of a pro-$`p` group

Let $`G` be a topologically finitely generated pro-$`p` group with generator rank $`d(G)` and finite
relation rank $`r(G) = \dim_{\mathbb{F}_p} H^2(G, \mathbb{F}_p)`. Its *deficiency* is the integer
$`\operatorname{def}(G) = d(G) - r(G)`. The deficiency bounds every finite presentation of $`G`: for
a presentation $`G \cong \langle X \mid \mathrm{rels} \rangle` of $`G` by a free pro-$`p` group $`F`
on a finite type $`X` and a finite set of relators $`\mathrm{rels}`,

```
#X - #rels ≤ def(G)   in ℤ,
```

with equality exactly when $`\mathrm{rels}` is a minimal set of normal generators of the relation
subgroup. So the deficiency bounds $`\#X - \#\mathrm{rels}` over the finite presentations of $`G`,
and a presentation whose relators form a minimal set of normal generators realizes the bound.

The inequality is the count $`\#X + r(G) = d(G) + d(R / R^p[R, F])` of the five-term exact sequence
of the presentation ({name}`TauCeti.presentedProP.card_add_finrank_cohomFp_two`), in which
$`d(R / R^p[R, F])`, the least number of generators of the relation subgroup $`R` as a closed normal
subgroup of $`F`, is at most $`\#\mathrm{rels}` since the relators generate $`R` normally
({name}`TauCeti.presentedProP.topologicalGeneratorRankNat_quotient_pLowerCentralStep_le_card`). The
relation rank of a group presented by finitely many relators is finite
({name}`TauCeti.presentedProP.module_finite_cohomFp_two_of_finite`), which is what makes the
deficiency of such a group defined. Every statement here is about the canonical carrier
$`\operatorname{cohomFp}(p, G, 2)` of the relation rank, so no action of $`G` on $`\mathbb{F}_p`
appears. The definition itself needs neither the primality of $`p` nor that $`G` be pro-$`p`: for
any natural number $`p` and topological group $`G` it is the difference of $`d(G)` and the
{forward_lean}`ZMod p`-rank
$`\operatorname{finrank}_{\operatorname{ZMod}(p)}(\operatorname{cohomFp}(p, G, 2))` of the
cohomology with trivial {forward_lean}`ZMod p` coefficients, and the reading of that rank as the
relation rank $`r(G)` is the pro-$`p` case.

## Main definitions

* {forward}`TauCeti.deficiency`: the deficiency
  $`\operatorname{def}(G) = d(G) - \operatorname{finrank}_{\operatorname{ZMod}(p)} H^2(G, \operatorname{ZMod}(p))`,
  in $`\mathbb{Z}`, of a topologically finitely generated topological group $`G` whose cohomology
  $`\operatorname{cohomFp}(p, G, 2)` with trivial {forward_lean}`ZMod p` coefficients is a finitely
  generated {forward_lean}`ZMod p`-module, for any natural number $`p`; for a prime $`p` and a
  pro-$`p` group $`G` this is $`d(G) - r(G)`. Both finiteness proofs are carried, as
  {name}`TauCeti.topologicalGeneratorRankNat` carries its own.

## Main results

* {forward}`TauCeti.deficiency_add_finrank_cohomFp_two`:
  $`d(G) = \operatorname{def}(G) + \operatorname{finrank}_{\operatorname{ZMod}(p)} H^2(G, \operatorname{ZMod}(p))`,
  that is $`d(G) = \operatorname{def}(G) + r(G)` for a pro-$`p` group $`G`.
* {forward}`TauCeti.presentedProP.card_sub_card_le_deficiency`:
  $`\#X - \#\mathrm{rels} \le \operatorname{def}(G)`, and
  {forward}`TauCeti.presentedProP.card_sub_card_eq_deficiency_iff`: equality holds exactly when the
  number of relators is the least number of normal generators of the relation subgroup.
* {forward}`TauCeti.deficiency_congr`: the deficiency is an isomorphism invariant.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.4) and
  (3.9.5).
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.3.
-/

public section

namespace TauCeti

open Subgroup

universe u v w

section Deficiency

-- The deficiency needs no primality of `p`, so the section precedes the `Fact p.Prime` variable.
variable (p : ℕ) (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- *The deficiency*
$`\operatorname{def}(G) = d(G) - \operatorname{finrank}_{\operatorname{ZMod}(p)} H^2(G, \operatorname{ZMod}(p))`,
in $`\mathbb{Z}`, of a topologically finitely generated topological group {lean}`G` whose cohomology
{lean}`cohomFp p G 2` with trivial {lean}`ZMod p` coefficients is a finitely generated
{lean}`ZMod p`-module: the topological generator rank minus the {lean}`ZMod p`-rank
{lean}`Module.finrank (ZMod p) (cohomFp p G 2)`, for any natural number {lean}`p`. The subtraction
is in $`\mathbb{Z}`, so no natural-number truncation occurs, and both finiteness proofs are carried,
as {name}`TauCeti.topologicalGeneratorRankNat` carries its own, so that the value is never a
truncation artefact. For a prime {lean}`p` and a pro-{lean}`p` group {lean}`G` the rank is the
relation rank $`r(G) = \dim_{\mathbb{F}_p} H^2(G, \mathbb{F}_p)`, so
$`\operatorname{def}(G) = d(G) - r(G)`, and for a finite presentation
$`\langle X \mid \mathrm{rels} \rangle` of {lean}`G` the deficiency is an upper bound for
$`\#X - \#\mathrm{rels}` ({forward}`TauCeti.presentedProP.card_sub_card_le_deficiency`), attained
exactly when $`\#\mathrm{rels} = d(R / R^p[R, F])`
({forward}`TauCeti.presentedProP.card_sub_card_eq_deficiency_iff`). -/
noncomputable def deficiency (hfg : IsTopologicallyFinitelyGenerated G)
    (_hfin : Module.Finite (ZMod p) (cohomFp p G 2)) : ℤ :=
  (topologicalGeneratorRankNat G hfg : ℤ) - Module.finrank (ZMod p) (cohomFp p G 2)

/-- The deficiency is the generator rank minus the {lean}`ZMod p`-rank of {lean}`cohomFp p G 2`,
which is the relation rank $`r(G)` for a prime {lean}`p` and a pro-{lean}`p` group {lean}`G`. -/
theorem deficiency_def (hfg : IsTopologicallyFinitelyGenerated G)
    (hfin : Module.Finite (ZMod p) (cohomFp p G 2)) :
    deficiency p G hfg hfin =
      (topologicalGeneratorRankNat G hfg : ℤ) - Module.finrank (ZMod p) (cohomFp p G 2) :=
  (rfl)

/-- *$`d(G) = \operatorname{def}(G) + \dim_{\mathbb{F}_p} H^2(G, \mathbb{F}_p)`*:
the generator rank is the deficiency plus the {lean}`ZMod p`-rank of {lean}`cohomFp p G 2`, which is
the relation rank $`r(G)` for a prime {lean}`p` and a pro-{lean}`p` group {lean}`G`. -/
@[simp]
theorem deficiency_add_finrank_cohomFp_two (hfg : IsTopologicallyFinitelyGenerated G)
    (hfin : Module.Finite (ZMod p) (cohomFp p G 2)) :
    deficiency p G hfg hfin + Module.finrank (ZMod p) (cohomFp p G 2) =
      topologicalGeneratorRankNat G hfg := by
  rw [deficiency_def, sub_add_cancel]

variable {G} in
/-- *The deficiency is an isomorphism invariant.* -/
theorem deficiency_congr [LocallyCompactSpace G] {H : Type w} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) (hG : IsTopologicallyFinitelyGenerated G)
    (hGfin : Module.Finite (ZMod p) (cohomFp p G 2)) (hH : IsTopologicallyFinitelyGenerated H)
    (hHfin : Module.Finite (ZMod p) (cohomFp p H 2)) :
    deficiency p G hG hGfin = deficiency p H hH hHfin := by
  rw [deficiency_def, deficiency_def, topologicalGeneratorRankNat_congr e,
    finrank_cohomFp_two_congr p e]

end Deficiency

namespace presentedProP

variable {p : ℕ} [Fact p.Prime] {X : Type u} [Finite X] {rels : Set (freeProP p X)} {G : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (e : presentedProP p X rels ≃ₜ* G)
include e

/-- *The deficiency inequality.* For a presentation $`G \cong \langle X \mid \mathrm{rels} \rangle`
of a pro-{lean}`p` group on a finite type {lean}`X` with finitely many relators,
$`\#X - \#\mathrm{rels} \le \operatorname{def}(G)` in $`\mathbb{Z}`: a presentation with $`\#X`
generators needs at least $`\#X - \operatorname{def}(G)` relators. The group {lean}`G` is
topologically finitely generated as a group presented on a finite type, and its relation rank is
finite as it is presented by finitely many relators. -/
theorem card_sub_card_le_deficiency (hrels : rels.Finite) :
    (Nat.card X : ℤ) - Nat.card rels ≤
      deficiency p G
        ((isTopologicallyFinitelyGenerated_congr e).mp isTopologicallyFinitelyGenerated)
        (module_finite_cohomFp_two_of_finite e hrels) := by
  have h1 := card_add_finrank_cohomFp_two e
    (isTopologicallyFinitelyGenerated_quotient_pLowerCentralStep_of_finite hrels)
  have h2 := topologicalGeneratorRankNat_quotient_pLowerCentralStep_le_card hrels
  rw [deficiency_def]
  omega

/-- *Equality in the deficiency inequality.* For a presentation
$`G \cong \langle X \mid \mathrm{rels} \rangle` of a pro-{lean}`p` group on a finite type {lean}`X`
with finitely many relators, $`\#X - \#\mathrm{rels} = \operatorname{def}(G)` exactly when the
number of relators is the least number of generators of the relation subgroup $`R` as a closed
normal subgroup, that is $`d(R / R^p[R, F])`. So a presentation whose relators form a minimal set of
normal generators realizes the deficiency. -/
theorem card_sub_card_eq_deficiency_iff (hrels : rels.Finite) :
    (Nat.card X : ℤ) - Nat.card rels =
        deficiency p G
          ((isTopologicallyFinitelyGenerated_congr e).mp isTopologicallyFinitelyGenerated)
          (module_finite_cohomFp_two_of_finite e hrels) ↔
      Nat.card rels = topologicalGeneratorRankNat ((normalClosure rels).topologicalClosure ⧸
        (pLowerCentralStep p (normalClosure rels).topologicalClosure).subgroupOf
          (normalClosure rels).topologicalClosure)
        (isTopologicallyFinitelyGenerated_quotient_pLowerCentralStep_of_finite hrels) := by
  have h1 := card_add_finrank_cohomFp_two e
    (isTopologicallyFinitelyGenerated_quotient_pLowerCentralStep_of_finite hrels)
  rw [deficiency_def]
  omega

end presentedProP

end TauCeti
