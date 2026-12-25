/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.HeckeRing.Defs
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke pair of unitary similitudes and a principal level

Let $`E` be a CM field, $`n` a finite type,
$`\operatorname{GU} \subseteq \operatorname{GL}_n(\mathbb{A}_f)` the unitary similitudes whose
multipliers are finite ideles of $`\mathbb{Q}`, that is, lie in the image of the finite ideles of
$`\mathbb{Q}` in those of $`E` ({name}`TauCeti.unitarySimilitudes`),
$`\operatorname{GU}^+ \subseteq \operatorname{GU}` the monoid of those with integral inverse
({name}`TauCeti.unitarySimilitudesPlus`) and
$`K(\mathfrak{N}) = \operatorname{GU} \cap K_{\operatorname{GL}}(\mathfrak{N})` the principal level
of an ideal $`\mathfrak{N}` of $`\mathcal{O} E` ({name}`TauCeti.similitudePrincipalLevel`), where
$`K_{\operatorname{GL}}(\mathfrak{N})` is the principal congruence level of
$`\operatorname{GL}_n(\mathbb{A}_f)`.

Every element of $`\operatorname{GU}` commensurates $`K(\mathfrak{N})`: the whole of
$`\operatorname{GL}_n(\mathbb{A}_f)` commensurates $`K_{\operatorname{GL}}(\mathfrak{N})`
({name}`IsDedekindDomain.FiniteAdeleRing.commensurator_principalLevel_eq_top`), and an element of
$`\operatorname{GU}` commensurates $`\operatorname{GU}` itself, hence the intersection. As
$`K(\mathfrak{N}) \subseteq \operatorname{GU}^+`, both $`(K(\mathfrak{N}), \operatorname{GU})` and
$`(K(\mathfrak{N}), \operatorname{GU}^+)` are Hecke pairs, in $`\operatorname{GL}_n(\mathbb{A}_f)`
and, through the trace $`K(\mathfrak{N}) \cap \operatorname{GU}` of $`K(\mathfrak{N})` on
$`\operatorname{GU}`, in $`\operatorname{GU}`. So every double coset
$`K(\mathfrak{N}) g K(\mathfrak{N})` with $`g \in \operatorname{GU}` is a finite union of cosets
$`h K(\mathfrak{N})`: after also importing
{module -checked}`TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic` (which brings in
{module -checked}`TauCeti.NumberTheory.HeckeRing.Basic`), the general {name}`Fintype` instance on
{name (scope := "TauCeti.NumberTheory.HeckeRing.Basic")}`DoubleCoset.DecompQuotient` for an element
of the monoid of a Hecke triple applies, and
{name (scope := "TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic")}`Subgroup.IsCosetSystem.finite_iff`
applied to
{name (scope := "TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic")}`Subgroup.isCosetSystem_out_mul`
turns it into finitely many cosets $`h K(\mathfrak{N})` in the double coset.

The commensuration results
{name}`TauCeti.unitarySimilitudes_le_commensurator_similitudePrincipalLevel` and
{name}`TauCeti.commensurator_subgroupOf_similitudePrincipalLevel_eq_top` live in
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude`.

## Main results

* {forward}`TauCeti.isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel`,
  {forward}`TauCeti.isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel`: the Hecke pairs
  $`(K(\mathfrak{N}), \operatorname{GU})` and $`(K(\mathfrak{N}), \operatorname{GU}^+)` in
  $`\operatorname{GL}_n(\mathbb{A}_f)`.
* {forward}`TauCeti.isHeckeTriple_top_subgroupOf_similitudePrincipalLevel`,
  {forward}`TauCeti.isHeckeTriple_comap_unitarySimilitudesPlus_subgroupOf_similitudePrincipalLevel`:
  the Hecke pairs $`(K(\mathfrak{N}), \operatorname{GU})` and
  $`(K(\mathfrak{N}), \operatorname{GU}^+)` in $`\operatorname{GU}`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; it descends from
  https://github.com/lsernau/grh-lean): the monoid New.Variety.GUPlus
  ([src/Lib/Shimura/Uniformisation/AdelicFrames.lean][AdelicFrames]), the level New.Variety.levelGU
  ([src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData]), the common level for finitely many
  conjugates [New.Variety.exists\_level\_conj\_mem][Model-914] and the anonymous instance that
  $`\operatorname{levelGU}(n, \mathfrak{m})`, as a subgroup of
  $`\operatorname{levelGU}(n, \mathfrak{N})`, has finite index, whose argument through the
  intersection with $`\operatorname{GU}` is generalised by
  {name (scope := "TauCeti.GroupTheory.Commensurable")}`Subgroup.Commensurable.inf`
  ([src/Lib/Shimura/HeckeTower/Model.lean][Model]). The source does not form the Hecke pair; here it
  follows from the commensuration of each $`K_{\operatorname{GL}}(\mathfrak{N})` by
  $`\operatorname{GL}_n(\mathbb{A}_f)`, which holds for $`\mathfrak{N} \ne 0` because
  $`K_{\operatorname{GL}}(\mathfrak{N})` is compact and open, and for $`\mathfrak{N} = 0` because
  $`K_{\operatorname{GL}}(0)` is trivial.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[AdelicFrames]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/Uniformisation/AdelicFrames.lean
[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[Model-914]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean#L914
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- *The Hecke pair $`(K(\mathfrak{N}), \operatorname{GU})`*: the principal level $`K(\mathfrak{N})`
and the group $`\operatorname{GU}` of unitary similitudes form a Hecke pair in
$`\operatorname{GL}_n(\mathbb{A}_f)`. -/
instance isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudes E n).toSubmonoid (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (Subgroup.toSubmonoid_le.mpr (similitudePrincipalLevel_le 𝔑))
    (Subgroup.toSubmonoid_le.mpr (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑))

/-- *The Hecke pair $`(K(\mathfrak{N}), \operatorname{GU}^+)`*: the principal level
$`K(\mathfrak{N})` and the monoid $`\operatorname{GU}^+` of unitary similitudes with integral
inverse form a Hecke pair in $`\operatorname{GL}_n(\mathbb{A}_f)`.
-/
instance isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑)
    (unitarySimilitudesPlus_le.trans (Subgroup.toSubmonoid_le.mpr
      (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑)))

/-- *The Hecke pair $`(K(\mathfrak{N}), \operatorname{GU})` in $`\operatorname{GU}`*: the trace of
$`K(\mathfrak{N})` on $`\operatorname{GU}` and the whole group $`\operatorname{GU}` form a Hecke
pair in $`\operatorname{GU}`. -/
instance isHeckeTriple_top_subgroupOf_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (⊤ : Submonoid (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) :=
  .of_diagonal le_top (by
    rw [commensurator_subgroupOf_similitudePrincipalLevel_eq_top, Subgroup.top_toSubmonoid])

/-- *The Hecke pair $`(K(\mathfrak{N}), \operatorname{GU}^+)` in $`\operatorname{GU}`*: the trace of
$`K(\mathfrak{N})` on $`\operatorname{GU}` and the monoid $`\operatorname{GU}^+`, pulled back to
$`\operatorname{GU}`, form a Hecke pair in $`\operatorname{GU}`. -/
instance isHeckeTriple_comap_unitarySimilitudesPlus_subgroupOf_similitudePrincipalLevel
    (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple ((unitarySimilitudesPlus E n).comap (unitarySimilitudes E n).subtype)
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) :=
  .of_diagonal
    (fun _ hg ↦ Submonoid.mem_comap.mpr (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑
      (Subgroup.mem_subgroupOf.mp ((Subgroup.mem_toSubmonoid _ _).mp hg))))
    (by rw [commensurator_subgroupOf_similitudePrincipalLevel_eq_top, Subgroup.top_toSubmonoid]
        exact le_top)

end TauCeti
