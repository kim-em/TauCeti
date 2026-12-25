/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke triple of $`\Gamma_1(N)\cdot\{\pm I\}`

{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic` puts $`\Gamma_1(N)` into a Hecke
triple $`\Gamma_1(N) \le \Delta_0(N) \le \operatorname{commensurator}(\Gamma_1(N))`. This file does
the same for $`\Gamma_1(N)\cdot\{\pm I\}`, the subgroup
{forward_lean (ns := HeckeRing.GL2)}`(CongruenceSubgroup.Gamma1 N).withCenter` obtained by adjoining
the centre of $`\operatorname{SL}_2(\mathbb{Z})`.

## Why the enlarged group is the one some statements need

$`\Gamma_1(N)` does *not* contain $`-I` once $`N \ge 3` — $`-I` has diagonal $`(-1, -1)` while
$`\Gamma_1(N)` asks for $`\equiv (1, 1)`, so
{name (scope := "TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic")}`CongruenceSubgroup.neg_one_mem_Gamma1_iff`
holds exactly when $`N \mid 2`. Any statement whose hypothesis is "this subgroup contains $`-I`" is
therefore simply false at $`\Gamma_1(N)` for almost every level, and a fundamental-domain or
Petersson argument that needs it has to run over a group that does contain it.

$`\Gamma \sqcup Z(G)` contains $`-I` for *every* $`\Gamma`, and it is the group TauCeti's Petersson
layer already works with:
{name (scope := "TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex")}`CuspForm.peterssonInnerCosets`
sums over the quotient of $`\operatorname{SL}(2, \mathbb{Z})` by {name}`Subgroup.withCenter` of
$`\Gamma`. That this enlarged group is itself a Hecke triple with the same $`\Delta_0(N)` is what
lets a Hecke coset be formed over it at all.

Nothing here is deep — the point is that the passage from $`\Gamma_1(N)` to
$`\Gamma_1(N)\cdot\{\pm I\}` costs nothing on either side of the triple. Containment in
$`\Delta_0(N)` survives because $`\Gamma_0(N)` already contains $`-I`, so it absorbs the central
factor and $`\Gamma_1(N)\cdot\{\pm I\} \le \Gamma_0(N)` still holds; commensurability survives
because the enlarged group still has finite index in $`\operatorname{SL}_2(\mathbb{Z})`, containing
$`\Gamma_1(N)`.

*This file declares only the instance.* Neither half of the triple mentions $`\Gamma_1(N)`: the
$`\Delta_0(N)` containment needs only $`H \le \Gamma_0(N)` and is
{name (full := HeckeRing.GL2.map_withCenter_le_Delta0)}`map_withCenter_le_Delta0` in
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic`, while the commensurator half needs only
finite index — nothing about {name}`Subgroup.withCenter` at all — and is
{name (full := HeckeRing.GL2.Delta0_le_commensurator_map)}`Delta0_le_commensurator_map` in
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Delta0`.

## Main results

* the {forward_lean (ns := HeckeRing.GL2)}`IsHeckeTriple (Delta0 N) H H` instance for $`H :=`
  {forward_lean (ns := HeckeRing.GL2)}`((CongruenceSubgroup.Gamma1 N).withCenter).map (Matrix.SpecialLinearGroup.mapGL ℚ)`,
  which is {name (full := HeckeRing.GL2.map_withCenter_le_Delta0)}`map_withCenter_le_Delta0` applied
  at $`\Gamma_1(N)`. The {name}`Subgroup.FiniteIndex` instance it needs is supplied generically by
  {name}`Subgroup.instFiniteIndexWithCenter`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1–3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn Subgroup

open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable (N : ℕ)

variable [NeZero N]

/-- *The Hecke triple of $`\Gamma_1(N)\cdot\{\pm I\}`*:
$`\Gamma_1(N)\cdot\{\pm I\} \le \Delta_0(N) \le \operatorname{commensurator}(\Gamma_1(N)\cdot\{\pm I\})`
inside $`\operatorname{GL}_2(\mathbb{Q})`, with the same monoid $`\Delta_0(N)` as the triple of
$`\Gamma_1(N)` itself. -/
instance : IsHeckeTriple (Delta0 N) (((Gamma1 N).withCenter).map (mapGL ℚ))
    (((Gamma1 N).withCenter).map (mapGL ℚ)) :=
  IsHeckeTriple.of_diagonal (map_withCenter_le_Delta0 N (Gamma1_le_Gamma0 N))
    (Delta0_le_commensurator_map N ((Gamma1 N).withCenter))

end HeckeRing.GL2
