/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.Radical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic unipotent radical of a matrix

Let $`E` be a CM field, $`s` a sign vector and $`G(s) = G_{\infty}(s) \times G_f` the adelic unitary
group, preserving the form $`J` that is $`\operatorname{diag}(s)` at the infinite places and $`1_n`
at the finite places. For an adelic matrix $`a`, the subgroup
{forward}`TauCeti.adelicUnipotentRadical` (applied to $`s` and $`a`) of $`G(s)` consists of the
$`g` that fix the columns of $`a` and leave unchanged the pairing of any two vectors of their
$`J`-orthogonal when $`g` acts on the second vector alone: componentwise, the subgroup
{name}`Matrix.unipotentRadical` of $`\operatorname{diag}(s)` and of the infinite components of
$`a`, times that of $`1_n` and of the finite components. It is closed
({forward}`TauCeti.isClosed_adelicUnipotentRadical`).

Locally it is the product of its archimedean factors and the restricted product of its finite
factors with respect to their integral subgroups, over the places $`v` of the maximal totally real
subfield $`E^+`. At a place $`v` with a single place $`w` of $`E` above it, for columns of $`a`
totally isotropic with $`a^{\perp\perp} = a`, the factor is the unipotent radical of the stabiliser
of their span over $`E_w`. At a place $`v` split into $`w` and its conjugate $`w'`, the involution
exchanges the two factors, and the condition at $`w` involves both the column span at $`w` and the
annihilator of the column span at $`w'`. When the columns of $`a` are totally isotropic, the first
lies in the second, and the factor is the unipotent radical of the stabiliser of the flag they form.
If the column span of $`a` descends to a totally isotropic subspace of a compatible framed Hermitian
space over $`E`, the subgroup is the group of adelic points of the unipotent radical of the
corresponding global parabolic.

## Attribution

Adapted from the source's definition of the unipotent radical and the source's lemma that the
unipotent radical is closed in
[src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean][UnipotentRadical] of [lsernau/grh-lean][grh]
at [72fead1][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean

[UnipotentRadical]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι m : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) (a : Matrix ι m 𝔸[E]) in
/-- The elements $`g = (g_{\infty}, g_f)` of $`G(s)` such that $`g_{\infty}` lies in
{name}`Matrix.unipotentRadical` of $`\operatorname{diag}(s)` and the infinite components of
{lean}`a`, and $`g_f` in that of $`1_n` and the finite components of {lean}`a`. See the module
docstring for its local factors over the places of $`E^+` and its global interpretation. -/
noncomputable def adelicUnipotentRadical : Subgroup (adelicUnitaryGroup E s) :=
  ((unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (a.map Prod.fst)).prod
    (unipotentRadical 1 (a.map Prod.snd))).subgroupOf (adelicUnitaryGroup E s)

variable {s : ι → ℤˣ} {a : Matrix ι m 𝔸[E]}

/-- Membership in {lean}`adelicUnipotentRadical s a`: the infinite component lies in the radical of
$`\operatorname{diag}(s)` and the infinite components of {lean}`a`, and the finite component in that
of $`1_n` and the finite components of {lean}`a`. -/
theorem mem_adelicUnipotentRadical_iff {g : adelicUnitaryGroup E s} :
    g ∈ adelicUnipotentRadical s a ↔
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 ∈
          unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (a.map Prod.fst) ∧
        (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 ∈ unipotentRadical 1 (a.map Prod.snd) := by
  rw [adelicUnipotentRadical, Subgroup.mem_subgroupOf, Subgroup.mem_prod]

/-- {lean}`adelicUnipotentRadical s a` is closed in $`G(s)`. -/
theorem isClosed_adelicUnipotentRadical :
    IsClosed (adelicUnipotentRadical s a : Set (adelicUnitaryGroup E s)) := by
  have : IsClosed ((unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
      (a.map Prod.fst)).prod (unipotentRadical 1 (a.map Prod.snd)) :
        Set (GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])) := by
    rw [Subgroup.coe_prod]
    exact isClosed_unipotentRadical.prod isClosed_unipotentRadical
  exact Subgroup.isClosed_subgroupOf _ _

end TauCeti
