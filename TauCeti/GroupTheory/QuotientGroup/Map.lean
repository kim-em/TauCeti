/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient homomorphism between two quotients of a group

For normal subgroups $`V \le U` of a group $`G`, the class of $`g` modulo $`V` determines its class
modulo $`U`, so there is a homomorphism $`G / V \to G / U`: the homomorphism underlying Mathlib's
{name (scope := "Mathlib.GroupTheory.Coset.Basic")}`Subgroup.quotientMapOfLE`. It is Mathlib's
{name}`QuotientGroup.map` at the identity of $`G`, the map
{name (scope := "Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits")}`ProfiniteGrp.toFiniteQuotientFunctor`
sends $`V \le U` to, and it is the canonical transition map of the system of quotient groups of $`G`
indexed by its normal subgroups ordered by inclusion, and of the systems built from those quotients.

{name}`QuotientGroup.map` asks for $`V \le \operatorname{comap}(\operatorname{id}_G, U)` (via
{name}`Subgroup.comap` and {name}`MonoidHom.id`) rather than $`V \le U`, and the two are equal only
up to unfolding; naming the specialization keeps the systems built on it rewritable.

## Main definitions

* {forward}`TauCeti.QuotientGroup.mapOfLE` applied to a proof hVU of $`V \le U`: the quotient
  homomorphism $`G / V \to G / U` for $`V \le U`.

## Main statements

* {forward}`TauCeti.QuotientGroup.mapOfLE_mk`: the map sends the class of $`g` to the class of $`g`,
  which is what characterizes it.
* {forward}`TauCeti.QuotientGroup.mapOfLE_eq_map`: the map is {name}`QuotientGroup.map` at the
  identity of $`G`.
* {forward}`TauCeti.QuotientGroup.mapOfLE_refl` and {forward}`TauCeti.QuotientGroup.mapOfLE_comp`:
  the two functor laws.
* {forward}`TauCeti.QuotientGroup.mapOfLE_comp_mk'`: composing it with the quotient map of $`G`
  modulo $`V` gives the quotient map of $`G` modulo $`U`.
* {forward}`TauCeti.QuotientGroup.map_comp_mapOfLE` and
  {forward}`TauCeti.QuotientGroup.mapOfLE_comp_map`: it commutes with the homomorphisms
  {name}`QuotientGroup.map` induced by a homomorphism $`G \to H` on the quotients.
* {forward}`TauCeti.QuotientGroup.mapOfLE_surjective`: the map is surjective.
* {forward}`TauCeti.QuotientGroup.closure_range_quotient_mk_eq_top_of_le`: a family generating
  $`G / N'` also generates $`G / N` when $`N' \le N`.
* {forward}`TauCeti.QuotientGroup.ker_mapOfLE`: its kernel is the image of $`U` in $`G / V`.

## Usage

Work with {forward (full := TauCeti.QuotientGroup.mapOfLE)}`mapOfLE` through the lemmas above:
{forward (full := TauCeti.QuotientGroup.mapOfLE_mk)}`mapOfLE_mk` evaluates it on classes,
{forward (full := TauCeti.QuotientGroup.mapOfLE_refl)}`mapOfLE_refl`,
{forward (full := TauCeti.QuotientGroup.mapOfLE_comp)}`mapOfLE_comp`,
{forward (full := TauCeti.QuotientGroup.mapOfLE_comp_mk')}`mapOfLE_comp_mk'`,
{forward (full := TauCeti.QuotientGroup.map_comp_mapOfLE)}`map_comp_mapOfLE` and
{forward (full := TauCeti.QuotientGroup.mapOfLE_comp_map)}`mapOfLE_comp_map` simplify identities and
composites, {forward (full := TauCeti.QuotientGroup.mapOfLE_surjective)}`mapOfLE_surjective` feeds
constructions that need a surjection, such as
{name (scope := "Mathlib.GroupTheory.Sylow")}`Sylow.mapSurjective`, and
{forward (full := TauCeti.QuotientGroup.ker_mapOfLE)}`ker_mapOfLE` identifies its kernel. Use
{forward (full := TauCeti.QuotientGroup.closure_range_quotient_mk_eq_top_of_le)}`closure_range_quotient_mk_eq_top_of_le`
to descend generation by a family from a quotient by a normal subgroup to the quotient by a larger
normal subgroup. To identify {forward (full := TauCeti.QuotientGroup.mapOfLE)}`mapOfLE` applied to
hVU with another homomorphism out of $`G / V`, compare the two on classes with
{name}`QuotientGroup.induction_on` and
{forward (full := TauCeti.QuotientGroup.mapOfLE_mk)}`mapOfLE_mk`. To apply a result stated for
{name}`QuotientGroup.map`, rewrite with
{forward (full := TauCeti.QuotientGroup.mapOfLE_eq_map)}`mapOfLE_eq_map`.
-/

public section

namespace TauCeti

namespace QuotientGroup

variable {G : Type*} [Group G] {U V W : Subgroup G}

/-- The quotient homomorphism {lean}`G ⧸ V →* G ⧸ U` for normal subgroups $`V \le U`. This is
Mathlib's {name}`QuotientGroup.map` at the identity of {lean}`G`, the map
{name (scope := "Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits")}`ProfiniteGrp.toFiniteQuotientFunctor`
sends $`V \le U` to. -/
def mapOfLE [U.Normal] [V.Normal] (hVU : V ≤ U) : G ⧸ V →* G ⧸ U :=
  _root_.QuotientGroup.map V U (.id G) fun _ hv => hVU hv

/-- The quotient homomorphism sends the class of {lean}`g` modulo {lean}`V` to the class of
{lean}`g` modulo {lean}`U`. -/
@[simp]
theorem mapOfLE_mk [U.Normal] [V.Normal] (hVU : V ≤ U) (g : G) :
    mapOfLE hVU (g : G ⧸ V) = (g : G ⧸ U) :=
  (rfl)

/-- The quotient homomorphism {lean}`G ⧸ V →* G ⧸ U` is, by definition, Mathlib's
{name}`QuotientGroup.map` at the identity of {lean}`G`. Rewrite with it to apply results stated for
{name}`QuotientGroup.map`. -/
theorem mapOfLE_eq_map [U.Normal] [V.Normal] (hVU : V ≤ U) :
    mapOfLE hVU = _root_.QuotientGroup.map V U (.id G) fun _ hv ↦ hVU hv :=
  (rfl)

/-- The quotient homomorphism for $`U \le U` is the identity of $`G / U`. -/
@[simp]
theorem mapOfLE_refl [U.Normal] :
    mapOfLE (le_refl U) = MonoidHom.id (G ⧸ U) :=
  _root_.QuotientGroup.map_id U _

/-- The quotient homomorphisms compose: $`G / W \to G / V \to G / U` is the quotient homomorphism
for $`W \le U`. -/
@[simp]
theorem mapOfLE_comp [U.Normal] [V.Normal] [W.Normal] (hWV : W ≤ V) (hVU : V ≤ U) :
    (mapOfLE hVU).comp (mapOfLE hWV) = mapOfLE (hWV.trans hVU) :=
  _root_.QuotientGroup.map_comp_map W V U (.id G) (.id G) _ _ _

/-- The quotient homomorphism {lean}`G ⧸ V →* G ⧸ U` is the quotient map of {lean}`G` modulo
{lean}`U`, read through the quotient map of {lean}`G` modulo {lean}`V`. -/
@[simp]
theorem mapOfLE_comp_mk' [U.Normal] [V.Normal] (hVU : V ≤ U) :
    (mapOfLE hVU).comp (_root_.QuotientGroup.mk' V) = _root_.QuotientGroup.mk' U :=
  MonoidHom.ext fun g ↦ mapOfLE_mk hVU g

/-- The homomorphism {lean}`G ⧸ U →* H ⧸ N` induced by {lean}`f` composed with the quotient
homomorphism {lean}`G ⧸ V →* G ⧸ U` is the homomorphism {lean}`G ⧸ V →* H ⧸ N` induced by {lean}`f`.
-/
@[simp]
theorem map_comp_mapOfLE {H : Type*} [Group H] {N : Subgroup H} [N.Normal] [U.Normal] [V.Normal]
    (hVU : V ≤ U) (f : G →* H) (h : U ≤ N.comap f) :
    (_root_.QuotientGroup.map U N f h).comp (mapOfLE hVU) =
      _root_.QuotientGroup.map V N f (hVU.trans h) :=
  _root_.QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun g ↦ by simp)

/-- The quotient homomorphism {lean}`H ⧸ M →* H ⧸ N` composed with the homomorphism
{lean}`G ⧸ U →* H ⧸ M` induced by {lean}`f` is the homomorphism {lean}`G ⧸ U →* H ⧸ N` induced by
{lean}`f`. -/
@[simp]
theorem mapOfLE_comp_map {H : Type*} [Group H] {M N : Subgroup H} [M.Normal] [N.Normal]
    [U.Normal] (hMN : M ≤ N) (f : G →* H) (h : U ≤ M.comap f) :
    (mapOfLE hMN).comp (_root_.QuotientGroup.map U M f h) =
      _root_.QuotientGroup.map U N f (h.trans (Subgroup.comap_mono hMN)) :=
  _root_.QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun g ↦ by simp)

/-- The quotient homomorphism {lean}`G ⧸ V →* G ⧸ U` is surjective. -/
theorem mapOfLE_surjective [U.Normal] [V.Normal] (hVU : V ≤ U) :
    Function.Surjective (mapOfLE hVU) :=
  _root_.QuotientGroup.map_surjective_of_surjective V U (.id G)
    _root_.QuotientGroup.mk_surjective _

/-- Generation by a family modulo a normal subgroup descends to any larger normal subgroup. -/
theorem closure_range_quotient_mk_eq_top_of_le {ι : Type*} {N N' : Subgroup G}
    [N.Normal] [N'.Normal] (h : N' ≤ N) {x : ι → G}
    (hx : Subgroup.closure (Set.range fun i ↦ (_root_.QuotientGroup.mk (x i) : G ⧸ N')) = ⊤) :
    Subgroup.closure (Set.range fun i ↦ (_root_.QuotientGroup.mk (x i) : G ⧸ N)) = ⊤ := by
  have hmap := congrArg (Subgroup.map (mapOfLE h)) hx
  rw [MonoidHom.map_closure, ← Set.range_comp,
    Subgroup.map_top_of_surjective _ (mapOfLE_surjective h)] at hmap
  simpa only [Function.comp_def, mapOfLE_mk] using hmap

/-- The kernel of the quotient homomorphism {lean}`G ⧸ V →* G ⧸ U` is the image of {lean}`U` in
$`G / V`. -/
@[simp]
theorem ker_mapOfLE [U.Normal] [V.Normal] (hVU : V ≤ U) :
    (mapOfLE hVU).ker = U.map (_root_.QuotientGroup.mk' V) :=
  (_root_.QuotientGroup.ker_map V U (.id G) fun _ hv ↦ hVU hv).trans (by rw [Subgroup.comap_id])

end QuotientGroup

end TauCeti
