/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Preimage
public import TauCeti.SetTheory.Forcing.FinitePartialFunction.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting finite partial functions along complementary sets of coordinates

Forcing with finite partial functions over a disjoint union of coordinate sets is the product of the
forcings over the pieces: a condition is the same thing as a pair of conditions, one for each piece.
For Cohen forcing this is the decomposition of $`\operatorname{Fn}(J \cup K, 2)`, for disjoint sets
$`J` and $`K` of coordinates, as the product
$`\operatorname{Fn}(J, 2) \times \operatorname{Fn}(K, 2)`: a generic assignment of bits to the
coordinates in $`J \cup K` is the same as a pair of mutually generic assignments of bits, one to the
coordinates in $`J` and one to those in $`K`. Taking the coordinates
$`(J \cup K) \times \mathbb{N}`, each index in $`J \cup K` carries a whole Cohen real, and the
decomposition compares adding the Cohen reals indexed by $`J \cup K` at once with adding those
indexed by $`J` and those indexed by $`K`.

The pieces are given by injective maps $`f : \kappa \hookrightarrow \iota` and
$`g : \kappa' \hookrightarrow \iota` of coordinates whose ranges are complementary, for instance the
inclusions of a set of coordinates and of its complement, or the two injections into a sum. The
*pullback* {forward}`TauCeti.Forcing.FinitePartialFunction.comap` applied to $`p` and $`f` of a
condition $`p` along $`f` is the condition on $`\kappa` that assigns to $`j` the value $`p` assigns
to $`f(j)`. Pullback is monotone and is a left inverse of transport along $`f`
({forward}`TauCeti.Forcing.FinitePartialFunction.comap_map`); in the other order, transporting back
gives the restriction of $`p` to the range of $`f`
({forward}`TauCeti.Forcing.FinitePartialFunction.map_comap`), which identifies the pullback with the
coordinate projection {name}`TauCeti.Forcing.FinitePartialFunction.restrict` up to reindexing.

When the ranges of $`f` and $`g` cover the coordinates, a condition strengthens another exactly when
both pullbacks do ({forward}`TauCeti.Forcing.FinitePartialFunction.le_iff_comap_le_and_comap_le`).
When the ranges are moreover disjoint, the pair of pullbacks is an order isomorphism onto the
product, whose inverse is the union of the two transported conditions
({forward}`TauCeti.Forcing.FinitePartialFunction.orderIsoProdOfIsCompl`). Consequently every
property of forcing posets invariant under order isomorphism, such as the chain conditions
({name (scope := "TauCeti.SetTheory.Forcing.ChainCondition")}`OrderIso.isKnaster_iff`), passes
between the forcing over $`\iota` and the product of the forcings over the pieces.

## Main definitions

* {forward}`TauCeti.Forcing.FinitePartialFunction.comap`: the pullback of a condition along an
  injective map of coordinates.
* {forward}`TauCeti.Forcing.FinitePartialFunction.orderIsoProdOfIsCompl`: the order isomorphism
  between the conditions over $`\iota` and pairs of conditions over two pieces with complementary
  ranges.

## Main results

* {forward}`TauCeti.Forcing.FinitePartialFunction.lookup_comap`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.keys_comap)}`keys_comap`: the values and
  the domain of a pullback.
* {forward}`TauCeti.Forcing.FinitePartialFunction.comap_insert_apply`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.comap_union)}`comap_union`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.comap_restrict)}`comap_restrict`: pullback
  commutes with insertion, union and restriction.
* {forward}`TauCeti.Forcing.FinitePartialFunction.comap_map`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.map_comap)}`map_comap`: pullback inverts
  transport on the left, and transport inverts pullback up to restriction to the range.
* {forward}`TauCeti.Forcing.FinitePartialFunction.comap_le_iff_le_map`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.gc_comap_map)}`gc_comap_map`: pullback and
  transport form a Galois connection.
* {forward}`TauCeti.Forcing.FinitePartialFunction.exists_le_comap_eq_iff`: lifting along the
  pullback, the pullbacks of the strengthenings of $`p` are exactly the strengthenings of the
  pullback of $`p`.
* {forward}`TauCeti.Forcing.FinitePartialFunction.le_iff_comap_le_and_comap_le`: the forcing order
  splits along two maps of coordinates whose ranges cover the coordinates.
* {forward}`TauCeti.Forcing.FinitePartialFunction.lookup_union_map_map_left`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.lookup_union_map_map_right)}`lookup_union_map_map_right`:
  over disjoint ranges, the union of two transported conditions takes the transported values of
  each.
* {forward}`TauCeti.Forcing.FinitePartialFunction.lookup_orderIsoProdOfIsCompl_symm_apply_left`,
  {forward (full := TauCeti.Forcing.FinitePartialFunction.lookup_orderIsoProdOfIsCompl_symm_apply_right)}`lookup_orderIsoProdOfIsCompl_symm_apply_right`:
  the condition corresponding to a pair takes the values of its components.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland (1980), Chapter VII for the posets
  $`\operatorname{Fn}(I, J)` and Chapter VIII for product forcing, where Cohen forcing over a
  disjoint union of coordinate sets is treated as a product.
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 15 (product
  forcing).
-/

public section

universe u v w w'

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type u} {κ : Type w} {κ' : Type w'} {β : ι → Type v} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq κ']

/-! ### Pullback along an injective map of coordinates -/

/-- The *pullback* of a condition along an injective map {lean}`f` of coordinates: the condition on
{lean}`κ` that assigns to $`j` the value that {lean}`p` assigns to $`f(j)`. -/
noncomputable def comap (f : κ ↪ ι) (p : FinitePartialFunction β) :
    FinitePartialFunction fun j => β (f j) :=
  ⟨Finmap.keysLookupEquiv.symm
    ⟨(p.keys.preimage f f.injective.injOn, fun j => p.lookup (f j)), fun j => by
      rw [Finset.mem_preimage, mem_keys]⟩⟩

variable (f : κ ↪ ι) (g : κ' ↪ ι) {p q : FinitePartialFunction β}

/-- The pullback along {lean}`f` takes at {lean}`j` the value of {lean}`p` at {lean}`f j`. -/
@[simp, grind =]
theorem lookup_comap (p : FinitePartialFunction β) (j : κ) :
    (p.comap f).lookup j = p.lookup (f j) := by
  rw [comap, lookup_mk, Finmap.keysLookupEquiv_symm_apply_lookup]

/-- The pullback along {lean}`f` decides the coordinates that {lean}`f` sends into the domain of
{lean}`p`. -/
@[simp, grind =]
theorem keys_comap (p : FinitePartialFunction β) :
    (p.comap f).keys = p.keys.preimage f f.injective.injOn := by
  rw [comap, keys_mk, Finmap.keysLookupEquiv_symm_apply_keys]

/-- Pullback is monotone: it maps strengthenings to strengthenings. -/
theorem comap_mono : Monotone (comap (β := β) f) := fun _ _ h =>
  le_def.2 fun j _ hb => by
    rw [lookup_comap] at hb ⊢
    exact le_def.1 h hb

/-- Pullback maps the weakest condition to the weakest condition. -/
@[simp]
theorem comap_top : (⊤ : FinitePartialFunction β).comap f = ⊤ :=
  ext fun j => by rw [lookup_comap, lookup_top, lookup_top]

/-- Inserting at a coordinate {lean}`f j` commutes with pullback along {lean}`f`. -/
@[simp]
theorem comap_insert_apply (p : FinitePartialFunction β) (j : κ) (b : β (f j)) :
    (p.insert (f j) b).comap f = (p.comap f).insert j b :=
  ext fun k => by rcases eq_or_ne k j with rfl | hk <;> grind

/-- Inserting at a coordinate outside the range of {lean}`f` does not change the pullback along
{lean}`f`. -/
@[simp]
theorem comap_insert_of_notMem_range (p : FinitePartialFunction β) {i : ι} (b : β i)
    (h : i ∉ Set.range f) : (p.insert i b).comap f = p.comap f :=
  ext fun j => by rw [lookup_comap, lookup_comap, lookup_insert_of_ne fun hj => h ⟨j, hj⟩]

/-- Pullback distributes over the union of conditions. -/
theorem comap_union (p q : FinitePartialFunction β) :
    (p.union q).comap f = (p.comap f).union (q.comap f) :=
  ext fun j => by by_cases hj : f j ∈ p.keys <;> grind [Finset.mem_preimage]

/-- Pullback along {lean}`f` of the restriction to {lean}`s` is the restriction of the pullback to
the preimage of {lean}`s`. -/
theorem comap_restrict (s : Set ι) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ f ⁻¹' s)]
    (p : FinitePartialFunction β) : (p.restrict s).comap f = (p.comap f).restrict (f ⁻¹' s) :=
  ext fun j => by
    rw [lookup_comap, lookup_restrict, lookup_restrict, lookup_comap]
    exact if_congr Set.mem_preimage.symm rfl rfl

/-- *Pullback inverts transport.* Pulling back along {lean}`f` a condition transported along
{lean}`f` recovers it. -/
@[simp]
theorem comap_map (p : FinitePartialFunction fun j => β (f j)) :
    (p.map f fun _ => id).comap f = p :=
  ext fun j => by rw [lookup_comap, lookup_map_apply, Option.map_id_apply]

/-- *Transport inverts pullback up to restriction.* Transporting back along {lean}`f` the pullback
of {lean}`p` along {lean}`f` gives the restriction of {lean}`p` to the range {lean}`t` of {lean}`f`.
-/
theorem map_comap {t : Set ι} [DecidablePred (· ∈ t)] (ht : Set.range f = t)
    (p : FinitePartialFunction β) : (p.comap f).map f (fun _ => id) = p.restrict t := by
  subst ht
  refine ext fun i => ?_
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [lookup_map_apply, lookup_comap, Option.map_id_apply,
      lookup_restrict_of_mem (Set.mem_range_self j)]
  · rw [lookup_map_eq_none_of_notMem_range f _ _ hi, lookup_restrict_of_notMem hi]

/-- Pullback along {lean}`f` and transport along {lean}`f` form a Galois connection. -/
theorem gc_comap_map : GaloisConnection (comap (β := β) f) (map f fun _ => id) := by
  classical
  exact GaloisConnection.monotone_intro (map_mono f _) (comap_mono f)
    (fun p => (map_comap f rfl p).symm ▸ le_restrict p _) fun x => (comap_map f x).le

/-- *Pullback is left adjoint to transport.* The pullback of {lean}`p` along {lean}`f` strengthens
{lean}`x` exactly when {lean}`p` strengthens the transport of {lean}`x` along {lean}`f`. -/
theorem comap_le_iff_le_map {x : FinitePartialFunction fun j => β (f j)} :
    p.comap f ≤ x ↔ p ≤ x.map f fun _ => id :=
  (gc_comap_map f).le_iff_le

/-- *Lifting along the pullback.* The pullbacks along {lean}`f` of the strengthenings of {lean}`p`
are exactly the strengthenings of the pullback of {lean}`p`; this is the projection property used
for product forcing. -/
theorem exists_le_comap_eq_iff {x : FinitePartialFunction fun j => β (f j)} :
    (∃ q ≤ p, q.comap f = x) ↔ x ≤ p.comap f := by
  classical
  refine ⟨fun ⟨q, hq, hx⟩ => hx ▸ comap_mono f hq, fun h => ?_⟩
  -- Transported along `f`, `x` strengthens the restriction of `p` to the range of `f`, so it
  -- lifts along the restriction.
  obtain ⟨q, hq, hx⟩ := exists_le_restrict_eq_iff.2
    ⟨by rw [keys_map]; exact Finset.coe_map_subset_range f x.keys,
      map_comap f rfl p ▸ map_mono f _ h⟩
  refine ⟨q, hq, ?_⟩
  rw [← map_comap f rfl q] at hx
  simpa only [comap_map] using congrArg (comap f) hx

/-- *The forcing order splits along a cover of the coordinates.* If the ranges of {lean}`f` and
{lean}`g` cover the coordinates, a condition strengthens another exactly when its pullbacks along
{lean}`f` and along {lean}`g` strengthen those of the other. -/
theorem le_iff_comap_le_and_comap_le (h : Codisjoint (Set.range f) (Set.range g)) :
    q ≤ p ↔ q.comap f ≤ p.comap f ∧ q.comap g ≤ p.comap g := by
  refine ⟨fun hqp => ⟨comap_mono f hqp, comap_mono g hqp⟩,
    fun ⟨hf, hg⟩ => le_def.2 fun i b hb => ?_⟩
  have hi : i ∈ Set.range f ∪ Set.range g := (codisjoint_iff.1 h).symm ▸ Set.mem_univ i
  rcases hi with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa only [lookup_comap] using le_def.1 hf (i := j) (by rwa [lookup_comap])
  · simpa only [lookup_comap] using le_def.1 hg (i := j) (by rwa [lookup_comap])

/-! ### Splitting along complementary ranges -/

variable {f g}

omit [DecidableEq κ'] in
/-- If the ranges of {lean}`f` and {lean}`g` are disjoint, the union of conditions transported along
{lean}`f` and along {lean}`g` takes at {lean}`f j` the transported value of the first condition at
{lean}`j`. -/
theorem lookup_union_map_map_left {γ : κ → Type*} {γ' : κ' → Type*}
    (h : Disjoint (Set.range f) (Set.range g)) (u : ∀ j, γ j → β (f j))
    (v : ∀ j, γ' j → β (g j)) (x : FinitePartialFunction γ) (y : FinitePartialFunction γ')
    (j : κ) : ((x.map f u).union (y.map g v)).lookup (f j) = (x.lookup j).map (u j) := by
  rw [lookup_union_of_notMem_right (lookup_eq_none_iff.1
    (lookup_map_eq_none_of_notMem_range g _ y (Set.disjoint_left.1 h ⟨j, rfl⟩))),
    lookup_map_apply]

omit [DecidableEq κ] in
/-- If the ranges of {lean}`f` and {lean}`g` are disjoint, the union of conditions transported along
{lean}`f` and along {lean}`g` takes at {lean}`g j` the transported value of the second condition at
{lean}`j`. -/
theorem lookup_union_map_map_right {γ : κ → Type*} {γ' : κ' → Type*}
    (h : Disjoint (Set.range f) (Set.range g)) (u : ∀ j, γ j → β (f j))
    (v : ∀ j, γ' j → β (g j)) (x : FinitePartialFunction γ) (y : FinitePartialFunction γ')
    (j : κ') : ((x.map f u).union (y.map g v)).lookup (g j) = (y.lookup j).map (v j) := by
  rw [lookup_union_of_notMem, lookup_map_apply]
  rw [← lookup_eq_none_iff]
  exact lookup_map_eq_none_of_notMem_range f _ _ (Set.disjoint_right.1 h ⟨j, rfl⟩)

/-- *Splitting along complementary sets of coordinates.* If the ranges of the injective maps
$`f : \kappa \hookrightarrow \iota` and $`g : \kappa' \hookrightarrow \iota` of coordinates are
complementary, the pair of pullbacks along {lean}`f` and along {lean}`g` is an order isomorphism
between the conditions over {lean}`ι` and pairs of conditions over {lean}`κ` and over {lean}`κ'`.
Its inverse sends a pair to the union of its components transported along {lean}`f` and along
{lean}`g`. For Cohen forcing and a set $`s` of coordinates, with {lean}`f` and {lean}`g` the
inclusions of $`s` and of its complement, this identifies $`\operatorname{Fn}(\iota, 2)` with
$`\operatorname{Fn}(s, 2) \times \operatorname{Fn}(s^c, 2)`. -/
noncomputable def orderIsoProdOfIsCompl (h : IsCompl (Set.range f) (Set.range g)) :
    FinitePartialFunction β ≃o
      FinitePartialFunction (fun j => β (f j)) × FinitePartialFunction fun j => β (g j) where
  toFun p := (p.comap f, p.comap g)
  invFun x := (x.1.map f fun _ => id).union (x.2.map g fun _ => id)
  left_inv p := by
    classical
    dsimp only
    rw [map_comap f rfl p, map_comap g h.compl_eq.symm p, union_restrict_compl]
  right_inv x := Prod.ext
    (ext fun j => by rw [lookup_comap, lookup_union_map_map_left h.disjoint, Option.map_id_apply])
    (ext fun j => by rw [lookup_comap, lookup_union_map_map_right h.disjoint, Option.map_id_apply])
  map_rel_iff' := (le_iff_comap_le_and_comap_le f g h.codisjoint).symm

variable (h : IsCompl (Set.range f) (Set.range g))

/-- The first component of the pair corresponding to a condition is its pullback along {lean}`f`. -/
@[simp]
theorem orderIsoProdOfIsCompl_apply_fst (p : FinitePartialFunction β) :
    (orderIsoProdOfIsCompl h p).1 = p.comap f :=
  (rfl)

/-- The second component of the pair corresponding to a condition is its pullback along {lean}`g`.
-/
@[simp]
theorem orderIsoProdOfIsCompl_apply_snd (p : FinitePartialFunction β) :
    (orderIsoProdOfIsCompl h p).2 = p.comap g :=
  (rfl)

/-- The condition corresponding to a pair is the union of its components transported along {lean}`f`
and along {lean}`g`. -/
theorem orderIsoProdOfIsCompl_symm_apply
    (x : FinitePartialFunction (fun j => β (f j)) × FinitePartialFunction fun j => β (g j)) :
    (orderIsoProdOfIsCompl h).symm x = (x.1.map f fun _ => id).union (x.2.map g fun _ => id) :=
  (rfl)

/-- The condition corresponding to a pair takes at {lean}`f j` the value of the first component at
{lean}`j`. -/
@[simp]
theorem lookup_orderIsoProdOfIsCompl_symm_apply_left
    (x : FinitePartialFunction (fun j => β (f j)) × FinitePartialFunction fun j => β (g j))
    (j : κ) : ((orderIsoProdOfIsCompl h).symm x).lookup (f j) = x.1.lookup j :=
  (lookup_union_map_map_left h.disjoint _ _ x.1 x.2 j).trans Option.map_id_apply

/-- The condition corresponding to a pair takes at {lean}`g j` the value of the second component at
{lean}`j`. -/
@[simp]
theorem lookup_orderIsoProdOfIsCompl_symm_apply_right
    (x : FinitePartialFunction (fun j => β (f j)) × FinitePartialFunction fun j => β (g j))
    (j : κ') : ((orderIsoProdOfIsCompl h).symm x).lookup (g j) = x.2.lookup j :=
  (lookup_union_map_map_right h.disjoint _ _ x.1 x.2 j).trans Option.map_id_apply

end TauCeti.Forcing.FinitePartialFunction
