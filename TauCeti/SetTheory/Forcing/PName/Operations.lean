/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.PName
import scripts.DocRoles

set_option doc.verso true

/-!
# Names for the empty set, pairs and unions

Verifying the axioms of Empty Set, Pairing and Union in a generic extension needs, for each of these
sets, a name built from names for its ingredients whose valuation is extensionally equivalent
({name}`PSet.Equiv`) to the intended set. This file constructs these candidate witnesses over a type
$`P` of forcing conditions and computes their valuations at a set $`G` of conditions, under the
weakest hypotheses on $`G` that each computation uses. Using them in a generic extension also
requires the constructed names to belong to the domain of ground names under consideration.

* the empty name $`\emptyset`, with no children, whose valuation at every set of conditions is
  equivalent to the empty pre-set;
* the name $`\operatorname{insert}(\sigma, \tau)`, which adds $`\sigma`, labelled by the condition
  $`\top`, to the children of $`\tau`; $`\top` is the weakest condition when it is the greatest
  element of the forcing order. At a set of conditions containing $`\top` its valuation is
  equivalent to that of $`\tau` with the valuation of $`\sigma` inserted. The singleton name
  $`\{\sigma\}` is $`\operatorname{insert}(\sigma, \emptyset)`, and the unordered pair name
  $`\{\sigma, \tau\}` is $`\operatorname{insert}(\sigma, \{\tau\})`; at a set of conditions
  containing $`\top`, its valuation is equivalent to the pair of the valuations of $`\sigma` and
  $`\tau`;
* the union name $`\bigcup \tau` ({forward}`TauCeti.Forcing.PName.sUnion`), whose children are
  the children $`\rho` of the children $`\pi` of $`\tau`, each repeated once for every condition
  $`r` that strengthens both the condition of $`\pi` in $`\tau` and that of $`\rho` in $`\pi`, the
  copy carrying $`r`. At an upward closed, downward directed set of conditions, such as a filter,
  its valuation is equivalent to the union of the valuation of $`\tau`; each of the two inclusions
  uses only one of these hypotheses.

The conditions $`r` of the union name are reindexed in the universe $`w` of child indices, which
requires {forward_lean}`Small.{w} P` rather than {forward_lean}`(P : Type w)`. This allows, for
instance, conditions that are the members of a set in the universe $`w`, whose type lives in a
larger universe.

These constructions follow Mathlib's pre-set operations {name}`PSet.empty`, {name}`PSet.insert` with
its {name}`Singleton` instance, and {name}`PSet.sUnion`, and extend them: the canonical names of
$`\emptyset`, $`\operatorname{insert}(x, y)` and $`\{x\}` are the empty name, the name
{name}`insert` of the canonical names of $`x` and $`y`, and the singleton name of the canonical name
of $`x` ({forward}`PSet.toPName_empty`, {forward}`PSet.toPName_insert`,
{forward}`PSet.toPName_singleton`). An inductive set needs no new construction: the canonical name
of the von Neumann ordinal $`\omega` has valuation equivalent to $`\omega` at every set of
conditions containing $`\top` ({name}`PSet.toPName_val_equiv`).

## Main declarations

* {forward}`TauCeti.Forcing.PName.val_empty_equiv`: the valuation of the empty name.
* {forward}`TauCeti.Forcing.PName.mem_val_insert_iff`,
  {forward}`TauCeti.Forcing.PName.val_insert_equiv`: the valuation of
  $`\operatorname{insert}(\sigma, \tau)`, and likewise
  {forward (full := TauCeti.Forcing.PName.val_singleton_equiv)}`val_singleton_equiv` and
  {forward (full := TauCeti.Forcing.PName.val_pair_equiv)}`val_pair_equiv`.
* {forward}`TauCeti.Forcing.PName.exists_child_eq_and_cond_eq_insert_iff`,
  {forward}`TauCeti.Forcing.PName.exists_child_eq_and_cond_eq_sUnion_iff`: the children of
  $`\operatorname{insert}(\sigma, \tau)` and of the union name together with their conditions.
* {forward}`TauCeti.Forcing.PName.sUnion`, {forward}`TauCeti.Forcing.PName.mem_val_sUnion_iff`: the
  union name and the members of its valuation at an arbitrary set of conditions.
* {forward}`TauCeti.Forcing.PName.val_sUnion_subset`,
  {forward}`TauCeti.Forcing.PName.sUnion_val_subset`,
  {forward}`TauCeti.Forcing.PName.val_sUnion_equiv`: at an upward closed, respectively downward
  directed, set of conditions, one inclusion between the valuation of the union name and the union
  of the valuation, and their equivalence at a set of conditions with both properties.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980), Chapter
  VII (the names $`up(\sigma, \tau)` of unordered pairs, and the verification of Pairing and Union
  in a generic extension).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14 (the proof that
  a generic extension satisfies Pairing and Union).
-/

public section

universe u w

namespace TauCeti.Forcing.PName

variable {P : Type u} {ρ σ τ : PName.{u, w} P} {G : Set P} {z : PSet.{w}}

/-- A property holds of the condition and the child at some index of {lean}`mk ι c p` exactly when
it holds of $`p(k)` and $`c(k)` for some $`k : \iota`. This is the constructor computation of
{name}`index_mk`, {name}`child_mk` and {name}`cond_mk` under the existential: since
{lean}`(mk ι c p).Index` is {lean}`ι` only by definition, the binder cannot be rewritten by
{name}`index_mk`, and the statement holds by {name}`Iff.rfl`, as {name}`isChild_mk_iff` does. -/
private theorem exists_index_mk_iff {ι : Type w} {c : ι → PName.{u, w} P} {p : ι → P}
    {Q : P → PName.{u, w} P → Prop} :
    (∃ k : (mk ι c p).Index, Q ((mk ι c p).cond k) ((mk ι c p).child k)) ↔
      ∃ k : ι, Q (p k) (c k) :=
  Iff.rfl

/-! ### The empty name -/

/-- The empty name, with no children. Its valuation at every set of conditions is extensionally
equivalent to the empty pre-set ({forward}`TauCeti.Forcing.PName.val_empty_equiv`). -/
instance : EmptyCollection (PName.{u, w} P) :=
  ⟨mk PEmpty PEmpty.elim PEmpty.elim⟩

theorem empty_def : (∅ : PName.{u, w} P) = mk PEmpty PEmpty.elim PEmpty.elim :=
  (rfl)

/-- The empty name has no child indices. -/
instance : IsEmpty (∅ : PName.{u, w} P).Index := by
  rw [empty_def, index_mk]
  infer_instance

/-- The empty name has no children. -/
@[simp]
theorem not_isChild_empty : ¬IsChild ρ (∅ : PName.{u, w} P) := by
  simp [isChild_iff]

/-- No pre-set belongs to the valuation of the empty name. -/
@[simp]
theorem notMem_val_empty : z ∉ (∅ : PName.{u, w} P).val G := by
  simp [mem_val_iff]

/-- The valuation of the empty name at any set of conditions is equivalent to the empty pre-set. -/
@[simp]
theorem val_empty_equiv (G : Set P) : ((∅ : PName.{u, w} P).val G).Equiv (∅ : PSet.{w}) :=
  PSet.equiv_iff_mem.2 <| iff_of_false notMem_val_empty (PSet.notMem_empty _)

/-! ### Insertion, singletons and unordered pairs -/

section Insert

variable [Top P] {r : P}

/-- The name $`\operatorname{insert}(\sigma, \tau)`: the children of $`\tau` with their conditions,
together with the child $`\sigma` labelled by the condition $`\top`, the weakest condition when
$`\top` is the greatest element of the forcing order. At a set of conditions containing $`\top`, its
valuation is extensionally equivalent to that of $`\tau` with the valuation of $`\sigma` inserted
({forward}`TauCeti.Forcing.PName.val_insert_equiv`). -/
instance : Insert (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun σ τ ↦ mk (Option τ.Index) (fun o ↦ o.elim σ τ.child) fun o ↦ o.elim ⊤ τ.cond⟩

theorem insert_def (σ τ : PName.{u, w} P) :
    insert σ τ = mk (Option τ.Index) (fun o ↦ o.elim σ τ.child) fun o ↦ o.elim ⊤ τ.cond :=
  (rfl)

/-- The singleton name $`\{\sigma\}` is $`\operatorname{insert}(\sigma, \emptyset)`: its only child
is $`\sigma`, under the condition $`\top`.
-/
instance : Singleton (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun σ ↦ insert σ ∅⟩

instance : LawfulSingleton (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun _ ↦ rfl⟩

/-- A property holds of the condition and the child at some index of {lean}`insert σ τ` exactly when
it holds of $`\top` and {lean}`σ`, or of the condition and the child at some index of {lean}`τ`. -/
private theorem exists_index_insert_iff {Q : P → PName.{u, w} P → Prop} :
    (∃ k, Q ((insert σ τ).cond k) ((insert σ τ).child k)) ↔
      Q ⊤ σ ∨ ∃ i, Q (τ.cond i) (τ.child i) := by
  rw [insert_def, exists_index_mk_iff]
  simp only [Option.exists, Option.elim_none, Option.elim_some]

/-- The children of {lean}`insert σ τ`, together with their conditions, are {lean}`σ` under the
condition $`\top` and the children of {lean}`τ` under their conditions in {lean}`τ`. -/
theorem exists_child_eq_and_cond_eq_insert_iff :
    (∃ k, (insert σ τ).child k = ρ ∧ (insert σ τ).cond k = r) ↔
      (σ = ρ ∧ ⊤ = r) ∨ ∃ i, τ.child i = ρ ∧ τ.cond i = r :=
  exists_index_insert_iff (Q := fun r' ρ' ↦ ρ' = ρ ∧ r' = r)

/-- The children of {lean}`insert σ τ` are {lean}`σ` and the children of {lean}`τ`. -/
@[simp]
theorem isChild_insert_iff : IsChild ρ (insert σ τ) ↔ ρ = σ ∨ IsChild ρ τ := by
  rw [insert_def, isChild_mk_iff, isChild_iff]
  simp [Option.exists, eq_comm]

/-- The only child of $`\{\sigma\}` is {lean}`σ`. -/
@[simp]
theorem isChild_singleton_iff : IsChild ρ ({σ} : PName.{u, w} P) ↔ ρ = σ := by
  simp [← insert_empty_eq]

/-- A pre-set belongs to the valuation of {lean}`insert σ τ` at a set {lean}`G` of conditions
exactly when $`\top \in G` and it is equivalent to the valuation of {lean}`σ`, or it belongs to the
valuation of {lean}`τ`. -/
@[simp]
theorem mem_val_insert_iff :
    z ∈ (insert σ τ).val G ↔ (⊤ ∈ G ∧ z.Equiv (σ.val G)) ∨ z ∈ τ.val G := by
  rw [mem_val_iff, mem_val_iff]
  exact exists_index_insert_iff (Q := fun r ρ ↦ r ∈ G ∧ z.Equiv (ρ.val G))

/-- At a set of conditions containing $`\top`, the valuation of {lean}`insert σ τ` is equivalent to
the valuation of {lean}`τ` with the valuation of {lean}`σ` inserted. -/
theorem val_insert_equiv (hG : ⊤ ∈ G) :
    ((insert σ τ).val G).Equiv (insert (σ.val G) (τ.val G)) :=
  PSet.equiv_iff_mem.2 <| by simp [hG]

/-- A pre-set belongs to the valuation of $`\{\sigma\}` at a set {lean}`G` of conditions exactly
when $`\top \in G` and it is equivalent to the valuation of {lean}`σ`. -/
@[simp]
theorem mem_val_singleton_iff :
    z ∈ ({σ} : PName.{u, w} P).val G ↔ ⊤ ∈ G ∧ z.Equiv (σ.val G) := by
  simp [← insert_empty_eq]

/-- At a set of conditions containing $`\top`, the valuation of $`\{\sigma\}` is equivalent to the
singleton of the valuation of {lean}`σ`. -/
theorem val_singleton_equiv (hG : ⊤ ∈ G) :
    (({σ} : PName.{u, w} P).val G).Equiv {σ.val G} :=
  PSet.equiv_iff_mem.2 <| by simp [hG]

/-- At a set of conditions containing $`\top`, the valuation of the unordered pair name
$`\{\sigma, \tau\}` is equivalent to the pair of the valuations of {lean}`σ` and {lean}`τ`. -/
theorem val_pair_equiv (hG : ⊤ ∈ G) :
    (({σ, τ} : PName.{u, w} P).val G).Equiv {σ.val G, τ.val G} :=
  PSet.equiv_iff_mem.2 <| by simp [hG]

end Insert

/-! ### The union name -/

section SUnion

variable [LE P] [Small.{w} P] {r : P}

/-- The union name of {lean}`τ`: its children are the children $`\rho` of the children $`\pi` of
{lean}`τ`, each repeated once for every condition $`r` that strengthens both the condition of $`\pi`
in {lean}`τ` and that of $`\rho` in $`\pi`, the copy carrying the condition $`r`. The conditions are
reindexed in the universe $`w` of child indices. At an upward closed, downward directed set of
conditions, its valuation is extensionally equivalent to the union of the valuation of {lean}`τ`
({forward}`TauCeti.Forcing.PName.val_sUnion_equiv`). -/
noncomputable def sUnion (τ : PName.{u, w} P) : PName.{u, w} P :=
  mk (Σ i : τ.Index, Σ j : (τ.child i).Index,
      Shrink.{w} {r : P // r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j})
    (fun k ↦ (τ.child k.1).child k.2.1) fun k ↦ ((equivShrink _).symm k.2.2).val

theorem sUnion_def (τ : PName.{u, w} P) :
    τ.sUnion = mk (Σ i : τ.Index, Σ j : (τ.child i).Index,
      Shrink.{w} {r : P // r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j})
        (fun k ↦ (τ.child k.1).child k.2.1) fun k ↦ ((equivShrink _).symm k.2.2).val :=
  (rfl)

/-- A property holds of the condition and the child at some index of the union name of {lean}`τ`
exactly when it holds of a common strengthening $`r` of $`\operatorname{cond}(\tau, i)` and the
condition {name (full := TauCeti.Forcing.PName.cond)}`cond` at index $`j` of the
{name (full := TauCeti.Forcing.PName.child)}`child` of {lean}`τ` at index $`i` and the child
$`\operatorname{child}(\operatorname{child}(\tau, i), j)`. -/
private theorem exists_index_sUnion_iff {Q : P → PName.{u, w} P → Prop} :
    (∃ k, Q (τ.sUnion.cond k) (τ.sUnion.child k)) ↔
      ∃ i j r, r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j ∧ Q r ((τ.child i).child j) := by
  rw [sUnion_def, exists_index_mk_iff]
  refine Sigma.exists.trans <| exists_congr fun i ↦ Sigma.exists.trans <| exists_congr fun j ↦ ?_
  refine ((equivShrink _).symm.exists_congr_right
    (q := fun r : {r : P // r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j} ↦
      Q r.val ((τ.child i).child j))).trans ?_
  simp only [Subtype.exists, exists_prop, and_assoc]

/-- The children of the union name of {lean}`τ`, together with their conditions, are the children
$`\operatorname{child}(\operatorname{child}(\tau, i), j)` of the children of {lean}`τ`, each under
every common strengthening of $`\operatorname{cond}(\tau, i)` and the condition
{name (full := TauCeti.Forcing.PName.cond)}`cond` at index $`j` of the
{name (full := TauCeti.Forcing.PName.child)}`child` of {lean}`τ` at index $`i`. -/
theorem exists_child_eq_and_cond_eq_sUnion_iff :
    (∃ k, τ.sUnion.child k = ρ ∧ τ.sUnion.cond k = r) ↔
      ∃ i j, r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j ∧ (τ.child i).child j = ρ := by
  rw [exists_congr fun _ ↦ and_comm, exists_index_sUnion_iff (Q := fun r' ρ' ↦ r' = r ∧ ρ' = ρ)]
  simp

/-- The children of the union name of {lean}`τ` are the children
$`\operatorname{child}(\operatorname{child}(\tau, i), j)` of the children of {lean}`τ` whose two
conditions have a common strengthening. -/
@[simp]
theorem isChild_sUnion_iff : IsChild ρ τ.sUnion ↔
    ∃ i j, (∃ r, r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j) ∧ (τ.child i).child j = ρ := by
  rw [isChild_iff, exists_index_sUnion_iff (Q := fun _ ρ' ↦ ρ' = ρ)]
  simp only [← and_assoc, exists_and_right]

/-- A pre-set belongs to the valuation of the union name of {lean}`τ` at a set {lean}`G` of
conditions exactly when it is equivalent to the valuation of a child
$`\operatorname{child}(\operatorname{child}(\tau, i), j)` of a child of {lean}`τ` for which some
condition of {lean}`G` strengthens both the condition
{name (full := TauCeti.Forcing.PName.cond)}`cond` of {lean}`τ` at index $`i` and the condition
{name (full := TauCeti.Forcing.PName.cond)}`cond` at index $`j` of the
{name (full := TauCeti.Forcing.PName.child)}`child` of {lean}`τ` at index $`i`. -/
@[simp]
theorem mem_val_sUnion_iff : z ∈ τ.sUnion.val G ↔ ∃ i j, ∃ r ∈ G,
    r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j ∧ z.Equiv (((τ.child i).child j).val G) := by
  rw [mem_val_iff, exists_index_sUnion_iff (Q := fun r ρ ↦ r ∈ G ∧ z.Equiv (ρ.val G))]
  refine exists_congr fun i ↦ exists_congr fun j ↦ exists_congr fun r ↦ ?_
  tauto

/-- At an upward closed set of conditions, the valuation of the union name of {lean}`τ` is included
in the union of the valuation of {lean}`τ`. -/
theorem val_sUnion_subset (hu : IsUpperSet G) : τ.sUnion.val G ⊆ PSet.sUnion (τ.val G) := by
  refine PSet.subset_iff.2 fun z hz ↦ ?_
  obtain ⟨i, j, r, hr, hri, hrj, hz⟩ := mem_val_sUnion_iff.1 hz
  exact PSet.mem_sUnion.2 ⟨_, val_child_mem_val (hu hri hr), mem_val_iff.2 ⟨j, hu hrj hr, hz⟩⟩

/-- At a downward directed set of conditions, the union of the valuation of {lean}`τ` is included in
the valuation of the union name of {lean}`τ`. -/
theorem sUnion_val_subset (hd : DirectedOn (· ≥ ·) G) : PSet.sUnion (τ.val G) ⊆ τ.sUnion.val G := by
  refine PSet.subset_iff.2 fun z hz ↦ ?_
  obtain ⟨y, hy, hzy⟩ := PSet.mem_sUnion.1 hz
  obtain ⟨i, hi, hyi⟩ := mem_val_iff.1 hy
  obtain ⟨j, hj, hzj⟩ := mem_val_iff.1 ((PSet.Mem.congr_right hyi).1 hzy)
  obtain ⟨r, hr, hri, hrj⟩ := hd _ hi _ hj
  exact mem_val_sUnion_iff.2 ⟨i, j, r, hr, hri, hrj, hzj⟩

/-- At an upward closed, downward directed set of conditions, such as a filter, the valuation of
the union name of {lean}`τ` is equivalent to the union of the valuation of {lean}`τ`. -/
theorem val_sUnion_equiv (hu : IsUpperSet G) (hd : DirectedOn (· ≥ ·) G) :
    (τ.sUnion.val G).Equiv (PSet.sUnion (τ.val G)) :=
  (PSet.Equiv.ext _ _).2 ⟨val_sUnion_subset hu, sUnion_val_subset hd⟩

end SUnion

end TauCeti.Forcing.PName

/-! ### Canonical names -/

namespace PSet

open TauCeti.Forcing

variable {P : Type u} [Top P]

/-- The canonical name of the empty pre-set is the empty name. -/
@[simp]
theorem toPName_empty : ((∅ : PSet.{w}).toPName : PName.{u, w} P) = ∅ := by
  rw [empty_def, toPName_mk, PName.empty_def]
  congr 1 <;> exact Subsingleton.elim _ _

/-- The canonical name of {lean}`insert x y` is the name {name}`insert` of the canonical names of
{lean}`x` and {lean}`y`. -/
@[simp]
theorem toPName_insert (x y : PSet.{w}) :
    ((insert x y).toPName : PName.{u, w} P) = insert x.toPName y.toPName := by
  cases y with
  | mk α A =>
    -- `insert x (mk α A)` is by definition the pre-set `mk (Option α) (Option.rec x A)`, for which
    -- Mathlib has no rewriting lemma, and no lemma turns `Option.rec` into `Option.elim`.
    refine (toPName_mk (P := P) (Option α) fun o ↦ o.casesOn x A).trans ?_
    rw [PName.insert_def, toPName_mk]
    simp only [PName.child_mk, PName.cond_mk]
    congr 1 <;> funext o
    · cases o <;> rfl
    · exact (Option.elim_none_some (fun _ : Option α ↦ (⊤ : P)) o).symm

/-- The canonical name of $`\{x\}` is the singleton name of the canonical name of {lean}`x`. -/
@[simp]
theorem toPName_singleton (x : PSet.{w}) :
    (({x} : PSet.{w}).toPName : PName.{u, w} P) = {x.toPName} := by
  simp [← insert_empty_eq]

end PSet
