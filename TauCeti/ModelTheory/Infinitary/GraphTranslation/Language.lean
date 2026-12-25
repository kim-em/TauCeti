/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Basic.Countable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The graph language of a first-order language

The graph language {forward}`FirstOrder.Language.graphLanguage` of $`L` has no function symbols. Its
relation symbols are those of $`L`, at their arities, together with one $`(k + 1)`-ary relation
symbol $`G_f` for each $`k`-ary function symbol $`f` of $`L`, standing for the graph
$`f(x_0, \ldots, x_{k-1}) = y` of $`f`. Every $`L`-structure becomes an
{forward}`FirstOrder.Language.graphLanguage` of $`L`-structure on the same carrier, its graph
expansion {forward}`FirstOrder.Language.graphExpansion` of $`L` and $`M`.

Formulas of $`L` translate into formulas of the graph language with the same realization in the
graph expansion ({module -checked}`TauCeti.ModelTheory.Infinitary.GraphTranslation.Relationalize`).
This is how statements proved for relational languages, in which every closed term of a constant
expansion is a constant, reach languages with function symbols.

The relation symbols of the graph language coming from given sets $`F` of function symbols and $`R`
of relation symbols of $`L` form the set
{forward_lean (ns := FirstOrder.Language.GraphRelation)}`relSym F R`. The two kinds of
graph-language symbols are disjoint, so {forward (full := FirstOrder.Language.relSym)}`relSym`
commutes with intersections: the symbols shared by two translated formulas are the translations of
the symbols shared by the two formulas
({forward (full := FirstOrder.Language.relSym_inter)}`relSym_inter`).

## Main definitions

* {forward}`FirstOrder.Language.GraphRelation`: the relation symbols of the graph language.
* {forward}`FirstOrder.Language.graphLanguage`: the graph language, which is relational.
* {forward}`FirstOrder.Language.graphExpansion`: the graph expansion of an $`L`-structure.
* {forward}`FirstOrder.Language.baseRelSym`, {forward}`FirstOrder.Language.graphRelSym`: the
  graph-language symbol of a relation symbol and of a function symbol of $`L`, as arity-tagged
  symbols.
* {forward}`FirstOrder.Language.relSym`: the graph-language symbols coming from sets of symbols of
  $`L`.

## Main results

* {forward}`FirstOrder.Language.baseRelSym_injective`,
  {forward}`FirstOrder.Language.graphRelSym_injective` and
  {forward}`FirstOrder.Language.baseRelSym_ne_graphRelSym`: the two symbol maps are injective with
  disjoint images.
* {forward}`FirstOrder.Language.relSym_inter`: the shared-vocabulary identity
  {forward_lean (ns := FirstOrder.Language.GraphRelation)}`relSym F₁ R₁ ∩ relSym F₂ R₂ = relSym (F₁ ∩ F₂) (R₁ ∩ R₂)`,
  with the laws {forward (full := FirstOrder.Language.relSym_union)}`relSym_union` and
  {forward (full := FirstOrder.Language.relSym_iUnion)}`relSym_iUnion`.
* {forward}`FirstOrder.Language.nonempty_equiv_graphExpansion_iff`: two structures are isomorphic
  exactly when their graph expansions are.

## References

* The graph language, its expansion, the symbol maps and
  {forward (full := FirstOrder.Language.relSym)}`relSym` follow
  {forward (full := FirstOrder.Language.GraphRelation)}`GraphRelation`,
  {forward (full := FirstOrder.Language.graphLanguage)}`graphLanguage`,
  {forward (full := FirstOrder.Language.graphExpansion)}`graphExpansion`,
  {forward (full := FirstOrder.Language.baseRelSym)}`baseRelSym`,
  {forward (full := FirstOrder.Language.graphRelSym)}`graphRelSym` and
  {forward (full := FirstOrder.Language.relSym)}`relSym` of
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  [518a366c](https://github.com/cameronfreer/infinitary-logic/tree/518a366cba97b1ae8c4dc64a297a396939bc3e0b), in
  [InfinitaryLogic/Methods/Interpolation/GraphLanguage.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Methods/Interpolation/GraphLanguage.lean).
  Divergences from that source: the graph language lives in the universes of $`L` rather than in
  {forward_lean (ns := FirstOrder.Language.GraphRelation)}`Language.{0, 0}`, and the graph expansion
  is defined on carriers in any universe.
-/

public section

universe u v w w'

namespace FirstOrder

namespace Language

variable (L : Language.{u, v})

/-- The relation symbols of the graph language of {lean}`L`: every relation symbol of {lean}`L` is
kept at its arity ({forward (full := FirstOrder.Language.GraphRelation.base)}`base`), and every
$`k`-ary function symbol of {lean}`L` gives a $`(k + 1)`-ary relation symbol
({forward (full := FirstOrder.Language.GraphRelation.graph)}`graph`) for its graph. -/
inductive GraphRelation : ℕ → Type (max u v)
  /-- A relation symbol of {lean}`L`, kept at its arity. -/
  | base {n : ℕ} (R : L.Relations n) : GraphRelation n
  /-- The graph of a {lean}`k`-ary function symbol of {lean}`L`, a $`(k + 1)`-ary relation symbol
  whose last argument is the value. -/
  | graph {k : ℕ} (f : L.Functions k) : GraphRelation (k + 1)

/-- The *graph language* of {lean}`L`: no function symbols, and as relation symbols those of
{lean}`L` together with the graph of each function symbol of {lean}`L`. The definition is reducible,
so that a relation symbol of the graph language is built and taken apart as a {name}`GraphRelation`.
-/
abbrev graphLanguage : Language.{u, max u v} where
  Functions _ := PEmpty
  Relations := L.GraphRelation

instance isRelational_graphLanguage : L.graphLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

variable {L}

/-- The graph-language symbol of an arity-tagged relation symbol of {lean}`L`. -/
def baseRelSym (R : Σ n, L.Relations n) : Σ n, L.GraphRelation n :=
  ⟨R.1, .base R.2⟩

/-- The graph-language symbol of an arity-tagged function symbol of {lean}`L`: the graph relation,
of arity one more. -/
def graphRelSym (f : Σ n, L.Functions n) : Σ n, L.GraphRelation n :=
  ⟨f.1 + 1, .graph f.2⟩

@[simp]
theorem baseRelSym_mk {n : ℕ} (R : L.Relations n) :
    baseRelSym ⟨n, R⟩ = ⟨n, GraphRelation.base R⟩ := (rfl)

@[simp]
theorem graphRelSym_mk {n : ℕ} (f : L.Functions n) :
    graphRelSym ⟨n, f⟩ = ⟨n + 1, GraphRelation.graph f⟩ := (rfl)

theorem baseRelSym_injective : Function.Injective (baseRelSym (L := L)) := by
  rintro ⟨n, R⟩ ⟨n', R'⟩ h
  simp only [baseRelSym_mk, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

theorem graphRelSym_injective : Function.Injective (graphRelSym (L := L)) := by
  rintro ⟨n, f⟩ ⟨n', f'⟩ h
  simp only [graphRelSym_mk, Sigma.mk.injEq, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

theorem baseRelSym_ne_graphRelSym (R : Σ n, L.Relations n) (f : Σ n, L.Functions n) :
    baseRelSym R ≠ graphRelSym f := by
  obtain ⟨n, R⟩ := R
  obtain ⟨k, f⟩ := f
  intro h
  simp only [baseRelSym_mk, graphRelSym_mk, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h

/-- A graph-language symbol is the symbol of a relation symbol or of a function symbol of {lean}`L`.
-/
theorem baseRelSym_or_graphRelSym (S : Σ n, L.GraphRelation n) :
    (∃ R, baseRelSym R = S) ∨ ∃ f, graphRelSym f = S := by
  obtain ⟨_, R | f⟩ := S
  · exact Or.inl ⟨⟨_, R⟩, rfl⟩
  · exact Or.inr ⟨⟨_, f⟩, rfl⟩

/-- The graph language has countably many relation symbols when {lean}`L` has countably many symbols
of both sorts. -/
instance countable_relations_graphLanguage [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] : Countable (Σ n, L.graphLanguage.Relations n) := by
  have : Function.Surjective (Sum.elim (baseRelSym (L := L)) graphRelSym) := fun S => by
    obtain ⟨R, hR⟩ | ⟨f, hf⟩ := baseRelSym_or_graphRelSym S
    · exact ⟨Sum.inl R, hR⟩
    · exact ⟨Sum.inr f, hf⟩
  exact this.countable

/-- The graph language has countably many relation symbols of each arity when {lean}`L` has
countably many symbols of each sort and arity. -/
instance countable_relations_arity_graphLanguage [∀ n, Countable (L.Functions n)]
    [∀ n, Countable (L.Relations n)] (n : ℕ) : Countable (L.graphLanguage.Relations n) :=
  (sigma_mk_injective (i := n)).countable

/-! ### The symbols coming from sets of symbols of $`L` -/

/-- The relation symbols of the graph language coming from a set {lean}`F` of function symbols and a
set {lean}`R` of relation symbols of {lean}`L`: the base symbols of {lean}`R` and the graph symbols
of {lean}`F`. -/
def relSym (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)) :
    Set (Σ n, L.GraphRelation n) :=
  baseRelSym '' R ∪ graphRelSym '' F

theorem relSym_def (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)) :
    relSym F R = baseRelSym '' R ∪ graphRelSym '' F := (rfl)

@[simp]
theorem baseRelSym_mem_relSym {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}
    {r : Σ n, L.Relations n} : baseRelSym r ∈ relSym F R ↔ r ∈ R := by
  rw [relSym, Set.mem_union, baseRelSym_injective.mem_set_image, or_iff_left]
  rintro ⟨f, -, h⟩
  exact baseRelSym_ne_graphRelSym r f h.symm

@[simp]
theorem graphRelSym_mem_relSym {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}
    {f : Σ n, L.Functions n} : graphRelSym f ∈ relSym F R ↔ f ∈ F := by
  rw [relSym, Set.mem_union, graphRelSym_injective.mem_set_image, or_iff_right]
  rintro ⟨r, -, h⟩
  exact baseRelSym_ne_graphRelSym r f h

/-- {name}`baseRelSym_mem_relSym` for the raw pair, the simp normal form of
{lean}`baseRelSym ⟨n, r⟩`. -/
@[simp]
theorem mk_base_mem_relSym {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}
    {n : ℕ} {r : L.Relations n} :
    (⟨n, GraphRelation.base r⟩ : Σ n, L.GraphRelation n) ∈ relSym F R ↔ ⟨n, r⟩ ∈ R :=
  baseRelSym_mem_relSym (r := ⟨n, r⟩)

/-- {name}`graphRelSym_mem_relSym` for the raw pair, the simp normal form of
{lean}`graphRelSym ⟨n, f⟩`. -/
@[simp]
theorem mk_graph_mem_relSym {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}
    {n : ℕ} {f : L.Functions n} :
    (⟨n + 1, GraphRelation.graph f⟩ : Σ n, L.GraphRelation n) ∈ relSym F R ↔ ⟨n, f⟩ ∈ F :=
  graphRelSym_mem_relSym (f := ⟨n, f⟩)

/-- The relation symbols of {lean}`L` whose base symbol comes from {lean}`F` and {lean}`R` are those
of {lean}`R`. -/
@[simp]
theorem preimage_baseRelSym_relSym (F : Set (Σ n, L.Functions n))
    (R : Set (Σ n, L.Relations n)) : baseRelSym ⁻¹' relSym F R = R :=
  Set.ext fun _ => baseRelSym_mem_relSym

/-- The function symbols of {lean}`L` whose graph symbol comes from {lean}`F` and {lean}`R` are
those of {lean}`F`. -/
@[simp]
theorem preimage_graphRelSym_relSym (F : Set (Σ n, L.Functions n))
    (R : Set (Σ n, L.Relations n)) : graphRelSym ⁻¹' relSym F R = F :=
  Set.ext fun _ => graphRelSym_mem_relSym

@[simp]
theorem relSym_empty :
    relSym (∅ : Set (Σ n, L.Functions n)) (∅ : Set (Σ n, L.Relations n)) = ∅ := by
  simp [relSym]

theorem relSym_union (F₁ F₂ : Set (Σ n, L.Functions n)) (R₁ R₂ : Set (Σ n, L.Relations n)) :
    relSym (F₁ ∪ F₂) (R₁ ∪ R₂) = relSym F₁ R₁ ∪ relSym F₂ R₂ := by
  simp only [relSym, Set.image_union]
  exact Set.union_union_union_comm _ _ _ _

theorem relSym_iUnion {κ : Sort*} (F : κ → Set (Σ n, L.Functions n))
    (R : κ → Set (Σ n, L.Relations n)) :
    relSym (⋃ i, F i) (⋃ i, R i) = ⋃ i, relSym (F i) (R i) := by
  simp only [relSym, Set.image_iUnion]
  exact (Set.iUnion_union_distrib _ _).symm

/-- *The shared-vocabulary identity*: the graph-language symbols coming from two pairs of symbol
sets meet exactly in the symbols coming from the shared symbols. -/
theorem relSym_inter (F₁ F₂ : Set (Σ n, L.Functions n)) (R₁ R₂ : Set (Σ n, L.Relations n)) :
    relSym F₁ R₁ ∩ relSym F₂ R₂ = relSym (F₁ ∩ F₂) (R₁ ∩ R₂) := by
  ext S
  obtain ⟨R, rfl⟩ | ⟨f, rfl⟩ := baseRelSym_or_graphRelSym S <;> simp

/-! ### The graph expansion -/

variable (L) (M : Type w) [L.Structure M]

/-- The *graph expansion* of an {lean}`L`-structure: relation symbols of {lean}`L` keep their
interpretation, and the graph relation of $`f` holds of $`(x_0, \ldots, x_{k-1}, y)` exactly when
$`f(x_0, \ldots, x_{k-1}) = y`. The graph language has no function symbols to interpret. -/
@[instance_reducible]
def graphExpansion : L.graphLanguage.Structure M where
  funMap f := PEmpty.elim f
  RelMap
    | .base R, xs => Structure.RelMap R xs
    | .graph f, xs => Structure.funMap f (Fin.init xs) = xs (Fin.last _)

variable {L M}

@[simp]
theorem graphExpansion_relMap_base {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (graphExpansion L M).RelMap (GraphRelation.base R) xs ↔ Structure.RelMap R xs :=
  Iff.rfl

@[simp]
theorem graphExpansion_relMap_graph {k : ℕ} (f : L.Functions k) (xs : Fin (k + 1) → M) :
    (graphExpansion L M).RelMap (GraphRelation.graph f) xs ↔
      Structure.funMap f (Fin.init xs) = xs (Fin.last k) :=
  Iff.rfl

/-- Two structures are isomorphic exactly when their graph expansions are: an {lean}`L`-isomorphism
preserves the graph of every function symbol, and a bijection preserving these graphs commutes
with the function symbols. -/
theorem nonempty_equiv_graphExpansion_iff {N : Type w'} [L.Structure N] :
    letI := graphExpansion L M
    letI := graphExpansion L N
    Nonempty (M ≃[L.graphLanguage] N) ↔ Nonempty (M ≃[L] N) := by
  let := graphExpansion L M
  let := graphExpansion L N
  constructor
  · rintro ⟨e⟩
    refine ⟨{ toEquiv := e.toEquiv, map_fun' := ?_, map_rel' := ?_ }⟩
    · intro k f x
      have h := (e.map_rel (GraphRelation.graph f) (Fin.snoc x (Structure.funMap f x))).mpr
        (by simp)
      simp only [graphExpansion_relMap_graph, Fin.init_def, Function.comp_apply,
        Fin.snoc_castSucc, Fin.snoc_last] at h
      exact h.symm
    · intro k R x
      have h := e.map_rel (GraphRelation.base R) x
      rw [graphExpansion_relMap_base, graphExpansion_relMap_base] at h
      exact h
  · rintro ⟨e⟩
    refine ⟨{ toEquiv := e.toEquiv, map_fun' := fun f => PEmpty.elim f, map_rel' := ?_ }⟩
    intro k R x
    cases R with
    | base R =>
      rw [graphExpansion_relMap_base, graphExpansion_relMap_base]
      exact e.map_rel R x
    | graph f =>
      rw [graphExpansion_relMap_graph, graphExpansion_relMap_graph]
      have : Fin.init (e.toFun ∘ x) = e ∘ Fin.init x := rfl
      rw [this, ← e.map_fun]
      exact e.injective.eq_iff

end Language

end FirstOrder
