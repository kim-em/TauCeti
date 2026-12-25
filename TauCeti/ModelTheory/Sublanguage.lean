/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Basic
public import TauCeti.ModelTheory.LanguageMap
public import TauCeti.ModelTheory.Term.Symbols
import scripts.DocRoles

set_option doc.verso true

/-!
# Symbol sublanguages and structure expansions

For a set $`F` of function symbols and a set $`R` of relation symbols of a language $`L`, each
tagged by its arity, {forward_lean (ns := FirstOrder.Language.Term)}`symbSublang F R` is the
sublanguage of $`L` whose symbols are the members of $`F` and $`R`, and
{forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` is its inclusion into $`L`. The
inclusion is injective, the sublanguage has countably many symbols of each sort when $`F` and $`R`
are countable, and it is relational whenever $`L` is relational or $`F` is empty. Nested symbol sets
$`F_1 \subseteq F_2` and $`R_1 \subseteq R_2` induce an injective inclusion
{forward}`FirstOrder.Language.symbSublangInclusion` built from the inclusions $`hF` and $`hR`
commuting with the inclusions into $`L`.

Given a {forward_lean (ns := FirstOrder.Language.Term)}`(symbSublang F R)`-structure on $`M` and an
instance
{forward_lean (ns := FirstOrder.Language)}`Nonempty ((L : FirstOrder.Language).Structure M)`—which
holds automatically on every nonempty carrier
({name (full := FirstOrder.Language.nonempty_structure_of_nonempty)}`nonempty_structure_of_nonempty`)
and on arbitrary, possibly empty carriers when $`L` is relational
({name}`FirstOrder.Language.nonempty_structure_of_isRelational`)—
{forward}`FirstOrder.Language.expandSymbStructure` applied to $`F`, $`R` and $`M` expands it to an
$`L`-structure on $`M` by interpreting symbols outside $`F` using a chosen $`L`-structure on $`M`
and relation symbols outside $`R` as empty. The inclusion
{forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` is an expansion on
{forward}`FirstOrder.Language.expandSymbStructure` applied to $`F`, $`R` and $`M`, and taking the
reduct back along {forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` recovers the
given sublanguage structure.

A term of $`L` whose function symbols lie in $`F` restricts to the sublanguage
({forward (full := FirstOrder.Language.Term.restrictSymbols)}`Term.restrictSymbols`), translating
the restriction back along {forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R`
recovers the term, and on any expansion along
{forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` the restriction evaluates to
the same element as the term. If every symbol of $`F` and $`R` lies in the range of a language map
{forward_lean (ns := FirstOrder.Language)}`(g : L →ᴸ L')`, the inclusion factors through $`g`; no
injectivity of $`g` is needed, since a preimage is chosen for each symbol. The restriction of
infinitary formulas and the generated symbol sublanguages of formulas and sets of formulas live in
{module -checked}`TauCeti.ModelTheory.Infinitary.Sublanguage`.

## Main definitions

* {forward}`FirstOrder.Language.symbSublang`: the sublanguage with the given symbols.
* {forward}`FirstOrder.Language.symbSublangIncl`: its inclusion into $`L`, which is injective.
* {forward}`FirstOrder.Language.symbSublangInclusion`: the inclusion between nested symbol
  sublanguages.
* {forward}`FirstOrder.Language.expandSymbStructure`: expansion of a
  {forward_lean (ns := FirstOrder.Language.Term)}`(symbSublang F R)`-structure to an $`L`-structure
  under an instance
  {forward_lean (ns := FirstOrder.Language)}`Nonempty ((L : FirstOrder.Language).Structure M)`.
* {forward}`FirstOrder.Language.Term.restrictSymbols`: the restriction of a term to a sublanguage
  containing its function symbols.

## Main results

* {forward}`FirstOrder.Language.isExpansionOn_expandSymbStructure`:
  {forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` is an expansion on
  {forward}`FirstOrder.Language.expandSymbStructure` applied to $`F`, $`R` and $`M`.
* {forward}`FirstOrder.Language.reduct_expandSymbStructure`: the reduct of
  {forward}`FirstOrder.Language.expandSymbStructure` applied to $`F`, $`R` and $`M` along
  {forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` is the original
  {forward_lean (ns := FirstOrder.Language.Term)}`(symbSublang F R)`-structure.
* {forward}`FirstOrder.Language.Term.onTerm_restrictSymbols` and
  {forward}`FirstOrder.Language.Term.realize_restrictSymbols`:
  {forward_lean (ns := FirstOrder.Language.Term)}`symbSublangIncl F R` sends the restriction back to
  the term, preserving term evaluation in any expansion.
* {forward}`FirstOrder.Language.BoundedFormula.exists_finite_forall_mem_range_onBoundedFormula`: a
  first-order formula is the image of a formula of every symbol sublanguage containing some finite
  sets of symbols.
* {forward}`FirstOrder.Language.LHom.exists_comp_eq_symbSublangIncl`: the inclusion factors through
  any language map whose range contains the symbols.

## References

* {forward (full := FirstOrder.Language.symbSublang)}`symbSublang`,
  {forward (full := FirstOrder.Language.symbSublangIncl)}`symbSublangIncl`, their countability and
  the restriction of terms follow {forward (full := FirstOrder.Language.symbSublang)}`symbSublang`,
  {forward (full := FirstOrder.Language.symbSublangIncl)}`symbSublangIncl` and
  {forward (full := FirstOrder.Language.Term.restrictSymbols)}`Term.restrictSymbols` of
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  518a366cba97b1ae8c4dc64a297a396939bc3e0b, in
  [InfinitaryLogic/Methods/GeneratedSublanguage.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Methods/GeneratedSublanguage.lean).
  Divergences from that source: the sublanguage lives in the universes of $`L` rather than in
  {forward_lean (ns := FirstOrder.Language.Term)}`Language.{0, 0}`, and
  {forward (full := FirstOrder.Language.symbSublangInclusion)}`symbSublangInclusion` and the
  factorization through a language map are new.
* {forward (full := FirstOrder.Language.expandSymbStructure)}`expandSymbStructure` and
  {forward (full := FirstOrder.Language.isExpansionOn_expandSymbStructure)}`isExpansionOn_expandSymbStructure`
  play the role of
  [InfinitaryLogic/Methods/SymbSublangExpansion.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Methods/SymbSublangExpansion.lean)
  in [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  518a366cba97b1ae8c4dc64a297a396939bc3e0b and parallel Mathlib's
  {name}`FirstOrder.Language.LHom.defaultExpansion` and
  {name}`FirstOrder.Language.LHom.Injective.isExpansionOn_default` in
  {module}`Mathlib.ModelTheory.LanguageMap`. Divergences:
  {forward (full := FirstOrder.Language.expandSymbStructure)}`expandSymbStructure` works for
  {forward_lean (ns := FirstOrder.Language)}`(L : Language.{u, v})` and
  {forward_lean (ns := FirstOrder.Language)}`(M : Type w)` in arbitrary universes under an instance
  {forward_lean (ns := FirstOrder.Language)}`Nonempty ((L : FirstOrder.Language).Structure M)`
  (covering both nonempty carriers and relational languages on possibly empty carriers without
  {forward_lean}`Inhabited M` or decidability instances), interprets relation symbols outside $`R`
  as empty without choice, and satisfies the exact round-trip
  {forward (full := FirstOrder.Language.reduct_expandSymbStructure)}`reduct_expandSymbStructure`.
-/

public section

universe u v u' v' uα w

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}

/-- The *symbol sublanguage* of {lean}`L` whose function and relation symbols of each arity are the
members of {lean}`F` and {lean}`R`. The definition is reducible: a symbol of the sublanguage is a
symbol of {lean}`L` together with a proof of membership, and is built and taken apart as such. -/
abbrev symbSublang (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n)) :
    Language.{u, v} where
  Functions n := {f : L.Functions n // ⟨n, f⟩ ∈ F}
  Relations n := {r : L.Relations n // ⟨n, r⟩ ∈ R}

variable {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}

variable (F R) in
/-- The inclusion of a symbol sublanguage into {lean}`L`. -/
def symbSublangIncl : symbSublang F R →ᴸ L where
  onFunction _ f := f.val
  onRelation _ r := r.val

/-- The inclusion sends a function symbol of the sublanguage to the underlying symbol of {lean}`L`.
-/
@[simp]
theorem symbSublangIncl_onFunction {n : ℕ} (f : (symbSublang F R).Functions n) :
    (symbSublangIncl F R).onFunction f = f.val :=
  (rfl)

/-- The inclusion sends a relation symbol of the sublanguage to the underlying symbol of {lean}`L`.
-/
@[simp]
theorem symbSublangIncl_onRelation {n : ℕ} (r : (symbSublang F R).Relations n) :
    (symbSublangIncl F R).onRelation r = r.val :=
  (rfl)

variable (F R) in
/-- The inclusion of a symbol sublanguage is injective. -/
theorem symbSublangIncl_injective : (symbSublangIncl F R).Injective :=
  ⟨fun h => Subtype.val_injective h, fun h => Subtype.val_injective h⟩

/-- A symbol sublanguage with countably many function symbols has countably many function
symbols, counted over all arities. -/
instance countable_functions_symbSublang [Countable F] :
    Countable (Σ n, (symbSublang F R).Functions n) :=
  Function.Injective.countable (f := fun s : Σ n, (symbSublang F R).Functions n =>
      (⟨⟨s.1, s.2.val⟩, s.2.property⟩ : F)) <| by
    rintro ⟨n, f, hf⟩ ⟨m, f', hf'⟩ h
    cases congrArg Subtype.val h
    rfl

/-- A symbol sublanguage with countably many relation symbols has countably many relation
symbols, counted over all arities. -/
instance countable_relations_symbSublang [Countable R] :
    Countable (Σ n, (symbSublang F R).Relations n) :=
  Function.Injective.countable (f := fun s : Σ n, (symbSublang F R).Relations n =>
      (⟨⟨s.1, s.2.val⟩, s.2.property⟩ : R)) <| by
    rintro ⟨n, r, hr⟩ ⟨m, r', hr'⟩ h
    cases congrArg Subtype.val h
    rfl

/-- A symbol sublanguage with countably many relation symbols has countably many relation
symbols of each arity. -/
instance countable_relations_arity_symbSublang [Countable R] (n : ℕ) :
    Countable ((symbSublang F R).Relations n) :=
  (sigma_mk_injective (i := n)).countable

/-- Any symbol sublanguage of a relational language is relational. -/
instance isRelational_symbSublang [L.IsRelational] : (symbSublang F R).IsRelational :=
  fun _ => ⟨fun f => isEmptyElim f.val⟩

/-- A symbol sublanguage with an empty set of function symbols is relational. -/
instance isRelational_symbSublang_of_isEmpty [IsEmpty F] : (symbSublang F R).IsRelational :=
  fun n => ⟨fun f => isEmptyElim (⟨⟨n, f.val⟩, f.property⟩ : F)⟩

/-! ### Inclusions between symbol sublanguages -/

section Inclusion

variable {F₁ F₂ F₃ : Set (Σ n, L.Functions n)} {R₁ R₂ R₃ : Set (Σ n, L.Relations n)}

/-- The inclusion of a smaller symbol sublanguage into a larger one. -/
def symbSublangInclusion (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) :
    symbSublang F₁ R₁ →ᴸ symbSublang F₂ R₂ where
  onFunction _ f := ⟨f.val, hF f.property⟩
  onRelation _ r := ⟨r.val, hR r.property⟩

/-- {name}`symbSublangInclusion` sends a function symbol to the same symbol of {lean}`L` with
widened membership. -/
@[simp]
theorem symbSublangInclusion_onFunction (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) {n : ℕ}
    (f : (symbSublang F₁ R₁).Functions n) :
    (symbSublangInclusion hF hR).onFunction f = ⟨f.val, hF f.property⟩ :=
  (rfl)

/-- {name}`symbSublangInclusion` sends a relation symbol to the same symbol of {lean}`L` with
widened membership. -/
@[simp]
theorem symbSublangInclusion_onRelation (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) {n : ℕ}
    (r : (symbSublang F₁ R₁).Relations n) :
    (symbSublangInclusion hF hR).onRelation r = ⟨r.val, hR r.property⟩ :=
  (rfl)

/-- The inclusion between nested symbol sublanguages is injective. -/
theorem symbSublangInclusion_injective (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) :
    (symbSublangInclusion hF hR).Injective :=
  ⟨fun h => Subtype.ext (Subtype.mk.inj h), fun h => Subtype.ext (Subtype.mk.inj h)⟩

/-- Composing the outer inclusion into {lean}`L` with {name}`symbSublangInclusion` gives the inner
inclusion. -/
@[simp]
theorem symbSublangIncl_comp_symbSublangInclusion (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) :
    (symbSublangIncl F₂ R₂).comp (symbSublangInclusion hF hR) = symbSublangIncl F₁ R₁ :=
  LHom.funext (funext fun _ => rfl) (funext fun _ => rfl)

/-- Along reflexive subset proofs, {name}`symbSublangInclusion` is the identity language map. -/
@[simp]
theorem symbSublangInclusion_refl (hF : F ⊆ F) (hR : R ⊆ R) :
    symbSublangInclusion hF hR = LHom.id (symbSublang F R) :=
  LHom.funext (funext fun _ => rfl) (funext fun _ => rfl)

/-- Inclusions between symbol sublanguages compose to the transitive inclusion. -/
@[simp]
theorem symbSublangInclusion_comp (hF₂ : F₂ ⊆ F₃) (hR₂ : R₂ ⊆ R₃) (hF₁ : F₁ ⊆ F₂) (hR₁ : R₁ ⊆ R₂) :
    (symbSublangInclusion hF₂ hR₂).comp (symbSublangInclusion hF₁ hR₁) =
      symbSublangInclusion (hF₁.trans hF₂) (hR₁.trans hR₂) :=
  LHom.funext (funext fun _ => rfl) (funext fun _ => rfl)

end Inclusion

/-! ### Expanding structures from symbol sublanguages -/

section Expand

variable (F R) (M : Type w) [Nonempty (L.Structure M)] [(symbSublang F R).Structure M]

/-- *Expanding a symbol-sublanguage structure to {lean}`L`.* Given a
{lean}`(symbSublang F R)`-structure on {lean}`M` and a witness that {lean}`M` carries at least one
{lean}`L`-structure (automatic on any nonempty carrier via {name}`nonempty_structure_of_nonempty`,
and on arbitrary—possibly empty—carriers when {lean}`L` is relational via
{name}`nonempty_structure_of_isRelational`), {lean}`expandSymbStructure F R M` interprets function
and relation symbols in {lean}`F` and {lean}`R` as the sublanguage structure does, interprets
function symbols outside {lean}`F` using a chosen {lean}`L`-structure on {lean}`M`, and interprets
relation symbols outside {lean}`R` as empty. -/
@[instance_reducible]
noncomputable def expandSymbStructure : L.Structure M where
  funMap {n} f xs :=
    open Classical in
    if hf : ⟨n, f⟩ ∈ F then
      Structure.funMap (L := symbSublang F R) ⟨f, hf⟩ xs
    else
      (Classical.arbitrary (L.Structure M)).funMap f xs
  RelMap {n} r xs := ∃ hr : ⟨n, r⟩ ∈ R, Structure.RelMap (L := symbSublang F R) ⟨r, hr⟩ xs

variable {F R M}

/-- {name}`expandSymbStructure` interprets each function symbol in {lean}`F` as the sublanguage
structure does. -/
@[simp]
theorem expandSymbStructure_funMap_of_mem {n : ℕ} {f : L.Functions n} (hf : ⟨n, f⟩ ∈ F)
    (xs : Fin n → M) :
    (expandSymbStructure F R M).funMap f xs =
      Structure.funMap (L := symbSublang F R) ⟨f, hf⟩ xs :=
  dite_eq_left hf

/-- In {name}`expandSymbStructure`, a relation symbol holds of a tuple iff it lies in {lean}`R` and
holds in the sublanguage structure. -/
@[simp]
theorem expandSymbStructure_relMap_iff {n : ℕ} (r : L.Relations n) (xs : Fin n → M) :
    (expandSymbStructure F R M).RelMap r xs ↔
      ∃ hr : ⟨n, r⟩ ∈ R, Structure.RelMap (L := symbSublang F R) ⟨r, hr⟩ xs :=
  Iff.rfl

/-- {name}`expandSymbStructure` interprets each relation symbol in {lean}`R` as the sublanguage
structure does. -/
theorem expandSymbStructure_relMap_of_mem {n : ℕ} {r : L.Relations n} (hr : ⟨n, r⟩ ∈ R)
    (xs : Fin n → M) :
    (expandSymbStructure F R M).RelMap r xs ↔
      Structure.RelMap (L := symbSublang F R) ⟨r, hr⟩ xs := by
  simp [hr]

/-- {name}`expandSymbStructure` interprets every relation symbol outside {lean}`R` as empty. -/
theorem not_expandSymbStructure_relMap_of_notMem {n : ℕ} {r : L.Relations n} (hr : ⟨n, r⟩ ∉ R)
    (xs : Fin n → M) :
    ¬ (expandSymbStructure F R M).RelMap r xs := by
  simp [hr]

variable (F R M)

/-- The inclusion {lean}`symbSublangIncl F R` is an expansion on {lean}`expandSymbStructure F R M`.
-/
instance isExpansionOn_expandSymbStructure :
    @LHom.IsExpansionOn (symbSublang F R) L (symbSublangIncl F R) M _
      (expandSymbStructure F R M) :=
  @LHom.IsExpansionOn.mk (symbSublang F R) L (symbSublangIncl F R) M _
    (expandSymbStructure F R M)
    (fun f xs => expandSymbStructure_funMap_of_mem f.property xs)
    (fun r xs => propext (expandSymbStructure_relMap_of_mem r.property xs))

/-- Restricting {lean}`expandSymbStructure F R M` back along {lean}`symbSublangIncl F R` recovers
the original {lean}`(symbSublang F R)`-structure. -/
@[simp]
theorem reduct_expandSymbStructure :
    @LHom.reduct (symbSublang F R) L (symbSublangIncl F R) M (expandSymbStructure F R M) =
      ‹(symbSublang F R).Structure M› :=
  letI := expandSymbStructure F R M
  (symbSublangIncl F R).reduct_eq_of_isExpansionOn M

end Expand

/-! ### Restricting terms to symbol sublanguages -/

namespace Term

variable {α : Type uα}

/-- The restriction of a term to a symbol sublanguage containing its function symbols. -/
def restrictSymbols : ∀ t : L.Term α, t.functionsIn ⊆ F → (symbSublang F R).Term α
  | var a, _ => var a
  | func f ts, h =>
      func ⟨f, Set.singleton_subset_iff.1
          (Set.union_subset_iff.1 ((functionsIn_func f ts).symm.subset.trans h)).1⟩ fun i =>
        restrictSymbols (ts i) (Set.iUnion_subset_iff.1
          (Set.union_subset_iff.1 ((functionsIn_func f ts).symm.subset.trans h)).2 i)

/-- Restricting a variable gives the same variable. -/
@[simp]
theorem restrictSymbols_var (a : α) (h : (var a : L.Term α).functionsIn ⊆ F) :
    ((var a).restrictSymbols h : (symbSublang F R).Term α) = var a :=
  (rfl)

/-- Restricting an application restricts the function symbol and every argument. -/
@[simp]
theorem restrictSymbols_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (h : (func f ts).functionsIn ⊆ F) :
    ((func f ts).restrictSymbols h : (symbSublang F R).Term α) =
      func (⟨f, Set.singleton_subset_iff.1
          (Set.union_subset_iff.1 ((functionsIn_func f ts).symm.subset.trans h)).1⟩ :
          (symbSublang F R).Functions n) fun i =>
        (ts i).restrictSymbols (Set.iUnion_subset_iff.1
          (Set.union_subset_iff.1 ((functionsIn_func f ts).symm.subset.trans h)).2 i) :=
  (rfl)

/-- The inclusion sends the restriction of a term back to the term. -/
@[simp]
theorem onTerm_restrictSymbols (t : L.Term α) (h : t.functionsIn ⊆ F) :
    (symbSublangIncl F R).onTerm (t.restrictSymbols h) = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp [LHom.onTerm, ih]

/-- Restricting an included term recovers the original term. -/
@[simp]
theorem restrictSymbols_onTerm (t : (symbSublang F R).Term α)
    (h : ((symbSublangIncl F R).onTerm t).functionsIn ⊆ F) :
    ((symbSublangIncl F R).onTerm t).restrictSymbols (R := R) h = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp [LHom.onTerm, ih]

/-- Translating a restricted term along {name}`symbSublangInclusion` widens its symbol-set bounds.
-/
@[simp]
theorem onTerm_symbSublangInclusion_restrictSymbols {F₁ F₂ : Set (Σ n, L.Functions n)}
    {R₁ R₂ : Set (Σ n, L.Relations n)} (hF : F₁ ⊆ F₂) (hR : R₁ ⊆ R₂) (t : L.Term α)
    (ht : t.functionsIn ⊆ F₁) :
    (symbSublangInclusion hF hR).onTerm (t.restrictSymbols ht) =
      t.restrictSymbols (ht.trans hF) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [LHom.onTerm, ih]

/-- A symbol of {lean}`symbSublang F R` occurs in {lean}`t.restrictSymbols h` iff its underlying
symbol of {lean}`L` occurs in {lean}`t`. -/
@[simp]
theorem mem_functionsIn_restrictSymbols (t : L.Term α) (h : t.functionsIn ⊆ F)
    {s : Σ n, (symbSublang F R).Functions n} :
    s ∈ (t.restrictSymbols h).functionsIn ↔
      (⟨s.1, s.2.val⟩ : Σ n, L.Functions n) ∈ t.functionsIn := by
  conv_rhs => rw [← t.onTerm_restrictSymbols (R := R) h, functionsIn_onTerm]
  exact (Function.injective_id.sigma_map fun _ =>
    (symbSublangIncl_injective F R).onFunction).mem_set_image.symm

/-- On a carrier where the {lean}`L`-structure expands the {lean}`(symbSublang F R)`-structure along
{lean}`symbSublangIncl F R`, the restriction of a term evaluates to the same element as the term. -/
@[simp]
theorem realize_restrictSymbols {M : Type w} [L.Structure M] [(symbSublang F R).Structure M]
    [(symbSublangIncl F R).IsExpansionOn M] (t : L.Term α) (h : t.functionsIn ⊆ F) (v : α → M) :
    (t.restrictSymbols (R := R) h).realize v = t.realize v := by
  rw [← LHom.realize_onTerm (symbSublangIncl F R), onTerm_restrictSymbols]

/-- Evaluating a term whose function symbols lie in {lean}`F` inside
{lean}`expandSymbStructure F R M` agrees with evaluating its restriction in the
{lean}`(symbSublang F R)`-structure. -/
theorem realize_expandSymbStructure {M : Type w} [Nonempty (L.Structure M)]
    [(symbSublang F R).Structure M] (t : L.Term α) (h : t.functionsIn ⊆ F) (v : α → M) :
    @realize L M (expandSymbStructure F R M) α v t = (t.restrictSymbols (R := R) h).realize v := by
  let := expandSymbStructure F R M
  exact (t.realize_restrictSymbols (R := R) h v).symm

/-- Two {lean}`L`-structures on {lean}`M` that both expand a common
{lean}`(symbSublang F R)`-structure along {lean}`symbSublangIncl F R` agree on every term whose
occurring function symbols lie in {lean}`F`. -/
theorem realize_congr_of_isExpansionOn_symbSublangIncl {M : Type w}
    [S₀ : (symbSublang F R).Structure M] (S₁ S₂ : L.Structure M)
    [@LHom.IsExpansionOn (symbSublang F R) L (symbSublangIncl F R) M S₀ S₁]
    [@LHom.IsExpansionOn (symbSublang F R) L (symbSublangIncl F R) M S₀ S₂]
    (t : L.Term α) (h : t.functionsIn ⊆ F) (v : α → M) :
    @realize L M S₁ α v t = @realize L M S₂ α v t :=
  (@realize_restrictSymbols L F R α M S₁ S₀ _ t h v).symm.trans
    (@realize_restrictSymbols L F R α M S₂ S₀ _ t h v)

/-- Restricting an {lean}`L`-structure on {lean}`M` to {lean}`symbSublang F R` and re-expanding via
{forward}`FirstOrder.Language.expandSymbStructure` applied to $`F`, $`R` and $`M` preserves the
value of every term whose occurring function symbols lie in {lean}`F`. -/
theorem realize_expandSymbStructure_reduct {M : Type w} [S : L.Structure M]
    (t : L.Term α) (h : t.functionsIn ⊆ F) (v : α → M) :
    @realize L M (@expandSymbStructure L F R M ⟨S⟩ ((symbSublangIncl F R).reduct M)) α v t =
      t.realize v := by
  have : Nonempty (L.Structure M) := ⟨S⟩
  let : (symbSublang F R).Structure M := (symbSublangIncl F R).reduct M
  exact t.realize_congr_of_isExpansionOn_symbSublangIncl (R := R) (expandSymbStructure F R M) S h v

end Term

/-! ### First-order formulas in symbol sublanguages -/

namespace BoundedFormula

variable {α : Type uα}

/-- A first-order formula mentions only finitely many symbols: there are finite sets $`F_0` of
function symbols and $`R_0` of relation symbols such that the formula is the image of a formula of
every symbol sublanguage containing them. -/
theorem exists_finite_forall_mem_range_onBoundedFormula {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ F₀ : Set (Σ k, L.Functions k), F₀.Finite ∧ ∃ R₀ : Set (Σ k, L.Relations k), R₀.Finite ∧
      ∀ F R, F₀ ⊆ F → R₀ ⊆ R → φ ∈ Set.range
        ((symbSublangIncl F R).onBoundedFormula : (symbSublang F R).BoundedFormula α n → _) := by
  induction φ with
  | falsum => exact ⟨∅, Set.finite_empty, ∅, Set.finite_empty, fun _ _ _ _ => ⟨falsum, rfl⟩⟩
  | equal t₁ t₂ =>
    refine ⟨t₁.functionsIn ∪ t₂.functionsIn, t₁.functionsIn_finite.union t₂.functionsIn_finite,
      ∅, Set.finite_empty, fun F R hF _ => ⟨equal (t₁.restrictSymbols
        (Set.subset_union_left.trans hF)) (t₂.restrictSymbols (Set.subset_union_right.trans hF)),
        ?_⟩⟩
    simp [LHom.onBoundedFormula, Term.bdEqual]
  | rel r ts =>
    refine ⟨⋃ i, (ts i).functionsIn, Set.finite_iUnion fun i => (ts i).functionsIn_finite,
      {⟨_, r⟩}, Set.finite_singleton _, fun F R hF hR => ⟨rel ⟨r, hR rfl⟩ fun i =>
        (ts i).restrictSymbols ((Set.subset_iUnion _ i).trans hF), ?_⟩⟩
    simp [LHom.onBoundedFormula, Relations.boundedFormula, Function.comp_def]
  | imp φ ψ ihφ ihψ =>
    obtain ⟨F₁, hF₁, R₁, hR₁, h₁⟩ := ihφ
    obtain ⟨F₂, hF₂, R₂, hR₂, h₂⟩ := ihψ
    refine ⟨F₁ ∪ F₂, hF₁.union hF₂, R₁ ∪ R₂, hR₁.union hR₂, fun F R hF hR => ?_⟩
    obtain ⟨φ₀, rfl⟩ := h₁ F R (Set.subset_union_left.trans hF) (Set.subset_union_left.trans hR)
    obtain ⟨ψ₀, rfl⟩ := h₂ F R (Set.subset_union_right.trans hF) (Set.subset_union_right.trans hR)
    exact ⟨φ₀.imp ψ₀, rfl⟩
  | all φ ih =>
    obtain ⟨F₀, hF₀, R₀, hR₀, h⟩ := ih
    refine ⟨F₀, hF₀, R₀, hR₀, fun F R hF hR => ?_⟩
    obtain ⟨φ₀, rfl⟩ := h F R hF hR
    exact ⟨φ₀.all, rfl⟩

end BoundedFormula

namespace LHom

variable {L' : Language.{u', v'}}

/-- If every symbol of {lean}`F` and {lean}`R` is the image of a symbol under {lean}`g`, the
inclusion of the symbol sublanguage factors through {lean}`g`. -/
theorem exists_comp_eq_symbSublangIncl (g : L →ᴸ L') {F : Set (Σ n, L'.Functions n)}
    {R : Set (Σ n, L'.Relations n)}
    (hF : F ⊆
      Set.range fun s : Σ n, L.Functions n => (⟨s.1, g.onFunction s.2⟩ : Σ k, L'.Functions k))
    (hR : R ⊆
      Set.range fun s : Σ n, L.Relations n => (⟨s.1, g.onRelation s.2⟩ : Σ k, L'.Relations k)) :
    ∃ h : symbSublang F R →ᴸ L, g.comp h = symbSublangIncl F R := by
  have hF' : ∀ n (f : (symbSublang F R).Functions n), ∃ f₀ : L.Functions n,
      g.onFunction f₀ = f.val := by
    rintro n ⟨f, hf⟩
    obtain ⟨⟨k, f₀⟩, hk⟩ := hF hf
    cases hk
    exact ⟨f₀, rfl⟩
  have hR' : ∀ n (r : (symbSublang F R).Relations n), ∃ r₀ : L.Relations n,
      g.onRelation r₀ = r.val := by
    rintro n ⟨r, hr⟩
    obtain ⟨⟨k, r₀⟩, hk⟩ := hR hr
    cases hk
    exact ⟨r₀, rfl⟩
  choose fF hfF using hF'
  choose fR hfR using hR'
  exact ⟨⟨fun _ => fF _, fun _ => fR _⟩,
    LHom.funext (funext fun n => funext (hfF n)) (funext fun n => funext (hfR n))⟩

end LHom

end Language

end FirstOrder
