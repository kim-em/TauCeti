/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The fat wedge of a power of a pointed space

For a pointed space $`(X, x_0)`, the *fat wedge* of $`X^n` is the set of words of length $`n` some
letter of which is the basepoint ({forward}`TauCeti.fatWedge`). The quotient of $`X^n` by the fat
wedge is the $`n`-fold smash power of $`(X, x_0)`, formed as the pointed quotient of the pair
$`(X^n, \text{fat wedge})` ({forward}`TauCeti.fatWedgePair`). Exactly the fat wedge is collapsed to
the basepoint ({forward}`TauCeti.fatWedgePair_ordinaryPairQuotientπ_eq_basepoint_iff`), and a based
continuous map $`f : X \to Y` induces a map of pairs ({forward}`TauCeti.fatWedgePairMap`), hence the
$`n`-fold smash power of $`f` on the quotients. For $`n = 2` the image of $`(x, y)` in the smash
square is the smash $`x \land y` of two points ({forward}`TauCeti.smashMk`).

## Main definitions

* {forward}`TauCeti.fatWedge`: the words of length $`n` with a letter equal to the basepoint.
* {forward}`TauCeti.fatWedgePair`: the pair $`(X^n, \text{fat wedge})`.
* {forward}`TauCeti.fatWedgePairMap`: the map of pairs
  $`(X^n, \text{fat wedge}) \to (Y^n, \text{fat wedge})` induced by a based continuous map
  $`X \to Y`.
* {forward}`TauCeti.smashMk`: the smash $`x \land y` of two points, in the smash square
  $`X \land X`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

variable {X : Type u} {x₀ : X}

variable (X x₀) in
/-- The *fat wedge* of $`X^n`: the words of length {lean}`n` some letter of which is the basepoint.
The quotient of $`X^n` by the fat wedge is the {lean}`n`-fold smash power of $`(X, x_0)`. -/
def fatWedge (n : ℕ) : Set (Fin n → X) :=
  {v | ∃ i, v i = x₀}

@[simp]
theorem mem_fatWedge_iff {n : ℕ} {v : Fin n → X} : v ∈ fatWedge X x₀ n ↔ ∃ i, v i = x₀ :=
  Iff.rfl

theorem notMem_fatWedge_iff {n : ℕ} {v : Fin n → X} : v ∉ fatWedge X x₀ n ↔ ∀ i, v i ≠ x₀ := by
  simp

variable [TopologicalSpace X]

variable (X x₀) in
/-- The pair $`(X^n, \text{fat wedge})`. Its pointed quotient is the {lean}`n`-fold smash power of
$`(X, x_0)`. -/
abbrev fatWedgePair (n : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (Fin n → X)) (fatWedge X x₀ n)

instance (n : ℕ) : Nonempty (fatWedgePair X x₀ (n + 1)).snd :=
  ⟨⟨fun _ => x₀, 0, rfl⟩⟩

/-- A word lies in the fat wedge of the pair $`(X^n, \text{fat wedge})` exactly when one of its
letters is the basepoint. -/
theorem mem_range_fatWedgePair_map_iff {n : ℕ} {v : Fin n → X} :
    v ∈ Set.range (fatWedgePair X x₀ n).map ↔ ∃ i, v i = x₀ := by
  -- The ambient space of the pair is `TopCat.of (Fin n → X)`, whose carrier is `Fin n → X`.
  rw [TopPair.range_ofSubset_map]
  exact mem_fatWedge_iff

/-- A word is collapsed to the basepoint of the {lean}`n`-fold smash power exactly when one of its
letters is the basepoint. -/
theorem fatWedgePair_ordinaryPairQuotientπ_eq_basepoint_iff {n : ℕ} {v : Fin n → X} :
    (fatWedgePair X x₀ n).ordinaryPairQuotientπ v =
        (fatWedgePair X x₀ n).ordinaryPairQuotientBasepoint ↔ ∃ i, v i = x₀ :=
  (TopPair.ordinaryPairQuotientπ_eq_basepoint_iff (fatWedgePair X x₀ n) v).trans
    mem_range_fatWedgePair_map_iff

variable (x₀) in
/-- The *smash* $`x \land y` of two points of {lean}`X`: the image of $`(x, y)` in the smash square
$`X \land X = X^2 / \text{fat wedge}`. It is the basepoint exactly when {lean}`x` or {lean}`y` is
({forward}`TauCeti.smashMk_eq_basepoint_iff`). -/
def smashMk (x y : X) : (fatWedgePair X x₀ 2).ordinaryPairQuotient :=
  (fatWedgePair X x₀ 2).ordinaryPairQuotientπ ![x, y]

theorem smashMk_def (x y : X) :
    smashMk x₀ x y = (fatWedgePair X x₀ 2).ordinaryPairQuotientπ ![x, y] :=
  (rfl)

@[simp]
theorem smashMk_eq_basepoint_iff {x y : X} :
    smashMk x₀ x y = (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint ↔ x = x₀ ∨ y = x₀ := by
  rw [smashMk_def]
  simp [Fin.exists_fin_two]

/-- Every point of the smash square is a smash $`x \land y` of two points. -/
theorem smashMk_surjective : Function.Surjective fun p : X × X => smashMk x₀ p.1 p.2 := by
  intro z
  obtain ⟨v : Fin 2 → X, rfl⟩ :=
    (fatWedgePair X x₀ 2).isQuotientMap_ordinaryPairQuotientπ.surjective z
  refine ⟨(v 0, v 1), (smashMk_def _ _).trans (congrArg _ ?_)⟩
  ext i
  fin_cases i <;> simp

/-- Two smashes are equal exactly when they are the same pair of points or both are the
basepoint. -/
theorem smashMk_eq_smashMk_iff {x y x' y' : X} :
    smashMk x₀ x y = smashMk x₀ x' y' ↔
      x = x' ∧ y = y' ∨ (x = x₀ ∨ y = x₀) ∧ (x' = x₀ ∨ y' = x₀) := by
  rw [smashMk_def, smashMk_def]
  -- The words are compared in the carrier of the pair, so the word equality is restated in
  -- `Fin 2 → X`, where the `Matrix.vecCons` simp lemmas apply.
  refine ((fatWedgePair X x₀ 2).ordinaryPairQuotientπ_eq_iff ![x, y] ![x', y']).trans <|
    (or_congr (by simp : (![x, y] : Fin 2 → X) = ![x', y'] ↔ x = x' ∧ y = y')
      (and_congr mem_range_fatWedgePair_map_iff mem_range_fatWedgePair_map_iff)).trans ?_
  simp [Fin.exists_fin_two]

@[simp]
theorem smashMk_basepoint_left (y : X) :
    smashMk x₀ x₀ y = (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint :=
  smashMk_eq_basepoint_iff.2 (Or.inl rfl)

@[simp]
theorem smashMk_basepoint_right (x : X) :
    smashMk x₀ x x₀ = (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint :=
  smashMk_eq_basepoint_iff.2 (Or.inr rfl)

@[fun_prop]
theorem continuous_smashMk {Z : Type*} [TopologicalSpace Z] {f g : Z → X} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => smashMk x₀ (f z) (g z) :=
  (fatWedgePair X x₀ 2).ordinaryPairQuotientπ.hom.continuous.comp (by fun_prop)

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

/-- The map of pairs $`(X^n, \text{fat wedge}) \to (Y^n, \text{fat wedge})` applying a based
continuous map $`f : X \to Y` to each letter. On the pointed quotients it induces the {lean}`n`-fold
smash power of {lean}`f`. -/
def fatWedgePairMap (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    fatWedgePair X x₀ n ⟶ fatWedgePair Y y₀ n :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun v => f ∘ v, by fun_prop⟩) fun v hv => by
    obtain ⟨i, hi⟩ := mem_fatWedge_iff.1 hv
    exact ⟨i, by simp [hi, hf]⟩

@[simp]
theorem fatWedgePairMap_fst_apply (f : C(X, Y)) (hf : f x₀ = y₀) {n : ℕ} (v : Fin n → X) :
    TopPair.Hom.fst (fatWedgePairMap f hf n) v = f ∘ v := by
  unfold fatWedgePairMap
  exact TopPair.ofSubsetMap_fst_apply _ _ _

@[simp]
theorem fatWedgePairMap_id (n : ℕ) :
    fatWedgePairMap (ContinuousMap.id X) (x₀ := x₀) rfl n = 𝟙 (fatWedgePair X x₀ n) :=
  TopPair.ofSubsetMap_id _

/-- The smash square of a based map sends $`x \land y` to $`f x \land f y`. -/
@[simp]
theorem ordinaryPairQuotientMap_fatWedgePairMap_smashMk (f : C(X, Y)) (hf : f x₀ = y₀) (x y : X) :
    TopPair.ordinaryPairQuotientMap (fatWedgePairMap f hf 2) (smashMk x₀ x y) =
      smashMk y₀ (f x) (f y) := by
  rw [smashMk_def, smashMk_def]
  refine (TopPair.ordinaryPairQuotientπ_naturality_apply (fatWedgePairMap f hf 2) ![x, y]).trans
    (congrArg _ ((fatWedgePairMap_fst_apply f hf ![x, y]).trans ?_))
  funext i
  fin_cases i <;> simp

theorem fatWedgePairMap_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀)
    (n : ℕ) :
    fatWedgePairMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) n =
      fatWedgePairMap f hf n ≫ fatWedgePairMap g hg n := by
  unfold fatWedgePairMap
  exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := TopCat.ofHom ⟨fun v => f ∘ v, _⟩)
    (g' := TopCat.ofHom ⟨fun v => g ∘ v, _⟩) _ _ _ rfl).symm

end TauCeti
