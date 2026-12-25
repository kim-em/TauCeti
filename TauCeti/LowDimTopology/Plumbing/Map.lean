/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.LowDimTopology.Plumbing.Weight.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relabelling the vertices of a plumbing graph

An equivalence $`e : V \simeq W` carries a plumbing graph $`P` on $`V` to the plumbing graph
{forward_lean (ns := TauCeti.PlumbingGraph)}`map e P` on $`W`, whose vertex $`e(v)` has the framing
of $`v` and whose adjacencies are those of $`P`. The lattices $`V \to \mathbb{Z}` and
$`W \to \mathbb{Z}` are identified by $`x \mapsto x \circ e^{-1}`, which carries the intersection
form, the characteristic covectors and the characteristic weight of $`P` to those of
{forward_lean (ns := TauCeti.PlumbingGraph)}`map e P`. So the weight data of $`P` and
{forward_lean (ns := TauCeti.PlumbingGraph)}`map e P` correspond under the relabelling, and the
oriented lattice complexes of $`P` and {forward_lean (ns := TauCeti.PlumbingGraph)}`map e P`, which
depend on a linear order of the vertices, correspond up to the orientation isomorphism (see
{module -checked}`TauCeti.LowDimTopology.Plumbing.Signed.Genus.Relabel`). A change of the order of
the vertices is the relabelling of a plumbing graph along an equivalence of linearly ordered vertex
sets.

## Main definitions

* {forward}`TauCeti.PlumbingGraph.map`: the relabelling of a plumbing graph along an equivalence.
* {forward}`TauCeti.PlumbingGraph.mapCharacteristic`: the relabelling of a characteristic covector.

## Main results

* {forward}`TauCeti.PlumbingGraph.intersectionForm_map`: relabelling preserves the intersection
  form.
* {forward}`TauCeti.PlumbingGraph.isCharacteristicVector_map_iff`: relabelling preserves
  characteristic covectors.
* {forward}`TauCeti.PlumbingGraph.characteristicWeight_map`: relabelling preserves the
  characteristic weight.
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V W : Type*}

/-- The *relabelling* of a plumbing graph along an equivalence $`e : V \simeq W`: the vertex $`e(v)`
carries the framing of $`v`, and $`e(v)` and $`e(v')` are adjacent exactly when $`v` and $`v'` are.
-/
def map (e : V ≃ W) (P : PlumbingGraph V) : PlumbingGraph W where
  -- `Equiv.simpleGraph e` is `SimpleGraph.comap e.symm` by definition, which gives this instance
  -- and makes `map_adj` hold by `Iff.rfl`.
  toSimpleGraph := e.simpleGraph P.toSimpleGraph
  decidableAdj := inferInstanceAs (DecidableRel (P.toSimpleGraph.comap e.symm).Adj)
  weight := P.weight ∘ e.symm

/-- Two vertices of the relabelled graph are adjacent exactly when their preimages are. -/
@[simp]
theorem map_adj (e : V ≃ W) (P : PlumbingGraph V) {a b : W} :
    (P.map e).toSimpleGraph.Adj a b ↔ P.toSimpleGraph.Adj (e.symm a) (e.symm b) :=
  Iff.rfl

/-- The framing of a vertex of the relabelled graph is the framing of its preimage. -/
@[simp]
theorem map_weight (e : V ≃ W) (P : PlumbingGraph V) (a : W) :
    (P.map e).weight a = P.weight (e.symm a) :=
  (rfl)

variable (e : V ≃ W) (P : PlumbingGraph V)

/-- *Relabelling preserves characteristic covectors.* -/
@[simp]
theorem isCharacteristicVector_map_iff (k : V → ℤ) :
    (P.map e).IsCharacteristicVector (k ∘ e.symm) ↔ P.IsCharacteristicVector k := by
  simp only [isCharacteristicVector_iff, Function.comp_apply, map_weight]
  exact (e.forall_congr_left (p := fun v => k v ≡ P.weight v [ZMOD 2])).symm

/-- The relabelling of a characteristic covector of {lean}`P` along {lean}`e`, a characteristic
covector of {lean}`P.map e`. -/
def mapCharacteristic (k : P.characteristicVectors) : (P.map e).characteristicVectors :=
  ⟨k.val ∘ e.symm, (P.isCharacteristicVector_map_iff e k.val).2 k.property⟩

/-- The relabelled characteristic covector is the covector read through {lean}`e.symm`. -/
@[simp]
theorem mapCharacteristic_val (k : P.characteristicVectors) :
    (P.mapCharacteristic e k).val = k.val ∘ e.symm :=
  (rfl)

variable [DecidableEq V] [DecidableEq W]

/-- The intersection matrix of the relabelled graph is the relabelled intersection matrix. -/
@[simp]
theorem intersectionMatrix_map (a b : W) :
    (P.map e).intersectionMatrix a b = P.intersectionMatrix (e.symm a) (e.symm b) := by
  simp [intersectionMatrix_apply, e.symm.injective.eq_iff]

/-- *Relabelling preserves the intersection form.* -/
@[simp]
theorem intersectionForm_map [Fintype V] [Fintype W] (x y : V → ℤ) :
    (P.map e).intersectionForm (x ∘ e.symm) (y ∘ e.symm) = P.intersectionForm x y := by
  simp only [intersectionForm_apply, intersectionMatrix_map, Function.comp_apply]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun v _ => by rw [← e.sum_comp]; simp

variable [Fintype V] [Fintype W]

/-- Relabelling preserves the numerator of the characteristic weight. -/
@[simp]
theorem characteristicWeightNumerator_map (k x : V → ℤ) :
    (P.map e).characteristicWeightNumerator (k ∘ e.symm) (x ∘ e.symm) =
      P.characteristicWeightNumerator k x := by
  rw [characteristicWeightNumerator_def, characteristicWeightNumerator_def, intersectionForm_map,
    ← e.sum_comp]
  simp

/-- *Relabelling preserves the characteristic weight.* -/
@[simp]
theorem characteristicWeight_map (k : P.characteristicVectors) (x : V → ℤ) :
    (P.map e).characteristicWeight (P.mapCharacteristic e k) (x ∘ e.symm) =
      P.characteristicWeight k x := by
  rw [characteristicWeight_def, characteristicWeight_def, mapCharacteristic_val,
    characteristicWeightNumerator_map]

end PlumbingGraph

end TauCeti
