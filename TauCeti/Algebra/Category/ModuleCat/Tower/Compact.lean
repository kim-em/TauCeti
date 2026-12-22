/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero
public import TauCeti.Topology.Compactness.InverseSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# Towers of compact Hausdorff modules have vanishing $`\lim^1`

Let $`A_0 \leftarrow A_1 \leftarrow A_2 \leftarrow \cdots` be a tower of modules whose terms carry
compact Hausdorff topologies with continuous addition, and whose transitions
$`\varphi_n : A_{n+1} \to A_n` are continuous. Then the shift map $`\prod_n A_n \to \prod_n A_n`,
$`(x_n) \mapsto (x_n - \varphi_n(x_{n+1}))`, is surjective, so $`\lim^1 A = 0`. No surjectivity of
the transitions is assumed. For a family $`(b_n)`, the solutions of
$`x_n - \varphi_n(x_{n+1}) = b_n` are the points of the inverse limit of the spaces $`A_n` along the
continuous maps $`y \mapsto b_n + \varphi_n(y)`, and an inverse limit of nonempty compact Hausdorff
spaces is nonempty ({name}`TauCeti.exists_forall_map_succ_eq_of_compact_t2`, the sequential form of
Mathlib's {name}`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`). Equivalently: the
first $`N` equations are solved backwards from $`x_N = 0`, and compactness of $`\prod_n A_n` lets
$`N` go to infinity.

This is a statement about the underlying abelian groups: the topology only serves to produce
solutions. Compactness cannot be dropped: over $`\mathbb{Z}`, the tower
$`\mathbb{Z} \leftarrow \mathbb{Z} \leftarrow \cdots` with transitions multiplication by a prime
$`p` has $`\lim^1 \simeq \mathbb{Z}_p / \mathbb{Z} \ne 0`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.Tower.Padic")}`TauCeti.ModuleTower.nontrivial_limOne_multiplicationTower`),
whereas over $`\mathbb{Z}_p`, which is compact, the tower
$`\mathbb{Z}_p \leftarrow \mathbb{Z}_p \leftarrow \cdots` with the same transitions has
$`\lim^1 = 0`
({forward}`TauCeti.ModuleTower.subsingleton_limOne_multiplicationTower_of_compactSpace`).

Together with
{name (scope := "TauCeti.Algebra.Category.ModuleCat.Tower.Exact")}`TauCeti.ModuleTower.subsingleton_limOne_of_exact`,
this also gives $`\lim^1 = 0` for a levelwise extension of a tower with surjective transitions by a
compact tower, such as a tower of completed representation rings split into a rank part and compact
completed augmentation ideals. This is how the $`\lim^1` terms of Milnor sequences for sequential
colimits of spaces are killed.

## Main results

* {forward}`TauCeti.ModuleTower.shift_surjective_of_compactSpace`: the shift map of a tower of
  compact Hausdorff modules with continuous transitions is surjective.
* {forward}`TauCeti.ModuleTower.subsingleton_limOne_of_compactSpace`: such a tower has
  $`\lim^1 A = 0`.
* {forward}`TauCeti.ModuleTower.subsingleton_limOne_multiplicationTower_of_compactSpace`: for a
  compact Hausdorff topological ring $`R` and $`a : R`, the tower
  $`R \leftarrow R \leftarrow \cdots` with transitions multiplication by $`a` has $`\lim^1 = 0`.

## References

* M. F. Atiyah, G. B. Segal, _Equivariant K-theory and completion_, J. Differential Geom. 3
  (1969), 1–18, Proposition 4.2.
* C. A. Weibel, _An introduction to homological algebra_, §3.5.
-/

public section

noncomputable section

namespace TauCeti

namespace ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [Ring R]

section CompactSpace

variable (F : ModuleTower.{v} R) [∀ n, TopologicalSpace (F.obj (op n))]
  [∀ n, CompactSpace (F.obj (op n))] [∀ n, T2Space (F.obj (op n))]
  [∀ n, ContinuousAdd (F.obj (op n))]

/-- *The shift map of a tower of compact Hausdorff modules is surjective.* If the terms $`A_n` of a
tower are compact Hausdorff with continuous addition and the transitions $`\varphi_n` are
continuous, then every family $`(b_n)` is of the form $`(x_n - \varphi_n(x_{n+1}))`. The transitions
need not be surjective. -/
theorem shift_surjective_of_compactSpace (hF : ∀ n, Continuous (F.transition n)) :
    Function.Surjective F.shift := by
  intro b
  -- A compatible family of the spaces `Aₙ` along the continuous maps `y ↦ bₙ + φₙ(y)` solves
  -- `xₙ = bₙ + φₙ(xₙ₊₁)`, so it is a preimage of `b` under the shift map.
  obtain ⟨x, hx⟩ := exists_forall_map_succ_eq_of_compact_t2 (S := fun n ↦ F.obj (op n))
    (fun n y ↦ b n + F.transition n y) fun n ↦ continuous_const.add (hF n)
  exact ⟨x, funext fun n ↦ (F.shift_apply _ n).trans (sub_eq_of_eq_add (hx n).symm)⟩

/-- *Towers of compact Hausdorff modules have vanishing $`\lim^1`.* If the terms $`A_n` of a tower
are compact Hausdorff with continuous addition and the transitions are continuous, then
$`\lim^1 A = 0`, whether or not the transitions are surjective. -/
theorem subsingleton_limOne_of_compactSpace (hF : ∀ n, Continuous (F.transition n)) :
    Subsingleton F.limOne :=
  F.subsingleton_limOne_iff.2 (F.shift_surjective_of_compactSpace hF)

end CompactSpace

/-- For a compact Hausdorff topological ring {lean}`R` and $`a : R`, the tower
$`R \leftarrow R \leftarrow \cdots` whose transitions are multiplication by {lean}`a` has
$`\lim^1 = 0`. For instance this holds for $`R = \mathbb{Z}_p` and $`a = p`, although the same tower
over $`\mathbb{Z}` has nonzero $`\lim^1`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.Tower.Padic")}`TauCeti.ModuleTower.nontrivial_limOne_multiplicationTower`).
-/
theorem subsingleton_limOne_multiplicationTower_of_compactSpace [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [ContinuousAdd R] [ContinuousMul R] (a : R) :
    Subsingleton (multiplicationTower a).limOne := by
  -- The terms of `multiplicationTower a` are `R` (`multiplicationTower_obj`), with its topology.
  let (n : ℕ) : TopologicalSpace ((multiplicationTower a).obj (op n)) :=
    inferInstanceAs (TopologicalSpace R)
  have (n : ℕ) : CompactSpace ((multiplicationTower a).obj (op n)) :=
    inferInstanceAs (CompactSpace R)
  have (n : ℕ) : T2Space ((multiplicationTower a).obj (op n)) := inferInstanceAs (T2Space R)
  have (n : ℕ) : ContinuousAdd ((multiplicationTower a).obj (op n)) :=
    inferInstanceAs (ContinuousAdd R)
  refine subsingleton_limOne_of_compactSpace _ fun n ↦ ?_
  rw [multiplicationTower_transition]
  -- `toSpanSingleton R R a` is `x ↦ x • a = x * a` on the carrier `R` of the terms.
  exact (continuous_id.mul continuous_const : Continuous fun x : R ↦ x * a)

end ModuleTower

end TauCeti
