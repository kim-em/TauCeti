/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# Syzygies relative to a property of objects

Let $`P` be a property of objects of a category with zero morphisms, such as being a finitely
generated projective module. An object $`X` is a *$`k`-th syzygy relative to $`P`* when there is an
exact sequence $`0 \longrightarrow X \longrightarrow Q_1 \longrightarrow \cdots \longrightarrow Q_k`
with every $`Q_i` satisfying $`P`. It is defined by recursion on $`k`: every object is a $`0`-th
syzygy, and $`X` is a $`(k + 1)`-st syzygy when it is the first term of a short exact sequence
$`0 \longrightarrow X \longrightarrow Q \longrightarrow X' \longrightarrow 0` with $`P(Q)` and $`X'`
a $`k`-th syzygy. Splicing these short exact sequences gives the long exact sequence, ending in an
epimorphism onto the last cokernel; so for the projective objects of an abelian category, the
$`k`-th syzygies are the objects of the form $`\Omega^k N`.

## Main definitions

* {forward}`CategoryTheory.ObjectProperty.IsSyzygy` $`P` $`k`: the $`k`-th syzygies relative to
  $`P`.

## Main results

* {forward}`CategoryTheory.ObjectProperty.isSyzygy_succ_iff`: the recursive description.
* {forward}`CategoryTheory.ObjectProperty.IsSyzygy.of_succ`: a $`(k + 1)`-st syzygy is a $`k`-th
  syzygy.
* {forward}`CategoryTheory.ObjectProperty.IsSyzygy.mono`: syzygies relative to $`P` are syzygies
  relative to every weaker property.
* {forward}`CategoryTheory.ObjectProperty.isSyzygy_of_prop`: objects of $`P` are $`k`-th syzygies
  for every $`k` when a zero object satisfies $`P`.
* {forward}`CategoryTheory.ObjectProperty.IsSyzygy.map`: functors preserving short exact sequences
  preserve syzygies.
* The $`k`-th syzygies are closed under isomorphisms.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), §2.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- *$`k`-th syzygies relative to {lean}`P`*: every object is a $`0`-th syzygy, and $`X` is a
$`(k + 1)`-st syzygy when there is a short exact sequence
$`0 \longrightarrow X \longrightarrow Q \longrightarrow X' \longrightarrow 0` with $`P(Q)` and $`X'`
a $`k`-th syzygy. -/
def IsSyzygy : ℕ → ObjectProperty C
  | 0 => fun _ ↦ True
  | k + 1 => fun X ↦ ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (X ≅ S.X₁) ∧ P S.X₂ ∧
      IsSyzygy k S.X₃

/-- Every object is a $`0`-th syzygy. -/
@[simp]
theorem isSyzygy_zero (X : C) : P.IsSyzygy 0 X :=
  trivial

/-- {lean}`X` is a $`(k + 1)`-st syzygy exactly when it is the first term of a short exact sequence
whose middle term satisfies {lean}`P` and whose last term is a {lean}`k`-th syzygy. -/
theorem isSyzygy_succ_iff (k : ℕ) (X : C) :
    P.IsSyzygy (k + 1) X ↔ ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (X ≅ S.X₁) ∧ P S.X₂ ∧
      P.IsSyzygy k S.X₃ :=
  Iff.rfl

instance (k : ℕ) : (P.IsSyzygy k).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    cases k with
    | zero => exact isSyzygy_zero P _
    | succ k =>
      obtain ⟨S, hS, ⟨e'⟩, hQ, hX'⟩ := (P.isSyzygy_succ_iff k _).1 hX
      exact (P.isSyzygy_succ_iff k _).2 ⟨S, hS, ⟨e.symm ≪≫ e'⟩, hQ, hX'⟩

variable {P}

/-- A $`(k + 1)`-st syzygy is a {lean}`k`-th syzygy. -/
theorem IsSyzygy.of_succ {k : ℕ} {X : C} (h : P.IsSyzygy (k + 1) X) : P.IsSyzygy k X := by
  induction k generalizing X with
  | zero => exact isSyzygy_zero P X
  | succ k ih =>
    obtain ⟨S, hS, e, hQ, hX'⟩ := (P.isSyzygy_succ_iff (k + 1) X).1 h
    exact (P.isSyzygy_succ_iff k X).2 ⟨S, hS, e, hQ, ih hX'⟩

/-- A {lean}`k`-th syzygy is an {lean}`l`-th syzygy for every $`l \le k`. -/
theorem IsSyzygy.of_le {k l : ℕ} (hlk : l ≤ k) {X : C} (h : P.IsSyzygy k X) :
    P.IsSyzygy l X := by
  induction hlk with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- *Syzygies are preserved by functors* that preserve short exact sequences and send objects of
{lean}`P` to objects of {lean}`P'`. -/
theorem IsSyzygy.map {D : Type*} [Category* D] [HasZeroMorphisms D] {P' : ObjectProperty D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact)
    (hP : ∀ Q, P Q → P' (F.obj Q)) {k : ℕ} {X : C} (h : P.IsSyzygy k X) :
    P'.IsSyzygy k (F.obj X) := by
  induction k generalizing X with
  | zero => exact isSyzygy_zero P' _
  | succ k ih =>
    obtain ⟨S, hS, ⟨e⟩, hQ, hX'⟩ := (P.isSyzygy_succ_iff k X).1 h
    exact (P'.isSyzygy_succ_iff k _).2 ⟨S.map F, hF S hS, ⟨F.mapIso e⟩, hP _ hQ, ih hX'⟩

/-- *Weakening the property.* A {lean}`k`-th syzygy relative to {lean}`P` is a {lean}`k`-th syzygy
relative to every property {lean}`P'` implied by {lean}`P`. -/
theorem IsSyzygy.mono {P' : ObjectProperty C} (hPP' : P ≤ P') {k : ℕ} {X : C}
    (h : P.IsSyzygy k X) : P'.IsSyzygy k X := by
  induction k generalizing X with
  | zero => exact isSyzygy_zero P' X
  | succ k ih =>
    obtain ⟨S, hS, e, hQ, hX'⟩ := (P.isSyzygy_succ_iff k X).1 h
    exact (P'.isSyzygy_succ_iff k X).2 ⟨S, hS, e, hPP' _ hQ, ih hX'⟩

section HasZeroObject

open ZeroObject

variable [HasZeroObject C]

/-- If {lean}`P` holds for a zero object, every object satisfying {lean}`P` is an {lean}`n`-th
syzygy relative to {lean}`P` for every {lean}`n`, through the coresolution
$`0 \to X \to X \to 0 \to 0 \to \cdots`. -/
theorem isSyzygy_of_prop (h₀ : P 0) {X : C} (hX : P X) (n : ℕ) : P.IsSyzygy n X := by
  induction n generalizing X with
  | zero => exact isSyzygy_zero P X
  | succ n ih =>
    have : Epi (0 : X ⟶ 0) := ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _⟩
    -- The sequence `X ⟶ X ⟶ 0` is exact, with homology the cokernel `0` of `𝟙 X`.
    let L := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) comp_zero
    have hL : L.Exact := (ShortComplex.HomologyData.ofIsColimitCokernelCofork L rfl _
      (CokernelCofork.IsColimit.ofEpiOfIsZero (CokernelCofork.ofπ (0 : X ⟶ 0) comp_zero)
        inferInstance (isZero_zero C))).exact_iff.2 (isZero_zero C)
    exact (P.isSyzygy_succ_iff n X).2 ⟨L, ⟨hL⟩, ⟨Iso.refl _⟩, hX, ih h₀⟩

end HasZeroObject

end CategoryTheory.ObjectProperty
