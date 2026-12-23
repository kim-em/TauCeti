/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Sphere.Suspension
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable stems

Let $`S^n` be the unit sphere of {forward_lean}`EuclideanSpace ℝ (Fin (n + 1))`, pointed at its
north pole, and let $`E`, the group homomorphism from $`\pi_{m+1}(S^n)` to $`\pi_{m+2}(S^{n+1})`, be
the suspension homomorphism of spheres ({name}`TauCeti.sphereSuspensionHom`), which sends the class
$`\iota_n` of the collapse $`I^n \to S^n` to $`\iota_{n+1}`
({name}`TauCeti.sphereSuspensionHom_sphereGenLoopClass`).

For $`k \ge 0` the groups $`\pi_{k+j+2}(S^{j+2})`, $`j \ge 0`, are abelian, and the suspension
homomorphisms form a sequence

$`\pi_{k+2}(S^2) \to \pi_{k+3}(S^3) \to \pi_{k+4}(S^4) \to \cdots`

of abelian groups ({forward}`TauCeti.stableStemSequence`). Its colimit in {name}`AddCommGrpCat` is
the $`k`-th *stable stem* $`\pi_k^s` ({forward}`TauCeti.stableStem`). By the Freudenthal suspension
theorem the sequence is eventually constant, from $`\pi_{k+n}(S^n)` with $`n \ge k + 2` on, but the
colimit is defined without it. Its structure maps $`\iota_j : \pi_{k+j+2}(S^{j+2}) \to \pi_k^s`
({forward}`TauCeti.stableStem.ι`) are compatible with suspension
({forward}`TauCeti.stableStem.sphereSuspensionHom_comp_ι`), every element of $`\pi_k^s` comes from
some sphere ({forward}`TauCeti.stableStem.exists_ι_eq`), a class becomes zero in $`\pi_k^s` exactly
when some iterated suspension of it is zero ({forward}`TauCeti.stableStem.ι_eq_zero_iff`), and a
compatible family of homomorphisms out of the unstable groups descends uniquely
({forward}`TauCeti.stableStem.desc`, {forward}`TauCeti.stableStem.hom_ext`). The sequence starts at
$`S^2` so that every term is abelian; omitting finitely many terms does not change the colimit.

## Main declarations

* {forward}`TauCeti.stableStemSequence`: the sequence $`j \mapsto \pi_{k+j+2}(S^{j+2})` of
  suspension homomorphisms.
* {forward}`TauCeti.stableStem`: the stable stem $`\pi_k^s`, its colimit in {name}`AddCommGrpCat`.
* {forward}`TauCeti.stableStem.ι`, {forward}`TauCeti.stableStem.desc`: its structure maps and
  universal property.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 4.2 (the
  Freudenthal suspension theorem and the stable homotopy groups $`\pi_i^s`).
* H. Toda, _Composition Methods in Homotopy Groups of Spheres_, Annals of Mathematics Studies 49,
  Princeton University Press, 1962, Chapter I.
-/

public section

noncomputable section

open CategoryTheory Limits Metric
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

/-! ### The stable stems -/

variable (k : ℕ)

/-- The sequence of suspension homomorphisms
$`\pi_{k+2}(S^2) \to \pi_{k+3}(S^3) \to \pi_{k+4}(S^4) \to \cdots`, with $`\pi_{k+j+2}(S^{j+2})` in
degree $`j`, as abelian groups. Its colimit is the stable stem {lean}`TauCeti.stableStem k`. Its
objects are exposed, so that the structure maps of the stable stem apply to classes in the homotopy
groups of spheres. -/
@[expose] def stableStemSequence : ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.ofSequence
    (X := fun j ↦ AddCommGrpCat.of (Additive
      (π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
        (sphereNorthPole (j + 2)))))
    fun j ↦ AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive

/-- The term of degree {lean}`j` of the stable-stem sequence is $`\pi_{k+j+2}(S^{j+2})`, written
additively. This is not a {tactic}`simp` lemma: it would rewrite the types of elements and
morphisms. -/
theorem stableStemSequence_obj (j : ℕ) :
    (stableStemSequence k).obj j = AddCommGrpCat.of (Additive
      (π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
        (sphereNorthPole (j + 2)))) :=
  rfl

/-- The step $`j \to j + 1` of the stable-stem sequence is the suspension homomorphism. -/
@[simp]
theorem stableStemSequence_map_succ (j : ℕ) :
    (stableStemSequence k).map (homOfLE (j.le_add_right 1)) =
      AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive :=
  Functor.ofSequence_map_homOfLE_succ _ j

/-- The {lean}`k`-th *stable stem* $`\pi_k^s`, the colimit in {name}`AddCommGrpCat` of the homotopy
groups $`\pi_{k+j+2}(S^{j+2})` under the suspension homomorphisms
({name}`TauCeti.stableStemSequence`). -/
def stableStem : AddCommGrpCat.{0} :=
  colimit (stableStemSequence k)

namespace stableStem

/-- The structure map $`\pi_{k+j+2}(S^{j+2}) \to \pi_k^s` of the stable stem. -/
def ι (j : ℕ) : (stableStemSequence k).obj j ⟶ stableStem k :=
  colimit.ι (stableStemSequence k) j

/-- The structure maps of the stable stem are compatible with suspension:
$`\iota_{j+1} \circ E = \iota_j`. -/
@[simp, reassoc]
theorem sphereSuspensionHom_comp_ι (j : ℕ) :
    AddCommGrpCat.ofHom (sphereSuspensionHom (j + 2) (k + j + 1)).toAdditive ≫ ι k (j + 1) =
      ι k j := by
  rw [← stableStemSequence_map_succ]
  exact colimit.w (stableStemSequence k) _

/-- The structure maps of the stable stem are compatible with suspension, elementwise: a class
and its suspension have the same image in $`\pi_k^s`. -/
@[simp]
theorem ι_sphereSuspensionHom (j : ℕ)
    (a : π_ (k + j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (j + 2 + 1))) 1)
      (sphereNorthPole (j + 2))) :
    ι k (j + 1) (Additive.ofMul (sphereSuspensionHom (j + 2) (k + j + 1) a)) =
      ι k j (Additive.ofMul a) :=
  ConcreteCategory.congr_hom (sphereSuspensionHom_comp_ι k j) (Additive.ofMul a)

/-- Every element of the stable stem comes from the homotopy group of some sphere. -/
theorem exists_ι_eq (x : stableStem k) :
    ∃ (j : ℕ) (a : (stableStemSequence k).obj j), ι k j a = x :=
  Concrete.colimit_exists_rep (stableStemSequence k) x

/-- A class becomes zero in the stable stem exactly when one of its iterated suspensions is
zero. -/
theorem ι_eq_zero_iff {j : ℕ} (a : (stableStemSequence k).obj j) :
    ι k j a = 0 ↔ ∃ (l : ℕ) (h : j ≤ l), (stableStemSequence k).map (homOfLE h) a = 0 := by
  -- `ι` is the colimit inclusion, and `0` is the image of `0`
  have h := Concrete.colimit_rep_eq_iff_exists (stableStemSequence k) (i := j) (j := j) a 0
  rw [map_zero] at h
  refine h.trans ⟨fun ⟨l, f, g, h⟩ ↦ ⟨l, leOfHom f, ?_⟩,
    fun ⟨l, hl, h⟩ ↦ ⟨l, homOfLE hl, homOfLE hl, ?_⟩⟩
  · rwa [Subsingleton.elim g f, map_zero] at h
  · rw [h, map_zero]

/-- Morphisms out of the stable stem are determined by their composites with the structure
maps. -/
@[ext]
theorem hom_ext {A : AddCommGrpCat.{0}} {f g : stableStem k ⟶ A}
    (h : ∀ j, ι k j ≫ f = ι k j ≫ g) : f = g :=
  colimit.hom_ext h

/-- *The universal property of the stable stem*: homomorphisms $`f_j : \pi_{k+j+2}(S^{j+2}) \to A`
compatible with suspension, $`f_{j+1} \circ E = f_j`, descend to a homomorphism $`\pi_k^s \to A`. -/
def desc {A : AddCommGrpCat.{0}} (f : ∀ j, (stableStemSequence k).obj j ⟶ A)
    (hf : ∀ j, (stableStemSequence k).map (homOfLE (j.le_add_right 1)) ≫ f (j + 1) = f j) :
    stableStem k ⟶ A :=
  colimit.desc (stableStemSequence k)
    { pt := A
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj A) f fun j ↦ by
        rw [hf, Functor.const_obj_map]
        exact (Category.comp_id _).symm }

/-- The descended homomorphism restricts to $`f_j` on $`\pi_{k+j+2}(S^{j+2})`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem ι_desc {A : AddCommGrpCat.{0}} (f : ∀ j, (stableStemSequence k).obj j ⟶ A)
    (hf : ∀ j, (stableStemSequence k).map (homOfLE (j.le_add_right 1)) ≫ f (j + 1) = f j)
    (j : ℕ) :
    ι k j ≫ desc k f hf = f j :=
  colimit.ι_desc _ j

/-! ### The unit of the zeroth stable stem -/

/-- The class $`\iota_n` of the collapse $`I^n \to S^n`, read in $`\pi_q(S^n)` for a degree
{lean}`q` equal to {lean}`n` but not definitionally so, such as the degree $`0 + j + 2` of the
zeroth stable-stem sequence. -/
private def sphereGenLoopClassOfEq {q n : ℕ} (h : q = n) :
    π_ q (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) := by
  subst h
  exact sphereGenLoopClass q

private theorem sphereSuspensionHom_sphereGenLoopClassOfEq {q n : ℕ} [NeZero n] (h : q + 1 = n) :
    sphereSuspensionHom n q (sphereGenLoopClassOfEq h) =
      sphereGenLoopClassOfEq (show q + 2 = n + 1 by omega) := by
  subst h
  exact sphereSuspensionHom_sphereGenLoopClass q

private theorem orderOf_sphereGenLoopClassOfEq {q n : ℕ} (h : q + 1 = n) :
    orderOf (sphereGenLoopClassOfEq h) = 0 := by
  subst h
  exact orderOf_sphereGenLoopClass q

/-- The class $`\iota_{j+2}` in degree {lean}`j` of the zeroth stable-stem sequence. -/
private def sphereGenLoopClassSeq (j : ℕ) : (stableStemSequence 0).obj j :=
  Additive.ofMul (sphereGenLoopClassOfEq (show 0 + j + 2 = j + 2 by omega))

/-- The iterated suspensions of $`\iota_2` in the zeroth stable-stem sequence are the classes
$`\iota_{j+2}`. -/
private theorem stableStemSequence_map_sphereGenLoopClassSeq (j : ℕ) :
    (stableStemSequence 0).map (homOfLE (Nat.zero_le j)) (sphereGenLoopClassSeq 0) =
      sphereGenLoopClassSeq j := by
  induction j with
  | zero => exact ConcreteCategory.congr_hom ((stableStemSequence 0).map_id 0) _
  | succ j ih =>
    rw [← homOfLE_comp (Nat.zero_le j) (j.le_add_right 1), Functor.map_comp,
      ConcreteCategory.comp_apply, ih, stableStemSequence_map_succ]
    exact congrArg Additive.ofMul (sphereSuspensionHom_sphereGenLoopClassOfEq _)

/-- *The unit of the zeroth stable stem has infinite order.* The image in $`\pi_0^s` of the class
$`\iota_2 \in \pi_2(S^2)` of the collapse $`I^2 \to S^2`, which suspends to $`\iota_n` in every
$`\pi_n(S^n)`, has infinite additive order; in particular $`\pi_0^s` is nontrivial. -/
theorem addOrderOf_ι_sphereGenLoopClass :
    addOrderOf (ι 0 0 (Additive.ofMul (sphereGenLoopClass 2))) = 0 := by
  -- `ι₂` is read in the degree `0 + 0 + 2` of the zeroth stable-stem sequence; the degrees `2` and
  -- `0 + 0 + 2` agree only definitionally, so the goal is restated with `change`.
  change addOrderOf (ι 0 0 (sphereGenLoopClassSeq 0)) = 0
  refine addOrderOf_eq_zero_iff'.2 fun m hm h ↦ ?_
  rw [← map_nsmul, ι_eq_zero_iff] at h
  obtain ⟨j, hj, h⟩ := h
  -- The `j`-th iterated suspension of `m • ι₂` is `m • ιⱼ₊₂`, which is not zero.
  rw [map_nsmul, stableStemSequence_map_sphereGenLoopClassSeq] at h
  -- in multiplicative notation `h` says that `ιⱼ₊₂ ^ m = 1`
  exact orderOf_eq_zero_iff'.1 (orderOf_sphereGenLoopClassOfEq _) m hm
    (congrArg Additive.toMul h)

end stableStem

end TauCeti
