/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Lift.BasicAut
import TauCeti.Data.List.ProdOfFn
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic automorphisms of a non-orientable quadratic word

Let $`G` be a group and $`X` a set of variables containing pairwise distinct variables $`x_i`,
$`y_i` ($`i = 1, \ldots, n`), $`z_j` ($`j = 1, \ldots, m`) and $`u_k` ($`k = 1, \ldots, r`), and let
$`c_j \in G`. \[IFT\], §7.5, writes a non-orientable quadratic equation in a mixed form with
commutators and one or two squares, (113) and (114), whose left side is the word
$`S_1 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i] \prod_k u_k^2`
({forward (full := TauCeti.GroupAlgGeom.Lift.basicMixedWord)}`basicMixedWord`), where
$`[x, y] = x^{-1} y^{-1} x y`. This file defines the $`G`-automorphisms of the free $`G`-group
$`G[X]` that \[IFT\], §7.5, adds to the orientable basic automorphisms of
$`S_0 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i]` ({name}`TauCeti.GroupAlgGeom.Lift.basicWord`).
Writing $`w^A = A^{-1} w A`, they are
* {forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq)}`basicLinkSq`: $`z_j \mapsto z_j A`,
  $`u_k \mapsto u_k^A` with $`A = z_j^{-1} c_j z_j u_k^2`;
* {forward (full := TauCeti.GroupAlgGeom.Lift.basicCommSq)}`basicCommSq`: $`x_i \mapsto A^{-1} x_i`,
  $`y_i \mapsto y_i^A`, $`u_k \mapsto u_k^A` with $`A = y_i u_k^2`;
* {forward (full := TauCeti.GroupAlgGeom.Lift.basicSqMul)}`basicSqMul`: $`u_k \mapsto u_k A`,
  $`u_k' \mapsto A^{-1} u_k'` with $`A = u_k u_k'`;
* {forward (full := TauCeti.GroupAlgGeom.Lift.basicSqConj)}`basicSqConj`: $`u_k \mapsto u_k^A`,
  $`u_k' \mapsto u_k'^A` with $`A = u_k^2 u_k'^2`.

Each multiplies or conjugates the variables of two atoms of $`S_1` by a word $`A` that it fixes, so
it is a twist ({name}`TauCeti.GroupAlgGeom.twist`), and it fixes $`S_1` when the two atoms are
adjacent: {forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq)}`basicLinkSq` when there is no
commutator and it links the last coefficient atom with the first square,
{forward (full := TauCeti.GroupAlgGeom.Lift.basicCommSq)}`basicCommSq` when it links the last
commutator with the first square, and
{forward (full := TauCeti.GroupAlgGeom.Lift.basicSqMul)}`basicSqMul`,
{forward (full := TauCeti.GroupAlgGeom.Lift.basicSqConj)}`basicSqConj` for two consecutive squares.
In \[IFT\], §7.5, they are the automorphisms $`\gamma_m`, $`\gamma_{m+1}`, $`\gamma_{m+2}` (no
commutator) and $`\gamma_{m+4n}`, $`\gamma_{m+4n+1}`, $`\gamma_{m+4n+2}` (at least one commutator)
of equation (114). In $`\gamma_{m+1}` and $`\gamma_{m+4n+1}` the image $`u_k (u_k u_k')` of $`u_k`
is a product, not a conjugate: only the product makes these maps automorphisms fixing
$`u_k^2 u_k'^2`.

Being twists, their powers are given by the same formulas with $`A^p` in place of $`A`, for
every integer $`p`, as \[IFT\], Lemma 41, computes the positive powers of the orientable basic
automorphisms.

## Main definitions

* {forward}`TauCeti.GroupAlgGeom.Lift.sqAtom`: the square $`u_k^2` of a variable.
* {forward}`TauCeti.GroupAlgGeom.Lift.basicMixedWord`: the word $`S_1`.
* {forward}`TauCeti.GroupAlgGeom.Lift.basicLinkSq`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicCommSq)}`basicCommSq`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicSqMul)}`basicSqMul`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicSqConj)}`basicSqConj`: the basic automorphisms of
  the squares.

## Main results

* {forward}`TauCeti.GroupAlgGeom.Lift.basicLinkSq_basicMixedWord`,
  {forward}`TauCeti.GroupAlgGeom.Lift.basicCommSq_basicMixedWord`,
  {forward}`TauCeti.GroupAlgGeom.Lift.basicSqMul_basicMixedWord`,
  {forward}`TauCeti.GroupAlgGeom.Lift.basicSqConj_basicMixedWord`: the basic automorphisms of the
  squares fix $`S_1`; so do their inverses and their natural and integer powers
  ({forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq_symm_basicMixedWord)}`basicLinkSq_symm_basicMixedWord`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq_pow_basicMixedWord)}`basicLinkSq_pow_basicMixedWord`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq_zpow_basicMixedWord)}`basicLinkSq_zpow_basicMixedWord`,
  and the same for the other three).
* {forward}`TauCeti.GroupAlgGeom.Lift.basicLinkSq_inl`,
  {forward (full := TauCeti.GroupAlgGeom.Lift.basicLinkSq_inr_of_z)}`basicLinkSq_inr_of_z` and the
  lemmas after them: the basic automorphisms of the squares, their inverses and their natural and
  integer powers on the coefficients and on the variables.

## References

* \[IFT\] O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra
  290 (2005), §7.5, (113), (114) and the automorphisms $`\gamma_m, \ldots, \gamma_{m+4n+2}`; §7.1,
  Lemma 41.
-/

public section

open Monoid.Coprod
open scoped commutatorElement

namespace TauCeti.GroupAlgGeom.Lift

variable {G X : Type*} [Group G] {n m r : ℕ}

/-! ### The word $`S_1` -/

section Word

variable (x y : Fin n → X) (z : Fin m → X) (u : Fin r → X) (c : Fin m → G)

/-- The square $`u_k^2` of a variable. -/
def sqAtom (k : Fin r) : GX G X :=
  inr (.of (u k)) ^ 2

/-- The word $`S_1 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i] \prod_k u_k^2`, the left side of
\[IFT\], §7.5, (113) and (114) without its constant. -/
def basicMixedWord : GX G X :=
  basicWord x y z c * (List.ofFn (sqAtom (G := G) u)).prod

theorem sqAtom_def (k : Fin r) : sqAtom (G := G) u k = inr (.of (u k)) ^ 2 := (rfl)

theorem basicMixedWord_def :
    basicMixedWord x y z u c = basicWord x y z c * (List.ofFn (sqAtom (G := G) u)).prod := (rfl)

variable {H : Type*} [Group H] (ι : G →* H) (v : X → H)

@[simp]
theorem eval_sqAtom (k : Fin r) : eval ι v (sqAtom (G := G) u k) = v (u k) ^ 2 := by
  simp [sqAtom_def]

/-- The value of the word $`S_1` at a point {lean}`v`: the value of $`S_0` times
$`\prod_k v(u_k)^2`. -/
@[simp]
theorem eval_basicMixedWord :
    eval ι v (basicMixedWord x y z u c) =
      eval ι v (basicWord x y z c) * (List.ofFn fun k => v (u k) ^ 2).prod := by
  simp [basicMixedWord_def, map_list_prod, List.map_ofFn, Function.comp_def]

end Word

/-! ### Twists fixing the squares -/

/-- A twist whose exponents vanish at $`u_k` fixes the square $`u_k^2`. -/
theorem twistHom_sqAtom_of_eq_zero {u : Fin r → X} {B : GX G X} {e : X → ℤ × ℤ} (k : Fin r)
    (hk : e (u k) = 0) : twistHom B e (sqAtom u k) = sqAtom u k := by
  simp [sqAtom_def, hk]

/-! ### Exponents at the variables of $`S_1` -/

section BlockExp

variable {x y : Fin n → X} {z : Fin m → X} {u : Fin r → X}
  {e : ((Fin n ⊕ Fin n) ⊕ Fin m) ⊕ Fin r → ℤ × ℤ}
  (inj : (Sum.elim (Sum.elim (Sum.elim x y) z) u).Injective)
include inj

private theorem blockExp_x (i : Fin n) :
    blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u) e (x i) = e (.inl (.inl (.inl i))) :=
  blockExp_apply inj (.inl (.inl (.inl i)))

private theorem blockExp_y (i : Fin n) :
    blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u) e (y i) = e (.inl (.inl (.inr i))) :=
  blockExp_apply inj (.inl (.inl (.inr i)))

private theorem blockExp_z (j : Fin m) :
    blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u) e (z j) = e (.inl (.inr j)) :=
  blockExp_apply inj (.inl (.inr j))

private theorem blockExp_u (k : Fin r) :
    blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u) e (u k) = e (.inr k) :=
  blockExp_apply inj (.inr k)

end BlockExp

/-! ### The basic automorphisms of the squares -/

section Families

variable {x y : Fin n → X} {z : Fin m → X} {u : Fin r → X}
  (inj : (Sum.elim (Sum.elim (Sum.elim x y) z) u).Injective) (c : Fin m → G)
include inj

section LinkSq

variable (j : Fin m) (k : Fin r)

private theorem twistHom_linkSqTerm {B : GX G X} (hB : Commute B (coeffAtom z c j * sqAtom u k)) :
    twistHom B (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
        (Sum.elim (Sum.elim 0 (Pi.single j (0, 1))) (Pi.single k (-1, 1))))
      (coeffAtom z c j * sqAtom u k) = coeffAtom z c j * sqAtom u k := by
  calc _ = B⁻¹ * (coeffAtom z c j * sqAtom u k) * B := by
        simp only [coeffAtom_def, sqAtom_def, map_mul, map_inv, twistHom_inl, twistHom_inr_of,
          blockExp_z inj, blockExp_u inj, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same, zpow_zero,
          zpow_one, zpow_neg, one_mul, sq]
        group
    _ = _ := hB.inv_mul_cancel

/-- The basic automorphism $`z_j \mapsto z_j A`, $`u_k \mapsto A^{-1} u_k A` of $`G[X]`, where
$`A = z_j^{-1} c_j z_j u_k^2`; the other variables are fixed. For the last coefficient atom and the
first square of an equation without commutators it is the automorphism $`\gamma_m` of \[IFT\], §7.5.
-/
noncomputable def basicLinkSq : MulAut (GX G X) :=
  twist (coeffAtom z c j * sqAtom u k)
    (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
      (Sum.elim (Sum.elim 0 (Pi.single j (0, 1))) (Pi.single k (-1, 1))))
    (twistHom_linkSqTerm inj c j k (Commute.refl _))
    (twistHom_linkSqTerm inj c j k (Commute.refl _).inv_left)

@[simp]
theorem basicLinkSq_inl (g : G) : basicLinkSq inj c j k (inl g) = inl g := by
  simp [basicLinkSq]

@[simp]
theorem basicLinkSq_symm_inl (g : G) : (basicLinkSq inj c j k).symm (inl g) = inl g := by
  simp [basicLinkSq]

@[simp]
theorem basicLinkSq_pow_inl (p : ℕ) (g : G) : (basicLinkSq inj c j k ^ p) (inl g) = inl g := by
  simp [basicLinkSq]

@[simp]
theorem basicLinkSq_zpow_inl (p : ℤ) (g : G) : (basicLinkSq inj c j k ^ p) (inl g) = inl g := by
  simp [basicLinkSq]

@[simp]
theorem basicLinkSq_inr_of_z :
    basicLinkSq inj c j k (inr (.of (z j))) = inr (.of (z j)) * (coeffAtom z c j * sqAtom u k) := by
  simp [basicLinkSq, blockExp_z inj]

@[simp]
theorem basicLinkSq_symm_inr_of_z :
    (basicLinkSq inj c j k).symm (inr (.of (z j))) =
      inr (.of (z j)) * (coeffAtom z c j * sqAtom u k)⁻¹ := by
  simp [basicLinkSq, blockExp_z inj]

@[simp]
theorem basicLinkSq_pow_inr_of_z (p : ℕ) :
    (basicLinkSq inj c j k ^ p) (inr (.of (z j))) =
      inr (.of (z j)) * (coeffAtom z c j * sqAtom u k) ^ p := by
  simp [basicLinkSq, blockExp_z inj]

@[simp]
theorem basicLinkSq_zpow_inr_of_z (p : ℤ) :
    (basicLinkSq inj c j k ^ p) (inr (.of (z j))) =
      inr (.of (z j)) * (coeffAtom z c j * sqAtom u k) ^ p := by
  simp [basicLinkSq, blockExp_z inj]

@[simp]
theorem basicLinkSq_inr_of_u :
    basicLinkSq inj c j k (inr (.of (u k))) =
      (coeffAtom z c j * sqAtom u k)⁻¹ * inr (.of (u k)) * (coeffAtom z c j * sqAtom u k) := by
  simp [basicLinkSq, blockExp_u inj]

@[simp]
theorem basicLinkSq_symm_inr_of_u :
    (basicLinkSq inj c j k).symm (inr (.of (u k))) =
      (coeffAtom z c j * sqAtom u k) * inr (.of (u k)) * (coeffAtom z c j * sqAtom u k)⁻¹ := by
  simp [basicLinkSq, blockExp_u inj]

@[simp]
theorem basicLinkSq_pow_inr_of_u (p : ℕ) :
    (basicLinkSq inj c j k ^ p) (inr (.of (u k))) =
      ((coeffAtom z c j * sqAtom u k) ^ p)⁻¹ * inr (.of (u k)) *
        (coeffAtom z c j * sqAtom u k) ^ p := by
  simp [basicLinkSq, blockExp_u inj]

@[simp]
theorem basicLinkSq_zpow_inr_of_u (p : ℤ) :
    (basicLinkSq inj c j k ^ p) (inr (.of (u k))) =
      ((coeffAtom z c j * sqAtom u k) ^ p)⁻¹ * inr (.of (u k)) *
        (coeffAtom z c j * sqAtom u k) ^ p := by
  simp [basicLinkSq, blockExp_u inj]

theorem basicLinkSq_zpow_inr_of_of_ne {v : X} (hz : v ≠ z j) (hu : v ≠ u k) (p : ℤ) :
    (basicLinkSq inj c j k ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  rw [basicLinkSq, twist_zpow_apply, twistHom_inr_of, blockExp_eq_zero (by
    rintro (((l | l) | l) | l) rfl
    · rfl
    · rfl
    · exact Pi.single_eq_of_ne (fun h => hz (congrArg z h)) _
    · exact Pi.single_eq_of_ne (fun h => hu (congrArg u h)) _)]
  simp

theorem basicLinkSq_inr_of_of_ne {v : X} (hz : v ≠ z j) (hu : v ≠ u k) :
    basicLinkSq inj c j k (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicLinkSq_zpow_inr_of_of_ne inj c j k hz hu 1

theorem basicLinkSq_symm_inr_of_of_ne {v : X} (hz : v ≠ z j) (hu : v ≠ u k) :
    (basicLinkSq inj c j k).symm (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicLinkSq_zpow_inr_of_of_ne inj c j k hz hu (-1)

theorem basicLinkSq_pow_inr_of_of_ne {v : X} (hz : v ≠ z j) (hu : v ≠ u k) (p : ℕ) :
    (basicLinkSq inj c j k ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicLinkSq_zpow_inr_of_of_ne inj c j k hz hu p

/-- For an equation without commutators, the basic automorphism of the last coefficient atom and
the first square fixes the word $`S_1`. -/
theorem basicLinkSq_basicMixedWord (hn : n = 0) (hj : (j : ℕ) + 1 = m) (hk : (k : ℕ) = 0) :
    basicLinkSq inj c j k (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  subst hn
  have hS : basicMixedWord x y z u c =
      (List.ofFn (Fin.append (coeffAtom z c) (sqAtom u))).prod := by
    simp [basicMixedWord_def, basicWord_def, List.ofFn_fin_append]
  rw [basicLinkSq, twist_apply, hS]
  refine List.map_prod_ofFn_of_adjacent _ _ (i := Fin.castAdd r j) (i' := Fin.natAdd m k)
    (by simp [hj, hk]) (fun l hl hl' => ?_) ?_
  · induction l using Fin.addCases with
    | left l =>
      have hlj : l ≠ j := fun h => hl (h ▸ rfl)
      simpa using twistHom_coeffAtom_of_eq_zero c l (by simp [blockExp_z inj, hlj])
    | right l =>
      have hlk : l ≠ k := fun h => hl' (h ▸ rfl)
      simpa using twistHom_sqAtom_of_eq_zero l (by simp [blockExp_u inj, hlk])
  · rw [Fin.append_left, Fin.append_right]
    exact twistHom_linkSqTerm inj c j k (.refl _)

theorem basicLinkSq_zpow_basicMixedWord (hn : n = 0) (hj : (j : ℕ) + 1 = m) (hk : (k : ℕ) = 0)
    (p : ℤ) :
    (basicLinkSq inj c j k ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  rw [← MulAut.smul_def]
  exact MulAction.mem_fixedBy_zpow
    ((MulAut.smul_def _ _).trans (basicLinkSq_basicMixedWord inj c j k hn hj hk)) p

theorem basicLinkSq_symm_basicMixedWord (hn : n = 0) (hj : (j : ℕ) + 1 = m) (hk : (k : ℕ) = 0) :
    (basicLinkSq inj c j k).symm (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicLinkSq_zpow_basicMixedWord inj c j k hn hj hk (-1)

theorem basicLinkSq_pow_basicMixedWord (hn : n = 0) (hj : (j : ℕ) + 1 = m) (hk : (k : ℕ) = 0)
    (p : ℕ) :
    (basicLinkSq inj c j k ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicLinkSq_zpow_basicMixedWord inj c j k hn hj hk p

end LinkSq

section CommSq

variable (i : Fin n) (k : Fin r)

private theorem twistHom_commSqTerm {B : GX G X} (hB : Commute B (inr (.of (y i)) * sqAtom u k)) :
    twistHom B (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
        (Sum.elim (Sum.elim (Sum.elim (Pi.single i (-1, 0)) (Pi.single i (-1, 1))) 0)
          (Pi.single k (-1, 1))))
      (inr (.of (y i)) * sqAtom u k) = inr (.of (y i)) * sqAtom u k := by
  calc _ = B⁻¹ * (inr (.of (y i)) * sqAtom u k) * B := by
        simp only [sqAtom_def, map_mul, twistHom_inr_of, blockExp_y inj, blockExp_u inj,
          Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same, zpow_one, zpow_neg, sq]
        group
    _ = _ := hB.inv_mul_cancel

/-- The basic automorphism $`x_i \mapsto A^{-1} x_i`, $`y_i \mapsto A^{-1} y_i A`,
$`u_k \mapsto A^{-1} u_k A` of $`G[X]`, where $`A = y_i u_k^2`; the other variables are fixed. For
the last commutator and the first square it is the automorphism $`\gamma_{m+4n}` of \[IFT\], §7.5.
-/
noncomputable def basicCommSq : MulAut (GX G X) :=
  twist (inr (.of (y i)) * sqAtom u k)
    (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
      (Sum.elim (Sum.elim (Sum.elim (Pi.single i (-1, 0)) (Pi.single i (-1, 1))) 0)
        (Pi.single k (-1, 1))))
    (twistHom_commSqTerm inj i k (Commute.refl _))
    (twistHom_commSqTerm inj i k (Commute.refl _).inv_left)

@[simp]
theorem basicCommSq_inl (g : G) : basicCommSq inj i k (inl g) = inl g := by
  simp [basicCommSq]

@[simp]
theorem basicCommSq_symm_inl (g : G) : (basicCommSq inj i k).symm (inl g) = inl g := by
  simp [basicCommSq]

@[simp]
theorem basicCommSq_pow_inl (p : ℕ) (g : G) : (basicCommSq inj i k ^ p) (inl g) = inl g := by
  simp [basicCommSq]

@[simp]
theorem basicCommSq_zpow_inl (p : ℤ) (g : G) : (basicCommSq inj i k ^ p) (inl g) = inl g := by
  simp [basicCommSq]

@[simp]
theorem basicCommSq_inr_of_x :
    basicCommSq inj i k (inr (.of (x i))) =
      (inr (.of (y i)) * sqAtom (G := G) u k)⁻¹ * inr (.of (x i)) := by
  simp [basicCommSq, blockExp_x inj]

@[simp]
theorem basicCommSq_symm_inr_of_x :
    (basicCommSq inj i k).symm (inr (.of (x i))) =
      (inr (.of (y i)) * sqAtom (G := G) u k) * inr (.of (x i)) := by
  simp [basicCommSq, blockExp_x inj]

@[simp]
theorem basicCommSq_pow_inr_of_x (p : ℕ) :
    (basicCommSq inj i k ^ p) (inr (.of (x i))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (x i)) := by
  simp [basicCommSq, blockExp_x inj]

@[simp]
theorem basicCommSq_zpow_inr_of_x (p : ℤ) :
    (basicCommSq inj i k ^ p) (inr (.of (x i))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (x i)) := by
  simp [basicCommSq, blockExp_x inj]

@[simp]
theorem basicCommSq_inr_of_y :
    basicCommSq inj i k (inr (.of (y i))) =
      (inr (.of (y i)) * sqAtom (G := G) u k)⁻¹ * inr (.of (y i)) *
        (inr (.of (y i)) * sqAtom u k) := by
  simp [basicCommSq, blockExp_y inj]

@[simp]
theorem basicCommSq_symm_inr_of_y :
    (basicCommSq inj i k).symm (inr (.of (y i))) =
      (inr (.of (y i)) * sqAtom (G := G) u k) * inr (.of (y i)) *
        (inr (.of (y i)) * sqAtom u k)⁻¹ := by
  simp [basicCommSq, blockExp_y inj]

@[simp]
theorem basicCommSq_pow_inr_of_y (p : ℕ) :
    (basicCommSq inj i k ^ p) (inr (.of (y i))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (y i)) *
        (inr (.of (y i)) * sqAtom u k) ^ p := by
  simp [basicCommSq, blockExp_y inj]

@[simp]
theorem basicCommSq_zpow_inr_of_y (p : ℤ) :
    (basicCommSq inj i k ^ p) (inr (.of (y i))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (y i)) *
        (inr (.of (y i)) * sqAtom u k) ^ p := by
  simp [basicCommSq, blockExp_y inj]

@[simp]
theorem basicCommSq_inr_of_u :
    basicCommSq inj i k (inr (.of (u k))) =
      (inr (.of (y i)) * sqAtom (G := G) u k)⁻¹ * inr (.of (u k)) *
        (inr (.of (y i)) * sqAtom u k) := by
  simp [basicCommSq, blockExp_u inj]

@[simp]
theorem basicCommSq_symm_inr_of_u :
    (basicCommSq inj i k).symm (inr (.of (u k))) =
      (inr (.of (y i)) * sqAtom (G := G) u k) * inr (.of (u k)) *
        (inr (.of (y i)) * sqAtom u k)⁻¹ := by
  simp [basicCommSq, blockExp_u inj]

@[simp]
theorem basicCommSq_pow_inr_of_u (p : ℕ) :
    (basicCommSq inj i k ^ p) (inr (.of (u k))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (u k)) *
        (inr (.of (y i)) * sqAtom u k) ^ p := by
  simp [basicCommSq, blockExp_u inj]

@[simp]
theorem basicCommSq_zpow_inr_of_u (p : ℤ) :
    (basicCommSq inj i k ^ p) (inr (.of (u k))) =
      ((inr (.of (y i)) * sqAtom (G := G) u k) ^ p)⁻¹ * inr (.of (u k)) *
        (inr (.of (y i)) * sqAtom u k) ^ p := by
  simp [basicCommSq, blockExp_u inj]

theorem basicCommSq_zpow_inr_of_of_ne {v : X} (hx : v ≠ x i) (hy : v ≠ y i) (hu : v ≠ u k) (p : ℤ) :
    (basicCommSq inj i k ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  rw [basicCommSq, twist_zpow_apply, twistHom_inr_of, blockExp_eq_zero (by
    rintro (((l | l) | l) | l) rfl
    · exact Pi.single_eq_of_ne (fun h => hx (congrArg x h)) _
    · exact Pi.single_eq_of_ne (fun h => hy (congrArg y h)) _
    · rfl
    · exact Pi.single_eq_of_ne (fun h => hu (congrArg u h)) _)]
  simp

theorem basicCommSq_inr_of_of_ne {v : X} (hx : v ≠ x i) (hy : v ≠ y i) (hu : v ≠ u k) :
    basicCommSq inj i k (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicCommSq_zpow_inr_of_of_ne inj i k hx hy hu 1

theorem basicCommSq_symm_inr_of_of_ne {v : X} (hx : v ≠ x i) (hy : v ≠ y i) (hu : v ≠ u k) :
    (basicCommSq inj i k).symm (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicCommSq_zpow_inr_of_of_ne inj i k hx hy hu (-1)

theorem basicCommSq_pow_inr_of_of_ne {v : X} (hx : v ≠ x i) (hy : v ≠ y i) (hu : v ≠ u k) (p : ℕ) :
    (basicCommSq inj i k ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicCommSq_zpow_inr_of_of_ne inj i k hx hy hu p

private theorem basicCommSq_commAtom_mul_sqAtom :
    basicCommSq inj i k (commAtom (G := G) x y i * sqAtom u k) = commAtom x y i * sqAtom u k := by
  simp only [basicCommSq, twist_apply, commAtom_def, sqAtom_def, map_mul,
    map_inv, twistHom_inr_of, blockExp_x inj, blockExp_y inj, blockExp_u inj, Sum.elim_inl,
    Sum.elim_inr, Pi.single_eq_same, zpow_one, zpow_neg, zpow_zero, mul_one, sq,
    commutatorElement_def]
  group

/-- The basic automorphism of the last commutator and the first square fixes the word $`S_1`. -/
theorem basicCommSq_basicMixedWord (hi : (i : ℕ) + 1 = n) (hk : (k : ℕ) = 0) :
    basicCommSq inj i k (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  have hS : basicMixedWord x y z u c = (List.ofFn (coeffAtom z c)).prod *
      (List.ofFn (Fin.append (commAtom x y) (sqAtom u))).prod := by
    simp [basicMixedWord_def, basicWord_def, List.ofFn_fin_append, mul_assoc]
  rw [hS, map_mul]
  congr 1
  · refine List.map_prod_ofFn_of_forall _ _ fun l => ?_
    rw [basicCommSq, twist_apply]
    exact twistHom_coeffAtom_of_eq_zero c l (by simp [blockExp_z inj])
  refine List.map_prod_ofFn_of_adjacent _ _ (i := Fin.castAdd r i) (i' := Fin.natAdd n k)
    (by simp [hi, hk]) (fun l hl hl' => ?_) ?_
  · rw [basicCommSq, twist_apply]
    induction l using Fin.addCases with
    | left l =>
      have hli : l ≠ i := fun h => hl (h ▸ rfl)
      simpa using twistHom_commAtom_of_eq_zero l (by simp [blockExp_x inj, hli])
        (by simp [blockExp_y inj, hli])
    | right l =>
      have hlk : l ≠ k := fun h => hl' (h ▸ rfl)
      simpa using twistHom_sqAtom_of_eq_zero l (by simp [blockExp_u inj, hlk])
  · rw [Fin.append_left, Fin.append_right]
    exact basicCommSq_commAtom_mul_sqAtom inj i k

theorem basicCommSq_zpow_basicMixedWord (hi : (i : ℕ) + 1 = n) (hk : (k : ℕ) = 0) (p : ℤ) :
    (basicCommSq inj i k ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  rw [← MulAut.smul_def]
  exact MulAction.mem_fixedBy_zpow
    ((MulAut.smul_def _ _).trans (basicCommSq_basicMixedWord inj c i k hi hk)) p

theorem basicCommSq_symm_basicMixedWord (hi : (i : ℕ) + 1 = n) (hk : (k : ℕ) = 0) :
    (basicCommSq inj i k).symm (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicCommSq_zpow_basicMixedWord inj c i k hi hk (-1)

theorem basicCommSq_pow_basicMixedWord (hi : (i : ℕ) + 1 = n) (hk : (k : ℕ) = 0) (p : ℕ) :
    (basicCommSq inj i k ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicCommSq_zpow_basicMixedWord inj c i k hi hk p

end CommSq

section SqMul

variable (k k' : Fin r)

private theorem twistHom_sqMulTerm {B : GX G X}
    (hB : Commute B (inr (.of (u k)) * inr (.of (u k')))) :
    twistHom B (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
        (Sum.elim 0 (Pi.single k (0, 1) + Pi.single k' (-1, 0))))
      (inr (.of (u k)) * inr (.of (u k'))) = inr (.of (u k)) * inr (.of (u k')) := by
  rw [map_mul, twistHom_inr_of, twistHom_inr_of, blockExp_u inj, blockExp_u inj, Sum.elim_inr,
    Sum.elim_inr]
  by_cases hkk : k = k'
  · subst hkk
    simp only [Pi.add_apply, Pi.single_eq_same, Prod.mk_add_mk, zero_add, add_zero, zpow_one,
      zpow_neg]
    calc _ = B⁻¹ * (inr (.of (u k)) * inr (.of (u k))) * B := by group
      _ = _ := hB.inv_mul_cancel
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkk,
      Pi.single_eq_of_ne (Ne.symm hkk), add_zero, zero_add, zpow_zero, zpow_one, zpow_neg]
    group

/-- The basic automorphism $`u_k \mapsto u_k A`, $`u_k' \mapsto A^{-1} u_k'` of $`G[X]`, where
$`A = u_k u_k'`, for $`k \ne k'` (for $`k = k'` it conjugates $`u_k` by $`A = u_k^2`, which fixes
it); the other variables are fixed. For the two squares of \[IFT\], (114), it is the automorphism
$`\gamma_{m+1}`, respectively $`\gamma_{m+4n+1}`, of \[IFT\], §7.5. -/
noncomputable def basicSqMul : MulAut (GX G X) :=
  twist (inr (.of (u k)) * inr (.of (u k')))
    (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
      (Sum.elim 0 (Pi.single k (0, 1) + Pi.single k' (-1, 0))))
    (twistHom_sqMulTerm inj k k' (Commute.refl _))
    (twistHom_sqMulTerm inj k k' (Commute.refl _).inv_left)

@[simp]
theorem basicSqMul_inl (g : G) : basicSqMul inj k k' (inl g) = inl g := by
  simp [basicSqMul]

@[simp]
theorem basicSqMul_symm_inl (g : G) : (basicSqMul inj k k').symm (inl g) = inl g := by
  simp [basicSqMul]

@[simp]
theorem basicSqMul_pow_inl (p : ℕ) (g : G) : (basicSqMul inj k k' ^ p) (inl g) = inl g := by
  simp [basicSqMul]

@[simp]
theorem basicSqMul_zpow_inl (p : ℤ) (g : G) : (basicSqMul inj k k' ^ p) (inl g) = inl g := by
  simp [basicSqMul]

@[simp]
theorem basicSqMul_inr_of_left (h : k ≠ k') :
    basicSqMul inj k k' (inr (.of (u k))) =
      (inr (.of (u k)) : GX G X) * (inr (.of (u k)) * inr (.of (u k'))) := by
  simp [basicSqMul, blockExp_u inj, h]

@[simp]
theorem basicSqMul_symm_inr_of_left (h : k ≠ k') :
    (basicSqMul inj k k').symm (inr (.of (u k))) =
      (inr (.of (u k)) : GX G X) * (inr (.of (u k)) * inr (.of (u k')))⁻¹ := by
  simp [basicSqMul, blockExp_u inj, h]

@[simp]
theorem basicSqMul_pow_inr_of_left (h : k ≠ k') (p : ℕ) :
    (basicSqMul inj k k' ^ p) (inr (.of (u k))) =
      (inr (.of (u k)) : GX G X) * (inr (.of (u k)) * inr (.of (u k'))) ^ p := by
  simp [basicSqMul, blockExp_u inj, h]

@[simp]
theorem basicSqMul_zpow_inr_of_left (h : k ≠ k') (p : ℤ) :
    (basicSqMul inj k k' ^ p) (inr (.of (u k))) =
      (inr (.of (u k)) : GX G X) * (inr (.of (u k)) * inr (.of (u k'))) ^ p := by
  simp [basicSqMul, blockExp_u inj, h]

@[simp]
theorem basicSqMul_inr_of_right (h : k ≠ k') :
    basicSqMul inj k k' (inr (.of (u k'))) =
      ((inr (.of (u k)) : GX G X) * inr (.of (u k')))⁻¹ * inr (.of (u k')) := by
  simp [basicSqMul, blockExp_u inj, Ne.symm h]

@[simp]
theorem basicSqMul_symm_inr_of_right (h : k ≠ k') :
    (basicSqMul inj k k').symm (inr (.of (u k'))) =
      ((inr (.of (u k)) : GX G X) * inr (.of (u k'))) * inr (.of (u k')) := by
  simp [basicSqMul, blockExp_u inj, Ne.symm h]

@[simp]
theorem basicSqMul_pow_inr_of_right (h : k ≠ k') (p : ℕ) :
    (basicSqMul inj k k' ^ p) (inr (.of (u k'))) =
      (((inr (.of (u k)) : GX G X) * inr (.of (u k'))) ^ p)⁻¹ * inr (.of (u k')) := by
  simp [basicSqMul, blockExp_u inj, Ne.symm h]

@[simp]
theorem basicSqMul_zpow_inr_of_right (h : k ≠ k') (p : ℤ) :
    (basicSqMul inj k k' ^ p) (inr (.of (u k'))) =
      (((inr (.of (u k)) : GX G X) * inr (.of (u k'))) ^ p)⁻¹ * inr (.of (u k')) := by
  simp [basicSqMul, blockExp_u inj, Ne.symm h]

theorem basicSqMul_zpow_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') (p : ℤ) :
    (basicSqMul inj k k' ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  rw [basicSqMul, twist_zpow_apply, twistHom_inr_of, blockExp_eq_zero (by
    rintro (l | l) rfl
    · rfl
    · simp [show l ≠ k from fun h => hk (congrArg u h),
        show l ≠ k' from fun h => hk' (congrArg u h)])]
  simp

theorem basicSqMul_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') :
    basicSqMul inj k k' (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqMul_zpow_inr_of_of_ne inj k k' hk hk' 1

theorem basicSqMul_symm_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') :
    (basicSqMul inj k k').symm (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqMul_zpow_inr_of_of_ne inj k k' hk hk' (-1)

theorem basicSqMul_pow_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') (p : ℕ) :
    (basicSqMul inj k k' ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqMul_zpow_inr_of_of_ne inj k k' hk hk' p

private theorem basicSqMul_sqAtom_mul_sqAtom (h : k ≠ k') :
    basicSqMul (G := G) inj k k' (sqAtom u k * sqAtom u k') = sqAtom u k * sqAtom u k' := by
  simp only [basicSqMul, twist_apply, sqAtom_def, map_mul, twistHom_inr_of, blockExp_u inj,
    Sum.elim_inr, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne (Ne.symm h), add_zero, zero_add, zpow_zero, zpow_one, zpow_neg, one_mul,
    mul_one, sq]
  group

/-- The basic automorphism $`u_k \mapsto u_k (u_k u_{k+1})`,
$`u_{k+1} \mapsto (u_k u_{k+1})^{-1} u_{k+1}` of two consecutive squares fixes the word $`S_1`. -/
theorem basicSqMul_basicMixedWord (hk : (k : ℕ) + 1 = k') :
    basicSqMul inj k k' (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  have hne : k ≠ k' := fun h => by simp [h] at hk
  rw [basicMixedWord_def, map_mul]
  congr 1
  · rw [basicSqMul, twist_apply]
    exact twistHom_basicWord c (fun _ => by simp [blockExp_x inj])
      (fun _ => by simp [blockExp_y inj]) fun _ => by simp [blockExp_z inj]
  refine List.map_prod_ofFn_of_adjacent _ _ hk (fun l hl hl' => ?_)
    (basicSqMul_sqAtom_mul_sqAtom inj k k' hne)
  rw [basicSqMul, twist_apply]
  exact twistHom_sqAtom_of_eq_zero l (by simp [blockExp_u inj, hl, hl'])

theorem basicSqMul_zpow_basicMixedWord (hk : (k : ℕ) + 1 = k') (p : ℤ) :
    (basicSqMul inj k k' ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  rw [← MulAut.smul_def]
  exact MulAction.mem_fixedBy_zpow
    ((MulAut.smul_def _ _).trans (basicSqMul_basicMixedWord inj c k k' hk)) p

theorem basicSqMul_symm_basicMixedWord (hk : (k : ℕ) + 1 = k') :
    (basicSqMul inj k k').symm (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicSqMul_zpow_basicMixedWord inj c k k' hk (-1)

theorem basicSqMul_pow_basicMixedWord (hk : (k : ℕ) + 1 = k') (p : ℕ) :
    (basicSqMul inj k k' ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicSqMul_zpow_basicMixedWord inj c k k' hk p

end SqMul

section SqConj

variable (k k' : Fin r)

private theorem twistHom_sqConjTerm {B : GX G X} (hB : Commute B (sqAtom u k * sqAtom u k')) :
    twistHom B (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
        (Sum.elim 0 fun l => if l = k ∨ l = k' then (-1, 1) else 0))
      (sqAtom u k * sqAtom u k') = sqAtom u k * sqAtom u k' := by
  calc _ = B⁻¹ * (sqAtom u k * sqAtom u k') * B := by
        simp only [sqAtom_def, map_mul, twistHom_inr_of, blockExp_u inj, Sum.elim_inr, true_or,
          or_true,
          ite_true, zpow_one, zpow_neg, sq]
        group
    _ = _ := hB.inv_mul_cancel

/-- The basic automorphism $`u_k \mapsto A^{-1} u_k A`, $`u_k' \mapsto A^{-1} u_k' A` of $`G[X]`,
where $`A = u_k^2 u_k'^2`; the other variables are fixed. For the two squares of \[IFT\], (114), it
is the automorphism $`\gamma_{m+2}`, respectively $`\gamma_{m+4n+2}`, of \[IFT\], §7.5. -/
noncomputable def basicSqConj : MulAut (GX G X) :=
  twist (sqAtom u k * sqAtom u k')
    (blockExp (Sum.elim (Sum.elim (Sum.elim x y) z) u)
      (Sum.elim 0 fun l => if l = k ∨ l = k' then (-1, 1) else 0))
    (twistHom_sqConjTerm inj k k' (Commute.refl _))
    (twistHom_sqConjTerm inj k k' (Commute.refl _).inv_left)

@[simp]
theorem basicSqConj_inl (g : G) : basicSqConj inj k k' (inl g) = inl g := by
  simp [basicSqConj]

@[simp]
theorem basicSqConj_symm_inl (g : G) : (basicSqConj inj k k').symm (inl g) = inl g := by
  simp [basicSqConj]

@[simp]
theorem basicSqConj_pow_inl (p : ℕ) (g : G) : (basicSqConj inj k k' ^ p) (inl g) = inl g := by
  simp [basicSqConj]

@[simp]
theorem basicSqConj_zpow_inl (p : ℤ) (g : G) : (basicSqConj inj k k' ^ p) (inl g) = inl g := by
  simp [basicSqConj]

@[simp]
theorem basicSqConj_inr_of_left :
    basicSqConj inj k k' (inr (.of (u k))) =
      (sqAtom (G := G) u k * sqAtom u k')⁻¹ * inr (.of (u k)) * (sqAtom u k * sqAtom u k') := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_symm_inr_of_left :
    (basicSqConj inj k k').symm (inr (.of (u k))) =
      (sqAtom (G := G) u k * sqAtom u k') * inr (.of (u k)) * (sqAtom u k * sqAtom u k')⁻¹ := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_pow_inr_of_left (p : ℕ) :
    (basicSqConj inj k k' ^ p) (inr (.of (u k))) =
      ((sqAtom (G := G) u k * sqAtom u k') ^ p)⁻¹ * inr (.of (u k)) *
        (sqAtom u k * sqAtom u k') ^ p := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_zpow_inr_of_left (p : ℤ) :
    (basicSqConj inj k k' ^ p) (inr (.of (u k))) =
      ((sqAtom (G := G) u k * sqAtom u k') ^ p)⁻¹ * inr (.of (u k)) *
        (sqAtom u k * sqAtom u k') ^ p := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_inr_of_right :
    basicSqConj inj k k' (inr (.of (u k'))) =
      (sqAtom (G := G) u k * sqAtom u k')⁻¹ * inr (.of (u k')) * (sqAtom u k * sqAtom u k') := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_symm_inr_of_right :
    (basicSqConj inj k k').symm (inr (.of (u k'))) =
      (sqAtom (G := G) u k * sqAtom u k') * inr (.of (u k')) * (sqAtom u k * sqAtom u k')⁻¹ := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_pow_inr_of_right (p : ℕ) :
    (basicSqConj inj k k' ^ p) (inr (.of (u k'))) =
      ((sqAtom (G := G) u k * sqAtom u k') ^ p)⁻¹ * inr (.of (u k')) *
        (sqAtom u k * sqAtom u k') ^ p := by
  simp [basicSqConj, blockExp_u inj]

@[simp]
theorem basicSqConj_zpow_inr_of_right (p : ℤ) :
    (basicSqConj inj k k' ^ p) (inr (.of (u k'))) =
      ((sqAtom (G := G) u k * sqAtom u k') ^ p)⁻¹ * inr (.of (u k')) *
        (sqAtom u k * sqAtom u k') ^ p := by
  simp [basicSqConj, blockExp_u inj]

theorem basicSqConj_zpow_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') (p : ℤ) :
    (basicSqConj inj k k' ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  rw [basicSqConj, twist_zpow_apply, twistHom_inr_of, blockExp_eq_zero (by
    rintro (l | l) rfl
    · rfl
    · simp [show l ≠ k from fun h => hk (congrArg u h),
        show l ≠ k' from fun h => hk' (congrArg u h)])]
  simp

theorem basicSqConj_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') :
    basicSqConj inj k k' (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqConj_zpow_inr_of_of_ne inj k k' hk hk' 1

theorem basicSqConj_symm_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') :
    (basicSqConj inj k k').symm (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqConj_zpow_inr_of_of_ne inj k k' hk hk' (-1)

theorem basicSqConj_pow_inr_of_of_ne {v : X} (hk : v ≠ u k) (hk' : v ≠ u k') (p : ℕ) :
    (basicSqConj inj k k' ^ p) (inr (.of v)) = (inr (.of v) : GX G X) := by
  simpa using basicSqConj_zpow_inr_of_of_ne inj k k' hk hk' p

/-- The basic automorphism conjugating two consecutive square variables by the product of their
squares fixes the word $`S_1`. -/
theorem basicSqConj_basicMixedWord (hk : (k : ℕ) + 1 = k') :
    basicSqConj inj k k' (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  rw [basicSqConj, twist_apply, basicMixedWord_def, map_mul, twistHom_basicWord c
    (fun _ => by simp [blockExp_x inj]) (fun _ => by simp [blockExp_y inj])
    fun _ => by simp [blockExp_z inj]]
  congr 1
  exact List.map_prod_ofFn_of_adjacent _ _ hk (fun l hl hl' =>
    twistHom_sqAtom_of_eq_zero l (by simp [blockExp_u inj, hl, hl']))
    (twistHom_sqConjTerm inj k k' (.refl _))

theorem basicSqConj_zpow_basicMixedWord (hk : (k : ℕ) + 1 = k') (p : ℤ) :
    (basicSqConj inj k k' ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  rw [← MulAut.smul_def]
  exact MulAction.mem_fixedBy_zpow
    ((MulAut.smul_def _ _).trans (basicSqConj_basicMixedWord inj c k k' hk)) p

theorem basicSqConj_symm_basicMixedWord (hk : (k : ℕ) + 1 = k') :
    (basicSqConj inj k k').symm (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicSqConj_zpow_basicMixedWord inj c k k' hk (-1)

theorem basicSqConj_pow_basicMixedWord (hk : (k : ℕ) + 1 = k') (p : ℕ) :
    (basicSqConj inj k k' ^ p) (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  simpa using basicSqConj_zpow_basicMixedWord inj c k k' hk p

end SqConj

end Families

end TauCeti.GroupAlgGeom.Lift
