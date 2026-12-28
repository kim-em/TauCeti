/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Lift.Nonorientable.BasicAut
public import TauCeti.GroupTheory.GroupAlgGeom.Lift.BasicSeq
public import TauCeti.GroupTheory.GroupAlgGeom.Quadratic.MixedForm
import TauCeti.Data.List.ProdOfFn

set_option doc.verso true

/-!
# The basic sequence of automorphisms of a non-orientable quadratic equation

For pairwise distinct variables $`x_i`, $`y_i` ($`i = 1, \ldots, n`), $`z_j` ($`j = 1, \ldots, m`),
$`u_k` ($`k = 1, \ldots, r`) and coefficients $`c_j`, the basic sequence of the word
$`S_1 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i] \prod_k u_k^2`
({forward}`TauCeti.GroupAlgGeom.Lift.basicMixedWordSeq`) is the orientable basic sequence of
$`S_0 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i]`
({name}`TauCeti.GroupAlgGeom.Lift.basicWordSeq`), followed, if there is a square and $`S_0` has an
atom, by the automorphism linking the last atom of $`S_0` with the first square
({name}`TauCeti.GroupAlgGeom.Lift.basicCommSq` if there is a commutator,
{name}`TauCeti.GroupAlgGeom.Lift.basicLinkSq` if there is none), and, if there are at least two
squares, by the two automorphisms {name}`TauCeti.GroupAlgGeom.Lift.basicSqMul` and
{name}`TauCeti.GroupAlgGeom.Lift.basicSqConj` of the first two squares.

\[IFT\], §7.5, presents both mixed forms, with one square (113) and with two squares (114), and
constructs the basic sequence $`\Gamma = (\gamma_1, \ldots, \gamma_K)` for (114) only. For two
squares {forward}`TauCeti.GroupAlgGeom.Lift.basicMixedWordSeq` is that sequence, with $`K = m + 2`
when $`n = 0` and $`K = m + 4n + 2` when $`n \geq 1`. For one square it is an extension of \[IFT\]:
the same construction without the automorphisms of two squares. It has $`K = m + 4n` terms, ends
with the linking automorphism when $`S_0` has an atom, and is empty for $`S_1 = u_1^2`.

For a non-orientable standard quadratic equation $`S = 1`,
{forward_lean (ns := TauCeti.GroupAlgGeom.Lift)}`mixedBasicSeq S` is the basic sequence of its mixed
form ({name}`TauCeti.GroupAlgGeom.Quadratic.Standard.mixedWord`). Its automorphisms fix the
coefficients and the left side of the mixed form, and so do the products $`\varphi_{j,p}` of their
powers ({name}`TauCeti.GroupAlgGeom.Lift.phi`) and their inverses. Hence composing a solution of the
mixed form with any of them gives a solution of the mixed form. They act on the solutions of
$`S = 1` itself after conjugation by a change of coordinates: an elementary $`G`-automorphism $`f`
of $`G[X]` carries the left side of the mixed form to the left side of $`S`
({name}`TauCeti.GroupAlgGeom.Quadratic.Standard.exists_mem_elementaryAut_apply_mixedWord`), so the
conjugates $`f \gamma f^{-1}` fix the left side of $`S`
({forward}`TauCeti.GroupAlgGeom.Lift.conj_apply_toWord_of_mem_mixedBasicSeq`,
{forward}`TauCeti.GroupAlgGeom.Lift.conj_phi_mixedBasicSeq_toWord`), and the coefficients when $`f`
fixes them.

## Main definitions

* {forward}`TauCeti.GroupAlgGeom.Lift.basicMixedWordSeq`: the basic sequence of the word $`S_1`.
* {forward}`TauCeti.GroupAlgGeom.Lift.mixedBasicSeq`: the basic sequence of the mixed form of a
  non-orientable standard quadratic equation.

## Main results

* {forward}`TauCeti.GroupAlgGeom.Lift.mem_basicMixedWordSeq_iff`: the members of the basic sequence.
* {forward}`TauCeti.GroupAlgGeom.Lift.length_basicMixedWordSeq`: the length of the basic sequence.
* {forward}`TauCeti.GroupAlgGeom.Lift.apply_basicMixedWord_of_mem_basicMixedWordSeq`: its
  automorphisms fix $`S_1`.
* {forward}`TauCeti.GroupAlgGeom.Lift.apply_inr_of_of_mem_basicMixedWordSeq_of_ne`: they fix the
  variables outside the families $`x`, $`y`, $`z` and $`u`.
* {forward}`TauCeti.GroupAlgGeom.Lift.phi_basicMixedWordSeq_basicMixedWord`,
  {forward}`TauCeti.GroupAlgGeom.Lift.phi_basicMixedWordSeq_symm_basicMixedWord`: the products
  $`\varphi_{j,p}` of the basic sequence of $`S_1` and their inverses fix $`S_1`.
* {forward}`TauCeti.GroupAlgGeom.Lift.apply_mixedWord_of_mem_mixedBasicSeq`,
  {forward}`TauCeti.GroupAlgGeom.Lift.phi_mixedBasicSeq_mixedWord`,
  {forward}`TauCeti.GroupAlgGeom.Lift.phi_mixedBasicSeq_symm_mixedWord`: the basic sequence of a
  non-orientable equation, the products $`\varphi_{j,p}` and their inverses fix the left side of its
  mixed form.
* {forward}`TauCeti.GroupAlgGeom.Lift.conj_phi_mixedBasicSeq_toWord`: conjugated by an automorphism
  $`f` carrying the left side of the mixed form to that of $`S`, the products $`\varphi_{j,p}` fix
  the left side of $`S`.
* {forward}`TauCeti.GroupAlgGeom.Lift.length_mixedBasicSeq`: $`K = m + 2N - 2` for genus $`N`, that
  is $`m + 4n + 2` for $`2n + 2` squares and $`m + 4n` for $`2n + 1` squares.

## References

* \[IFT\] O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra
  290 (2005), §7.1, Notation 42, and §7.5.
-/

public section

open Monoid.Coprod

namespace TauCeti.GroupAlgGeom.Lift

variable {G X : Type*} [Group G] {n m r : ℕ}

/-! # The basic sequence of the word $`S_1` -/

section Seq

variable {x y : Fin n → X} {z : Fin m → X} {u : Fin r → X}
  (inj : (Sum.elim (Sum.elim (Sum.elim x y) z) u).Injective) (c : Fin m → G)

/-- The automorphism linking $`S_0` with the first square of $`S_1`, if there is a square and $`S_0`
has an atom. -/
private noncomputable def linkSqSeq : List (MulAut (GX G X)) :=
  if h : 0 < n ∧ 0 < r then [basicCommSq inj ⟨n - 1, by lia⟩ ⟨0, h.2⟩]
  else if h : 0 < m ∧ 0 < r then [basicLinkSq inj c ⟨m - 1, by lia⟩ ⟨0, h.2⟩] else []

/-- The two automorphisms of the first two squares of $`S_1`, if there are at least two squares. -/
private noncomputable def sqSeq : List (MulAut (GX G X)) :=
  if h : 1 < r then [basicSqMul inj ⟨0, by lia⟩ ⟨1, h⟩, basicSqConj inj ⟨0, by lia⟩ ⟨1, h⟩] else []

/-- The basic sequence of automorphisms of $`G[X]` fixing
$`S_1 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i] \prod_k u_k^2`: the orientable basic sequence of
$`S_0 = \prod_j z_j^{-1} c_j z_j \prod_i [x_i, y_i]`; then, if there is a square and $`S_0` has an
atom, the automorphism of the first square and the last commutator (or, if there is no commutator,
the last coefficient atom); then, if there are at least two squares, the two automorphisms of the
first two squares. For two squares this is the basic sequence of \[IFT\], §7.5, for (114). For one
square, (113), \[IFT\] gives no sequence, and this one extends its construction by leaving out the
automorphisms of two squares. The mixed form of a standard equation has one or two squares; for
three or more squares only the first two get automorphisms of their own. -/
noncomputable def basicMixedWordSeq : List (MulAut (GX G X)) :=
  basicWordSeq (Sum.elim_injective.1 inj).1 c ++ linkSqSeq inj c ++ sqSeq inj

/-- The basic sequence of $`S_1` written out in order: the orientable basic sequence of $`S_0`, then
the optional linking automorphism, then the optional automorphisms of the first two squares. The
order matters for the products $`\varphi_{j,p}`. -/
theorem basicMixedWordSeq_def :
    basicMixedWordSeq inj c =
      basicWordSeq (Sum.elim_injective.1 inj).1 c ++
        (if h : 0 < n ∧ 0 < r then [basicCommSq inj ⟨n - 1, by lia⟩ ⟨0, h.2⟩]
          else if h : 0 < m ∧ 0 < r then [basicLinkSq inj c ⟨m - 1, by lia⟩ ⟨0, h.2⟩]
          else []) ++
        (if h : 1 < r then
          [basicSqMul inj ⟨0, by lia⟩ ⟨1, h⟩, basicSqConj inj ⟨0, by lia⟩ ⟨1, h⟩] else []) :=
  (rfl)

/-- The length of the basic sequence of $`S_1`: the length $`K(m, n)` of the orientable basic
sequence of $`S_0`, plus one linking automorphism when there is a square and $`S_0` has an atom,
plus two when there are at least two squares. With two squares and an atom in $`S_0` this is
$`K(m, n) + 3`. -/
@[simp]
theorem length_basicMixedWordSeq :
    (basicMixedWordSeq inj c).length =
      (m - 1) + (if 0 < m ∧ 0 < n then 1 else 0) + (4 * n - 1) +
        (if 0 < r ∧ (0 < n ∨ 0 < m) then 1 else 0) + (if 1 < r then 2 else 0) := by
  simp only [basicMixedWordSeq_def, List.length_append, length_basicWordSeq]
  split_ifs <;> simp <;> lia

/-- The linking automorphism is that of the last commutator and the first square, or, if there is
no commutator, that of the last coefficient atom and the first square. -/
private theorem mem_linkSqSeq_iff {γ : MulAut (GX G X)} :
    γ ∈ linkSqSeq inj c ↔
      (∃ (i : Fin n) (k : Fin r), (i : ℕ) + 1 = n ∧ (k : ℕ) = 0 ∧ γ = basicCommSq inj i k) ∨
        ∃ (j : Fin m) (k : Fin r), n = 0 ∧ (j : ℕ) + 1 = m ∧ (k : ℕ) = 0 ∧
          γ = basicLinkSq inj c j k := by
  rw [linkSqSeq]
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · split_ifs at hγ with hn hm
    · exact .inl ⟨_, _, by simp; lia, rfl, List.mem_singleton.1 hγ⟩
    · exact .inr ⟨_, _, by lia, by simp; lia, rfl, List.mem_singleton.1 hγ⟩
    · simp at hγ
  · rintro (⟨i, k, hi, hk, rfl⟩ | ⟨j, k, hn, hj, hk, rfl⟩)
    · rw [dite_eq_left ⟨by lia, k.pos⟩, List.mem_singleton]
      exact congrArg₂ (basicCommSq inj) (Fin.ext (by simp; lia)) (Fin.ext hk)
    · rw [dite_eq_right (by lia), dite_eq_left ⟨by lia, k.pos⟩, List.mem_singleton]
      exact congrArg₂ (basicLinkSq inj c) (Fin.ext (by simp; lia)) (Fin.ext hk)

/-- The automorphisms of two squares are those of the first and the second square. -/
private theorem mem_sqSeq_iff {γ : MulAut (GX G X)} :
    γ ∈ sqSeq inj ↔
      (∃ k k' : Fin r, (k : ℕ) = 0 ∧ (k' : ℕ) = 1 ∧ γ = basicSqMul inj k k') ∨
        ∃ k k' : Fin r, (k : ℕ) = 0 ∧ (k' : ℕ) = 1 ∧ γ = basicSqConj inj k k' := by
  rw [sqSeq]
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · split_ifs at hγ
    · obtain rfl | rfl := List.mem_pair.1 hγ
      · exact .inl ⟨_, _, rfl, rfl, rfl⟩
      · exact .inr ⟨_, _, rfl, rfl, rfl⟩
    · simp at hγ
  · rintro (⟨k, k', hk, hk', rfl⟩ | ⟨k, k', hk, hk', rfl⟩) <;>
      rw [dite_eq_left (hk' ▸ k'.isLt : 1 < r)]
    · exact List.mem_cons.2 (.inl (congrArg₂ (basicSqMul inj) (Fin.ext hk) (Fin.ext hk')))
    · exact List.mem_pair.2 (.inr (congrArg₂ (basicSqConj inj) (Fin.ext hk) (Fin.ext hk')))

/-- The members of the basic sequence of $`S_1`: the members of the orientable basic sequence of
$`S_0`; the automorphism of the last commutator and the first square, if there are a commutator and
a square; the automorphism of the last coefficient atom and the first square, if there is no
commutator but a coefficient atom and a square; and the two automorphisms of the first two
squares, if there are at least two squares. -/
theorem mem_basicMixedWordSeq_iff {γ : MulAut (GX G X)} :
    γ ∈ basicMixedWordSeq inj c ↔
      γ ∈ basicWordSeq (Sum.elim_injective.1 inj).1 c ∨
        (∃ (i : Fin n) (k : Fin r), (i : ℕ) + 1 = n ∧ (k : ℕ) = 0 ∧ γ = basicCommSq inj i k) ∨
        (∃ (j : Fin m) (k : Fin r), n = 0 ∧ (j : ℕ) + 1 = m ∧ (k : ℕ) = 0 ∧
          γ = basicLinkSq inj c j k) ∨
        (∃ k k' : Fin r, (k : ℕ) = 0 ∧ (k' : ℕ) = 1 ∧ γ = basicSqMul inj k k') ∨
        ∃ k k' : Fin r, (k : ℕ) = 0 ∧ (k' : ℕ) = 1 ∧ γ = basicSqConj inj k k' := by
  simp only [basicMixedWordSeq, List.mem_append, mem_linkSqSeq_iff, mem_sqSeq_iff, or_assoc]

variable {inj c} {γ : MulAut (GX G X)}

/-- The automorphisms of the orientable basic sequence of $`S_0` fix $`S_1` when the square
variables are distinct from the variables of $`S_0`: they fix $`S_0` and the square variables. -/
theorem apply_basicMixedWord_of_mem_basicWordSeq_of_ne
    {inj : (Sum.elim (Sum.elim x y) z).Injective} (hγ : γ ∈ basicWordSeq inj c)
    (hu : ∀ a k, Sum.elim (Sum.elim x y) z a ≠ u k) :
    γ (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  have hsq (k : Fin r) : γ (sqAtom u k) = sqAtom u k := by
    rw [sqAtom_def, map_pow, apply_inr_of_of_mem_basicWordSeq_of_ne _ c hγ fun a ↦ hu a k]
  rw [basicMixedWord_def, map_mul, apply_basicWord_of_mem_basicWordSeq _ c hγ,
    List.map_prod_ofFn_of_forall _ _ hsq]

/-- Every automorphism of the basic sequence of $`S_1` fixes $`S_1`. -/
theorem apply_basicMixedWord_of_mem_basicMixedWordSeq (hγ : γ ∈ basicMixedWordSeq inj c) :
    γ (basicMixedWord x y z u c) = basicMixedWord x y z u c := by
  obtain hγ | ⟨i, k, hi, hk, rfl⟩ | ⟨j, k, hn, hj, hk, rfl⟩ | ⟨k, k', hk, hk', rfl⟩ |
      ⟨k, k', hk, hk', rfl⟩ := (mem_basicMixedWordSeq_iff inj c).1 hγ
  · exact apply_basicMixedWord_of_mem_basicWordSeq_of_ne hγ (Sum.elim_injective.1 inj).2.2
  · exact basicCommSq_basicMixedWord inj c i k hi hk
  · exact basicLinkSq_basicMixedWord inj c j k hn hj hk
  · exact basicSqMul_basicMixedWord inj c k k' (by lia)
  · exact basicSqConj_basicMixedWord inj c k k' (by lia)

/-- Every automorphism of the basic sequence of $`S_1` fixes the coefficients. -/
theorem apply_inl_of_mem_basicMixedWordSeq (hγ : γ ∈ basicMixedWordSeq inj c) (g : G) :
    γ (inl g) = inl g := by
  obtain hγ | ⟨i, k, -, -, rfl⟩ | ⟨j, k, -, -, -, rfl⟩ | ⟨k, k', -, -, rfl⟩ |
      ⟨k, k', -, -, rfl⟩ := (mem_basicMixedWordSeq_iff inj c).1 hγ
  · exact apply_inl_of_mem_basicWordSeq _ c hγ g
  · exact basicCommSq_inl inj i k g
  · exact basicLinkSq_inl inj c j k g
  · exact basicSqMul_inl inj k k' g
  · exact basicSqConj_inl inj k k' g

/-- Every automorphism of the basic sequence of $`S_1` fixes the variables other than the $`x_i`,
$`y_i`, $`z_j` and $`u_k`. -/
theorem apply_inr_of_of_mem_basicMixedWordSeq_of_ne (hγ : γ ∈ basicMixedWordSeq inj c) {v : X}
    (hv : ∀ a, Sum.elim (Sum.elim (Sum.elim x y) z) u a ≠ v) : γ (inr (.of v)) = inr (.of v) := by
  obtain hγ | ⟨i, k, -, -, rfl⟩ | ⟨j, k, -, -, -, rfl⟩ | ⟨k, k', -, -, rfl⟩ |
      ⟨k, k', -, -, rfl⟩ := (mem_basicMixedWordSeq_iff inj c).1 hγ
  · exact apply_inr_of_of_mem_basicWordSeq_of_ne _ c hγ fun a ↦ hv (.inl a)
  · exact basicCommSq_inr_of_of_ne inj i k (hv (.inl (.inl (.inl i)))).symm
      (hv (.inl (.inl (.inr i)))).symm (hv (.inr k)).symm
  · exact basicLinkSq_inr_of_of_ne inj c j k (hv (.inl (.inr j))).symm (hv (.inr k)).symm
  · exact basicSqMul_inr_of_of_ne inj k k' (hv (.inr k)).symm (hv (.inr k')).symm
  · exact basicSqConj_inr_of_of_ne inj k k' (hv (.inr k)).symm (hv (.inr k')).symm

/-- The products $`\varphi_{j,p}` of the basic sequence of $`S_1` fix $`S_1`. -/
@[simp]
theorem phi_basicMixedWordSeq_basicMixedWord (p : List ℕ) :
    phi (basicMixedWordSeq inj c) p (basicMixedWord x y z u c) = basicMixedWord x y z u c :=
  phi_apply_of_forall_mem (fun _ hγ ↦ apply_basicMixedWord_of_mem_basicMixedWordSeq hγ) p

/-- The products $`\varphi_{j,p}` of the basic sequence of $`S_1` fix the coefficients. -/
@[simp]
theorem phi_basicMixedWordSeq_inl (p : List ℕ) (g : G) :
    phi (basicMixedWordSeq inj c) p (inl g) = inl g :=
  phi_apply_of_forall_mem (fun _ hγ ↦ apply_inl_of_mem_basicMixedWordSeq hγ g) p

/-- The inverses of the products $`\varphi_{j,p}` of the basic sequence of $`S_1` fix $`S_1`. -/
@[simp]
theorem phi_basicMixedWordSeq_symm_basicMixedWord (p : List ℕ) :
    (phi (basicMixedWordSeq inj c) p).symm (basicMixedWord x y z u c) = basicMixedWord x y z u c :=
  phi_symm_apply_of_forall_mem (fun _ hγ ↦ apply_basicMixedWord_of_mem_basicMixedWordSeq hγ) p

/-- The inverses of the products $`\varphi_{j,p}` of the basic sequence of $`S_1` fix the
coefficients. -/
@[simp]
theorem phi_basicMixedWordSeq_symm_inl (p : List ℕ) (g : G) :
    (phi (basicMixedWordSeq inj c) p).symm (inl g) = inl g :=
  phi_symm_apply_of_forall_mem (fun _ hγ ↦ apply_inl_of_mem_basicMixedWordSeq hγ g) p

end Seq

/-! # Non-orientable standard quadratic equations -/

section Standard

open Quadratic Quadratic.Standard

/-- The basic sequence of automorphisms of $`G[X]` of a non-orientable standard quadratic equation
$`S = 1`: the basic sequence of the word $`S_1` of its mixed form. For even genus the mixed form has
two squares, and this is the basic sequence of \[IFT\], §7.5, for (114). For odd genus it has one
square, (113), for which \[IFT\] gives no sequence, and this is the extension
{name}`basicMixedWordSeq` of its construction to one square. -/
noncomputable def mixedBasicSeq : (S : Standard G X) → ¬S.IsOrientable → List (MulAut (GX G X))
  | .orientable _ hn _ _ inj, h => (h (isOrientable_orientable hn inj)).elim
  | .orientableCoeff _ _ hnm _ _ _ inj _ hc _ hd, h =>
    (h (isOrientable_orientableCoeff hnm inj hc hd)).elim
  | .nonorientable _ _ _ inj, _ =>
    basicMixedWordSeq (injective_sumElim_mixed (inj.sumElim_of_isEmpty Fin.elim0)) Fin.elim0
  | .nonorientableCoeff _ _ _ _ _ inj c _ _ _, _ =>
    basicMixedWordSeq (injective_sumElim_mixed inj) c

variable {N : ℕ} {x : Fin N → X} {z : Fin m → X} {c : Fin m → G} {d : G}

/-- The basic sequence of $`x_0^2 \cdots x^2_{N-1} = 1` is that of the word $`S_1` of its mixed
variables, without coefficients. -/
theorem mixedBasicSeq_nonorientable (hN : 0 < N) (inj : x.Injective) :
    mixedBasicSeq (nonorientable (G := G) N hN x inj) (not_isOrientable_nonorientable hN inj) =
      basicMixedWordSeq (injective_sumElim_mixed (inj.sumElim_of_isEmpty Fin.elim0))
        Fin.elim0 := (rfl)

/-- The basic sequence of $`x_0^2 \cdots x_{N-1}^2 \prod_j z_j^{-1} c_j z_j d = 1` is that of the
word $`S_1` of its mixed variables and its conjugated coefficients $`c_j`. -/
theorem mixedBasicSeq_nonorientableCoeff (hN : 0 < N) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    mixedBasicSeq (nonorientableCoeff N m hN x z inj c hc d hd)
        (not_isOrientable_nonorientableCoeff hN inj hc hd) =
      basicMixedWordSeq (injective_sumElim_mixed inj) c := (rfl)

open scoped commutatorElement in
/-- The word $`S_1` of the mixed variables of {lean}`x` and of {lean}`z`, {lean}`c` is the product
of its conjugated coefficients, its commutators and its squares, written as in {name}`mixedAtoms`.
-/
private theorem basicMixedWord_mixed_eq_prod (x : Fin N → X) (z : Fin m → X) (c : Fin m → G) :
    basicMixedWord (mixedFst x) (mixedSnd x) z (mixedSq x) c =
      (List.ofFn (fun j => (inr (FreeGroup.of (z j)) : GX G X)⁻¹ * inl (c j) *
          inr (FreeGroup.of (z j))) ++
        (List.ofFn (fun i => ⁅(inr (FreeGroup.of (mixedFst x i)) : GX G X)⁻¹,
            (inr (FreeGroup.of (mixedSnd x i)))⁻¹⁆) ++
          List.ofFn fun k => (inr (FreeGroup.of (mixedSq x k)) : GX G X) ^ 2)).prod := by
  simp only [basicMixedWord_def, basicWord_def, List.prod_append, mul_assoc,
    funext (coeffAtom_def z c), funext (commAtom_def (G := G) (mixedFst x) (mixedSnd x)),
    funext (sqAtom_def (G := G) (mixedSq x))]

/-- The product of the mixed atoms of $`x_0^2 \cdots x^2_{N-1} = 1` is the word $`S_1` of its mixed
variables. -/
private theorem basicMixedWord_eq_prod_mixedAtoms_nonorientable (hN : 0 < N) (inj : x.Injective) :
    basicMixedWord (mixedFst x) (mixedSnd x) Fin.elim0 (mixedSq x) (Fin.elim0 : Fin 0 → G) =
      ((nonorientable N hN x inj).mixedAtoms (not_isOrientable_nonorientable hN inj)).prod := by
  simp [basicMixedWord_mixed_eq_prod]

/-- The product of the mixed atoms of $`x_0^2 \cdots x_{N-1}^2 \prod_j z_j^{-1} c_j z_j d = 1` is
the word $`S_1` of its mixed variables and coefficients. -/
private theorem basicMixedWord_eq_prod_mixedAtoms_nonorientableCoeff (hN : 0 < N)
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    basicMixedWord (mixedFst x) (mixedSnd x) z (mixedSq x) c =
      ((nonorientableCoeff N m hN x z inj c hc d hd).mixedAtoms
        (not_isOrientable_nonorientableCoeff hN inj hc hd)).prod := by
  rw [basicMixedWord_mixed_eq_prod, mixedAtoms_nonorientableCoeff]

variable {S : Standard G X} (ho : ¬S.IsOrientable) {γ : MulAut (GX G X)}

/-- Every automorphism of the basic sequence of a non-orientable standard quadratic equation fixes
the coefficients. -/
theorem apply_inl_of_mem_mixedBasicSeq (hγ : γ ∈ mixedBasicSeq S ho) (g : G) :
    γ (inl g) = inl g := by
  cases S with
  | orientable n hn x y inj => exact absurd (isOrientable_orientable hn inj) ho
  | orientableCoeff n m hnm x y z inj c hc d hd =>
    exact absurd (isOrientable_orientableCoeff hnm inj hc hd) ho
  | nonorientable N hN x inj =>
    rw [mixedBasicSeq_nonorientable hN inj] at hγ
    exact apply_inl_of_mem_basicMixedWordSeq hγ g
  | nonorientableCoeff N m hN x z inj c hc d hd =>
    rw [mixedBasicSeq_nonorientableCoeff hN inj hc hd] at hγ
    exact apply_inl_of_mem_basicMixedWordSeq hγ g

/-- Every automorphism of the basic sequence of a non-orientable standard quadratic equation fixes
the left side of its mixed form. -/
theorem apply_mixedWord_of_mem_mixedBasicSeq (hγ : γ ∈ mixedBasicSeq S ho) :
    γ (S.mixedWord ho) = S.mixedWord ho := by
  rw [mixedWord_def, map_mul, apply_inl_of_mem_mixedBasicSeq ho hγ]
  congr 1
  cases S with
  | orientable n hn x y inj => exact absurd (isOrientable_orientable hn inj) ho
  | orientableCoeff n m hnm x y z inj c hc d hd =>
    exact absurd (isOrientable_orientableCoeff hnm inj hc hd) ho
  | nonorientable N hN x inj =>
    rw [mixedBasicSeq_nonorientable hN inj] at hγ
    rw [← basicMixedWord_eq_prod_mixedAtoms_nonorientable hN inj]
    exact apply_basicMixedWord_of_mem_basicMixedWordSeq hγ
  | nonorientableCoeff N m hN x z inj c hc d hd =>
    rw [mixedBasicSeq_nonorientableCoeff hN inj hc hd] at hγ
    rw [← basicMixedWord_eq_prod_mixedAtoms_nonorientableCoeff hN inj hc hd]
    exact apply_basicMixedWord_of_mem_basicMixedWordSeq hγ

/-- The automorphisms $`\varphi_{j,p}` of a non-orientable standard quadratic equation fix the left
side of its mixed form. -/
@[simp]
theorem phi_mixedBasicSeq_mixedWord (p : List ℕ) :
    phi (mixedBasicSeq S ho) p (S.mixedWord ho) = S.mixedWord ho :=
  phi_apply_of_forall_mem (fun _ hγ ↦ apply_mixedWord_of_mem_mixedBasicSeq ho hγ) p

/-- The automorphisms $`\varphi_{j,p}` of a non-orientable standard quadratic equation fix the
coefficients. -/
@[simp]
theorem phi_mixedBasicSeq_inl (p : List ℕ) (g : G) :
    phi (mixedBasicSeq S ho) p (inl g) = inl g :=
  phi_apply_of_forall_mem (fun _ hγ ↦ apply_inl_of_mem_mixedBasicSeq ho hγ g) p

/-- The inverses of the automorphisms $`\varphi_{j,p}` of a non-orientable standard quadratic
equation fix the left side of its mixed form. -/
@[simp]
theorem phi_mixedBasicSeq_symm_mixedWord (p : List ℕ) :
    (phi (mixedBasicSeq S ho) p).symm (S.mixedWord ho) = S.mixedWord ho :=
  phi_symm_apply_of_forall_mem (fun _ hγ ↦ apply_mixedWord_of_mem_mixedBasicSeq ho hγ) p

/-- The inverses of the automorphisms $`\varphi_{j,p}` of a non-orientable standard quadratic
equation fix the coefficients. -/
@[simp]
theorem phi_mixedBasicSeq_symm_inl (p : List ℕ) (g : G) :
    (phi (mixedBasicSeq S ho) p).symm (inl g) = inl g :=
  phi_symm_apply_of_forall_mem (fun _ hγ ↦ apply_inl_of_mem_mixedBasicSeq ho hγ g) p

variable {f : MulAut (GX G X)}

/-- *Transport to the standard form.* If {lean}`f` carries the left side of the mixed form of a
non-orientable standard quadratic equation $`S = 1` to the left side of {lean}`S` (for example the
elementary automorphism of {name}`Quadratic.Standard.exists_mem_elementaryAut_apply_mixedWord`),
then $`f \gamma f^{-1}` fixes the left side of {lean}`S` for every automorphism {lean}`γ` of the
basic sequence. -/
theorem conj_apply_toWord_of_mem_mixedBasicSeq (hf : f (S.mixedWord ho) = S.toWord)
    (hγ : γ ∈ mixedBasicSeq S ho) : (f * γ * f⁻¹) S.toWord = S.toWord := by
  rw [← hf, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
    apply_mixedWord_of_mem_mixedBasicSeq ho hγ]

/-- If {lean}`f` fixes the coefficients, then so does $`f \gamma f^{-1}` for every automorphism
{lean}`γ` of the basic sequence of a non-orientable standard quadratic equation. -/
theorem conj_apply_inl_of_mem_mixedBasicSeq (hf : ∀ g, f (inl g) = inl g)
    (hγ : γ ∈ mixedBasicSeq S ho) (g : G) : (f * γ * f⁻¹) (inl g) = inl g := by
  conv_lhs => rw [← hf g]
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
    apply_inl_of_mem_mixedBasicSeq ho hγ, hf]

/-- *Transport to the standard form.* If {lean}`f` carries the left side of the mixed form of a
non-orientable standard quadratic equation $`S = 1` to the left side of {lean}`S`, then the
conjugates $`f \varphi_{j,p} f^{-1}` of the products $`\varphi_{j,p}` fix the left side of
{lean}`S`. -/
theorem conj_phi_mixedBasicSeq_toWord (hf : f (S.mixedWord ho) = S.toWord) (p : List ℕ) :
    (f * phi (mixedBasicSeq S ho) p * f⁻¹) S.toWord = S.toWord := by
  rw [← hf, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
    phi_mixedBasicSeq_mixedWord]

/-- If {lean}`f` fixes the coefficients, then so do the conjugates $`f \varphi_{j,p} f^{-1}` of the
products $`\varphi_{j,p}` of the basic sequence of a non-orientable standard quadratic equation. -/
theorem conj_phi_mixedBasicSeq_inl (hf : ∀ g, f (inl g) = inl g) (p : List ℕ) (g : G) :
    (f * phi (mixedBasicSeq S ho) p * f⁻¹) (inl g) = inl g := by
  conv_lhs => rw [← hf g]
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self, phi_mixedBasicSeq_inl, hf]

/-- The basic sequence of the word $`S_1` of the mixed variables of genus {lean}`N`, with {lean}`m`
conjugated coefficients, has $`m + 2N - 2` terms. -/
private theorem length_basicMixedWordSeq_mixed {x : Fin N → X} (hN : 0 < N)
    (inj : (Sum.elim (Sum.elim (Sum.elim (mixedFst x) (mixedSnd x)) z) (mixedSq x)).Injective) :
    (basicMixedWordSeq inj c).length = m + 2 * N - 2 := by
  rw [length_basicMixedWordSeq]
  split_ifs <;> lia

/-- *The length of the basic sequence.* The basic sequence of a non-orientable standard quadratic
equation of genus $`N` with $`m` conjugated coefficients has $`m + 2N - 2` terms: $`m + 4n + 2` for
$`N = 2n + 2` (two squares; \[IFT\], §7.5, $`K(m, 0) = m + 2` and $`K(m, n) = m + 4n + 2` for
$`n \ge 1`) and $`m + 4n` for $`N = 2n + 1` (one square). -/
@[simp]
theorem length_mixedBasicSeq : (mixedBasicSeq S ho).length = S.atomicRank + S.genus - 2 := by
  cases S with
  | orientable n hn x y inj => exact absurd (isOrientable_orientable hn inj) ho
  | orientableCoeff n m hnm x y z inj c hc d hd =>
    exact absurd (isOrientable_orientableCoeff hnm inj hc hd) ho
  | nonorientable N hN x inj =>
    rw [mixedBasicSeq_nonorientable hN inj, length_basicMixedWordSeq_mixed hN,
      atomicRank_nonorientable, genus_nonorientable]
    lia
  | nonorientableCoeff N m hN x z inj c hc d hd =>
    rw [mixedBasicSeq_nonorientableCoeff hN inj hc hd, length_basicMixedWordSeq_mixed hN,
      atomicRank_nonorientableCoeff, genus_nonorientableCoeff]
    lia

end Standard

end TauCeti.GroupAlgGeom.Lift
