/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Induced
public import TauCeti.GroupTheory.Perm.Parabolic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# Shuffle masks as minimal coset representatives, coset bases, and the sign gauge

Let $`H_l = \operatorname{TypeAHeckeAlgebra}(R, q, l)` act on an $`R`-module $`U` through $`\rho`,
and let $`\operatorname{Sh}_k(U) = (\operatorname{ShuffleMask}(k, l) \to U)` be the shuffle module
of $`H = \operatorname{TypeAHeckeAlgebra}(R, q, k + l)` ($`\operatorname{shuffleRep}(k, \rho)`).
This file connects the mask combinatorics and triangularity of
{module}`TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic` to the Coxeter parabolic theory of
$`S_k \times S_l \le S_{k+l}` ({forward_lean}`TauCeti.blockParabolicSet k l`):

1. *Masks and minimal coset representatives.* Permutations of {forward_lean}`Fin (k + l)` act on
   {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`ShuffleMask k l`
   ({forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.perm`), with stabilizer of the initial mask
   $`\{0, \ldots, k - 1\}` equal to {forward_lean}`(Equiv.Perm.finSumPermHom k l).range`. Evaluating
   any shuffle path to a mask $`S` in {forward_lean}`TauCeti.permCoxeterSystem (k + l)` produces a
   well-defined $`(k, l)`-shuffle
   {forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`(S : ShuffleMask k l).toPerm`
   ({forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.toPerm`) of Coxeter length
   {forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`(S : ShuffleMask k l).length` and sign
   $`(-1)^{\operatorname{length}(S)}`, and
   {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.minimalCosetRepEquiv` identifies
   {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`ShuffleMask k l` with
   the minimal left coset representatives of $`S_k \times S_l` in $`S_{k+l}`. Consequently every
   shuffle path is a reduced word, whose Hecke generator product is
   $`\operatorname{Tw}(q, \operatorname{permCoxeterSystem}(k + l), \operatorname{toPerm}(S))`.
2. *The coset basis of $`\operatorname{Sh}_k(U)`.* Sending the vector $`u` at $`S` to
   $`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, u)`
   defines an $`R`-linear automorphism {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` of
   $`\operatorname{Sh}_k(U)` over every commutative ring $`R`, unit $`q : R^x`, and $`H_l`-module
   $`U`: after rescaling by $`(-1)^{\operatorname{length}(S)}`, the operator is $`1 - N`
   where $`N` strictly lowers mask lengths and so satisfies $`N^{k \cdot l + 1} = 0`. Mapping a
   basis $`b` of $`U` across this automorphism produces the PBW coset basis
   {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis` of $`\operatorname{Sh}_k(U)`, indexed by
   {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`ShuffleMask k l × ι`.
3. *The mask-length sign gauge.* Multiplying the value at each mask $`S` by
   $`(-1)^{\operatorname{length}(S)}` ({forward}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv`)
   conjugates $`\operatorname{shuffleRep}(k, \rho)` to an isomorphic Hecke representation
   $`\operatorname{unsignedShuffleRep}(k, \rho)` in which mixed exchanges carry positive signs
   $`[[q - q^{-1}, 1], [1, 0]]`, inverse shuffle words act without signs on the initial mask, and
   $`T_{\operatorname{toPerm}(S)}` has leading coefficient $`+1` at $`S`.

## Main definitions

* {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.perm`: the action of
  {forward_lean}`Equiv.Perm (Fin (k + l))` on masks.
* {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.toPerm`: the minimal coset representative of
  $`S_k \times S_l` associated to a mask.
* {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.minimalCosetRepEquiv`: the equivalence between
  {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`ShuffleMask k l` and
  minimal left coset representatives for {forward_lean}`TauCeti.blockParabolicSet k l`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv`: the $`R`-linear automorphism of
  $`\operatorname{Sh}_k(U)` sending $`\operatorname{Pi.single}(S, u)` to
  $`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, u)`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis`: the resulting basis of
  $`\operatorname{Sh}_k(U)` from a basis of $`U`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv`: the involutive linear equivalence
  multiplying the value at $`S` by $`(-1)^{\operatorname{length}(S)}`.
* {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep`:
  {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`shuffleRep` conjugated
  by {forward (full := TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv)}`shuffleSignEquiv`.

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.isMinimalCosetRep_toPerm`,
  {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.length_toPerm`,
  {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.sign_toPerm`, and
  {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath.isReduced`.
* {forward}`TauCeti.TypeAHeckeAlgebra.ShuffleMask.toPerm_perm_initial`: the minimal coset
  representative of any {forward_lean}`(π : Equiv.Perm (Fin (k + l)))` is
  {forward_lean (ns := TauCeti.TypeAHeckeAlgebra.ShuffleMask.IsShufflePath)}`(initial.perm π).toPerm`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv_single`,
  {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv_symm_Tw_toPerm_single_initial`,
  {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis_apply`, and
  {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis_repr_apply`.
* {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep_T_apply_of_mem_of_notMem` and
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep_T_apply_of_notMem_of_mem`: the sign-free
  generator formulas on mixed pairs.
* {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep_shuffleInvWord_single_initial`: in
  {forward (full := TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep)}`unsignedShuffleRep`,
  $`\operatorname{shuffleInvWord}(q, S)` sends
  $`\operatorname{Pi.single}(\operatorname{initial}, u)` directly to
  $`\operatorname{Pi.single}(S, u)`.

## References

* R. Dipper and G. James, _Representations of Hecke algebras of general linear groups_,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
* M. Geck and G. Pfeiffer, _Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras_,
  OUP (2000), Section 2.1.
-/

public section

open Finset

namespace TauCeti.TypeAHeckeAlgebra

namespace ShuffleMask

variable {k l : ℕ}

/-! ### Permuting masks -/

/-- The image of a mask under a permutation of {lean}`Fin (k + l)`. -/
def perm (π : Equiv.Perm (Fin (k + l))) (S : ShuffleMask k l) : ShuffleMask k l :=
  ⟨S.val.map π.toEmbedding, by rw [card_map, S.property]⟩

/-- A position lies in {lean}`S.perm π` exactly when $`\pi^{-1}` carries it into {lean}`S`. -/
@[simp]
theorem mem_perm {π : Equiv.Perm (Fin (k + l))} {S : ShuffleMask k l} {x : Fin (k + l)} :
    x ∈ (S.perm π).val ↔ π⁻¹ x ∈ S.val := by
  simp [perm, mem_map_equiv, Equiv.Perm.inv_def]

/-- The identity permutation fixes every mask. -/
@[simp]
theorem perm_one (S : ShuffleMask k l) : S.perm 1 = S :=
  Subtype.ext <| Finset.ext fun x ↦ by simp

/-- Permutations act on masks from the left: {lean}`(S.perm π₂).perm π₁ = S.perm (π₁ * π₂)`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm (Fin (k + l))) (S : ShuffleMask k l) :
    S.perm (π₁ * π₂) = (S.perm π₂).perm π₁ :=
  Subtype.ext <| Finset.ext fun x ↦ by simp

/-- Permuting a mask by a 2-cycle is {name}`ShuffleMask.swap`. -/
@[simp]
theorem perm_swap_eq (a b : Fin (k + l)) (S : ShuffleMask k l) :
    S.perm (Equiv.swap a b) = S.swap a b :=
  Subtype.ext <| Finset.ext fun x ↦ by simp

/-- Permuting a mask by an adjacent transposition exchanges $`\operatorname{strand}(i)` and
$`\operatorname{strandSucc}(i)`. -/
theorem perm_transposition (i : Fin (k + l - 1)) (S : ShuffleMask k l) :
    S.perm (BraidGroup.transposition i) =
      S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
  rw [BraidGroup.transposition_eq_swap, perm_swap_eq]

/-- Permuting masks by a fixed {lean}`π` is injective. -/
theorem perm_injective (π : Equiv.Perm (Fin (k + l))) :
    Function.Injective (perm π : ShuffleMask k l → ShuffleMask k l) := fun S₁ S₂ h ↦ by
  simpa [← perm_mul] using congrArg (perm π⁻¹) h

/-- *The stabilizer of the initial mask is $`S_k \times S_l`.* -/
@[simp]
theorem perm_initial_eq_initial_iff {π : Equiv.Perm (Fin (k + l))} :
    (initial : ShuffleMask k l).perm π = initial ↔ π ∈ (Equiv.Perm.finSumPermHom k l).range := by
  rw [← inv_mem_iff, Equiv.Perm.mem_range_finSumPermHom_iff, Subtype.ext_iff, Finset.ext_iff]
  simp

/-- Two permutations send the initial mask to the same mask exactly when they lie in the same left
coset of $`S_k \times S_l`. -/
theorem perm_initial_eq_perm_initial_iff {π₁ π₂ : Equiv.Perm (Fin (k + l))} :
    (initial : ShuffleMask k l).perm π₁ = initial.perm π₂ ↔
      π₁⁻¹ * π₂ ∈ (Equiv.Perm.finSumPermHom k l).range := by
  rw [← (perm_injective π₁⁻¹).eq_iff, ← perm_mul, ← perm_mul, inv_mul_cancel, perm_one, eq_comm,
    perm_initial_eq_initial_iff]

/-! ### Minimal coset representatives from masks -/

/-- The $`(k, l)`-shuffle permutation attached to a mask {lean}`S`: the product in
{lean}`TauCeti.permCoxeterSystem (k + l)` of the simple reflections along a shuffle path to
{lean}`S`. It does not depend on the chosen path
({forward}`ShuffleMask.IsShufflePath.wordProd_eq_toPerm`). -/
noncomputable def toPerm (S : ShuffleMask k l) : Equiv.Perm (Fin (k + l)) :=
  (permCoxeterSystem (k + l)).wordProd (exists_isShufflePath S).choose

/-- Every shuffle path to {lean}`S` spells {lean}`S.toPerm` in
{lean}`TauCeti.permCoxeterSystem (k + l)`. -/
theorem IsShufflePath.wordProd_eq_toPerm {w : List (Fin (k + l - 1))} {S : ShuffleMask k l}
    (h : IsShufflePath w S) :
    (permCoxeterSystem (k + l)).wordProd w = S.toPerm := by
  rw [toPerm, permCoxeterSystem_wordProd, permCoxeterSystem_wordProd]
  exact h.prod_map_eq (fun i j hij ↦ BraidGroup.transposition_mul_transposition_comm (.inl hij))
    (exists_isShufflePath S).choose_spec

/-- The initial mask corresponds to the identity permutation. -/
@[simp]
theorem toPerm_initial : (initial : ShuffleMask k l).toPerm = 1 := by
  simp [← IsShufflePath.nil.wordProd_eq_toPerm]

/-- Moving a selected position $`\operatorname{strand}(i)` past the rest position
$`\operatorname{strandSucc}(i)` left-multiplies {name}`toPerm` by
$`\operatorname{transposition}(i)`. -/
theorem toPerm_swap {i : Fin (k + l - 1)} {S : ShuffleMask k l}
    (ha : BraidGroup.strand i ∈ S.val) (hb : BraidGroup.strandSucc i ∉ S.val) :
    (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)).toPerm =
      BraidGroup.transposition i * S.toPerm := by
  obtain ⟨w, hw⟩ := exists_isShufflePath S
  rw [← (hw.cons ha hb).wordProd_eq_toPerm, ← hw.wordProd_eq_toPerm,
    CoxeterSystem.wordProd_cons, permCoxeterSystem_simple]

/-- Applying {lean}`S.toPerm` to the initial mask recovers {lean}`S`. -/
@[simp]
theorem perm_toPerm_initial (S : ShuffleMask k l) :
    (initial : ShuffleMask k l).perm S.toPerm = S := by
  obtain ⟨w, hw⟩ := exists_isShufflePath S
  rw [← hw.wordProd_eq_toPerm]
  induction hw with
  | nil => simp
  | cons _ _ _ ih =>
    rw [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, perm_mul, ih, perm_transposition]

/-- A position {lean}`x` is selected in {lean}`S` exactly when {lean}`S.toPerm⁻¹ x` lies in
$`\{0, \ldots, k - 1\}`. -/
theorem mem_iff_toPerm_inv_lt {S : ShuffleMask k l} {x : Fin (k + l)} :
    x ∈ S.val ↔ (S.toPerm⁻¹ x : ℕ) < k := by
  conv_lhs => rw [← S.perm_toPerm_initial]
  rw [mem_perm, mem_initial]

/-- {name}`ShuffleMask.toPerm` is injective. -/
theorem toPerm_injective :
    Function.Injective (toPerm : ShuffleMask k l → Equiv.Perm (Fin (k + l))) := fun S₁ S₂ h ↦ by
  rw [← S₁.perm_toPerm_initial, ← S₂.perm_toPerm_initial, h]

/-- *Every mask's permutation is a minimal coset representative of $`S_k \times S_l` in $`S_{k+l}`.*
-/
theorem isMinimalCosetRep_toPerm (S : ShuffleMask k l) :
    (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) S.toPerm := by
  obtain ⟨w, hw⟩ := exists_isShufflePath S
  induction hw with
  | nil =>
    rw [toPerm_initial]
    exact (permCoxeterSystem (k + l)).isMinimalCosetRep_one _
  | @cons _ S i _ ha hb ih =>
    rw [toPerm_swap ha hb, ← permCoxeterSystem_simple]
    refine (ih.simple_mul_or_exists_eq_mul_simple (permCoxeterSystem (k + l)) i).resolve_right ?_
    rintro ⟨j, hj, heq⟩
    have hmem : (permCoxeterSystem (k + l)).simple j ∈ (Equiv.Perm.finSumPermHom k l).range := by
      rw [← permCoxeterSystem_parabolic_blockParabolicSet]
      exact (permCoxeterSystem (k + l)).simple_mem_parabolic hj
    have hperm := congrArg (perm · (initial : ShuffleMask k l)) heq
    rw [perm_mul, perm_mul, perm_toPerm_initial, perm_initial_eq_initial_iff.mpr hmem,
      perm_toPerm_initial, permCoxeterSystem_simple, perm_transposition] at hperm
    have hmem_s : BraidGroup.strandSucc i ∈
        (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)).val := by
      simp [ha]
    rw [hperm] at hmem_s
    exact hb hmem_s

/-- *The Coxeter length of {lean}`S.toPerm` equals the mask length {lean}`S.length`.* -/
@[simp]
theorem length_toPerm (S : ShuffleMask k l) :
    (permCoxeterSystem (k + l)).length (B := Fin (k + l - 1)) S.toPerm = S.length := by
  obtain ⟨w, hw⟩ := exists_isShufflePath S
  induction hw with
  | nil => simp
  | @cons _ S i _ ha hb ih =>
    have ha' : (S.toPerm⁻¹ (BraidGroup.strand i) : ℕ) < k := mem_iff_toPerm_inv_lt.mp ha
    have hb' : ¬ (S.toPerm⁻¹ (BraidGroup.strandSucc i) : ℕ) < k :=
      mt mem_iff_toPerm_inv_lt.mpr hb
    have hnd : ¬ (permCoxeterSystem (k + l)).IsLeftDescent S.toPerm i := by
      rw [isLeftDescent_permCoxeterSystem_iff, Fin.lt_def]
      omega
    rw [toPerm_swap ha hb, ← permCoxeterSystem_simple,
      (permCoxeterSystem (k + l)).not_isLeftDescent_iff.mp hnd, ih,
      length_swap_of_mem_of_notMem (by simp) ha hb]

/-- *Every shuffle path is a reduced word in {lean}`TauCeti.permCoxeterSystem (k + l)`.* -/
theorem IsShufflePath.isReduced {w : List (Fin (k + l - 1))} {S : ShuffleMask k l}
    (h : IsShufflePath w S) :
    (permCoxeterSystem (k + l)).IsReduced w := by
  rw [CoxeterSystem.IsReduced, h.wordProd_eq_toPerm, S.length_toPerm, h.length_eq]

/-- *The sign of {lean}`S.toPerm` is {lean}`(-1) ^ S.length`.* -/
@[simp]
theorem sign_toPerm (S : ShuffleMask k l) :
    Equiv.Perm.sign S.toPerm = (-1 : ℤˣ) ^ S.length := by
  rw [← lengthPowHom_neg_one_permCoxeterSystem (k + l), CoxeterSystem.lengthPowHom_apply,
    S.length_toPerm]

/-- *The minimal coset representative of {lean}`π` is {lean}`(initial.perm π).toPerm`.* -/
theorem toPerm_perm_initial (π : Equiv.Perm (Fin (k + l))) :
    ((initial : ShuffleMask k l).perm π).toPerm =
      (permCoxeterSystem (k + l)).minimalCosetRep (blockParabolicSet k l) π := by
  rw [(permCoxeterSystem (k + l)).eq_minimalCosetRep_iff]
  refine ⟨isMinimalCosetRep_toPerm _, ?_⟩
  rw [permCoxeterSystem_parabolic_blockParabolicSet, ← perm_initial_eq_perm_initial_iff,
    perm_toPerm_initial]

/-- *Masks biject with minimal left coset representatives of $`S_k \times S_l` in $`S_{k+l}`.* -/
noncomputable def minimalCosetRepEquiv (k l : ℕ) :
    ShuffleMask k l ≃
      {d : Equiv.Perm (Fin (k + l)) //
        (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d} where
  toFun S := ⟨S.toPerm, S.isMinimalCosetRep_toPerm⟩
  invFun d := initial.perm d.val
  left_inv S := S.perm_toPerm_initial
  right_inv d := Subtype.ext <|
    (toPerm_perm_initial d.val).trans (d.property.minimalCosetRep_eq (permCoxeterSystem (k + l)))

/-- {name}`ShuffleMask.minimalCosetRepEquiv` sends a mask {lean}`S` to {lean}`S.toPerm`. -/
@[simp]
theorem coe_minimalCosetRepEquiv_apply (S : ShuffleMask k l) :
    (minimalCosetRepEquiv k l S : Equiv.Perm (Fin (k + l))) = S.toPerm :=
  (rfl)

/-- The inverse of {name}`ShuffleMask.minimalCosetRepEquiv` sends a minimal coset representative
{lean}`d` to {forward_lean}`initial.perm d`. -/
@[simp]
theorem minimalCosetRepEquiv_symm_apply
    (d : {d : Equiv.Perm (Fin (k + l)) //
      (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d}) :
    (minimalCosetRepEquiv k l).symm d = initial.perm d.val :=
  (rfl)

end ShuffleMask

/-! ### The PBW coset isomorphism and coset basis of $`\operatorname{Sh}_k(U)` -/

section CosetBasis

variable {R : Type*} [CommRing R] {q : Rˣ} {k l : ℕ}
variable {U : Type*} [AddCommGroup U] [Module R U]

/-- Along any shuffle path to {lean}`S`, the product of the Hecke generators $`T_i` equals
{lean}`Tw q (permCoxeterSystem (k + l)) S.toPerm`. -/
theorem ShuffleMask.IsShufflePath.prod_map_T_eq_Tw_toPerm {w : List (Fin (k + l - 1))}
    {S : ShuffleMask k l} (h : ShuffleMask.IsShufflePath w S) :
    (w.map (T (R := R) q)).prod = Tw q (permCoxeterSystem (k + l)) S.toPerm := by
  rw [← h.wordProd_eq_toPerm, Tw_wordProd (permCoxeterSystem (k + l)) h.isReduced]

/-- *Leading coefficient of $`T_{\operatorname{toPerm}(S)}` on the initial mask*:
$`T_{\operatorname{toPerm}(S)}` sends {lean}`u` at the initial mask to a function whose value at
{lean}`S` is {lean}`(-1) ^ S.length • u`. -/
theorem shuffleRep_Tw_toPerm_single_initial_apply_self
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) S =
      (-1 : R) ^ S.length • u := by
  obtain ⟨w, hw⟩ := ShuffleMask.exists_isShufflePath S
  rw [← hw.prod_map_T_eq_Tw_toPerm, hw.shuffleRep_prod_T_single_initial_apply_self]

/-- *Lower terms of $`T_{\operatorname{toPerm}(S)}` on the initial mask*:
$`T_{\operatorname{toPerm}(S)}` sends {lean}`u` at the initial mask to a function vanishing at every
mask $`M \ne S` with {lean}`S.length ≤ M.length`. -/
theorem shuffleRep_Tw_toPerm_single_initial_apply_of_length_le
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U)
    {M : ShuffleMask k l} (hM : S.length ≤ M.length) (hne : M ≠ S) :
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) M = 0 := by
  obtain ⟨w, hw⟩ := ShuffleMask.exists_isShufflePath S
  rw [← hw.prod_map_T_eq_Tw_toPerm,
    hw.shuffleRep_prod_T_single_initial_apply_of_length_le ρ u hM hne]

variable (R k l U) in
/-- The *mask-length sign gauge* on $`\operatorname{Sh}_k(U)`: the involutive {lean}`R`-linear
equivalence multiplying the value at each mask $`S` by $`(-1)^{\operatorname{length}(S)}`. -/
def shuffleSignEquiv : (ShuffleMask k l → U) ≃ₗ[R] (ShuffleMask k l → U) :=
  LinearEquiv.ofInvolutive
    { toFun f S := (-1 : R) ^ S.length • f S
      map_add' f g := funext fun S ↦ smul_add _ (f S) (g S)
      map_smul' c f := funext fun S ↦ smul_comm ((-1 : R) ^ S.length) c (f S) }
    fun f ↦ funext fun S ↦ neg_one_pow_smul_neg_one_pow_smul S.length (f S)

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` multiplies the value at {lean}`S` by
{lean}`(-1) ^ S.length`. -/
@[simp]
theorem shuffleSignEquiv_apply (f : ShuffleMask k l → U) (S : ShuffleMask k l) :
    shuffleSignEquiv R k l U f S = (-1 : R) ^ S.length • f S :=
  (rfl)

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` is equal to its own inverse. -/
@[simp]
theorem shuffleSignEquiv_symm :
    (shuffleSignEquiv R k l U).symm = shuffleSignEquiv R k l U :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Applying {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` twice is the identity. -/
@[simp]
theorem shuffleSignEquiv_shuffleSignEquiv (f : ShuffleMask k l → U) :
    shuffleSignEquiv R k l U (shuffleSignEquiv R k l U f) = f :=
  (shuffleSignEquiv R k l U).symm_apply_apply f

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` scales
{lean}`(Pi.single S u : ShuffleMask k l → U)` by {lean}`(-1) ^ S.length`. -/
@[simp]
theorem shuffleSignEquiv_single (S : ShuffleMask k l) (u : U) :
    shuffleSignEquiv R k l U (Pi.single S u) = (-1 : R) ^ S.length • Pi.single S u := by
  ext M
  by_cases hM : M = S
  · subst hM
    simp
  · simp [Pi.single_eq_of_ne hM]

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` fixes vectors supported on the initial mask.
-/
theorem shuffleSignEquiv_single_initial (u : U) :
    shuffleSignEquiv R k l U (Pi.single ShuffleMask.initial u) =
      Pi.single ShuffleMask.initial u := by
  simp

private noncomputable def shuffleCosetMap
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (ShuffleMask k l → U) →ₗ[R] (ShuffleMask k l → U) :=
  LinearMap.lsum R (fun _ : ShuffleMask k l ↦ U) R fun S ↦
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm) ∘ₗ
      LinearMap.single R (fun _ : ShuffleMask k l ↦ U) ShuffleMask.initial

private theorem shuffleCosetMap_apply
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (f : ShuffleMask k l → U) :
    shuffleCosetMap ρ f =
      ∑ S : ShuffleMask k l,
        shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
          (Pi.single ShuffleMask.initial (f S)) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [shuffleCosetMap, LinearMap.lsum_piSingle, LinearMap.comp_apply, LinearMap.single_apply]

variable (k) in
/-- *The PBW coset isomorphism of the shuffle module.* Over every commutative ring {lean}`R`, unit
$`q : R^x`, and $`H_l`-module {lean}`U`, the {lean}`R`-linear map sending $`f` of type
{lean}`ShuffleMask k l → U` to
$`\sum_S T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, f(S))`
is an isomorphism of {lean}`R`-modules. -/
noncomputable def shuffleCosetEquiv
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (ShuffleMask k l → U) ≃ₗ[R] (ShuffleMask k l → U) :=
  let D : Module.End R (ShuffleMask k l → U) := (shuffleSignEquiv R k l U).toLinearMap
  let N : Module.End R (ShuffleMask k l → U) := 1 - shuffleCosetMap ρ * D
  have hnil : N ^ (k * l + 1) = 0 := by
    have hN_apply (g : ShuffleMask k l → U) (M : ShuffleMask k l) :
        N g M = -∑ S ∈ Finset.univ.erase M,
          (-1 : R) ^ S.length • shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
            (Pi.single ShuffleMask.initial (g S)) M := by
      simp only [N, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
        shuffleCosetMap_apply, Finset.sum_apply, D, LinearEquiv.coe_toLinearMap,
            shuffleSignEquiv_apply,
        Pi.single_smul, map_smul, Pi.smul_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M),
        shuffleRep_Tw_toPerm_single_initial_apply_self, neg_one_pow_smul_neg_one_pow_smul,
        sub_add_eq_sub_sub, sub_self, zero_sub]
    have hpow : ∀ (m : ℕ) (f : ShuffleMask k l → U) (M : ShuffleMask k l),
        k * l < M.length + m → (N ^ m) f M = 0 := by
      intro m
      induction m with
      | zero =>
        intro f M hM
        have := M.length_le_mul
        omega
      | succ m ih =>
        intro f M hM
        rw [pow_succ', mul_apply_eq_comp, hN_apply, neg_eq_zero]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hne : M ≠ S := (Finset.mem_erase.mp hS).1.symm
        rcases le_or_gt S.length M.length with hle | hgt
        · rw [shuffleRep_Tw_toPerm_single_initial_apply_of_length_le ρ S _ hle hne, smul_zero]
        · rw [ih f S (by omega), Pi.single_zero, map_zero, Pi.zero_apply, smul_zero]
    exact LinearMap.ext fun f ↦ funext fun M ↦ hpow (k * l + 1) f M (by omega)
  have hBD : IsUnit (shuffleCosetMap ρ * D) :=
    sub_sub_cancel 1 (shuffleCosetMap ρ * D) ▸ IsNilpotent.isUnit_one_sub ⟨k * l + 1, hnil⟩
  have hD : IsUnit D := (Module.End.isUnit_iff D).mpr (shuffleSignEquiv R k l U).bijective
  have hmul : (shuffleCosetMap ρ * D) * D = shuffleCosetMap ρ := by
    have hD : D * D = 1 :=
      LinearMap.ext (shuffleSignEquiv_shuffleSignEquiv (R := R) (k := k) (l := l) (U := U))
    rw [mul_assoc, hD, mul_one]
  LinearEquiv.ofBijective (shuffleCosetMap ρ) ((Module.End.isUnit_iff _).mp (hmul ▸ hBD.mul hD))

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` expands {lean}`f` as
$`\sum_S T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, f(S))`. -/
theorem shuffleCosetEquiv_apply
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (f : ShuffleMask k l → U) :
    shuffleCosetEquiv k ρ f =
      ∑ S : ShuffleMask k l,
        shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
          (Pi.single ShuffleMask.initial (f S)) :=
  shuffleCosetMap_apply ρ f

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` sends
{lean}`(Pi.single S u : ShuffleMask k l → U)` to
$`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, u)`. -/
@[simp]
theorem shuffleCosetEquiv_single
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleCosetEquiv k ρ (Pi.single S u) =
      shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) := by
  rw [shuffleCosetEquiv, LinearEquiv.ofBijective_apply, shuffleCosetMap, LinearMap.lsum_piSingle,
    LinearMap.comp_apply, LinearMap.single_apply]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` sends the coset vector
$`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, u)` back to
{lean}`(Pi.single S u : ShuffleMask k l → U)`. -/
@[simp]
theorem shuffleCosetEquiv_symm_Tw_toPerm_single_initial
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    (shuffleCosetEquiv k ρ).symm
        (shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
          (Pi.single ShuffleMask.initial u)) =
      Pi.single S u := by
  rw [← shuffleCosetEquiv_single, LinearEquiv.symm_apply_apply]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` fixes vectors supported on
the initial mask. -/
@[simp]
theorem shuffleCosetEquiv_symm_single_initial
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (u : U) :
    (shuffleCosetEquiv k ρ).symm (Pi.single ShuffleMask.initial u) =
      Pi.single ShuffleMask.initial u := by
  simpa using shuffleCosetEquiv_symm_Tw_toPerm_single_initial (k := k) ρ ShuffleMask.initial u

variable (k) in
/-- *The PBW coset basis of $`\operatorname{Sh}_k(U)`* associated to a basis {lean}`b` of {lean}`U`:
the vectors
$`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, b(i))` for
$`(S, i)` in {lean}`ShuffleMask k l × ι` form an {lean}`R`-basis of $`\operatorname{Sh}_k(U)`. -/
noncomputable def shuffleCosetBasis {ι : Type*}
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (b : Module.Basis ι R U) :
    Module.Basis (ShuffleMask k l × ι) R (ShuffleMask k l → U) :=
  ((Pi.basis fun _ : ShuffleMask k l ↦ b).reindex
    (Equiv.sigmaEquivProd (ShuffleMask k l) ι)).map (shuffleCosetEquiv k ρ)

/-- At $`(S, i)`, {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis` is
$`T_{\operatorname{toPerm}(S)} \cdot \operatorname{Pi.single}(\operatorname{initial}, b(i))`. -/
@[simp]
theorem shuffleCosetBasis_apply {ι : Type*}
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (b : Module.Basis ι R U)
    (p : ShuffleMask k l × ι) :
    shuffleCosetBasis k ρ b p =
      shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) p.1.toPerm)
        (Pi.single ShuffleMask.initial (b p.2)) := by
  simp [shuffleCosetBasis]

/-- Coordinates in {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetBasis` are the coordinates of the
inverse coset image in {lean}`b`. -/
@[simp]
theorem shuffleCosetBasis_repr_apply {ι : Type*}
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (b : Module.Basis ι R U)
    (f : ShuffleMask k l → U) (p : ShuffleMask k l × ι) :
    (shuffleCosetBasis k ρ b).repr f p = b.repr ((shuffleCosetEquiv k ρ).symm f p.1) p.2 := by
  simp [shuffleCosetBasis]

end CosetBasis

/-! ### The unsigned shuffle module -/

section UnsignedShuffle

variable {R : Type*} [CommRing R] {q : Rˣ} {k l : ℕ}
variable {U : Type*} [AddCommGroup U] [Module R U]

variable (k) in
/-- *The unsigned shuffle module*: {lean}`TauCeti.TypeAHeckeAlgebra.shuffleRep k ρ` conjugated by
the mask-length sign gauge {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv`. Adjacent masks differ
in length by $`1`, so conjugating by $`(-1)^{\operatorname{length}(S)}` flips the off-diagonal signs
$`-1` of {name}`shuffleRep` to $`+1`, turning the mixed block $`[[q - q^{-1}, -1], [-1, 0]]` into
$`[[q - q^{-1}, 1], [1, 0]]`. -/
noncomputable def unsignedShuffleRep
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    TypeAHeckeAlgebra R q (k + l) →ₐ[R] Module.End R (ShuffleMask k l → U) :=
  (shuffleSignEquiv R k l U).conjAlgEquiv R |>.toAlgHom.comp (shuffleRep k ρ)

/-- {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep` conjugates {name}`shuffleRep` by
{name}`shuffleSignEquiv`. -/
theorem unsignedShuffleRep_apply
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (x : TypeAHeckeAlgebra R q (k + l)) :
    unsignedShuffleRep k ρ x =
      (shuffleSignEquiv R k l U).toLinearMap ∘ₗ shuffleRep k ρ x ∘ₗ
        (shuffleSignEquiv R k l U).toLinearMap := by
  refine LinearMap.ext fun f ↦ funext fun S ↦ ?_
  simp [unsignedShuffleRep, LinearEquiv.conjAlgEquiv_apply]

/-- Pointwise evaluation of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep` at a mask
{lean}`S`. -/
theorem unsignedShuffleRep_apply_apply
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (x : TypeAHeckeAlgebra R q (k + l)) (f : ShuffleMask k l → U) (S : ShuffleMask k l) :
    unsignedShuffleRep k ρ x f S =
      (-1 : R) ^ S.length • shuffleRep k ρ x (shuffleSignEquiv R k l U f) S := by
  simp [unsignedShuffleRep_apply]

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv` intertwines {name}`shuffleRep` and
{name}`unsignedShuffleRep`. -/
theorem shuffleSignEquiv_comp_shuffleRep
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (x : TypeAHeckeAlgebra R q (k + l)) :
    (shuffleSignEquiv R k l U).toLinearMap ∘ₗ shuffleRep k ρ x =
      unsignedShuffleRep k ρ x ∘ₗ (shuffleSignEquiv R k l U).toLinearMap := by
  refine LinearMap.ext fun f ↦ funext fun S ↦ ?_
  rw [unsignedShuffleRep_apply]
  simp

/-- When both {lean}`i` and $`i + 1` are selected in {lean}`S`, {lean}`T q i` acts by {lean}`q` at
{lean}`S` in {name}`unsignedShuffleRep`. -/
@[simp]
theorem unsignedShuffleRep_T_apply_of_mem_of_mem
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) {i : Fin (k + l - 1)}
    {S : ShuffleMask k l} (ha : BraidGroup.strand i ∈ S.val) (hb : BraidGroup.strandSucc i ∈ S.val)
    (f : ShuffleMask k l → U) :
    unsignedShuffleRep k ρ (T q i) f S = (q : R) • f S := by
  simp [unsignedShuffleRep_apply_apply, ha, hb, smul_comm ((-1 : R) ^ S.length) (q : R)]

/-- When {lean}`i` is selected and $`i + 1` is not, {lean}`T q i` acts at {lean}`S` in
{name}`unsignedShuffleRep` by $`(q - q^{-1}) \cdot f(S) + f(\operatorname{swap}(S, i, i + 1))`, with
a $`+` sign on the exchange term. -/
@[simp]
theorem unsignedShuffleRep_T_apply_of_mem_of_notMem
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) {i : Fin (k + l - 1)}
    {S : ShuffleMask k l} (ha : BraidGroup.strand i ∈ S.val) (hb : BraidGroup.strandSucc i ∉ S.val)
    (f : ShuffleMask k l → U) :
    unsignedShuffleRep k ρ (T q i) f S =
      ((q : R) - ↑q⁻¹) • f S + f (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) := by
  simp [unsignedShuffleRep_apply_apply, ha, hb,
    ShuffleMask.length_swap_of_mem_of_notMem (by simp) ha hb, pow_succ, smul_add,
    smul_comm ((-1 : R) ^ S.length) ((q : R) - ↑q⁻¹)]

/-- When {lean}`i` is not selected and $`i + 1` is selected, {lean}`T q i` acts at {lean}`S` in
{name}`unsignedShuffleRep` by $`f(\operatorname{swap}(S, i, i + 1))`, with no $`-` sign. -/
@[simp]
theorem unsignedShuffleRep_T_apply_of_notMem_of_mem
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) {i : Fin (k + l - 1)}
    {S : ShuffleMask k l} (ha : BraidGroup.strand i ∉ S.val) (hb : BraidGroup.strandSucc i ∈ S.val)
    (f : ShuffleMask k l → U) :
    unsignedShuffleRep k ρ (T q i) f S =
      f (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) := by
  rw [unsignedShuffleRep_apply_apply, shuffleRep_T_apply_of_notMem_of_mem ρ ha hb,
    ← ShuffleMask.length_swap_add_one_of_notMem_of_mem (by simp) ha hb]
  simp [pow_succ]

/-- When neither {lean}`i` nor $`i + 1` is selected in {lean}`S`, {lean}`T q i` acts at {lean}`S` in
{name}`unsignedShuffleRep` by the compressed $`H_l`-generator
$`T(q, \operatorname{restIndex}(S, i))`. -/
@[simp]
theorem unsignedShuffleRep_T_apply_of_notMem_of_notMem
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) {i : Fin (k + l - 1)}
    {S : ShuffleMask k l} (ha : BraidGroup.strand i ∉ S.val) (hb : BraidGroup.strandSucc i ∉ S.val)
    (f : ShuffleMask k l → U) :
    unsignedShuffleRep k ρ (T q i) f S =
      ρ (T q ⟨S.restIndex (BraidGroup.strand i),
        ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩) (f S) := by
  simp [unsignedShuffleRep_apply_apply, ha, hb]

/-- *Sign-free monomial action of inverse shuffle words*: in {name}`unsignedShuffleRep`, the inverse
shuffle word of {lean}`S` sends {lean}`(Pi.single ShuffleMask.initial u : ShuffleMask k l → U)`
directly to {lean}`(Pi.single S u : ShuffleMask k l → U)`, with no $`(-1)` sign. -/
theorem unsignedShuffleRep_shuffleInvWord_single_initial
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    unsignedShuffleRep k ρ (shuffleInvWord q S) (Pi.single ShuffleMask.initial u) =
      Pi.single S u := by
  simp [unsignedShuffleRep_apply, shuffleRep_shuffleInvWord_single_initial]

/-- *Sign-free leading coefficient of $`T_{\operatorname{toPerm}(S)}`*: in
{name}`unsignedShuffleRep`, $`T_{\operatorname{toPerm}(S)}` sends
{lean}`(Pi.single ShuffleMask.initial u : ShuffleMask k l → U)` to a function with value {lean}`u`
at {lean}`S`. -/
theorem unsignedShuffleRep_Tw_toPerm_single_initial_apply_self
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    unsignedShuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) S = u := by
  simp [unsignedShuffleRep_apply_apply, shuffleRep_Tw_toPerm_single_initial_apply_self]

end UnsignedShuffle

end TauCeti.TypeAHeckeAlgebra
