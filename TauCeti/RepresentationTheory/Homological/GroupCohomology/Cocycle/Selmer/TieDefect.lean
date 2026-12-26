/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Module.ScalarDifference
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
import Mathlib.LinearAlgebra.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tie relations and kernel-length bounds for cocycle Selmer modules

Let $`G` be a topological space with multiplication, $`O` a commutative ring, $`A` an $`O`-algebra,
$`\rho : G \to A`, and $`V` an $`A`-module (hence an $`O`-module via $`O \to A`). Given elements
$`\gamma, \varphi : G` and a slope $`s : O`, the *tie relation* $`c(\gamma) = s \cdot c(\varphi)` is
encoded by the finitely supported relation
$`\operatorname{cocycleTieRelation}(A, \gamma, \varphi, s) = \operatorname{single}(\gamma, 1) - \operatorname{single}(\varphi, \operatorname{algebraMap}(O, A, s))`.

When a cocycle $`c` satisfies the commutation identity
$`(\rho \varphi - 1) \cdot c \gamma = (\rho \gamma - 1) \cdot c \varphi` (which arises at a tame
auxiliary prime from $`c(\varphi \cdot \gamma) = c(\gamma \cdot \varphi)`), and $`\rho \gamma` acts
on $`c \varphi` by $`1 + s \cdot y` while either $`s = 0` or $`\rho \varphi` acts on $`c \varphi` by
$`1 + y`, the tie defect $`c \gamma - s \cdot c \varphi` is killed by $`\rho \varphi - 1`
({name}`TauCeti.sub_one_smul_sub_smul_eq_zero`).

More generally, if a finite family of tie defects $`c(\gamma_i) - s_i \cdot c(\varphi_i)` of every
cocycle $`c` in $`\operatorname{cocycleSelmerModule}(O, V, \rho, X, L)` is annihilated by
$`O`-linear maps $`T_i` from $`V` to $`V`, then the quotient of the Selmer module by the submodule
obeying all those tie relations embeds into $`\prod_i \ker(T_i)`, bounding its length by
$`\sum_i \operatorname{length}_O(\ker(T_i))`
({forward}`TauCeti.length_quotient_cocycleSelmerModule_tie_le`). Over a discrete valuation ring $`O`
with coefficients $`(O / (a))^n` and $`T_i` given by square matrices $`M_i`, combining with
{name}`Matrix.length_ker_le_addVal_det` bounds this colength by
$`\sum_i \operatorname{addVal}_O(\det(M_i))`.

## Main definitions

* {forward}`TauCeti.cocycleTieRelation`: the relation
  $`\operatorname{single}(\gamma, 1) - \operatorname{single}(\varphi, \operatorname{algebraMap}(O, A, s))`,
  a finitely supported function from $`G` to $`A`, encoding $`c \gamma = s \cdot c \varphi`.

## Main results

* {forward}`TauCeti.cocycleTieRelation_def` and {forward}`TauCeti.cocycleTieRelation_zero`: defining
  formula and evaluation at slope $`0`.
* {forward}`TauCeti.linearCombination_cocycleTieRelation`: evaluating
  {forward (full := TauCeti.cocycleTieRelation)}`cocycleTieRelation` on $`c` gives
  $`c \gamma - s \cdot c \varphi`.
* {name}`TauCeti.sub_one_smul_eq_of_cocycle_comm`:
  $`c \varphi + \rho \varphi \cdot c \gamma = c \gamma + \rho \gamma \cdot c \varphi` gives
  $`(\rho \varphi - 1) \cdot c \gamma = (\rho \gamma - 1) \cdot c \varphi`.
* {name}`TauCeti.inv_sub_one_smul_eq_of_commute`: passes
  $`(\rho \varphi - 1) \cdot c \gamma = (\rho \gamma - 1) \cdot c \varphi` from $`\varphi` to
  $`\varphi^{-1}` when $`\rho \varphi^{-1}` commutes with $`\rho \gamma`.
* {name}`TauCeti.sub_one_smul_sub_smul_eq_zero`: annihilates the tie defect $`u - s \cdot v` by
  $`\Phi - 1`.
* {forward}`TauCeti.mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff`: characterizes
  membership in a cocycle Selmer module with tie relations adjoined.
* {forward}`TauCeti.length_quotient_cocycleSelmerModule_tie_le`: bounds the colength of imposing a
  finite family of tie relations by the sum of the kernel lengths of the annihilating operators.
* {forward}`TauCeti.length_quotient_cocycleSelmerModule_tie_le_sum_addVal_det`: discrete valuation
  ring matrix specialization over $`(O/(a))^n`.

## Provenance

Adapted from [src/New/Congruences/Selmer/Untied.lean][Untied] of https://github.com/lsernau/grh-lean
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC): the source's lemma on commuting cocycle values, its inversion lemma,
its lemma that Frobenius minus one annihilates the tie defect on a Selmer line,
its relative length bound by kernel lengths, and
its relative length bound for tied primes. Generalized here to an arbitrary ring $`A`,
$`O`-algebra structure, and {name}`TauCeti.cocycleSelmerModule`.

[Untied]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/Untied.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Finset IsDiscreteValuationRing LinearMap Matrix Module Submodule

namespace TauCeti

section Relations

variable {G O : Type*} (A : Type*) [CommSemiring O] [Ring A] [Algebra O A]

/-- The finitely supported relation
{lean}`(Finsupp.single γ 1 - Finsupp.single φ (algebraMap O A s) : G →₀ A)` encoding the tie
equation $`c \gamma = s \cdot c \varphi` on cocycles $`c : G \to V`. -/
def cocycleTieRelation (γ φ : G) (s : O) : G →₀ A :=
  Finsupp.single γ 1 - Finsupp.single φ (algebraMap O A s)

/-- Defining formula for {name}`TauCeti.cocycleTieRelation`. -/
theorem cocycleTieRelation_def (γ φ : G) (s : O) :
    cocycleTieRelation A γ φ s = Finsupp.single γ 1 - Finsupp.single φ (algebraMap O A s) :=
  (rfl)

/-- At slope $`0`, {name}`TauCeti.cocycleTieRelation` reduces to the single-element vanishing
relation {lean}`Finsupp.single γ 1`. -/
@[simp]
theorem cocycleTieRelation_zero (γ φ : G) :
    cocycleTieRelation A γ φ (0 : O) = Finsupp.single γ 1 := by
  simp [cocycleTieRelation]

/-- Evaluating {lean}`cocycleTieRelation A γ φ s` on a function $`c : G \to V` yields
{lean}`c γ - s • c φ`. -/
@[simp]
theorem linearCombination_cocycleTieRelation {V : Type*} [AddCommGroup V] [Module O V] [Module A V]
    [IsScalarTower O A V] (c : G → V) (γ φ : G) (s : O) :
    Finsupp.linearCombination A c (cocycleTieRelation A γ φ s) = c γ - s • c φ := by
  simp [cocycleTieRelation, algebraMap_smul]

end Relations

section SelmerMembership

variable {G O A V : Type*} [TopologicalSpace G] [Mul G] [CommSemiring O] [Ring A] [Algebra O A]
  [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- A function $`c : G \to V` lies in the cocycle Selmer module obtained by adjoining the tie
relations $`\operatorname{cocycleTieRelation}(A, \gamma_i, \varphi_i, s_i)` if and only if it lies
in the original cocycle Selmer module and satisfies $`c(\gamma_i) = s_i \cdot c(\varphi_i)` for
every $`i`. -/
theorem mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff {I : Type*}
    (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) (γ φ : I → G) (s : I → O) (c : G → V) :
    c ∈ cocycleSelmerModule O V ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i)) ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ ∀ i : I, c (γ i) = s i • c (φ i) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup A
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨hloc, hmul, hX, hrel⟩
    refine ⟨⟨hloc, hmul, hX, fun R hR ↦ hrel R (Or.inl hR)⟩, fun i ↦ ?_⟩
    exact sub_eq_zero.1 (by
      simpa only [linearCombination_cocycleTieRelation] using hrel _ (Or.inr ⟨i, rfl⟩))
  · rintro ⟨⟨hloc, hmul, hX, hrel⟩, htie⟩
    refine ⟨hloc, hmul, hX, ?_⟩
    rintro R (hR | ⟨i, rfl⟩)
    · exact hrel R hR
    · rw [linearCombination_cocycleTieRelation, htie i, sub_self]

end SelmerMembership

section SelmerLength

variable {G O A V : Type*} [TopologicalSpace G] [Mul G] [CommRing O] [Ring A] [Algebra O A]
  [AddCommGroup V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- *Tie-defect colength bound for cocycle Selmer modules.* Let {lean}`I` be a finite index set,
$`\gamma \varphi : I \to G`, $`s : I \to O`, and {lean}`T : I → V →ₗ[O] V`. If every cocycle $`c` in
{lean}`cocycleSelmerModule O V ρ X L` has $`T_i(c(\gamma_i) - s_i \cdot c(\varphi_i)) = 0` for all
$`i : I`, then imposing the tie relations $`c(\gamma_i) = s_i \cdot c(\varphi_i)` lowers the length
by at most {lean}`∑ i, Module.length O (LinearMap.ker (T i))`. -/
theorem length_quotient_cocycleSelmerModule_tie_le {I : Type*} [Fintype I]
    (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) (γ φ : I → G) (s : I → O) (T : I → V →ₗ[O] V)
    (hT : ∀ c ∈ cocycleSelmerModule O V ρ X L, ∀ i : I, T i (c (γ i) - s i • c (φ i)) = 0) :
    Module.length O (cocycleSelmerModule O V ρ X L ⧸
      (cocycleSelmerModule O V ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i))).comap
          (cocycleSelmerModule O V ρ X L).subtype) ≤
      ∑ i : I, Module.length O (LinearMap.ker (T i)) := by
  let Sel := cocycleSelmerModule O V ρ X L
  let L' := L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i)
  let evalTie : Sel →ₗ[O] (i : I) → LinearMap.ker (T i) :=
    { toFun c i := ⟨c.val (γ i) - s i • c.val (φ i), hT c.val c.property i⟩
      map_add' c₁ c₂ := by ext i; simp [smul_add, sub_add_sub_comm]
      map_smul' a c := by ext i; simp [smul_sub, smul_comm a] }
  have hker : LinearMap.ker evalTie = (cocycleSelmerModule O V ρ X L').comap Sel.subtype := by
    ext c
    simp only [LinearMap.mem_ker, funext_iff, Subtype.ext_iff, Pi.zero_apply, ZeroMemClass.coe_zero,
      Submodule.mem_comap, Submodule.coe_subtype, L', evalTie, LinearMap.coe_mk, AddHom.coe_mk,
      sub_eq_zero]
    rw [mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff]
    exact (and_iff_right c.property).symm
  calc Module.length O (Sel ⧸ (cocycleSelmerModule O V ρ X L').comap Sel.subtype)
      = Module.length O (Sel ⧸ LinearMap.ker evalTie) :=
        (Submodule.quotEquivOfEq _ _ hker.symm).length_eq
    _ = Module.length O (LinearMap.range evalTie) := evalTie.quotKerEquivRange.length_eq
    _ ≤ Module.length O ((i : I) → LinearMap.ker (T i)) :=
        Module.length_le_of_injective (LinearMap.range evalTie).subtype Subtype.val_injective
    _ = ∑ i : I, Module.length O (LinearMap.ker (T i)) := Module.length_pi_of_fintype O _

end SelmerLength

section DVR

variable {G O n I : Type*} [TopologicalSpace G] [Mul G] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Fintype n] [DecidableEq n] [Fintype I]

/-- *Discrete valuation ring specialization of {name}`length_quotient_cocycleSelmerModule_tie_le`.*
For coefficients {lean}`n → O ⧸ Ideal.span {a}` and square matrices {lean}`M : I → Matrix n n O`
annihilating the tie defects $`c(\gamma_i) - s_i \cdot c(\varphi_i)`, the colength of imposing the
tie relations is at most {lean}`∑ i, addVal O (M i).det`. -/
theorem length_quotient_cocycleSelmerModule_tie_le_sum_addVal_det
    (a : O) (ρ : G → Matrix n n O) (X : Set G) (L : Set (G →₀ Matrix n n O))
    (γ φ : I → G) (s : I → O) (M : I → Matrix n n O)
    (hM : ∀ c ∈ cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L, ∀ i : I,
      M i • (c (γ i) - s i • c (φ i)) = 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L ⧸
      (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation (Matrix n n O) (γ i) (φ i) (s i))).comap
          (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L).subtype) ≤
      ∑ i : I, addVal O (M i).det := by
  let B := O ⧸ Ideal.span {a}
  let T (i : I) : (n → B) →ₗ[O] (n → B) := Algebra.lsmul O O (n → B) (M i)
  refine (length_quotient_cocycleSelmerModule_tie_le ρ X L γ φ s T hM).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hker_eq : LinearMap.ker (T i) = (M i).ker B := by
    ext u
    simp [T, funext_iff, Matrix.Module.smul_apply]
  rw [hker_eq]
  exact (M i).length_ker_le_addVal_det a

end DVR

end TauCeti
