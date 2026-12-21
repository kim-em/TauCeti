/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Algebra.PeriodicSequences

import Mathlib.Data.Nat.Periodic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting and tensor exactness for periodic sequences

For a commutative semiring $`R` and an $`R`-algebra $`S`, evaluating a periodic sequence at $`0`
({forward}`TauCeti.periodicSequences.evalAt` applied to $`R`, $`S` and $`0`) is an $`R`-linear
retraction of {forward_lean}`TauCeti.periodicSequences.const R S`, and for every $`R`-module $`M`
the fixed points of $`\sigma \otimes M` on $`\operatorname{periodicSequences}(R, S) \otimes_{R} M`
are precisely the range of $`\operatorname{const} \otimes M`
({forward}`TauCeti.periodicSequences.rTensor_shift_eq_self_iff`, with no ring or torsion assumption
on $`S` and no flatness assumption on $`M`). The proof uses the residue-class embeddings
{forward}`TauCeti.periodicSequences.periodicIndicator` and the period-$`N` projection
{forward}`TauCeti.periodicSequences.periodProj`, which for $`N > 0` resolves any $`N`-periodic
sequence into its first $`N` coordinates (and is the zero map when $`N = 0`). When $`S` has torsion
underlying additive monoid ({name}`IsAddTorsion` $`S`) — in particular whenever $`(p : S) = 0` for a
positive integer $`p` — the partial-sum operator $`f \mapsto (k \mapsto \sum_{i < k} f(i))`
preserves periodicity and defines an $`R`-linear endomorphism
{forward}`TauCeti.periodicSequences.partialSums` of $`\operatorname{periodicSequences}(R, S)`.

When $`R` is a commutative ring and $`S` is a ring, $`\operatorname{const} \otimes M` and
$`(\sigma - 1) \otimes M` are exact at $`\operatorname{periodicSequences}(R, S) \otimes_{R} M` for
every $`R`-module $`M`. When in addition {name}`IsAddTorsion` $`S`,
$`\operatorname{evalAt}(R, S, 0)` and
{forward (full := TauCeti.periodicSequences.partialSums)}`partialSums` split the short exact
sequence
$`0 \to S \to \operatorname{periodicSequences}(R, S) \xrightarrow{\sigma - 1} \operatorname{periodicSequences}(R, S) \to 0`
over $`R`, making $`(\sigma - 1) \otimes M` surjective as well.

## Main definitions

* {forward}`TauCeti.periodicSequences.evalAt`: $`R`-linear evaluation at $`k : \mathbb{N}` on
  $`\operatorname{periodicSequences}(R, S)`.
* {forward}`TauCeti.periodicSequences.periodicIndicator`: for $`j : \operatorname{Fin}(N)`, the
  $`R`-linear embedding
  $`s \mapsto (k \mapsto \text{if } k \bmod N = j \text{ then } s \text{ else } 0)` of $`S` into
  $`\operatorname{periodicSequences}(R, S)`.
* {forward}`TauCeti.periodicSequences.periodProj`: for $`N > 0`, the $`R`-linear projection onto
  $`N`-periodic sequences
  $`f \mapsto \sum_{j : \operatorname{Fin}(N)} \operatorname{periodicIndicator}(R, S, N, j)(f(j))`
  (and the zero map when $`N = 0`).
* {forward}`TauCeti.periodicSequences.partialSums`: for {name}`IsAddTorsion` $`S`, the $`R`-linear
  partial-sum operator $`f \mapsto (k \mapsto \sum_{i < k} f(i))` on
  $`\operatorname{periodicSequences}(R, S)`.

## Main results

* {forward}`TauCeti.periodicSequences.evalAt_apply`,
  {forward}`TauCeti.periodicSequences.evalAt_comp_const`,
  {forward}`TauCeti.periodicSequences.evalAt_comp_shift`: coordinate evaluation and compatibility
  with {forward_lean (ns := TauCeti.periodicSequences)}`const` and
  {forward_lean (ns := TauCeti.periodicSequences)}`shift`.
* {forward}`TauCeti.periodicSequences.periodicIndicator_apply_val`,
  {forward}`TauCeti.periodicSequences.sum_periodicIndicator`,
  {forward}`TauCeti.periodicSequences.periodProj_apply_val`,
  {forward}`TauCeti.periodicSequences.periodProj_eq_self`,
  {forward}`TauCeti.periodicSequences.periodProj_periodic`,
  {forward}`TauCeti.periodicSequences.periodProj_eq_self_iff`,
  {forward}`TauCeti.periodicSequences.periodProj_periodProj`,
  {forward}`TauCeti.periodicSequences.periodProj_comp_periodProj`: evaluation of
  {forward (full := TauCeti.periodicSequences.periodicIndicator)}`periodicIndicator`,
  $`\sum_{j : \operatorname{Fin}(N)} \operatorname{periodicIndicator}(R, S, N, j) = \operatorname{const}(R, S)`
  (for $`N > 0`), evaluation of {forward (full := TauCeti.periodicSequences.periodProj)}`periodProj`
  (for $`N > 0`), $`N`-periodicity, fixed-point characterization (for $`N > 0`), and idempotence of
  {forward (full := TauCeti.periodicSequences.periodProj)}`periodProj`.
* {forward}`TauCeti.periodicSequences.rTensor_const_injective`,
  {forward}`TauCeti.periodicSequences.rTensor_shift_eq_self_iff`: over any commutative semiring $`R`
  and $`R`-algebra $`S`, $`\operatorname{const} \otimes M` is injective and the fixed points of
  $`\sigma \otimes M` are precisely the range of $`\operatorname{const} \otimes M`, for every
  $`R`-module $`M`.
* {forward}`TauCeti.periodicSequences.partialSums_apply_val`,
  {forward}`TauCeti.periodicSequences.shift_sub_id_comp_const`,
  {forward}`TauCeti.periodicSequences.shift_sub_id_comp_partialSums`,
  {forward}`TauCeti.periodicSequences.const_comp_evalAt_zero_add_partialSums_comp_shift_sub_id`: the
  $`R`-linear splitting identities for {forward_lean (ns := TauCeti.periodicSequences)}`const` and
  $`\sigma - 1`.
* {forward}`TauCeti.periodicSequences.rTensor_shift_sub_id_surjective`,
  {forward}`TauCeti.periodicSequences.rTensor_exact_const_shift_sub_id`: surjectivity of
  $`(\sigma - 1) \otimes M` (under {name}`IsAddTorsion` $`S`) and exactness of
  $`\operatorname{const} \otimes M` and $`(\sigma - 1) \otimes M`, for every $`R`-module $`M`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/PadicComparison/ToricTower.lean][ToricTower] (the source's lemma
  [`New.Variety.periodicSeq.koszulExact_shift`][ToricTower-448]). Generalized from
  $`O^\flat`-algebras (characteristic $`p`) to arbitrary $`R`-algebras $`S` (with
  {name}`CommSemiring` $`R` and {name}`Semiring` $`S`
  for {forward (full := TauCeti.periodicSequences.evalAt)}`evalAt`,
  {forward (full := TauCeti.periodicSequences.periodicIndicator)}`periodicIndicator`,
  {forward (full := TauCeti.periodicSequences.periodProj)}`periodProj`,
  {forward (full := TauCeti.periodicSequences.partialSums)}`partialSums`,
  {forward (full := TauCeti.periodicSequences.rTensor_const_injective)}`rTensor_const_injective`,
  and
  {forward (full := TauCeti.periodicSequences.rTensor_shift_eq_self_iff)}`rTensor_shift_eq_self_iff`,
  and {name}`IsAddTorsion` $`S` required only for
  {forward (full := TauCeti.periodicSequences.partialSums)}`partialSums` and surjectivity of
  $`(\sigma - 1) \otimes M`) and arbitrary universes.

[ToricTower]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean
[ToricTower-448]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L448
-/

public section

open Finset

namespace TauCeti.periodicSequences

section Semiring

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluation at index $`k : \mathbb{N}` on {lean}`periodicSequences R S`, as an {lean}`R`-linear
map. -/
def evalAt (k : ℕ) : periodicSequences R S →ₗ[R] S :=
  (LinearMap.proj k).comp (periodicSequences R S).toSubmodule.subtype

@[simp]
theorem evalAt_apply (k : ℕ) (f : periodicSequences R S) : evalAt R S k f = f.val k := by rfl

/-- Evaluating a constant sequence at any index {lean}`k` recovers the constant. -/
@[simp]
theorem evalAt_comp_const (k : ℕ) :
    (evalAt R S k).comp (const R S).toLinearMap = LinearMap.id := by
  ext c
  simp

/-- Evaluating a shifted sequence at {lean}`k` is evaluation at $`k + 1`. -/
@[simp]
theorem evalAt_comp_shift (k : ℕ) :
    (evalAt R S k).comp (shift R S).toLinearMap = evalAt R S (k + 1) := by
  ext f
  simp

/-- Tensoring the constant-sequence inclusion with any {lean}`R`-module {lean}`M` on the right is
injective, since {lean}`evalAt R S 0` provides an {lean}`R`-linear retraction. -/
theorem rTensor_const_injective (M : Type*) [AddCommMonoid M] [Module R M] :
    Function.Injective ((const R S).toLinearMap.rTensor M) := by
  refine Function.LeftInverse.injective (g := (evalAt R S 0).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, evalAt_comp_const, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- For {lean}`j : Fin N`, the {lean}`R`-linear embedding of {lean}`S` into
{lean}`periodicSequences R S` supported on the residue class $`k \bmod N = j`. -/
def periodicIndicator (N : ℕ) (j : Fin N) : S →ₗ[R] periodicSequences R S :=
  (ofFin R S N j.pos).toLinearMap.comp (LinearMap.single R (fun _ : Fin N ↦ S) j)

@[simp]
theorem periodicIndicator_apply_val (N : ℕ) (j : Fin N) (s : S) (k : ℕ) :
    (periodicIndicator R S N j s).val k = if k % N = j.val then s else 0 := by
  simp [periodicIndicator, Pi.single_apply, Fin.ext_iff]

/-- Summing the residue-class embeddings modulo $`N > 0` recovers the constant-sequence map. -/
theorem sum_periodicIndicator (N : ℕ) (hN : 0 < N) :
    ∑ j : Fin N, periodicIndicator R S N j = (const R S).toLinearMap := by
  refine LinearMap.ext fun s ↦ ?_
  calc (∑ j : Fin N, periodicIndicator R S N j) s
      = ofFin R S N hN (∑ j : Fin N, Pi.single j s) := by
        simp [periodicIndicator, map_sum]
    _ = ofFin R S N hN (Function.const (Fin N) s) :=
        congrArg (ofFin R S N hN) (Finset.univ_sum_single (Function.const (Fin N) s))
    _ = const R S s := ofFin_const N hN s

/-- For $`N > 0`, the {lean}`R`-linear projection onto {lean}`N`-periodic sequences resolving $`f`
into its first {lean}`N` coordinates via {name}`periodicIndicator`; for $`N = 0`, this is the zero
map. -/
def periodProj (N : ℕ) : periodicSequences R S →ₗ[R] periodicSequences R S :=
  ∑ j : Fin N, (periodicIndicator R S N j).comp (evalAt R S j.val)

@[simp]
theorem periodProj_apply_val (N : ℕ) (hN : 0 < N) (f : periodicSequences R S) (k : ℕ) :
    (periodProj R S N f).val k = f.val (k % N) := by
  have h : periodProj R S N f = ofFin R S N hN (fun j ↦ f.val j.val) := by
    calc periodProj R S N f
        = ofFin R S N hN (∑ j : Fin N, Pi.single j (f.val j.val)) := by
          simp [periodProj, periodicIndicator, map_sum]
      _ = ofFin R S N hN (fun j ↦ f.val j.val) := by
          rw [Finset.univ_sum_single (fun j : Fin N ↦ f.val j.val)]
  rw [h, ofFin_apply_val]

/-- For $`N > 0`, the period-{lean}`N` projection fixes every {lean}`N`-periodic sequence. -/
theorem periodProj_eq_self {N : ℕ} (hN : 0 < N) {f : periodicSequences R S}
    (hf : Function.Periodic f.val N) : periodProj R S N f = f := by
  ext k
  rw [periodProj_apply_val R S N hN, hf.map_mod_nat]

/-- The sequence {lean}`periodProj R S N f` is {lean}`N`-periodic for every $`N : \mathbb{N}`. -/
theorem periodProj_periodic (N : ℕ) (f : periodicSequences R S) :
    Function.Periodic (periodProj R S N f).val N := fun k ↦ by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp [periodProj_apply_val R S N hN, Nat.add_mod_right]

/-- For $`N > 0`, {lean}`periodProj R S N` fixes {lean}`f` if and only if {lean}`f` is
{lean}`N`-periodic. -/
theorem periodProj_eq_self_iff {N : ℕ} (hN : 0 < N) {f : periodicSequences R S} :
    periodProj R S N f = f ↔ Function.Periodic f.val N :=
  ⟨fun h ↦ h ▸ periodProj_periodic R S N f, periodProj_eq_self R S hN⟩

/-- {lean}`periodProj R S N` is idempotent for every $`N : \mathbb{N}`. -/
@[simp]
theorem periodProj_periodProj (N : ℕ) (f : periodicSequences R S) :
    periodProj R S N (periodProj R S N f) = periodProj R S N f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [periodProj]
  · exact periodProj_eq_self R S hN (periodProj_periodic R S N f)

/-- {lean}`periodProj R S N` is idempotent as an {lean}`R`-linear endomorphism. -/
@[simp]
theorem periodProj_comp_periodProj (N : ℕ) :
    (periodProj R S N).comp (periodProj R S N) = periodProj R S N :=
  LinearMap.ext (periodProj_periodProj R S N)

/-- Every tensor $`z : \operatorname{periodicSequences}(R, S) \otimes_{R} M` is fixed by
$`\operatorname{periodProj}(N') \otimes M` for all positive multiples $`N'` of some period $`N > 0`.
-/
theorem exists_rTensor_periodProj_eq_self (M : Type*) [AddCommMonoid M] [Module R M]
    (z : TensorProduct R (periodicSequences R S) M) :
    ∃ N > 0, ∀ (N' : ℕ), 0 < N' → N ∣ N' → (periodProj R S N').rTensor M z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    obtain ⟨N, hN, hf⟩ := mem_periodicSequences_iff.mp f.property
    refine ⟨N, hN, fun N' hN' ⟨d, hd⟩ ↦ ?_⟩
    have hf' : Function.Periodic f.val N' := (hd.trans (mul_comm N d)) ▸ hf.nat_mul d
    simp [LinearMap.rTensor_tmul, periodProj_eq_self R S hN' hf']
  | add y z hy hz =>
    obtain ⟨N₁, hN₁, hy⟩ := hy
    obtain ⟨N₂, hN₂, hz⟩ := hz
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun N' hN' hdiv ↦ ?_⟩
    rw [map_add, hy N' hN' (dvd_of_mul_right_dvd hdiv), hz N' hN' (dvd_of_mul_left_dvd hdiv)]

/-- Any tensor fixed by $`\sigma \otimes M` has the same image under
$`\operatorname{evalAt}(k) \otimes M` for every $`k : \mathbb{N}`. -/
theorem rTensor_evalAt_eq_of_rTensor_shift_eq_self (M : Type*) [AddCommMonoid M] [Module R M]
    {x : TensorProduct R (periodicSequences R S) M}
    (hx : (shift R S).toLinearMap.rTensor M x = x) (k : ℕ) :
    (evalAt R S k).rTensor M x = (evalAt R S 0).rTensor M x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← evalAt_comp_shift, LinearMap.rTensor_comp, LinearMap.comp_apply, hx, ih]

/-- The fixed points of $`\sigma \otimes M` on
$`\operatorname{periodicSequences}(R, S) \otimes_{R} M` are precisely the range of
$`\operatorname{const} \otimes M`, for every {lean}`R`-module {lean}`M`. -/
theorem rTensor_shift_eq_self_iff (M : Type*) [AddCommMonoid M] [Module R M]
    (x : TensorProduct R (periodicSequences R S) M) :
    (shift R S).toLinearMap.rTensor M x = x ↔
      x ∈ LinearMap.range ((const R S).toLinearMap.rTensor M) := by
  constructor
  · intro hx
    obtain ⟨N, hN, hfix⟩ := exists_rTensor_periodProj_eq_self R S M x
    refine ⟨(evalAt R S 0).rTensor M x, ?_⟩
    calc
      ((const R S).toLinearMap.rTensor M) ((evalAt R S 0).rTensor M x)
          = (∑ j : Fin N, (periodicIndicator R S N j).rTensor M)
              ((evalAt R S 0).rTensor M x) := by
            rw [← sum_periodicIndicator R S N hN, LinearMap.rTensor_sum]
      _ = ∑ j : Fin N, ((periodicIndicator R S N j).comp (evalAt R S j.val)).rTensor M x := by
            simp [LinearMap.rTensor_comp, rTensor_evalAt_eq_of_rTensor_shift_eq_self R S M hx]
      _ = (periodProj R S N).rTensor M x := by
            rw [periodProj, LinearMap.rTensor_sum, LinearMap.sum_apply]
      _ = x := hfix N hN dvd_rfl
  · rintro ⟨y, rfl⟩
    have hsc : (shift R S).toLinearMap.comp (const R S).toLinearMap = (const R S).toLinearMap := by
      rw [← AlgHom.comp_toLinearMap, shift_comp_const]
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hsc]

/-- For an {lean}`R`-algebra {lean}`S` with torsion underlying additive monoid, the partial-sum
operator $`f \mapsto (k \mapsto \sum_{i \in \operatorname{range}(k)} f(i))` preserves periodicity
and defines an {lean}`R`-linear endomorphism of {lean}`periodicSequences R S`. -/
def partialSums (hS : IsAddTorsion S) : periodicSequences R S →ₗ[R] periodicSequences R S where
  toFun f := ⟨fun k ↦ ∑ i ∈ range k, f.val i,
    mem_periodicSequences_iff.mpr <| mem_periodicSequencesAddSubmonoid_iff.mp <|
      periodicSequencesAddSubmonoid.partialSum_mem hS <|
        mem_periodicSequencesAddSubmonoid_iff.mpr <| mem_periodicSequences_iff.mp f.property⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    simp only [Subalgebra.coe_add, Pi.add_apply, sum_add_distrib]
  map_smul' r _ := Subtype.ext <| funext fun _ ↦ by
    simp only [RingHom.id_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_sum]

@[simp]
theorem partialSums_apply_val (hS : IsAddTorsion S) (f : periodicSequences R S) (k : ℕ) :
    (partialSums R S hS f).val k = ∑ i ∈ range k, f.val i := by rfl

end Semiring

section Torsion

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]

/-- Constant sequences lie in the kernel of $`\sigma - 1`, i.e.
$`(\sigma - 1) \circ \operatorname{const} = 0`. -/
@[simp]
theorem shift_sub_id_comp_const :
    ((shift R S).toLinearMap - LinearMap.id).comp (const R S).toLinearMap = 0 := by
  ext c k
  simp

/-- The partial-sum operator is a right inverse of $`\sigma - 1`, i.e.
$`(\sigma - 1) \circ \operatorname{partialSums} = \operatorname{id}`.
-/
@[simp]
theorem shift_sub_id_comp_partialSums (hS : IsAddTorsion S) :
    ((shift R S).toLinearMap - LinearMap.id).comp (partialSums R S hS) = LinearMap.id := by
  ext f k
  simp [sum_range_succ]

/-- The {lean}`R`-linear splitting identity
$`\operatorname{const} \circ \operatorname{evalAt}(0) + \operatorname{partialSums} \circ (\sigma - 1) = \operatorname{id}`.
-/
theorem const_comp_evalAt_zero_add_partialSums_comp_shift_sub_id (hS : IsAddTorsion S) :
    (const R S).toLinearMap.comp (evalAt R S 0) +
      (partialSums R S hS).comp ((shift R S).toLinearMap - LinearMap.id) = LinearMap.id := by
  ext f k
  simp [← sum_sub_distrib, sum_range_sub]

end Torsion

section Tensor

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
variable (M : Type*) [AddCommMonoid M] [Module R M]

/-- When {lean}`IsAddTorsion S`, $`(\sigma - 1) \otimes M` is surjective on
$`\operatorname{periodicSequences}(R, S) \otimes_{R} M` for every {lean}`R`-module {lean}`M`, with
section $`\operatorname{partialSums} \otimes M`. -/
theorem rTensor_shift_sub_id_surjective (hS : IsAddTorsion S) :
    Function.Surjective (((shift R S).toLinearMap - LinearMap.id).rTensor M) := by
  refine Function.RightInverse.surjective (g := (partialSums R S hS).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, shift_sub_id_comp_partialSums,
    LinearMap.rTensor_id, LinearMap.id_apply]

/-- The sequence
$`S \otimes_{R} M \to \operatorname{periodicSequences}(R, S) \otimes_{R} M \to \operatorname{periodicSequences}(R, S) \otimes_{R} M`
induced by {name}`const` and $`\sigma - 1` is exact for every {lean}`R`-module {lean}`M`. -/
theorem rTensor_exact_const_shift_sub_id :
    Function.Exact ((const R S).toLinearMap.rTensor M)
      (((shift R S).toLinearMap - LinearMap.id).rTensor M) := fun x ↦ by
  rw [LinearMap.rTensor_def, TensorProduct.map_sub_left_apply, ← LinearMap.rTensor_def,
    ← LinearMap.rTensor_def, LinearMap.rTensor_id, LinearMap.id_apply, sub_eq_zero]
  exact (rTensor_shift_eq_self_iff R S M x).trans LinearMap.mem_range

end Tensor

end TauCeti.periodicSequences
