/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
public import TauCeti.Algebra.TypeAHeckeAlgebra.CycleWord
import scripts.DocRoles

set_option doc.verso true

/-!
# Cycle-block words span the cocenter of a Hecke stage

Let $`H_n` be the stage of the first $`n` strands of the infinite type-A Hecke algebra
({name}`TauCeti.InfiniteTypeAHeckeAlgebra.stage`), which is the Hecke algebra on $`n` strands
({name}`TauCeti.TypeAHeckeAlgebra.stageEquiv`). Its _cocenter_ is the cyclic quotient
$`\operatorname{cyclicQuotient}(R, H_n) = H_n / [H_n, H_n]` of $`H_n` by the $`R`-linear span
$`\operatorname{commutatorSubmodule}(R, H_n)` of the commutators $`x \cdot y - y \cdot x`; this span
is not an ideal. Its image in the infinite algebra is
{forward}`TauCeti.InfiniteTypeAHeckeAlgebra.stageCommutatorSpan`, which is where the arguments of
this file take place. A linear map on $`H_n` is a trace exactly when it kills this span, so trace
functionals on $`H_n` are the linear functionals on the cocenter.

Write $`g_i = q \cdot T i` and let $`\zeta_m = g_{m-2} \cdot \cdots \cdot g_0` be the cycle word on
$`m` strands ({name}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleWord`). For a list $`[m_1, \ldots, m_k]`
of block sizes, the cycle-block word ({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlockWord`)
places $`\zeta_{m_1}, \ldots, \zeta_{m_k}` on consecutive disjoint blocks of strands:
$`\zeta_{m_1} \cdot \operatorname{shift}(m_1, \zeta_{m_2}) \cdot \operatorname{shift}(m_1 + m_2, \zeta_{m_3}) \cdot \cdots`.
For a partition $`\lambda` of $`n`, the element $`\zeta_\lambda`
({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock`) is the cycle-block word of the parts
$`\lambda_1 \ge \lambda_2 \ge \cdots` of $`\lambda`. It is the element $`q^{n - k} \cdot T_w`
attached to the permutation $`w` with these consecutive cycles, where $`k` is the number of parts,
although that identification is not needed here.

The main result,
{forward}`TauCeti.InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_stageCommutatorSpan`, says that the
classes of the elements $`\zeta_\lambda`, for $`\lambda` a partition of $`n`, span the cocenter of
$`H_n`, over every commutative ring and for every unit $`q`. Consequently two trace functionals on
$`H_n` agree as soon as they agree on every $`\zeta_\lambda`
({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.trace_eq_of_cycleBlock_values`). This is the spanning
half of the theorem that these classes form a basis of the cocenter; their linear independence, over
an infinite integral domain and for parameters at which the $`Q`-integers $`[d]_Q`, $`d \le n`, are
nonzero, is proved in {module -checked}`TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basis`.

A linear functional $`\tau` on the infinite type-A Hecke algebra is _block multiplicative_ when
$`\tau(x \cdot \operatorname{shift}(a, y)) = \tau(x) \cdot \tau(y)` for every $`x` in the stage of
the first $`a` strands and every $`y`. Such a functional is determined on each $`\zeta_\lambda` by
its values on the cycle words, so two tracial, block-multiplicative functionals agreeing on every
cycle word $`\zeta_m` are equal
({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.towerTrace_eq_of_cycleChain_values`). The
block-multiplicativity hypothesis is essential: the values on the cycle words alone do not determine
an arbitrary trace. In particular a tracial, block-multiplicative functional with the cycle values
$`(q \cdot z)^{m - 1}` of a Markov trace is that Markov trace
({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.eq_of_map_cycleWord`).

The same comparison holds for families of functionals on the finite Hecke algebras
$`\operatorname{TypeAHeckeAlgebra}(R, q, n)`, with block multiplicativity taken along the block maps
$`(x, y) \mapsto \operatorname{castAdd}(x) \cdot \operatorname{natAdd}(y)`
({forward}`TauCeti.TypeAHeckeAlgebra.trace_eq_of_cycleWord_values`). Such a family need not be
compatible with the tower maps, as for the weighted traces of tensor representations whose weights
are not normalized.

The proof has two steps. First, along the decomposition $`H_{n+1} = H_n + H_n T_{n-1} H_n`, every
element of $`H_n` is congruent modulo commutators to a combination of cycle-block words of
compositions of $`n`, with blocks in arbitrary order. Second, reordering the blocks does not change
the class of a cycle-block word: for $`x \in H_a` and $`y \in H_b`, the element
$`x \cdot \operatorname{shift}(a, y)` is conjugate in $`{H_{a+}}_b` to
$`y \cdot \operatorname{shift}(b, x)`
({forward}`TauCeti.InfiniteTypeAHeckeAlgebra.mul_shift_sub_mul_shift_mem_stageCommutatorSpan`). The
conjugating element is the positive lift of the permutation exchanging the two blocks, the product
of the descending words $`T(b + k - 1) \cdot \cdots \cdot T(k)` for $`k < a`, which moves the first
$`a` strands past the next $`b` strands.

## Main definitions

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.stageCommutatorSpan`: the span of the commutators of
  $`H_n`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlockWord`: the cycle-block word of a list of
  block sizes.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock`: the element $`\zeta_\lambda` of a
  partition $`\lambda`.

## Main results

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.mul_shift_sub_mul_shift_mem_stageCommutatorSpan`:
  elements on two consecutive blocks of strands may be exchanged modulo commutators.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlockWord_sub_mem_stageCommutatorSpan`: permuting
  the blocks of a cycle-block word does not change its class in the cocenter.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_stageCommutatorSpan` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_commutatorSubmodule`: the elements
  $`\zeta_\lambda` span the cocenter of $`H_n`, in the infinite algebra and in the stage itself.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.trace_eq_of_cycleBlock_values` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.trace_apply_eq_of_cycleBlock_values`: trace
  functionals on $`H_n` agreeing on every $`\zeta_\lambda` agree on $`H_n`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.towerTrace_eq_of_cycleChain_values`: tracial,
  block-multiplicative functionals agreeing on all cycle words are equal.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.eq_of_map_cycleWord`: a tracial,
  block-multiplicative functional with the cycle values of a Markov trace is that Markov trace.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_cycleBlock`: a Markov trace with
  parameter $`z` takes the value $`\prod_i (q \cdot z)^{\lambda_i - 1}` on $`\zeta_\lambda`.
* {forward}`TauCeti.TypeAHeckeAlgebra.apply_stageEquiv_symm_cycleBlock`: a family of functionals on
  the finite Hecke algebras, multiplicative along the block maps, takes the value
  $`\varphi(0, 1) \cdot \prod_i \varphi(\zeta_{\lambda_i})` on $`\zeta_\lambda`.
* {forward}`TauCeti.TypeAHeckeAlgebra.exists_sub_sum_mem_commutatorSubmodule`: every element of the
  Hecke algebra on $`n` strands is a combination of the preimages of the elements $`\zeta_\lambda`
  modulo commutators.
* {forward}`TauCeti.TypeAHeckeAlgebra.trace_eq_of_cycleWord_values`: on the finite Hecke algebras,
  two families of trace functionals which are multiplicative along the block maps
  {name}`TauCeti.TypeAHeckeAlgebra.castAdd` and {name}`TauCeti.TypeAHeckeAlgebra.natAdd` and agree
  on all cycle words are equal, without any compatibility with the tower maps.

## References

* V. F. R. Jones, _Hecke algebra representations of braid groups and link polynomials_,
  Ann. of Math. 126 (1987), 335–388, Section 5, for the reduction of traces along
  $`H_{n+1} = H_n + H_n T_{n-1} H_n`.
* M. Geck and G. Pfeiffer, _Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras_,
  OUP (2000), Sections 8.2 and 8.4, where the classes of the elements $`T_w` of minimal length in
  the conjugacy classes of $`W` are shown to span (and to form a basis of) the cocenter.
* A. Ram, _A Frobenius formula for the characters of the Hecke algebras_, Invent. Math. 106
  (1991), 461–488, for the cycle-block words $`\zeta_\lambda`.
-/

public section

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ}

section Commutators

variable (R q) in
/-- The {lean}`R`-linear span of the commutators $`x \cdot y - y \cdot x` of elements $`x`, $`y` of
the stage of the first {lean}`n` strands, as a submodule of the infinite algebra: the image of the
commutator submodule of the stage. The quotient of the stage by it is the cocenter of the stage. -/
def stageCommutatorSpan (n : ℕ) : Submodule R (InfiniteTypeAHeckeAlgebra R q) :=
  (commutatorSubmodule R (stage R q n)).map (stage R q n).val.toLinearMap

variable (R q) in
/-- The commutator span of a stage is the image of the commutator submodule of the stage. -/
theorem stageCommutatorSpan_def (n : ℕ) :
    stageCommutatorSpan R q n =
      (commutatorSubmodule R (stage R q n)).map (stage R q n).val.toLinearMap :=
  (rfl)

/-- An element lies in the commutator span of the stage {lean}`n` exactly when it is (the image of)
an element of the commutator submodule of the stage. -/
theorem mem_stageCommutatorSpan_iff {n : ℕ} {x : InfiniteTypeAHeckeAlgebra R q} :
    x ∈ stageCommutatorSpan R q n ↔
      ∃ c ∈ commutatorSubmodule R (stage R q n), (c : InfiniteTypeAHeckeAlgebra R q) = x :=
  Iff.rfl

/-- A commutator of two elements of the stage {lean}`n` lies in the commutator span of that stage.
-/
theorem mul_sub_mul_mem_stageCommutatorSpan {n : ℕ} {x y : InfiniteTypeAHeckeAlgebra R q}
    (hx : x ∈ stage R q n) (hy : y ∈ stage R q n) :
    x * y - y * x ∈ stageCommutatorSpan R q n :=
  ⟨_, mul_sub_mul_mem_commutatorSubmodule R _ ⟨x, hx⟩ ⟨y, hy⟩, rfl⟩

/-- The commutator span of the stage {lean}`n` is contained in a submodule exactly when every
commutator of two elements of the stage is. -/
theorem stageCommutatorSpan_le_iff {n : ℕ} {p : Submodule R (InfiniteTypeAHeckeAlgebra R q)} :
    stageCommutatorSpan R q n ≤ p ↔ ∀ x ∈ stage R q n, ∀ y ∈ stage R q n, x * y - y * x ∈ p := by
  rw [stageCommutatorSpan, Submodule.map_le_iff_le_comap, ← Submodule.ker_mkQ p,
    ← LinearMap.ker_comp, commutatorSubmodule_le_ker_iff]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val, Subtype.forall, Submodule.ker_mkQ,
    MulMemClass.coe_mul]

/-- The commutator span of a stage is contained in the stage. -/
theorem stageCommutatorSpan_le_toSubmodule_stage (n : ℕ) :
    stageCommutatorSpan R q n ≤ Subalgebra.toSubmodule (stage R q n) :=
  stageCommutatorSpan_le_iff.2 fun _ hx _ hy ↦ by
    rw [Subalgebra.mem_toSubmodule]
    exact sub_mem (mul_mem hx hy) (mul_mem hy hx)

/-- The commutator spans increase with the number of strands. -/
theorem stageCommutatorSpan_mono : Monotone (stageCommutatorSpan R q) :=
  fun _ _ hmn ↦ stageCommutatorSpan_le_iff.2 fun _ hx _ hy ↦
    mul_sub_mul_mem_stageCommutatorSpan (stage_mono hmn hx) (stage_mono hmn hy)

/-- A linear map kills the commutator span of the stage {lean}`n` exactly when it is a trace on that
stage. -/
theorem stageCommutatorSpan_le_ker_iff {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] M} :
    stageCommutatorSpan R q n ≤ LinearMap.ker τ ↔
      ∀ x ∈ stage R q n, ∀ y ∈ stage R q n, τ (x * y) = τ (y * x) := by
  simp only [stageCommutatorSpan_le_iff, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Multiplying the shift by {lean}`a` of a commutator of the stage {lean}`k` on the left by an
element of the stage {lean}`a` gives a commutator of the stage $`a + k`. -/
theorem mul_shift_mem_stageCommutatorSpan_left {a k : ℕ} {x c : InfiniteTypeAHeckeAlgebra R q}
    (hx : x ∈ stage R q a) (hc : c ∈ stageCommutatorSpan R q k) :
    x * shift R q a c ∈ stageCommutatorSpan R q (a + k) := by
  have h : stageCommutatorSpan R q k ≤ (stageCommutatorSpan R q (a + k)).comap
      (LinearMap.mulLeft R x ∘ₗ (shift R q a).toLinearMap) :=
    stageCommutatorSpan_le_iff.2 fun u hu v hv ↦ by
      have hU : shift R q a u ∈ stage R q (a + k) := by
        rw [Nat.add_comm]
        exact shift_mem_stage a hu
      have hV : shift R q a v ∈ stage R q (a + k) := by
        rw [Nat.add_comm]
        exact shift_mem_stage a hv
      -- `x * [U, V] = [U, x * V]`, since `x` commutes with `U`.
      have hxU := (commute_shift_of_mem_stage hx u).eq
      have key : x * shift R q a (u * v - v * u) =
          shift R q a u * (x * shift R q a v) - x * shift R q a v * shift R q a u := by
        rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, hxU, mul_assoc, mul_assoc]
      rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, key]
      exact mul_sub_mul_mem_stageCommutatorSpan hU
        (mul_mem (stage_mono (Nat.le_add_right a k) hx) hV)
  exact h hc

/-- Multiplying a commutator of the stage {lean}`k` on the right by the shift by {lean}`k` of an
element of the stage {lean}`m` gives a commutator of the stage $`k + m`. -/
theorem mul_shift_mem_stageCommutatorSpan_right {k m : ℕ} {c y : InfiniteTypeAHeckeAlgebra R q}
    (hc : c ∈ stageCommutatorSpan R q k) (hy : y ∈ stage R q m) :
    c * shift R q k y ∈ stageCommutatorSpan R q (k + m) := by
  have hY : shift R q k y ∈ stage R q (k + m) := by
    rw [Nat.add_comm]
    exact shift_mem_stage k hy
  have h : stageCommutatorSpan R q k ≤ (stageCommutatorSpan R q (k + m)).comap
      (LinearMap.mulRight R (shift R q k y)) := stageCommutatorSpan_le_iff.2 fun u hu v hv ↦ by
    -- `[u, v] * Y = [u, v * Y]`, since `Y` commutes with `u`.
    have huY := (commute_shift_of_mem_stage hu y).eq
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, sub_mul, mul_assoc u,
      mul_assoc v, huY, ← mul_assoc v]
    exact mul_sub_mul_mem_stageCommutatorSpan (stage_mono (Nat.le_add_right k m) hu)
      (mul_mem (stage_mono (Nat.le_add_right k m) hv) hY)
  exact h hc

end Commutators

section BlockSwap

/-- The positive lift of the permutation moving the first $`a` strands past the next $`b` strands:
$`\operatorname{blockSwap}(q, 0, b) = 1` and
$`\operatorname{blockSwap}(q, a + 1, b) = (T(b - 1) \cdot \cdots \cdot T(0)) \cdot \operatorname{shift}(1, \operatorname{blockSwap}(q, a, b))`.
-/
private def blockSwap (q : Rˣ) : ℕ → ℕ → InfiniteTypeAHeckeAlgebra R q
  | 0, _ => 1
  | a + 1, b => cosetRep q b 0 * shift R q 1 (blockSwap q a b)

private theorem blockSwap_zero (b : ℕ) : blockSwap q 0 b = 1 := by
  rw [blockSwap]

private theorem blockSwap_succ (a b : ℕ) :
    blockSwap q (a + 1) b = cosetRep q b 0 * shift R q 1 (blockSwap q a b) := by
  rw [blockSwap]

private theorem blockSwap_mem_stage (a b : ℕ) : blockSwap q a b ∈ stage R q (a + b) := by
  induction a with
  | zero => simpa only [blockSwap_zero] using one_mem _
  | succ a ih =>
    rw [blockSwap_succ]
    refine mul_mem (stage_mono (by omega) (cosetRep_mem_stage b 0)) ?_
    simpa only [Nat.add_right_comm a 1 b] using shift_mem_stage 1 ih

private theorem isUnit_blockSwap (a b : ℕ) :
    IsUnit (⟨blockSwap q a b, blockSwap_mem_stage a b⟩ : stage R q (a + b)) := by
  induction a with
  | zero =>
    simp only [blockSwap_zero]
    exact isUnit_one
  | succ a ih =>
    have e : (⟨blockSwap q (a + 1) b, blockSwap_mem_stage (a + 1) b⟩ : stage R q (a + 1 + b)) =
        Subalgebra.inclusion (stage_mono (by omega)) ⟨_, cosetRep_mem_stage b 0⟩ *
          Subalgebra.inclusion (stage_mono (by omega))
            ⟨_, shift_mem_stage 1 (blockSwap_mem_stage a b)⟩ :=
      Subtype.ext (blockSwap_succ a b)
    rw [e]
    exact ((isUnit_mk_cosetRep b 0).map _).mul ((isUnit_mk_shift 1 ih).map _)

/-- The block swap carries a generator crossing two of the last {lean}`b` strands to the
corresponding generator crossing two of the first {lean}`b` strands. -/
private theorem blockSwap_mul_T_add {a b j : ℕ} (hj : j + 1 < b) :
    blockSwap q a b * T q (a + j) = T q j * blockSwap q a b := by
  induction a generalizing j with
  | zero => rw [blockSwap_zero, Nat.zero_add, one_mul, mul_one]
  | succ a ih =>
    have hs : shift R q 1 (blockSwap q a b) * T q (a + 1 + j) =
        T q (j + 1) * shift R q 1 (blockSwap q a b) := by
      rw [show a + 1 + j = a + j + 1 by omega, ← shift_T 1 (a + j), ← map_mul, ih hj, map_mul,
        shift_T]
    rw [blockSwap_succ, mul_assoc, hs, ← mul_assoc, cosetRep_mul_T_succ (Nat.zero_le j)
      (by omega), mul_assoc]

/-- The block swap carries a generator crossing two of the first {lean}`a` strands to the
corresponding generator crossing two of the strands $`b, \ldots, a + b - 1`. -/
private theorem blockSwap_mul_T {a b i : ℕ} (hi : i + 1 < a) :
    blockSwap q a b * T q i = T q (i + b) * blockSwap q a b := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    rcases i with _ | i
    · -- The crossing `T 0` of the first two strands, which needs the two-block identity.
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hT : Commute (T q 0) (shift R q 2 (blockSwap q a b)) :=
        commute_shift_of_mem_stage (T_mem_stage (by omega)) _
      have hP : blockSwap q (a + 1 + 1) b =
          cosetRep q b 0 * cosetRep q (b + 1) 1 * shift R q 2 (blockSwap q a b) := by
        simp only [blockSwap_succ, map_mul, shift_shift, shift_cosetRep, Nat.zero_add, mul_assoc]
      rw [hP, Nat.zero_add]
      calc cosetRep q b 0 * cosetRep q (b + 1) 1 * shift R q 2 (blockSwap q a b) * T q 0
          = cosetRep q b 0 * cosetRep q (b + 1) 1 * T q 0 * shift R q 2 (blockSwap q a b) := by
            rw [mul_assoc, ← hT.eq, ← mul_assoc]
        _ = T q b * (cosetRep q b 0 * cosetRep q (b + 1) 1 * shift R q 2 (blockSwap q a b)) := by
            rw [cosetRep_mul_cosetRep_mul_T_zero]
            simp only [mul_assoc]
    · -- A crossing inside the shifted block, which commutes past `cosetRep q b 0`.
      have hs : shift R q 1 (blockSwap q a b) * T q (i + 1) =
          T q (i + 1 + b) * shift R q 1 (blockSwap q a b) := by
        rw [← shift_T 1 i, ← map_mul, ih (by omega), map_mul, shift_T,
          show i + b + 1 = i + 1 + b by omega]
      have hc : cosetRep q b 0 * T q (i + 1 + b) = T q (i + 1 + b) * cosetRep q b 0 :=
        (commute_T_of_mem_stage (by omega) (cosetRep_mem_stage b 0)).eq.symm
      rw [blockSwap_succ, mul_assoc, hs, ← mul_assoc, hc, mul_assoc]

/-- *Exchanging two blocks of strands.* For {lean}`x` in the stage {lean}`a` and {lean}`y` in the
stage {lean}`b`, the block swap conjugates $`x \cdot \operatorname{shift}(a, y)` to
$`y \cdot \operatorname{shift}(b, x)`. -/
private theorem blockSwap_mul_mul_shift {a b : ℕ} {x y : InfiniteTypeAHeckeAlgebra R q}
    (hx : x ∈ stage R q a) (hy : y ∈ stage R q b) :
    blockSwap q a b * (x * shift R q a y) = y * shift R q b x * blockSwap q a b := by
  have hX :
      stage R q a ≤ intertwiningSubalgebra (blockSwap q a b) (shift R q b) (AlgHom.id R _) :=
    stage_le_iff.2 fun i hi ↦ mem_intertwiningSubalgebra.2 <| by
      rw [AlgHom.id_apply, shift_T, blockSwap_mul_T hi]
  have hY :
      stage R q b ≤ intertwiningSubalgebra (blockSwap q a b) (AlgHom.id R _) (shift R q a) :=
    stage_le_iff.2 fun j hj ↦ mem_intertwiningSubalgebra.2 <| by
      rw [AlgHom.id_apply, shift_T, Nat.add_comm j a, blockSwap_mul_T_add hj]
  have hx' : blockSwap q a b * x = shift R q b x * blockSwap q a b := by
    simpa only [AlgHom.id_apply] using mem_intertwiningSubalgebra.1 (hX hx)
  have hy' : blockSwap q a b * shift R q a y = y * blockSwap q a b := by
    simpa only [AlgHom.id_apply] using mem_intertwiningSubalgebra.1 (hY hy)
  rw [← mul_assoc, hx', mul_assoc, hy', ← mul_assoc, (commute_shift_of_mem_stage hy x).eq]

end BlockSwap

section Exchange

/-- *Exchanging two blocks modulo commutators.* For {lean}`x` in the stage {lean}`a` and {lean}`y`
in the stage {lean}`b`, the element $`x \cdot \operatorname{shift}(a, y)`, with {lean}`x` on the
first {lean}`a` strands and {lean}`y` on the next {lean}`b`, is congruent modulo the commutators of
the stage $`a + b` to $`y \cdot \operatorname{shift}(b, x)`, with the two blocks exchanged. -/
theorem mul_shift_sub_mul_shift_mem_stageCommutatorSpan {a b : ℕ}
    {x y : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q a) (hy : y ∈ stage R q b) :
    x * shift R q a y - y * shift R q b x ∈ stageCommutatorSpan R q (a + b) := by
  obtain ⟨u, hu⟩ := isUnit_blockSwap (q := q) a b
  set P := blockSwap q a b
  set P' : InfiniteTypeAHeckeAlgebra R q :=
    (((u⁻¹ : (stage R q (a + b))ˣ) : stage R q (a + b)) : InfiniteTypeAHeckeAlgebra R q)
  have hP' : P' ∈ stage R q (a + b) := SetLike.coe_mem _
  have hP'P : P' * P = 1 := by
    simpa only [hu, MulMemClass.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val u.inv_mul
  have hPP' : P * P' = 1 := by
    simpa only [hu, MulMemClass.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val u.mul_inv
  set Z := y * shift R q b x
  have hZ : Z ∈ stage R q (a + b) :=
    mul_mem (stage_mono (Nat.le_add_left b a) hy) (shift_mem_stage b hx)
  -- `x * shift a y = P' * (Z * P)` and `Z = (Z * P) * P'`.
  have hX : x * shift R q a y = P' * (Z * P) := by
    rw [← blockSwap_mul_mul_shift hx hy, ← mul_assoc, hP'P, one_mul]
  have hZ' : P' * (Z * P) - Z = P' * (Z * P) - Z * P * P' := by rw [mul_assoc Z, hPP', mul_one]
  rw [hX, hZ']
  exact mul_sub_mul_mem_stageCommutatorSpan hP' (mul_mem hZ (blockSwap_mem_stage a b))

/-- A trace on the stage $`a + b` takes the same value on $`x \cdot \operatorname{shift}(a, y)` and
on $`y \cdot \operatorname{shift}(b, x)`, for {lean}`x` in the stage {lean}`a` and {lean}`y` in the
stage {lean}`b`. -/
theorem map_mul_shift_comm {M : Type*} [AddCommGroup M] [Module R M]
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] M} {a b : ℕ}
    (hτ : ∀ x ∈ stage R q (a + b), ∀ y ∈ stage R q (a + b), τ (x * y) = τ (y * x))
    {x y : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q a) (hy : y ∈ stage R q b) :
    τ (x * shift R q a y) = τ (y * shift R q b x) := by
  rw [← sub_eq_zero, ← map_sub]
  exact stageCommutatorSpan_le_ker_iff.2 hτ (mul_shift_sub_mul_shift_mem_stageCommutatorSpan hx hy)

end Exchange

section CycleBlockWord

variable (q) in
/-- The cycle-block word of a list $`[m_1, \ldots, m_k]` of block sizes: the cycle words
$`\zeta_{m_1}, \ldots, \zeta_{m_k}` placed on consecutive disjoint blocks of strands,
$`\zeta_{m_1} \cdot \operatorname{shift}(m_1, \zeta_{m_2}) \cdot \operatorname{shift}(m_1 + m_2, \zeta_{m_3}) \cdot \cdots`.
-/
def cycleBlockWord : List ℕ → InfiniteTypeAHeckeAlgebra R q
  | [] => 1
  | m :: l => cycleWord q m * shift R q m (cycleBlockWord l)

/-- The cycle-block word of the empty list is $`1`. -/
@[simp]
theorem cycleBlockWord_nil : cycleBlockWord q [] = 1 := by
  rw [cycleBlockWord]

/-- The cycle-block word of $`m :: l` is $`\zeta_m` followed by the shift by {lean}`m` of the
cycle-block word of {lean}`l`. -/
theorem cycleBlockWord_cons (m : ℕ) (l : List ℕ) :
    cycleBlockWord q (m :: l) = cycleWord q m * shift R q m (cycleBlockWord q l) := by
  rw [cycleBlockWord]

/-- The cycle-block word of a single block is the cycle word. -/
@[simp]
theorem cycleBlockWord_singleton (m : ℕ) : cycleBlockWord q [m] = cycleWord q m := by
  rw [cycleBlockWord_cons, cycleBlockWord_nil, map_one, mul_one]

/-- The cycle-block word of a concatenation is the cycle-block word of the first list followed by
the shifted cycle-block word of the second. -/
theorem cycleBlockWord_append (l l' : List ℕ) :
    cycleBlockWord q (l ++ l') = cycleBlockWord q l * shift R q l.sum (cycleBlockWord q l') := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.cons_append, cycleBlockWord_cons, cycleBlockWord_cons, ih, map_mul, shift_shift,
      List.sum_cons, mul_assoc]

/-- The cycle-block word of a list of block sizes lies in the stage of its total number of
strands. -/
theorem cycleBlockWord_mem_stage (l : List ℕ) : cycleBlockWord q l ∈ stage R q l.sum := by
  induction l with
  | nil => simpa only [cycleBlockWord_nil] using one_mem _
  | cons m l ih =>
    rw [cycleBlockWord_cons, List.sum_cons]
    refine mul_mem (stage_mono (Nat.le_add_right m l.sum) (cycleWord_mem_stage m)) ?_
    rw [Nat.add_comm]
    exact shift_mem_stage m ih

/-- *Reordering blocks.* Permuting the block sizes does not change the class of a cycle-block
word modulo the commutators of its stage. -/
theorem cycleBlockWord_sub_mem_stageCommutatorSpan {l l' : List ℕ} (h : l.Perm l') :
    cycleBlockWord q l - cycleBlockWord q l' ∈ stageCommutatorSpan R q l.sum := by
  induction h with
  | nil => simp
  | cons m _ ih =>
    rw [cycleBlockWord_cons, cycleBlockWord_cons, ← mul_sub, ← map_sub, List.sum_cons]
    exact mul_shift_mem_stageCommutatorSpan_left (cycleWord_mem_stage m) ih
  | swap m m' l =>
    have key : cycleBlockWord q (m' :: m :: l) - cycleBlockWord q (m :: m' :: l) =
        (cycleWord q m' * shift R q m' (cycleWord q m) -
          cycleWord q m * shift R q m (cycleWord q m')) *
          shift R q (m' + m) (cycleBlockWord q l) := by
      simp only [cycleBlockWord_cons, map_mul, shift_shift, sub_mul, mul_assoc, Nat.add_comm m m']
    rw [key, List.sum_cons, List.sum_cons, ← Nat.add_assoc]
    exact mul_shift_mem_stageCommutatorSpan_right
      (mul_shift_sub_mul_shift_mem_stageCommutatorSpan (cycleWord_mem_stage m')
        (cycleWord_mem_stage m))
      (cycleBlockWord_mem_stage l)
  | trans h₁ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel _ (cycleBlockWord q _)]
    exact add_mem ih₁ (h₁.sum_eq ▸ ih₂)

end CycleBlockWord

section CycleBlock

variable (q) in
/-- The element $`\zeta_\lambda` of a partition $`\lambda` of {lean}`n`: the cycle-block word of the
parts $`\lambda_1 \ge \lambda_2 \ge \cdots` of $`\lambda`, placing the cycle word
$`\zeta_{\lambda_i}` on the $`i`-th of consecutive disjoint blocks of strands. -/
def cycleBlock {n : ℕ} (μ : n.Partition) : InfiniteTypeAHeckeAlgebra R q :=
  cycleBlockWord q (μ.parts.sort (· ≥ ·))

/-- The element $`\zeta_\lambda` is the cycle-block word of the parts of $`\lambda` in nonincreasing
order. -/
theorem cycleBlock_def {n : ℕ} (μ : n.Partition) :
    cycleBlock q μ = cycleBlockWord q (μ.parts.sort (· ≥ ·)) := (rfl)

/-- The element $`\zeta_\lambda` of a partition of {lean}`n` lies in the stage of the first
{lean}`n` strands.
-/
theorem cycleBlock_mem_stage {n : ℕ} (μ : n.Partition) : cycleBlock q μ ∈ stage R q n := by
  have h := cycleBlockWord_mem_stage (q := q) (μ.parts.sort (· ≥ ·))
  rwa [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum] at h

/-- The cycle-block word of a list of positive block sizes with sum {lean}`n` is congruent modulo
the commutators of the stage {lean}`n` to the element $`\zeta_\lambda` of the partition $`\lambda`
with these parts.
-/
theorem cycleBlockWord_sub_cycleBlock_mem_stageCommutatorSpan {n : ℕ} {l : List ℕ}
    (hpos : ∀ m ∈ l, 0 < m) (hsum : l.sum = n) :
    cycleBlockWord q l -
        cycleBlock (n := n) q ⟨↑l, fun hm ↦ hpos _ hm, by rw [Multiset.sum_coe, hsum]⟩ ∈
      stageCommutatorSpan R q n := by
  have h := cycleBlockWord_sub_mem_stageCommutatorSpan (q := q)
    (Multiset.coe_eq_coe.1 (Multiset.sort_eq (↑l : Multiset ℕ) (· ≥ ·))).symm
  rw [hsum] at h
  rwa [cycleBlock_def]

/-- The submodule of the stage $`n + 1` spanned modulo commutators by the products of an element of
the stage $`j \le n` with the cycle word on the remaining $`n + 1 - j` strands. -/
private def lastCycleSpan (n : ℕ) : Submodule R (InfiniteTypeAHeckeAlgebra R q) :=
  Submodule.span R {z | ∃ j ≤ n, ∃ x ∈ stage R q j, z = x * shift R q j (cycleWord q (n + 1 - j))}
    ⊔ stageCommutatorSpan R q (n + 1)

/-- The rotation step of the reduction: for {lean}`b` and {lean}`e` in the stage $`a + 1` and
$`a < n`, the element $`b \cdot T(a) \cdot e \cdot \operatorname{cosetRep}(q, n, a + 1)` is
congruent modulo the commutators of the stage $`n + 1` to {lean}`e * b * cosetRep q n a`. -/
private theorem mul_T_mul_mul_cosetRep_sub_mem {a n : ℕ} (han : a < n)
    {b e : InfiniteTypeAHeckeAlgebra R q} (hb : b ∈ stage R q (a + 1))
    (he : e ∈ stage R q (a + 1)) :
    b * T q a * e * cosetRep q n (a + 1) - e * b * cosetRep q n a ∈
      stageCommutatorSpan R q (n + 1) := by
  have hbc : b * cosetRep q n (a + 1) = cosetRep q n (a + 1) * b := by
    rw [cosetRep_eq_smul_shift_cycleWord, mul_smul_comm, smul_mul_assoc,
      (commute_shift_of_mem_stage hb _).eq]
  have hle : a + 1 ≤ n + 1 := by omega
  have hbTe : b * T q a * e ∈ stage R q (n + 1) :=
    mul_mem (mul_mem (stage_mono hle hb) (T_mem_stage (by omega))) (stage_mono hle he)
  have hC : cosetRep q n (a + 1) ∈ stage R q (n + 1) := cosetRep_mem_stage n (a + 1)
  -- Rotate `cosetRep q n (a + 1)` to the front, then `e` to the front.
  have h₁ := mul_sub_mul_mem_stageCommutatorSpan hbTe hC
  have h₂ := mul_sub_mul_mem_stageCommutatorSpan
    (mul_mem (mul_mem (stage_mono hle hb) hC) (T_mem_stage (i := a) (by omega)))
    (stage_mono hle he)
  have e₁ : cosetRep q n (a + 1) * (b * T q a * e) = b * cosetRep q n (a + 1) * T q a * e := by
    rw [hbc]
    simp only [mul_assoc]
  have e₂ : e * (b * cosetRep q n (a + 1) * T q a) = e * b * cosetRep q n a := by
    rw [mul_assoc b, cosetRep_succ_mul_T han, mul_assoc]
  have key : b * T q a * e * cosetRep q n (a + 1) - e * b * cosetRep q n a =
      (b * T q a * e * cosetRep q n (a + 1) - cosetRep q n (a + 1) * (b * T q a * e)) +
        (b * cosetRep q n (a + 1) * T q a * e - e * (b * cosetRep q n (a + 1) * T q a)) := by
    rw [e₁, e₂]
    abel
  rw [key]
  exact add_mem h₁ h₂

/-- The reduction along $`H_{n+1} = H_n + H_n T_{n-1} H_n`: for {lean}`y` in the stage $`a + 1` and
$`a \le n`, the element {lean}`y * cosetRep q n a` lies in {lean}`lastCycleSpan (q := q) n`. -/
private theorem mul_cosetRep_mem_lastCycleSpan {a n : ℕ} (han : a ≤ n)
    {y : InfiniteTypeAHeckeAlgebra R q} (hy : y ∈ stage R q (a + 1)) :
    y * cosetRep q n a ∈ lastCycleSpan (q := q) n := by
  have hgen : ∀ {j}, j ≤ n → ∀ {x}, x ∈ stage R q j → x * cosetRep q n j ∈ lastCycleSpan n :=
    fun hj x hx ↦ by
      rw [cosetRep_eq_smul_shift_cycleWord, mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hj, x, hx,
        rfl⟩))
  induction a generalizing y with
  | zero =>
    have h0 : stage R q (0 + 1) = stage R q 0 := by
      rw [stage_eq_bot_of_le_one le_rfl, stage_eq_bot_of_le_one (Nat.zero_le 1)]
    exact hgen han (h0 ▸ hy)
  | succ a ih =>
    let P : Submodule R (InfiniteTypeAHeckeAlgebra R q) :=
      (lastCycleSpan n).comap (LinearMap.mulRight R (cosetRep q n (a + 1)))
    refine (toSubmodule_stage_add_two_le_iff (P := P)).2 ⟨fun b hb ↦ hgen han hb,
      fun b hb e he ↦ ?_⟩ hy
    -- `b * T a * e * cosetRep q n (a + 1) ≡ e * b * cosetRep q n a`, which is in the span by the
    -- inductive hypothesis.
    have h := mul_T_mul_mul_cosetRep_sub_mem (by omega : a < n) hb he
    have hm := ih (by omega) (mul_mem he hb)
    rw [Submodule.mem_comap, LinearMap.mulRight_apply,
      ← sub_add_cancel (b * T q a * e * cosetRep q n (a + 1)) (e * b * cosetRep q n a)]
    exact add_mem (Submodule.mem_sup_right h) hm

/-- The span of the cycle-block words of compositions of {lean}`n`, that is of lists of positive
block sizes with sum {lean}`n`. -/
private def compositionSpan (n : ℕ) : Submodule R (InfiniteTypeAHeckeAlgebra R q) :=
  Submodule.span R {z | ∃ l : List ℕ, (∀ m ∈ l, 0 < m) ∧ l.sum = n ∧ z = cycleBlockWord q l}

/-- Every element of the stage {lean}`n` is congruent modulo commutators to a combination of
cycle-block words of compositions of {lean}`n`. -/
private theorem toSubmodule_stage_le_compositionSpan_sup (n : ℕ) :
    Subalgebra.toSubmodule (stage R q n) ≤
      compositionSpan (q := q) n ⊔ stageCommutatorSpan R q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · -- On no strands the stage consists of the scalars, multiples of the empty word.
      intro x hx
      rw [Subalgebra.mem_toSubmodule, stage_eq_bot_of_le_one (Nat.zero_le 1), Algebra.mem_bot] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨[], by simp, rfl, by rw [cycleBlockWord_nil]⟩))
    · intro y hy
      have hy' := mul_cosetRep_mem_lastCycleSpan (q := q) le_rfl hy
      rw [cosetRep_self, mul_one] at hy'
      refine (sup_le (Submodule.span_le.2 ?_) le_sup_right :
        lastCycleSpan n ≤ compositionSpan (n + 1) ⊔ stageCommutatorSpan R q (n + 1)) hy'
      rintro _ ⟨j, hj, x, hx, rfl⟩
      -- Append the last block to each composition of `j` expressing `x`.
      have hle : compositionSpan j ⊔ stageCommutatorSpan R q j ≤
          (compositionSpan (n + 1) ⊔ stageCommutatorSpan R q (n + 1)).comap
            (LinearMap.mulRight R (shift R q j (cycleWord q (n + 1 - j)))) := by
        refine sup_le (Submodule.span_le.2 ?_) fun c hc ↦ ?_
        · rintro _ ⟨l, hpos, hsum, rfl⟩
          refine Submodule.mem_sup_left (Submodule.subset_span ⟨l ++ [n + 1 - j], ?_, ?_, ?_⟩)
          · simp only [List.mem_append, List.mem_singleton]
            rintro m (hm | rfl)
            exacts [hpos m hm, by omega]
          · rw [List.sum_append, hsum, List.sum_singleton]
            omega
          · rw [LinearMap.mulRight_apply, cycleBlockWord_append, hsum, cycleBlockWord_singleton]
        · have := mul_shift_mem_stageCommutatorSpan_right hc
            (cycleWord_mem_stage (q := q) (n + 1 - j))
          rw [show j + (n + 1 - j) = n + 1 by omega] at this
          exact Submodule.mem_sup_right this
      exact hle (ih j (by omega) hx)

/-- *The elements $`\zeta_\lambda` span the cocenter.* The stage of the first {lean}`n` strands is
spanned by the elements $`\zeta_\lambda`, for $`\lambda` a partition of {lean}`n`, together with its
commutators. -/
theorem span_cycleBlock_sup_stageCommutatorSpan (n : ℕ) :
    Submodule.span R (Set.range (cycleBlock (R := R) q (n := n))) ⊔ stageCommutatorSpan R q n =
      Subalgebra.toSubmodule (stage R q n) := by
  refine le_antisymm (sup_le (Submodule.span_le.2 ?_) (stageCommutatorSpan_le_toSubmodule_stage n))
    ((toSubmodule_stage_le_compositionSpan_sup n).trans
      (sup_le (Submodule.span_le.2 ?_) le_sup_right))
  · rintro _ ⟨μ, rfl⟩
    exact cycleBlock_mem_stage μ
  · rintro _ ⟨l, hpos, hsum, rfl⟩
    rw [← sub_add_cancel (cycleBlockWord q l) (cycleBlock (n := n) q ⟨↑l, fun hm ↦ hpos _ hm,
      by rw [Multiset.sum_coe, hsum]⟩)]
    exact add_mem (Submodule.mem_sup_right
      (cycleBlockWord_sub_cycleBlock_mem_stageCommutatorSpan hpos hsum))
      (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩))

/-- *The classes of the elements $`\zeta_\lambda` span the cocenter.* Inside the stage of the first
{lean}`n` strands, the elements $`\zeta_\lambda`, for $`\lambda` a partition of {lean}`n`, together
with the commutator submodule span everything: their classes span the cyclic quotient
$`H_n / [H_n, H_n]`. -/
theorem span_cycleBlock_sup_commutatorSubmodule (n : ℕ) :
    Submodule.span R (Set.range fun μ : n.Partition ↦
        (⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ : stage R q n)) ⊔
      commutatorSubmodule R (stage R q n) = ⊤ := by
  have h : (Submodule.span R (Set.range fun μ : n.Partition ↦
        (⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ : stage R q n)) ⊔
      commutatorSubmodule R (stage R q n)).map (stage R q n).val.toLinearMap =
        Subalgebra.toSubmodule (stage R q n) := by
    rw [Submodule.map_sup, Submodule.map_span, ← Set.range_comp]
    exact span_cycleBlock_sup_stageCommutatorSpan n
  refine eq_top_iff.2 fun z _ ↦ ?_
  have hz : (z : InfiniteTypeAHeckeAlgebra R q) ∈ Subalgebra.toSubmodule (stage R q n) := z.property
  rw [← h] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  rwa [← Subtype.val_injective hwz]

/-- Two linear maps on the infinite algebra which are traces on the stage of the first {lean}`n`
strands agree on that stage as soon as they agree on the element $`\zeta_\lambda` of every partition
$`\lambda` of {lean}`n`. -/
theorem trace_apply_eq_of_cycleBlock_values {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {τ τ' : InfiniteTypeAHeckeAlgebra R q →ₗ[R] M}
    (hτ : ∀ x ∈ stage R q n, ∀ y ∈ stage R q n, τ (x * y) = τ (y * x))
    (hτ' : ∀ x ∈ stage R q n, ∀ y ∈ stage R q n, τ' (x * y) = τ' (y * x))
    (h : ∀ μ : n.Partition, τ (cycleBlock q μ) = τ' (cycleBlock q μ))
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q n) : τ x = τ' x := by
  have hle : Submodule.span R (Set.range (cycleBlock (R := R) q (n := n))) ⊔
      stageCommutatorSpan R q n ≤ LinearMap.ker (τ - τ') := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨μ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, h μ, sub_self]
    · exact stageCommutatorSpan_le_ker_iff.2 fun x hx y hy ↦ by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, hτ x hx y hy, hτ' x hx y hy]
  rw [span_cycleBlock_sup_stageCommutatorSpan] at hle
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  exact hle hx

/-- *Traces are determined by their values on the elements $`\zeta_\lambda`.* Two trace functionals
on the stage of the first {lean}`n` strands are equal as soon as they agree on the element
$`\zeta_\lambda` of every partition $`\lambda` of {lean}`n`. -/
theorem trace_eq_of_cycleBlock_values {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {τ τ' : stage R q n →ₗ[R] M} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτ' : ∀ x y, τ' (x * y) = τ' (y * x))
    (h : ∀ μ : n.Partition,
      τ ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ = τ' ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) :
    τ = τ' := by
  have hle : Submodule.span R (Set.range fun μ : n.Partition ↦
        (⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ : stage R q n)) ⊔
      commutatorSubmodule R (stage R q n) ≤ LinearMap.ker (τ - τ') := by
    refine sup_le (Submodule.span_le.2 ?_) ((commutatorSubmodule_le_ker_iff _).2 fun x y ↦ ?_)
    · rintro _ ⟨μ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, h μ, sub_self]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, hτ, hτ']
  rw [span_cycleBlock_sup_commutatorSubmodule, top_le_iff, LinearMap.ker_eq_top,
    sub_eq_zero] at hle
  exact hle

/-- *Cycle words determine block-multiplicative traces.* Two tracial linear functionals on the
infinite type-A Hecke algebra, both multiplicative on disjoint blocks of strands, are equal as
soon as they agree on every cycle word $`\zeta_m`. -/
theorem towerTrace_eq_of_cycleChain_values {τ τ' : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτ' : ∀ x y, τ' (x * y) = τ' (y * x))
    (hτm : ∀ {a x}, x ∈ stage R q a → ∀ y, τ (x * shift R q a y) = τ x * τ y)
    (hτm' : ∀ {a x}, x ∈ stage R q a → ∀ y, τ' (x * shift R q a y) = τ' x * τ' y)
    (h : ∀ m, τ (cycleWord q m) = τ' (cycleWord q m)) : τ = τ' := by
  -- Block multiplicativity gives agreement on every cycle-block word.
  have hl : ∀ l, τ (cycleBlockWord q l) = τ' (cycleBlockWord q l) := by
    intro l
    induction l with
    | nil => simpa only [cycleWord_zero, cycleBlockWord_nil] using h 0
    | cons m l ih =>
      rw [cycleBlockWord_cons, hτm (cycleWord_mem_stage m), hτm' (cycleWord_mem_stage m), h, ih]
  ext x
  obtain ⟨n, hx⟩ := exists_mem_stage x
  exact trace_apply_eq_of_cycleBlock_values (fun x _ y _ ↦ hτ x y) (fun x _ y _ ↦ hτ' x y)
    (fun _ ↦ hl _) hx

end CycleBlock

namespace IsMarkovTrace

variable {z : R} {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}

/-- A Markov trace with parameter {lean}`z` takes the value $`\prod_i (q \cdot z)^{m_i - 1}` on the
cycle-block word of $`[m_1, \ldots, m_k]`. -/
theorem map_cycleBlockWord (hτ : IsMarkovTrace z τ) (l : List ℕ) :
    τ (cycleBlockWord q l) = (l.map fun m ↦ ((q : R) * z) ^ (m - 1)).prod := by
  induction l with
  | nil => rw [cycleBlockWord_nil, hτ.map_one, List.map_nil, List.prod_nil]
  | cons m l ih =>
    rw [cycleBlockWord_cons, hτ.map_mul_shift (cycleWord_mem_stage m), hτ.map_cycleWord, ih,
      List.map_cons, List.prod_cons]

/-- A Markov trace with parameter {lean}`z` takes the value $`\prod_i (q \cdot z)^{\lambda_i - 1}`
on the element $`\zeta_\lambda` of a partition $`\lambda`. -/
theorem map_cycleBlock (hτ : IsMarkovTrace z τ) {n : ℕ} (μ : n.Partition) :
    τ (cycleBlock q μ) = (μ.parts.map fun m ↦ ((q : R) * z) ^ (m - 1)).prod := by
  rw [cycleBlock_def, hτ.map_cycleBlockWord, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq]

/-- A tracial, block-multiplicative linear functional taking the value $`(q \cdot z)^{m - 1}` on
every cycle word $`\zeta_m` is the Markov trace with parameter {lean}`z`. -/
theorem eq_of_map_cycleWord {τ' : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}
    (hτ : IsMarkovTrace z τ) (hτ' : ∀ x y, τ' (x * y) = τ' (y * x))
    (hτm' : ∀ {a x}, x ∈ stage R q a → ∀ y, τ' (x * shift R q a y) = τ' x * τ' y)
    (h : ∀ m, τ' (cycleWord q m) = ((q : R) * z) ^ (m - 1)) : τ' = τ :=
  towerTrace_eq_of_cycleChain_values hτ' hτ.map_mul_comm hτm' hτ.map_mul_shift
    fun m ↦ by rw [h, hτ.map_cycleWord]

end IsMarkovTrace

end InfiniteTypeAHeckeAlgebra

namespace TypeAHeckeAlgebra

open InfiniteTypeAHeckeAlgebra (stage cycleBlockWord cycleBlock cycleBlock_mem_stage)

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- *Block-multiplicative functionals on cycle-block words.* A family of functionals on the
finite Hecke algebras which is multiplicative along the block maps takes, on an element whose image
in the infinite algebra is the cycle-block word of $`[m_1, \ldots, m_k]`, the value
$`\varphi(0, 1) \cdot \prod_i \varphi(\zeta_{m_i})`. -/
theorem apply_eq_mul_prod_of_toInfinite_eq_cycleBlockWord
    {φ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    (hφm : ∀ a b x y, φ (a + b) (castAdd R q a b x * natAdd R q a b y) = φ a x * φ b y)
    (l : List ℕ) :
    ∀ {n} (_ : l.sum = n) (x : TypeAHeckeAlgebra R q n),
      toInfinite R q n x = cycleBlockWord q l →
        φ n x = φ 0 1 * (l.map fun m ↦ φ m (cycleWord q m)).prod := by
  induction l with
  | nil =>
    rintro n hn x hx
    rw [List.sum_nil] at hn
    subst hn
    obtain rfl : x = 1 := toInfinite_injective R q 0 (by
      rw [hx, InfiniteTypeAHeckeAlgebra.cycleBlockWord_nil, map_one])
    rw [List.map_nil, List.prod_nil, mul_one]
  | cons m l ih =>
    rintro n hn x hx
    rw [List.sum_cons] at hn
    subst hn
    -- The second block is the preimage of the cycle-block word of `l` in its stage.
    set y := (stageEquiv R q l.sum).symm
      ⟨cycleBlockWord q l, InfiniteTypeAHeckeAlgebra.cycleBlockWord_mem_stage l⟩
    have hy : toInfinite R q l.sum y = cycleBlockWord q l := toInfinite_stageEquiv_symm_apply _
    obtain rfl : x = castAdd R q m l.sum (cycleWord q m) * natAdd R q m l.sum y :=
      toInfinite_injective R q _ (by
        rw [hx, InfiniteTypeAHeckeAlgebra.cycleBlockWord_cons, map_mul, toInfinite_castAdd,
          toInfinite_natAdd, toInfinite_cycleWord, hy])
    rw [hφm, ih rfl y hy, List.map_cons, List.prod_cons, mul_left_comm]

/-- *Block-multiplicative functionals on the elements $`\zeta_\lambda`.* A family of functionals on
the finite Hecke algebras which is multiplicative along the block maps takes, on the preimage in the
Hecke algebra on {lean}`n` strands of the element $`\zeta_\lambda` of a partition $`\lambda` of
{lean}`n`, the value $`\varphi(0, 1) \cdot \prod_i \varphi(\zeta_{\lambda_i})`. -/
theorem apply_stageEquiv_symm_cycleBlock {φ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    (hφm : ∀ a b x y, φ (a + b) (castAdd R q a b x * natAdd R q a b y) = φ a x * φ b y)
    {n : ℕ} (μ : n.Partition) :
    φ n ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) =
      φ 0 1 * (μ.parts.map fun m ↦ φ m (cycleWord q m)).prod := by
  rw [apply_eq_mul_prod_of_toInfinite_eq_cycleBlockWord hφm (μ.parts.sort (· ≥ ·))
      (by rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]) _
      (by
        rw [toInfinite_stageEquiv_symm_apply]
        exact InfiniteTypeAHeckeAlgebra.cycleBlock_def μ),
    ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- *The elements $`\zeta_\lambda` span the cocenter of the finite Hecke algebra.* Every element of
the Hecke algebra on {lean}`n` strands is congruent, modulo its commutator submodule, to a
combination of the preimages of the elements $`\zeta_\lambda`, for $`\lambda` a partition of
{lean}`n`. -/
theorem exists_sub_sum_mem_commutatorSubmodule {n : ℕ} (x : TypeAHeckeAlgebra R q n) :
    ∃ c : n.Partition → R, x - ∑ μ, c μ •
        (stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ ∈
      commutatorSubmodule R (TypeAHeckeAlgebra R q n) := by
  have hx : stageEquiv R q n x ∈ Submodule.span R (Set.range fun μ : n.Partition ↦
      (⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ : InfiniteTypeAHeckeAlgebra.stage R q n)) ⊔
        commutatorSubmodule R (InfiniteTypeAHeckeAlgebra.stage R q n) := by
    rw [InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_commutatorSubmodule]
    trivial
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 hy
  refine ⟨c, ?_⟩
  rw [← algEquiv_apply_mem_commutatorSubmodule_iff (stageEquiv R q n), map_sub, map_sum]
  simpa only [map_smul, AlgEquiv.apply_symm_apply, ← hyk, add_sub_cancel_left] using hk

/-- *Cycle words determine block-multiplicative traces on the finite Hecke algebras.* Two families
of trace functionals on the Hecke algebras on {lean}`n` strands, both multiplicative along the block
maps $`(x, y) \mapsto \operatorname{castAdd}(x) \cdot \operatorname{natAdd}(y)`, agree on every
Hecke algebra as soon as they agree on every cycle word $`\zeta_m`. No compatibility with the tower
maps is needed. -/
theorem trace_eq_of_cycleWord_values {φ φ' : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    (hφ : ∀ n x y, φ n (x * y) = φ n (y * x)) (hφ' : ∀ n x y, φ' n (x * y) = φ' n (y * x))
    (hφm : ∀ a b x y, φ (a + b) (castAdd R q a b x * natAdd R q a b y) = φ a x * φ b y)
    (hφm' : ∀ a b x y, φ' (a + b) (castAdd R q a b x * natAdd R q a b y) = φ' a x * φ' b y)
    (h : ∀ m, φ m (cycleWord q m) = φ' m (cycleWord q m)) (n : ℕ) : φ n = φ' n := by
  -- Transport both families to the stage, where the cocenter comparison applies.
  let ψ (φ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R) : stage R q n →ₗ[R] R :=
    φ n ∘ₗ (stageEquiv R q n).symm.toLinearMap
  have hψ (φ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R) (hφ : ∀ n x y, φ n (x * y) = φ n (y * x))
      (x y : stage R q n) : ψ φ (x * y) = ψ φ (y * x) := by
    simp only [ψ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hφ]
  have key : ψ φ = ψ φ' := InfiniteTypeAHeckeAlgebra.trace_eq_of_cycleBlock_values
    (hψ φ hφ) (hψ φ' hφ') fun μ ↦ by
      have h₀ : φ 0 1 = φ' 0 1 := by simpa using h 0
      simp only [ψ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        apply_stageEquiv_symm_cycleBlock hφm, apply_stageEquiv_symm_cycleBlock hφm', h, h₀]
  ext x
  simpa [ψ] using LinearMap.congr_fun key (stageEquiv R q n x)

end TypeAHeckeAlgebra

end TauCeti
