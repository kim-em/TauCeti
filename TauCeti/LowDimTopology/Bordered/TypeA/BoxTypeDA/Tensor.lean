/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.StrictUnit
import TauCeti.Data.Fin.Cast
import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Identity
import scripts.DocRoles

set_option doc.verso true

/-!
# The box tensor product of a type $`A` module with a type $`DA` bimodule over the idempotents

Let $`M` be an $`A_\infty` right module over $`(B, dB)` whose operations vanish from some arity on,
and $`P = {}^B P_A` a type $`DA` bimodule ({name}`TauCeti.TypeDAStructure`) with generators $`Y`,
over a ring of characteristic two. The type $`A` module $`M \boxtimes P` of
{name}`TauCeti.TypeDAStructure.typeABoxModule` is built on all the row vectors $`\psi : Y \to M`,
standing for $`\sum_y \psi(y) \otimes y` over $`R`. The box tensor product of bordered Floer theory
is taken over the ring of idempotents of $`B`: the elementary tensor $`m \otimes y` only survives on
the summand $`m_2(m, \iota_B(\operatorname{idem}(y)))` of $`m`. This file passes to that tensor
product, and proves that the identity bimodule is a unit for it.

* *The box tensor product over the idempotents.* $`M \boxtimes_I P` is the submodule of row vectors
  with $`m_2(\psi(y), \iota_B(\operatorname{idem}(y))) = \psi(y)` for every generator $`y`
  ({forward}`TauCeti.TypeDAStructure.typeABoxTensor`). When $`M` is strictly unital and the
  idempotents are cycles, every operation of $`M \boxtimes P` preserves it
  ({forward}`TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`): in the matrix module of $`M`
  over $`Y`, the membership condition says that the diagonal unit
  $`\operatorname{diag}(\iota_B \circ \operatorname{idem})` fixes $`\psi`, and the operations of
  $`M \boxtimes P` are a twisted differential along the block matrix of $`P`, whose entries to $`y`
  lie in the summand of $`\iota_B(\operatorname{idem}(y))` on the right. So $`M \boxtimes_I P` is
  again an $`A_\infty` module over $`(A, dA)`
  ({forward}`TauCeti.TypeDAStructure.typeABoxTensorModule`), whose operations vanish from some arity
  on when those of $`P` do, so that it can be paired again.
* *The unit law.* Let the idempotents $`\iota s` of $`A` be orthogonal cycles summing to $`1`, and
  let $`[I]` be the identity bimodule ({name}`TauCeti.TypeDAStructure.identity`), with one generator
  $`s` at each idempotent and the single operation
  $`\delta^1_2(s, a) = \sum_t \iota s \cdot a \cdot \iota t \otimes t`. The block matrix of $`[I]`
  only has entries from $`x` to $`x + 1`, so the operations of $`M \boxtimes [I]` are those of the
  matrix module of $`M` along the matrices $`(\iota s \cdot a_l \cdot \iota t)_{s, t}`
  ({forward}`TauCeti.TypeDAStructure.typeABoxAct_identity_apply`). For a strictly unital $`M`, on
  $`M \boxtimes_I [I]` the units on the left of these inputs are absorbed by the previous input and
  by $`\psi`, and summing the units on the right gives $`a_l \cdot \sum_t \iota t = a_l`, so that
  $`\sum_s m_{n+1}(\psi, a_1, \ldots, a_n)(s) = m_{n+1}(\sum_s \psi s, a_1, \ldots, a_n)`
  ({forward}`TauCeti.TypeDAStructure.sum_typeABoxAct_identity_apply`). When moreover
  $`m_2(m, 1) = m`, the map $`\psi \mapsto \sum_s \psi s` is a linear equivalence
  $`M \boxtimes_I [I] \simeq M` with inverse $`m \mapsto (s \mapsto m_2(m, \iota s))`
  ({forward}`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`), and it intertwines the
  operations ({forward}`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`), so that both it
  and its inverse are strict morphisms of $`A_\infty` modules
  ({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded")}`TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`).

On all row vectors the unit law fails: $`M \boxtimes [I]` has the row vectors with $`\psi s` outside
the summand of $`\iota s`, the elementary tensors that vanish over the idempotents.

## Main definitions

* {forward}`TauCeti.TypeDAStructure.typeABoxTensor`: the row vectors of $`M \boxtimes_I P`.
* {forward}`TauCeti.TypeDAStructure.typeABoxTensorModule`: the $`A_\infty` module
  $`M \boxtimes_I P`.
* {forward}`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv`: the identification
  $`M \boxtimes_I [I] \simeq M`.

## Main results

* {forward}`TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`: the operations of
  $`M \boxtimes P` preserve $`M \boxtimes_I P`.
* {forward}`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxTensorModule_act_eq_zero`: the
  operations of $`M \boxtimes_I P` vanish from some arity on.
* {forward}`TauCeti.TypeDAStructure.typeABoxAct_identity_apply`: the operations of
  $`M \boxtimes [I]`.
* {forward}`TauCeti.TypeDAStructure.sum_typeABoxAct_identity_apply`: summing the components of the
  operations of $`M \boxtimes_I [I]`.
* {forward}`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`: $`M \boxtimes_I [I] \simeq M`
  intertwines the operations.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (box tensor products of type $`A` modules with type $`DA` bimodules over the idempotents, and the
  identity type $`DA` bimodule).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {M : Type*} [AddCommGroup M] [Module R M]

/-! ### The box tensor product over the idempotents -/

section BoxTensor

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y) (Mm : UngradedAInfinityRightModule dB M)

/-- The row vectors of the *box tensor product* $`M \boxtimes_I P` over the idempotents of a type
{lean}`A` module {lean}`M` with a type $`DA` bimodule {lean}`P`: the row vectors $`\psi : Y \to M`,
standing for $`\sum_y \psi(y) \otimes y`, with
$`m_2(\psi(y), \iota_B(\operatorname{idem}(y))) = \psi(y)` for every generator $`y`. For a strictly
unital module whose idempotents are cycles the operations of $`M \boxtimes P` preserve them
({forward}`TauCeti.TypeDAStructure.typeABoxAct_mem_typeABoxTensor`), and they form the $`A_\infty`
module {forward}`TauCeti.TypeDAStructure.typeABoxTensorModule`. -/
def typeABoxTensor : Submodule R (Y → M) where
  carrier := {ψ | ∀ y, Mm.act 1 (fun _ => ιB (P.idem y)) (ψ y) = ψ y}
  add_mem' {φ ψ} hφ hψ y := by simp [hφ y, hψ y]
  zero_mem' := by simp
  smul_mem' r φ hφ y := by simp [hφ y]

@[simp]
theorem mem_typeABoxTensor_iff {ψ : Y → M} :
    ψ ∈ P.typeABoxTensor Mm ↔ ∀ y, Mm.act 1 (fun _ => ιB (P.idem y)) (ψ y) = ψ y :=
  Iff.rfl

variable [DecidableEq Y] {P Mm}

/-- *The operations of $`M \boxtimes P` preserve $`M \boxtimes_I P`* when {lean}`M` is strictly
unital and its idempotents are cycles, over a ring of characteristic two. -/
theorem typeABoxAct_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    {ψ : Y → M} (hψ : ψ ∈ P.typeABoxTensor Mm) :
    P.typeABoxAct Mm n a ψ ∈ P.typeABoxTensor Mm := by
  -- In the matrix module of `M` over `Y`, membership says that the diagonal unit
  -- `diag (ιB ∘ idem)` fixes the row vector under `m₂`.
  have hfix (φ : Y → M) : (Mm.matrix Y).act 1 (fun _ => Matrix.diagonal fun y => ιB (P.idem y)) φ =
      φ ↔ φ ∈ P.typeABoxTensor Mm := by
    simp only [UngradedAInfinityRightModule.matrix_act, funext_iff,
      UngradedAInfinityRightModule.matrixAct_one_diagonal_apply, mem_typeABoxTensor_iff]
  have hD : dB.mapMatrix (Matrix.diagonal fun y => ιB (P.idem y)) = 0 := by
    rw [LinearMap.mapMatrix_apply, Matrix.diagonal_map (map_zero dB)]
    simp [hι]
  rw [← hfix, P.typeABoxAct_apply_eq_twistedDifferential Mm hK]
  refine (hMm.matrix Y).act_one_matrix_twistedDifferential_apply (Fin (n + 1)) (s := P.idem) hD
    (fun x => ?_) ?_
  · ext y y'
    rw [Matrix.mul_diagonal, P.blockMatrix_apply_mul_idem]
  · by_cases h0 : Fin.last n = 0
    · rw [h0, Pi.single_eq_same, hfix]
      exact hψ
    · rw [Pi.single_eq_of_ne h0, map_zero]

variable (P) in
/-- *The box tensor product $`M \boxtimes_I P` over the idempotents* of a strictly unital type
{lean}`A` module {lean}`M`, whose idempotents are cycles and whose operations vanish from some arity
on, with a type $`DA` bimodule {lean}`P`, over a ring of characteristic two: the restriction of the
$`A_\infty` module $`M \boxtimes P` ({name}`TauCeti.TypeDAStructure.typeABoxModule`) to the row
vectors of {name}`TauCeti.TypeDAStructure.typeABoxTensor`. -/
noncomputable def typeABoxTensorModule [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    UngradedAInfinityRightModule dA (P.typeABoxTensor Mm) :=
  (P.typeABoxModule Mm hM).restrict (P.typeABoxTensor Mm) fun n a _ hψ => by
    rw [typeABoxModule_act]
    exact typeABoxAct_mem_typeABoxTensor hMm hι hM.choose_spec n a hψ

/-- The operations of $`M \boxtimes_I P` are those of $`M \boxtimes P`. -/
@[simp]
theorem coe_typeABoxTensorModule_act_apply [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB)
    (hι : ∀ s, dB (ιB s) = 0) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor Mm) :
    ((P.typeABoxTensorModule hMm hι hM).act n a ψ : Y → M) = P.typeABoxAct Mm n a ψ := by
  rw [typeABoxTensorModule, UngradedAInfinityRightModule.coe_restrict_act_apply,
    typeABoxModule_act]

/-- The operations of $`M \boxtimes_I P` vanish from some arity on when those of {lean}`P` do, so
that $`M \boxtimes_I P` can be paired again. -/
theorem exists_forall_ge_typeABoxTensorModule_act_eq_zero [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ιB) (hι : ∀ s, dB (ιB s) = 0)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ L, ∀ l, L ≤ l → P.coeff l = 0) :
    ∃ K, ∀ k, K ≤ k → (P.typeABoxTensorModule hMm hι hM).act k = 0 := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM hP
  refine ⟨K, fun k hk => MultilinearMap.ext fun a => LinearMap.ext fun ψ => Subtype.ext ?_⟩
  have h := hK k hk
  rw [typeABoxModule_act] at h
  rw [coe_typeABoxTensorModule_act_apply, h]
  rfl

end BoxTensor

/-! ### The identity bimodule is a unit -/

section Identity

variable {d : A →ₗ[R] A} {S : Type*} {ι : S → A} [Fintype S] [DecidableEq S] [CharP R 2]
  {Mm : UngradedAInfinityRightModule d M} (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
  (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1)

/-- *The operations of $`M \boxtimes [I]`.* The block matrix of the identity bimodule only has
entries from $`x` to $`x + 1`, the matrices
$`\delta^1_2(a_{x+1}) = (\iota s \cdot a_{x+1} \cdot \iota t)_{s, t}`, so the only cut of
$`a_1, \ldots, a_n` contributing to $`m_{n+1}(\psi, a_1, \ldots, a_n)` is the cut into single
inputs: the operations of $`M \boxtimes [I]` are those of the matrix module of {lean}`M` along these
matrices. -/
theorem typeABoxAct_identity_apply {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (a : Fin n → A) (ψ : S → M) :
    (identity ι hd hι hιι hsum).typeABoxAct Mm n a ψ =
      Mm.matrixAct S n (fun l => (identity ι hd hι hιι hsum).coeff 1 fun _ => a l) ψ := by
  set P := identity ι hd hι hιι hsum
  -- A path from `0` to `n` taking steps of one is the identity.
  have hpath {k : ℕ} (x : Fin (k + 1) → Fin (n + 1)) (h0 : x 0 = 0)
      (hstep : ∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1) (t : Fin (k + 1)) :
      (x t : ℕ) = t :=
    (Fin.apply_eq_apply_zero_add_of_succ_eq (x := fun t => (x t : ℕ)) hstep t).trans
      (by simp only [h0, Fin.val_zero, Nat.zero_add])
  -- Every other path from `0` to `n` meets a vanishing entry.
  have hterm {k : ℕ} (x : Fin (k + 1) → Fin (n + 1)) (hx : x 0 = 0 ∧ x (Fin.last k) = Fin.last n)
      (hne : ¬(k = n ∧ ∀ t, (x t : ℕ) = t)) :
      (Mm.matrix S).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ)) ψ = 0 := by
    by_cases hs : ∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1
    · refine absurd ⟨?_, hpath x hx.1 hs⟩ hne
      have h := hpath x hx.1 hs (Fin.last k)
      rw [hx.2] at h
      simpa using h.symm
    · push Not at hs
      obtain ⟨t, ht⟩ := hs
      rw [((Mm.matrix S).act k).map_coord_zero t
        (identity_blockMatrix_apply_eq_zero hd hι hιι hsum a ht), LinearMap.zero_apply]
  rw [P.typeABoxAct_apply Mm hK]
  by_cases hn : n < K
  · rw [Finset.sum_eq_single n (fun k _ hk => Finset.sum_eq_zero fun x _ => by
        split_ifs with hx
        · exact hterm x hx fun h => hk h.1
        · rfl) (fun h => absurd (Finset.mem_range.mpr hn) h),
      Fintype.sum_eq_single (fun t => t) (fun x hx => by
        split_ifs with hx'
        · exact hterm x hx' fun h => hx (funext fun t => Fin.ext (h.2 t))
        · rfl), ite_eq_left ⟨rfl, rfl⟩, UngradedAInfinityRightModule.matrix_act]
    exact congrArg (fun F => Mm.matrixAct S n F ψ)
      (funext (identity_blockMatrix_castSucc_succ hd hι hιι hsum a))
  · rw [Mm.matrixAct_eq_zero_of_act_eq_zero S (hK n (by omega))]
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · exact hterm x hx fun h => by rw [Finset.mem_range] at hk; omega
    · rfl

/-- *Summing the components of the operations of $`M \boxtimes_I [I]`.* For a strictly unital module
{lean}`M` and a row vector {lean}`ψ` of $`M \boxtimes_I [I]`, the sum of the components of
$`m_{n+1}(\psi, a_1, \ldots, a_n)` is $`m_{n+1}(\sum_s \psi s, a_1, \ldots, a_n)`. Each path
$`s_0 \to s_1 \to \cdots \to s_n` contributes
$`m_{n+1}(\psi s_0, \iota s_0 a_1 \iota s_1, \ldots, \iota s_{n-1} a_n \iota s_n)`; the unit
$`\iota s_0` is absorbed by $`\psi s_0` and each $`\iota s_l` on the left of an input by the
previous input, and summing over the units $`\iota s_l` on the right gives
$`a_l \cdot \sum_t \iota t = a_l`. -/
theorem sum_typeABoxAct_identity_apply (hMm : Mm.IsStrictlyUnital ι) {K : ℕ}
    (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A) {ψ : S → M}
    (hψ : ψ ∈ (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    ∑ s, (identity ι hd hι hιι hsum).typeABoxAct Mm n a ψ s = Mm.act n a (∑ s, ψ s) := by
  simp only [mem_typeABoxTensor_iff, identity_idem] at hψ
  -- The sum of the components is the sum over all paths of generators.
  simp only [typeABoxAct_identity_apply hd hι hιι hsum hK,
    UngradedAInfinityRightModule.matrixAct_apply, identity_coeff_one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum]
  cases n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun c => Mm.act 0 c _) (Subsingleton.elim _ _)
  | succ n =>
    -- Absorb the units on the left of the inputs.
    have habs (u : Fin (n + 2) → S) :
        Mm.act (n + 1) (fun l => ι (u l.castSucc) * a l * ι (u l.succ)) (ψ (u 0)) =
          Mm.act (n + 1) (fun l => a l * ι (u l.succ)) (ψ (u 0)) := by
      simp_rw [mul_assoc]
      exact hMm.act_unit_mul hι (fun l => u l.castSucc) (fun l => a l * ι (u l.succ))
        (fun l => by rw [Fin.succ_castSucc, mul_assoc, hιι]) (hψ (u 0))
    simp only [habs]
    -- Sum over the units on the right of the inputs.
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [← LinearMap.sum_apply, ← MultilinearMap.map_sum (Mm.act (n + 1)) fun l t => a l * ι t]
    simp only [← Finset.mul_sum, hsum, mul_one]

/-- *The identity bimodule is a unit: $`M \boxtimes_I [I] \simeq M`.* For a strictly unital module
{lean}`M` with $`m_2(m, 1) = m`, over orthogonal idempotent cycles $`\iota s` summing to $`1`, the
map $`\psi \mapsto \sum_s \psi s` identifies the row vectors of $`M \boxtimes_I [I]` with {lean}`M`,
with inverse $`m \mapsto (s \mapsto m_2(m, \iota s))`. It intertwines the operations
({forward}`TauCeti.TypeDAStructure.typeABoxTensorIdentityEquiv_act`). -/
noncomputable def typeABoxTensorIdentityEquiv (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (identity ι hd hι hιι hsum).typeABoxTensor Mm ≃ₗ[R] M where
  toFun ψ := ∑ s, (ψ : S → M) s
  map_add' ψ φ := by simp [Finset.sum_add_distrib]
  map_smul' r ψ := by simp [Finset.smul_sum]
  invFun m := ⟨fun s => Mm.act 1 (fun _ => ι s) m, fun s => by
    simpa using hMm.act_one_act_one (hι s) (hιι s) m⟩
  left_inv ψ := by
    obtain ⟨ψ, hψ⟩ := ψ
    simp only [mem_typeABoxTensor_iff, identity_idem] at hψ
    refine Subtype.ext (funext fun t => ?_)
    -- The unit `ι t` kills the components `ψ s`, `s ≠ t`, and fixes `ψ t`.
    have h (s : S) : Mm.act 1 (fun _ => ι t) (ψ s) = if s = t then ψ t else 0 := by
      conv_lhs => rw [← hψ s]
      rw [hMm.act_one_act (hι t) (n := 0)]
      split_ifs with hst
      · subst hst
        have hu : Function.update (fun _ : Fin 1 => ι s) (Fin.last 0) (ι s * ι s) = fun _ => ι s :=
          funext fun l => by rw [Fin.fin_one_eq_zero l, hιι]; simp
        exact (congrArg (fun c => Mm.act 1 c (ψ s)) hu).trans (hψ s)
      · rw [(Mm.act (0 + 1)).map_coord_zero (Fin.last 0)
          (by rw [Function.update_self, hιo s t hst]), LinearMap.zero_apply]
    simp [map_sum, h]
  right_inv m := by
    dsimp only
    have hr (r : Fin 1 → S) :
        (fun _ : Fin 1 => ι (Equiv.funUnique (Fin 1) S r)) = fun l => ι (r l) :=
      funext fun l => by rw [Fin.fin_one_eq_zero l]; rfl
    rw [← LinearMap.sum_apply, ← (Equiv.funUnique (Fin 1) S).sum_comp]
    simp only [hr]
    rw [← MultilinearMap.map_sum (Mm.act 1) fun _ t => ι t, hsum, hM1]

/-- $`M \boxtimes_I [I] \simeq M` sums the components of a row vector. -/
@[simp]
theorem typeABoxTensorIdentityEquiv_apply (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1 ψ = ∑ s, (ψ : S → M) s :=
  (rfl)

/-- The inverse $`M \simeq M \boxtimes_I [I]` sends {lean}`m` to the row vector
$`s \mapsto m_2(m, \iota s)`. -/
@[simp]
theorem coe_typeABoxTensorIdentityEquiv_symm_apply (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m) (m : M)
    (s : S) :
    ((typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm m : S → M) s =
      Mm.act 1 (fun _ => ι s) m :=
  (rfl)

/-- *$`M \boxtimes_I [I] \simeq M` intertwines the operations*, so that it is a strict isomorphism
of $`A_\infty` modules
({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded")}`TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`).
-/
theorem typeABoxTensorIdentityEquiv_act (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : (identity ι hd hι hιι hsum).typeABoxTensor Mm) :
    typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1
        ((typeABoxTensorModule (identity ι hd hι hιι hsum) hMm hι hM).act n a ψ) =
      Mm.act n a (typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1 ψ) := by
  rw [typeABoxTensorIdentityEquiv_apply, typeABoxTensorIdentityEquiv_apply,
    coe_typeABoxTensorModule_act_apply]
  exact sum_typeABoxAct_identity_apply hd hι hιι hsum hMm hM.choose_spec n a ψ.property

/-- The inverse $`M \simeq M \boxtimes_I [I]` intertwines the operations. -/
theorem typeABoxTensorIdentityEquiv_symm_act (hMm : Mm.IsStrictlyUnital ι)
    (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) (hM1 : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A) (m : M) :
    (typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm (Mm.act n a m) =
      (typeABoxTensorModule (identity ι hd hι hιι hsum) hMm hι hM).act n a
        ((typeABoxTensorIdentityEquiv hd hι hιι hsum hMm hιo hM1).symm m) := by
  rw [LinearEquiv.symm_apply_eq, typeABoxTensorIdentityEquiv_act, LinearEquiv.apply_symm_apply]

end Identity

end TypeDAStructure

end TauCeti
