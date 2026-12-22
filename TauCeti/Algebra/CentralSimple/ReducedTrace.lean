/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Imported publicly: `Matrix.trace` and `LinearMap.trace` occur in exported statements, the matrix
-- simplicity instance is needed to state `TauCeti.Algebra.reducedTrace_matrix`, and the base-change
-- module supplies `TauCeti.Algebra.deg` together with the instances making `L ⊗[K] A` central
-- simple over `L` (used in the statement of `TauCeti.Algebra.reducedTrace_tmul`).
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.Algebra.CentralSimple.BaseChange
-- The quaternion reduced trace occurs in the statement of
-- `TauCeti.Algebra.reducedTrace_quaternionAlgebra`.
public import TauCeti.Algebra.Quaternion.ReducedTrace
-- Used only in proofs: the separable and algebraic closures and infinite Galois descent, the
-- Skolem-Noether theorem, splitting over a separably closed field, the Galois twist of a splitting
-- and tower base change, the trace of a reindexed matrix and of left multiplication on matrices.
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.Algebra.CrossedProduct.Splitting.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
-- Used only in proofs: the trace of left multiplication by a quaternion.
import TauCeti.Algebra.Quaternion.AlgEquiv
-- Used only by the worked examples: the real numbers and the real quaternions, with their
-- centrality.
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Central.Quaternion
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced trace of a central simple algebra

Let $`A` be a finite-dimensional central simple algebra over a field $`K`. This file defines its
*reduced trace* {forward}`TauCeti.Algebra.reducedTrace`, a $`K`-linear map from $`A` to $`K`:
after extending scalars to any field $`L` over which $`A` splits, an $`L`-algebra isomorphism
from $`L \otimes_K A` to $`\operatorname{Matrix}(m, m, L)`, the reduced trace of $`a` is the matrix
trace of the image of $`1 \otimes a`. It is the trace form of a central simple algebra: for a
semisimple algebra over $`\mathbb{Q}` the reduced trace is assembled from those of its simple
factors over their centres, and it is the form whose positivity on $`x \cdot \operatorname{star}(x)`
defines a positive involution and whose Gram determinants are the discriminants of orders.

The regular trace of left multiplication is $`\deg(K, A)` times the reduced trace
({forward}`TauCeti.Algebra.trace_mulLeft_eq_deg_mul_reducedTrace`), so in characteristic zero either
determines the other; in characteristic dividing the degree the regular trace vanishes
identically, while the reduced trace is still nondegenerate.

## The construction

The definition uses the separable closure {name}`SeparableClosure` of $`K`, which splits $`A`
({name}`TauCeti.Algebra.isSplittingField_of_isSepClosed`), and a chosen splitting over it. The
choice does not matter: two splittings over the same field differ by an automorphism of a matrix
algebra, which is inner by Skolem-Noether, and the matrix trace is invariant under conjugation.
Twisting a splitting by a Galois automorphism $`\sigma` gives another splitting, so the trace is
$`\sigma`-invariant, and infinite Galois theory
({name}`InfiniteGalois.mem_range_algebraMap_iff_fixed`) puts it in $`K`. An arbitrary splitting
field $`L` is compared with the separable closure inside an algebraic closure of $`L`, which
receives a copy of the separable closure of $`K`; this gives the characterization
{forward}`TauCeti.Algebra.algebraMap_reducedTrace`, from which every other property is derived
without unfolding the definition.

## Main results

* {forward}`TauCeti.Algebra.reducedTrace`: the reduced trace, a $`K`-linear map from $`A` to $`K`.
* {forward}`TauCeti.Algebra.algebraMap_reducedTrace`: for every field extension $`L / K` and every
  splitting $`e`, an $`L`-algebra isomorphism from $`L \otimes_K A` to
  $`\operatorname{Matrix}(m, m, L)`, the reduced trace of $`a` is the trace of $`e (1 \otimes a)`.
* {forward}`TauCeti.Algebra.reducedTrace_eq_trace`, {forward}`TauCeti.Algebra.reducedTrace_matrix`:
  on a matrix algebra over $`K` the reduced trace is the matrix trace.
* {forward}`TauCeti.Algebra.reducedTrace_one`, {forward}`TauCeti.Algebra.reducedTrace_algebraMap`:
  the reduced trace of a scalar $`c` is $`\deg(K, A) \cdot c`.
* {forward}`TauCeti.Algebra.reducedTrace_mul_comm`:
  $`\operatorname{Trd}(a \cdot b) = \operatorname{Trd}(b \cdot a)`.
* {forward}`TauCeti.Algebra.eq_zero_of_forall_reducedTrace_mul_eq_zero`: the pairing
  $`(a, b) \mapsto \operatorname{Trd}(a \cdot b)` is nondegenerate.
* {forward}`TauCeti.Algebra.reducedTrace_algEquiv`, {forward}`TauCeti.Algebra.reducedTrace_op`,
  {forward}`TauCeti.Algebra.reducedTrace_star`: invariance under algebra isomorphisms, passage to
  the opposite algebra, and invariance under a $`K`-linear involution.
* {forward}`TauCeti.Algebra.reducedTrace_tmul`: compatibility with base change to a field extension.
* {forward}`TauCeti.Algebra.trace_mulLeft_eq_deg_mul_reducedTrace`: the regular trace of left
  multiplication is $`\deg(K, A)` times the reduced trace.
* {forward}`TauCeti.Algebra.reducedTrace_quaternionAlgebra`: on a central simple quaternion algebra
  the reduced trace is the quaternion reduced trace $`x + \operatorname{star}(x)`.

## References

* P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, _Maximal Orders_, London Mathematical Society Monographs 5, Section 9 (reduced norms
  and traces).
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

section Splitting

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Two splittings of {lean}`A` over the same field have the same trace: they differ by an
automorphism of a matrix algebra, which is inner by Skolem-Noether. -/
private theorem trace_splitting_eq [IsSimpleRing A] [FiniteDimensional K A]
    {L : Type*} [Field L] [Algebra K L]
    {m m' : Type*} [Fintype m] [Fintype m']
    (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (e' : L ⊗[K] A ≃ₐ[L] Matrix m' m' L) (x : L ⊗[K] A) :
    (e x).trace = (e' x).trace := by
  classical
  -- Both matrix sizes square to `finrank K A`, which is positive.
  have hm := finrank_eq_sq_of_algEquiv_matrix K A L
    (e.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m)))
  have hm' := finrank_eq_sq_of_algEquiv_matrix K A L
    (e'.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m')))
  have hcard : Fintype.card m' = Fintype.card m :=
    Nat.pow_left_injective two_ne_zero (hm'.symm.trans hm)
  have : Nonempty m := by
    rw [← Fintype.card_pos_iff, Nat.pos_iff_ne_zero]
    intro h0
    exact Module.finrank_pos.ne' (by rw [hm, h0, zero_pow two_ne_zero])
  let r : m' ≃ m := Fintype.equivOfCardEq hcard
  obtain ⟨u, hu⟩ := exists_unit_conj_of_algEquiv L
    (e.symm.trans (e'.trans (Matrix.reindexAlgEquiv L L r)))
  have h := hu (e x)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Matrix.coe_reindexAlgEquiv] at h
  rw [← Matrix.trace_units_conj u (e x), ← h]
  exact Matrix.trace_reindex_self r (e' x)

/-- A splitting over {lean}`L` extends to a splitting over any field {lean}`Ω` above {lean}`L`, and
the trace moves along $`L \to \Omega`. -/
private theorem exists_splitting_trace_eq_algebraMap {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    ∃ e' : Ω ⊗[K] A ≃ₐ[Ω] Matrix m m Ω, ∀ a : A,
      (e' (1 ⊗ₜ a)).trace = algebraMap L Ω (e (1 ⊗ₜ a)).trace := by
  classical
  refine ⟨(TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans (matrixBaseChangeAlgEquiv L Ω m)),
    fun a ↦ ?_⟩
  simp [AddMonoidHom.map_trace]

end Splitting

section Galois

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- The trace of a splitting over a Galois extension, evaluated on $`1 \otimes a`, is fixed by the
Galois group: twisting the splitting by {lean}`σ` is another splitting, whose trace is the
{lean}`σ`-image. -/
private theorem galois_trace_splitting {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (σ : L ≃ₐ[K] L) (a : A) :
    σ (e (1 ⊗ₜ a)).trace = (e (1 ⊗ₜ a)).trace := by
  classical
  -- The `σ`-twist of `e` by the `L`-algebra automorphism `splittingAut e σ` is again a splitting.
  have h : (e.trans (splittingAut e σ).symm) (1 ⊗ₜ a) = (e (1 ⊗ₜ a)).map σ := by
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, splittingAut_map, AlgEquiv.symm_apply_apply]
    simp
  rw [AddMonoidHom.map_trace, ← h]
  exact trace_splitting_eq _ e _

end Galois

section Def

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- A fixed splitting of {lean}`A` over the separable closure of {lean}`K`. -/
private noncomputable def sepClosureSplitting :
    SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
  (isSplittingField_of_isSepClosed K A (SeparableClosure K)).nonempty_algEquiv_matrix_deg.some

/-- The trace through {name}`sepClosureSplitting`, as a {lean}`K`-linear map into the separable
closure. -/
private noncomputable def sepClosureTrace : A →ₗ[K] SeparableClosure K :=
  ((Matrix.traceLinearMap _ (SeparableClosure K) (SeparableClosure K)).restrictScalars K).comp
    (((sepClosureSplitting K A).toLinearMap.restrictScalars K).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := SeparableClosure K)).toLinearMap)

private theorem sepClosureTrace_apply (a : A) :
    sepClosureTrace K A a = (sepClosureSplitting K A (1 ⊗ₜ a)).trace :=
  (rfl)

private theorem sepClosureTrace_mem_range (a : A) :
    sepClosureTrace K A a ∈ LinearMap.range (Algebra.linearMap K (SeparableClosure K)) := by
  rw [LinearMap.mem_range, sepClosureTrace_apply]
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦
    galois_trace_splitting _ σ a

/-- *The reduced trace* $`\operatorname{Trd} : A \to K` of a finite-dimensional central simple
algebra {lean}`A` over a field {lean}`K`. -/
noncomputable def reducedTrace : A →ₗ[K] K :=
  (LinearEquiv.ofInjective (Algebra.linearMap K (SeparableClosure K))
      (by rw [Algebra.coe_linearMap]; exact (algebraMap K (SeparableClosure K)).injective)).symm
      |>.toLinearMap.comp
    ((sepClosureTrace K A).codRestrict _ (sepClosureTrace_mem_range K A))

private theorem algebraMap_reducedTrace_sepClosure (a : A) :
    algebraMap K (SeparableClosure K) (reducedTrace K A a) = sepClosureTrace K A a := by
  rw [reducedTrace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.ofInjective_symm_apply (f := Algebra.linearMap K (SeparableClosure K)) _

variable {K A}

/-- *The reduced trace is the trace of any splitting.* For every field extension $`L / K` and every
{lean}`L`-algebra isomorphism {lean}`e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the trace of
$`e (1 \otimes a)` is the reduced trace of {lean}`a`, viewed in {lean}`L`. -/
theorem algebraMap_reducedTrace {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (reducedTrace K A a) = (e (1 ⊗ₜ a)).trace := by
  classical
  -- Compare `e` with the separable-closure splitting in an algebraically closed field `Ω`
  -- containing both `L` and a copy of the separable closure of `K`.
  let Ω := AlgebraicClosure L
  let φ : SeparableClosure K →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra (SeparableClosure K) Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  obtain ⟨e₁, he₁⟩ := exists_splitting_trace_eq_algebraMap e Ω
  obtain ⟨e₂, he₂⟩ := exists_splitting_trace_eq_algebraMap (sepClosureSplitting K A) Ω
  apply (algebraMap L Ω).injective
  rw [← he₁, trace_splitting_eq e₁ e₂, he₂, ← sepClosureTrace_apply,
    ← algebraMap_reducedTrace_sepClosure, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- Over the base field itself: if {lean}`f : A ≃ₐ[K] Matrix m m K` presents {lean}`A` as a matrix
algebra, the reduced trace is the matrix trace. -/
theorem reducedTrace_eq_trace {m : Type*} [Fintype m]
    (f : A ≃ₐ[K] Matrix m m K) (a : A) : reducedTrace K A a = (f a).trace := by
  classical
  simpa using algebraMap_reducedTrace ((Algebra.TensorProduct.lid K A).trans f) a

/-- The reduced trace of the identity is the degree. -/
@[simp]
theorem reducedTrace_one : reducedTrace K A 1 = deg K A := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedTrace (sepClosureSplitting K A), ← Algebra.TensorProduct.one_def, map_one,
    Matrix.trace_one, Fintype.card_fin, map_natCast]

/-- The reduced trace of a scalar {lean}`c` is {lean}`deg K A * c`. -/
@[simp]
theorem reducedTrace_algebraMap (c : K) : reducedTrace K A (algebraMap K A c) = deg K A * c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, reducedTrace_one, smul_eq_mul, mul_comm]

/-- The reduced trace is a trace: it vanishes on commutators. -/
theorem reducedTrace_mul_comm (a b : A) : reducedTrace K A (a * b) = reducedTrace K A (b * a) := by
  apply (algebraMap K (SeparableClosure K)).injective
  have h (x y : A) : (1 : SeparableClosure K) ⊗ₜ[K] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [algebraMap_reducedTrace (sepClosureSplitting K A), algebraMap_reducedTrace
    (sepClosureSplitting K A), h, h, map_mul, map_mul, Matrix.trace_mul_comm]

/-- *The reduced trace pairing is nondegenerate*: an element {lean}`a` with
$`\operatorname{Trd}(a \cdot b) = 0` for every $`b` is zero. -/
theorem eq_zero_of_forall_reducedTrace_mul_eq_zero {a : A}
    (h : ∀ b, reducedTrace K A (a * b) = 0) : a = 0 := by
  let e := sepClosureSplitting K A
  -- `X ↦ trace (e (1 ⊗ a) * X)` vanishes on the image of every pure tensor, hence everywhere.
  have hzero (t : SeparableClosure K ⊗[K] A) : (e (1 ⊗ₜ a) * e t).trace = 0 := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, mul_add, Matrix.trace_add, ht, hu, add_zero]
    | tmul l b =>
      rw [TensorProduct.tmul_eq_smul_one_tmul l b, map_smul, mul_smul_comm, Matrix.trace_smul,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← algebraMap_reducedTrace e, h,
        map_zero, smul_zero]
  have hX : e (1 ⊗ₜ a) = 0 :=
    Matrix.ext_iff_trace_mul_right.2 fun X ↦ by simpa using hzero (e.symm X)
  apply Algebra.TensorProduct.includeRight_injective (A := SeparableClosure K)
    (algebraMap K (SeparableClosure K)).injective
  simpa using hX

/-- The reduced trace is invariant under {lean}`K`-algebra isomorphisms. -/
@[simp]
theorem reducedTrace_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedTrace K B (f a) = reducedTrace K A a := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedTrace (sepClosureSplitting K B),
    algebraMap_reducedTrace
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := SeparableClosure K)
        (A₁ := SeparableClosure K)) f).trans (sepClosureSplitting K B))]
  simp

/-- The reduced trace of the opposite algebra is the reduced trace:
$`\operatorname{Trd}(\operatorname{op}(a)) = \operatorname{Trd}(a)`. -/
@[simp]
theorem reducedTrace_op (a : A) :
    reducedTrace K Aᵐᵒᵖ (MulOpposite.op a) = reducedTrace K A a := by
  let e := sepClosureSplitting K A
  -- Transposition turns the opposite of the matrix algebra back into the matrix algebra.
  let eop : SeparableClosure K ⊗[K] Aᵐᵒᵖ ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    (TensorProduct.baseChangeOpAlgEquiv K (SeparableClosure K) A).trans
      ((AlgEquiv.op e).trans (Matrix.transposeAlgEquiv _ _ _).symm)
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedTrace eop, algebraMap_reducedTrace e]
  simp [eop]

/-- *A {lean}`K`-linear involution preserves the reduced trace*:
$`\operatorname{Trd}(\operatorname{star}(a)) = \operatorname{Trd}(a)`. -/
@[simp]
theorem reducedTrace_star [StarRing K] [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedTrace K A (star a) = reducedTrace K A a := by
  -- The involution is a `K`-algebra isomorphism `A ≃ₐ[K] Aᵐᵒᵖ`.
  let f : A ≃ₐ[K] Aᵐᵒᵖ :=
    { starRingEquiv with map_smul' := fun c x ↦ by simp [star_smul] }
  -- `f` is `starRingEquiv` with the commutation proof attached, so it evaluates through
  -- `starRingEquiv_apply`.
  have hf : f a = MulOpposite.op (star a) := starRingEquiv_apply a
  rw [← reducedTrace_op, ← hf, reducedTrace_algEquiv]

/-- *The reduced trace is compatible with base change*: on $`L \otimes_{K} A`, central simple over
{lean}`L`, the reduced trace of $`l \otimes a` is {lean}`l` times the reduced trace of {lean}`a`. -/
@[simp]
theorem reducedTrace_tmul (L : Type*) [Field L] [Algebra K L] (l : L) (a : A) :
    reducedTrace L (L ⊗[K] A) (l ⊗ₜ a) = l * algebraMap K L (reducedTrace K A a) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul l a, map_smul, smul_eq_mul]
  congr 1
  let Ω := AlgebraicClosure L
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed L (L ⊗[K] A) Ω).nonempty_algEquiv_matrix_deg
  apply (algebraMap L Ω).injective
  rw [algebraMap_reducedTrace e, ← IsScalarTower.algebraMap_apply,
    algebraMap_reducedTrace ((TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans e)]
  simp

/-- *The regular trace is {name}`deg` times the reduced trace*: the trace of left multiplication by
{lean}`a` on {lean}`A` is $`\deg(K, A) \cdot \operatorname{Trd}(a)`. -/
theorem trace_mulLeft_eq_deg_mul_reducedTrace (a : A) :
    LinearMap.trace K A (LinearMap.mulLeft K a) = deg K A * reducedTrace K A a := by
  let e := sepClosureSplitting K A
  apply (algebraMap K (SeparableClosure K)).injective
  -- `Algebra.baseChange_lmul` is stated with `Algebra.lmul R B f`, whose underlying map is
  -- `LinearMap.mulLeft R f` by definition, so the `show` restates it in the `LinearMap.mulLeft`
  -- form in which `LinearMap.trace_baseChange` leaves the goal and which
  -- `AlgEquiv.linearEquivConj_mulLeft` rewrites.
  rw [map_mul, map_natCast, algebraMap_reducedTrace e, ← LinearMap.trace_baseChange,
    show (LinearMap.mulLeft K a).baseChange (SeparableClosure K) =
      LinearMap.mulLeft (SeparableClosure K) (1 ⊗ₜ a) from Algebra.baseChange_lmul a,
    ← LinearMap.trace_conj' _ e.toLinearEquiv]
  -- `rw` no longer matches the coercion of `e.toLinearEquiv` produced by `trace_conj'`.
  erw [AlgEquiv.linearEquivConj_mulLeft]
  rw [Matrix.trace_mulLeft, Fintype.card_fin]
  rfl

end Def

section Matrix

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The reduced trace of a full matrix algebra is the matrix trace. -/
@[simp]
theorem reducedTrace_matrix [Nonempty n] (M : Matrix n n K) :
    reducedTrace K (Matrix n n K) M = M.trace :=
  reducedTrace_eq_trace AlgEquiv.refl M

end Matrix

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- On a central simple quaternion algebra over a field of characteristic other than two, the
reduced trace is the quaternion reduced trace
{lean}`x + star x = ((2 * x.re + c₂ * x.imI : K) : ℍ[K,c₁,c₂,c₃])`. -/
theorem reducedTrace_quaternionAlgebra [NeZero (2 : K)] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedTrace K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.reducedTrace c₁ c₂ c₃ x := by
  have hdeg : deg K ℍ[K,c₁,c₂,c₃] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [QuaternionAlgebra.finrank_eq_four]; norm_num)
  have h := trace_mulLeft_eq_deg_mul_reducedTrace (K := K) x
  rw [QuaternionAlgebra.trace_mulLeft, hdeg, Nat.cast_two] at h
  exact (mul_left_cancel₀ two_ne_zero h).symm

end Quaternion

/-! ### Worked examples -/

section Examples

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

/-- On `M₂(ℚ)` the reduced trace is the matrix trace. -/
example : reducedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![1, 2; 3, 4] = 5 := by
  rw [reducedTrace_matrix, Matrix.trace_fin_two_of]
  norm_num

/-- On `M₂(ℚ)` the regular trace is twice the reduced trace, so the two traces differ already for
a split algebra. -/
example (x : Matrix (Fin 2) (Fin 2) ℚ) :
    LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ x) = 2 * reducedTrace ℚ _ x := by
  rw [trace_mulLeft_eq_deg_mul_reducedTrace, deg_matrix, deg_self]
  norm_num

/-- The real quaternions do not split over `ℝ`, yet their reduced trace is the familiar `2 re`. -/
example (x : ℍ[ℝ]) : reducedTrace ℝ ℍ[ℝ] x = 2 * x.re := by
  rw [reducedTrace_quaternionAlgebra, QuaternionAlgebra.reducedTrace_apply]
  simp

end Examples

end Algebra

end TauCeti
