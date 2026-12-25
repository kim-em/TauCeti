/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# A vector followed by a basis of a hyperplane

Let $`V` be a vector space of dimension $`k + 1`, $`W` a subspace and $`b` a basis of $`W` indexed
by {forward_lean}`Fin k`. For any $`v \notin W`, the vectors $`v, b 0, \ldots, b (k - 1)` form a
basis of $`V` ({forward}`Module.Basis.mkFinConsOfNotMem`). This is Mathlib's
{name}`Module.Basis.mkFinCons` for vector spaces, where the dimension count replaces the hypothesis
that $`v` and $`W` together span $`V`.

Over any commutative ring, if a basis $`c` of $`V` is $`v` followed by a basis $`b` of $`W`, then
$`u \mapsto \operatorname{det}_c(v, u)` is the determinant with respect to $`b`
({forward}`Module.Basis.det_finCons_eq_det`). In particular, $`v` followed by a basis of $`W` has
nonzero determinant with respect to every basis of $`V`
({forward}`Module.Basis.det_finCons_ne_zero`).

Reindexing a basis along {name}`finCongr` and then precomposing with a {name}`Fin.cast` is the
original basis precomposed with the composite cast
({forward}`Module.Basis.reindex_finCongr_comp_cast`). This identifies the families on which
top-degree forms are evaluated when the dimension is written in different but equal ways. A basis
$`b` indexed by {forward_lean}`Fin n` shows that $`\operatorname{finrank}(R, M) = n`
({forward}`Module.Basis.finrank_eq_of_fin`), so it can be reindexed by
$`\operatorname{Fin}(\operatorname{finrank}(R, M))` ({forward}`Module.Basis.reindexFinrank`), for
coordinates indexed by the dimension.

The product of bases $`b` of $`M` and $`c` of $`N` indexed by {forward_lean}`Fin m` and
{forward_lean}`Fin n`, reindexed by {forward_lean}`Fin (m + n)`, is
$`(b 0, 0), \ldots, (b (m - 1), 0), (0, c 0), \ldots, (0, c (n - 1))`
({forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv`), and similarly when it is reindexed by
{forward_lean}`Fin k` for $`m + n = k`
({forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`). For the coordinate bases
of {forward_lean}`Fin m → R` and {forward_lean}`Fin n → R`, concatenating the two components of its
vectors gives the coordinate basis of {forward_lean}`Fin (m + n) → R`
({forward}`Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`). After a further reindexing
it begins with a chosen vector of either factor, followed by the remaining vectors in their order
({forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
{forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`). These are the bases of
$`M \times N` that begin with a vector transverse to a hyperplane of one factor. Similarly, for the
unit basis of $`R` and the coordinate basis of {forward_lean}`Fin m → R`, reindexed by
{forward_lean}`Fin (m + 1)`, prepending the first component of each vector to its second gives the
coordinate basis of {forward_lean}`Fin (m + 1) → R`
({forward}`Module.Basis.cons_singleton_prod_basisFun_reindex_finSumFinEquiv_trans_finCongr`).

A basis indexed by {forward_lean}`Fin n × Fin 2`, reindexed by {forward_lean}`Fin k` for
$`n \cdot 2 = k`, lists its vectors in the interleaved order
({forward}`Module.Basis.coe_reindex_finProdFinEquiv`), as for Darboux bases
$`(q_1, p_1, \ldots, q_n, p_n)`. Interleaving the product of two such bases lists the interleaved
basis of the first factor before that of the second
({forward}`Module.Basis.coe_reindex_prod_finProdFinEquiv`).

## Main definitions

* {forward}`Module.Basis.mkFinConsOfNotMem`: the basis $`v, b 0, \ldots, b (k - 1)` of $`V`.
* {forward}`Module.Basis.reindexFinrank`: a basis indexed by {forward_lean}`Fin n`, reindexed by
  $`\operatorname{Fin}(\operatorname{finrank}(R, M))`.

## Main results

* {forward}`Module.Basis.det_finCons_eq_det`: the determinant of $`v` followed by a family in $`W`,
  with respect to a basis beginning with $`v` and continuing with $`b`, is its determinant with
  respect to $`b`.
* {forward}`Module.Basis.det_finCons_ne_zero`: $`v` followed by a basis of $`W` has nonzero
  determinant.
* {forward}`Module.Basis.exists_repr_zero_ne_zero`: a nonzero vector has nonzero zeroth coordinate
  in some basis indexed by {forward_lean}`Fin (k + 1)`.
* {forward}`Module.Basis.exists_basis_finCons_of_apply_eq_one`: if a linear functional takes the
  value one on $`v`, then $`v` followed by a basis of its kernel is a basis.
* {forward}`Module.Basis.reindex_finCongr_comp_cast`: a basis reindexed along {name}`finCongr` and
  precomposed with a {name}`Fin.cast` is the original basis precomposed with a {name}`Fin.cast`.
* {forward}`Module.Basis.finrank_eq_of_fin`, {forward}`Module.Basis.reindexFinrank_apply`,
  {forward}`Module.Basis.reindexFinrank_repr_apply`: a basis indexed by {forward_lean}`Fin n` shows
  $`\operatorname{finrank}(R, M) = n`, and reindexed by
  $`\operatorname{Fin}(\operatorname{finrank}(R, M))` it has the same vectors and coordinates.
* {forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv`,
  {forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`: the product basis indexed
  by {forward_lean}`Fin (m + n)` or by {forward_lean}`Fin k` for $`m + n = k`.
* {forward}`Module.Basis.prod_reindex_finSumFinEquiv_castAdd`,
  {forward}`Module.Basis.prod_reindex_finSumFinEquiv_last`: its vectors at the first indices, and at
  the last index when the second factor has rank one.
* {forward}`Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`: concatenating the
  components of the product of two coordinate bases gives the coordinate basis.
* {forward}`Module.Basis.cons_singleton_prod_basisFun_reindex_finSumFinEquiv_trans_finCongr`:
  prepending the first component of the product of the unit basis and a coordinate basis gives the
  coordinate basis.
* {forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
  {forward}`Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`: the product basis beginning
  with the first vector of the first or of the second factor.
* {forward}`Module.Basis.coe_reindex_finProdFinEquiv`: a basis indexed by
  {forward_lean}`Fin n × Fin 2` in the interleaved order.
* {forward}`Module.Basis.coe_reindex_prod_finProdFinEquiv`: the interleaved product of two bases
  indexed by {forward_lean}`Fin m × Fin 2` and {forward_lean}`Fin n × Fin 2`.
-/

public section

noncomputable section

namespace Module.Basis

/-- A basis reindexed along {lean}`finCongr h` and precomposed with {lean}`Fin.cast h'` is the
original basis precomposed with the composite cast. -/
theorem reindex_finCongr_comp_cast {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {k m m' : ℕ} (b : Basis (Fin m) R M) (h : m = m') (h' : k = m') :
    ⇑(b.reindex (finCongr h)) ∘ Fin.cast h' = ⇑b ∘ Fin.cast (h'.trans h.symm) := by
  funext i
  simp

section Finrank

variable {R M : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  {n : ℕ}

/-- A module with a basis indexed by {lean}`Fin n` has dimension {lean}`n`. -/
theorem finrank_eq_of_fin (b : Basis (Fin n) R M) : finrank R M = n := by
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- A basis indexed by {lean}`Fin n`, reindexed by {lean}`Fin (finrank R M)`, which has the same
size. -/
def reindexFinrank (b : Basis (Fin n) R M) : Basis (Fin (finrank R M)) R M :=
  b.reindex (finCongr b.finrank_eq_of_fin.symm)

/-- The vectors of {lean}`b.reindexFinrank` are those of {lean}`b`, read through the cast
{lean}`Fin (finrank R M) ≃ Fin n`. -/
@[simp]
theorem reindexFinrank_apply (b : Basis (Fin n) R M) (i : Fin (finrank R M)) :
    b.reindexFinrank i = b (finCongr b.finrank_eq_of_fin i) := by
  simp [reindexFinrank]

/-- The coordinates of {lean}`v` in {lean}`b.reindexFinrank` are those in {lean}`b`, read through
the cast {lean}`Fin (finrank R M) ≃ Fin n`. -/
@[simp]
theorem reindexFinrank_repr_apply (b : Basis (Fin n) R M) (v : M) (i : Fin (finrank R M)) :
    b.reindexFinrank.repr v i = b.repr v (finCongr b.finrank_eq_of_fin i) := by
  simp [reindexFinrank]

end Finrank

section Prod

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {m n : ℕ}

/-- The product of bases {lean}`b` and {lean}`c` indexed by {lean}`Fin m` and {lean}`Fin n`,
reindexed by {lean}`Fin (m + n)`, is
$`(b 0, 0), \ldots, (b (m - 1), 0), (0, c 0), \ldots, (0, c (n - 1))`. -/
theorem coe_prod_reindex_finSumFinEquiv (b : Basis (Fin m) R M) (c : Basis (Fin n) R N) :
    ⇑((b.prod c).reindex finSumFinEquiv) = Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j)) := by
  funext i
  induction i using Fin.addCases <;> simp [prod_apply]

/-- The vectors of the product basis of {lean}`b` and {lean}`c`, reindexed by {lean}`Fin (m + n)`,
at the first {lean}`m` indices are those of {lean}`b`. -/
theorem prod_reindex_finSumFinEquiv_castAdd (b : Basis (Fin m) R M) (c : Basis (Fin n) R N)
    (i : Fin m) : (b.prod c).reindex finSumFinEquiv (Fin.castAdd n i) = (b i, 0) := by
  rw [coe_prod_reindex_finSumFinEquiv, Fin.append_left]

/-- The vector of the product basis of {lean}`b` and a basis {lean}`c` indexed by {lean}`Fin 1`,
reindexed by {lean}`Fin (m + 1)`, at the last index is that of {lean}`c`. -/
theorem prod_reindex_finSumFinEquiv_last (b : Basis (Fin m) R M) (c : Basis (Fin 1) R N) :
    (b.prod c).reindex finSumFinEquiv (Fin.last m) = (0, c 0) := by
  rw [coe_prod_reindex_finSumFinEquiv, Fin.append_right_eq_snoc, Fin.snoc_last]

/-- Concatenating the two components of the product of the coordinate bases of {lean}`Fin m → R` and
{lean}`Fin n → R`, reindexed by {lean}`Fin (m + n)`, gives the coordinate basis of
{lean}`Fin (m + n) → R`. -/
theorem addCases_basisFun_prod_reindex_finSumFinEquiv (i : Fin (m + n)) :
    Fin.addCases (motive := fun _ ↦ R)
        (((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin n))).reindex finSumFinEquiv i).1
        (((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin n))).reindex finSumFinEquiv i).2 =
      Pi.basisFun R (Fin (m + n)) i := by
  funext l
  induction i using Fin.addCases <;> induction l using Fin.addCases <;>
    simp [prod_apply, Pi.single_apply, Fin.ext_iff] <;> omega

/-- The product of bases {lean}`b` and {lean}`c` indexed by {lean}`Fin m` and {lean}`Fin n`,
reindexed by {lean}`Fin k` for $`m + n = k`, is
$`(b 0, 0), \ldots, (b (m - 1), 0), (0, c 0), \ldots, (0, c (n - 1))` read through {name}`Fin.cast`.
-/
theorem coe_prod_reindex_finSumFinEquiv_trans_finCongr {k : ℕ} (b : Basis (Fin m) R M)
    (c : Basis (Fin n) R N) (h : m + n = k) :
    ⇑((b.prod c).reindex (finSumFinEquiv.trans (finCongr h))) =
      fun r ↦ Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j)) (Fin.cast h.symm r) := by
  funext r
  rw [← coe_prod_reindex_finSumFinEquiv]
  simp [reindex_apply]

/-- Prepending the first component to the second component of the product of the unit basis of
{lean}`R` and the coordinate basis of {lean}`Fin m → R`, reindexed by {lean}`Fin (m + 1)`, gives the
coordinate basis of {lean}`Fin (m + 1) → R`. -/
theorem cons_singleton_prod_basisFun_reindex_finSumFinEquiv_trans_finCongr (i : Fin (m + 1)) :
    Fin.cons (α := fun _ ↦ R)
        (((Basis.singleton (Fin 1) R).prod (Pi.basisFun R (Fin m))).reindex
          (finSumFinEquiv.trans (finCongr (add_comm 1 m))) i).1
        (((Basis.singleton (Fin 1) R).prod (Pi.basisFun R (Fin m))).reindex
          (finSumFinEquiv.trans (finCongr (add_comm 1 m))) i).2 =
      Pi.basisFun R (Fin (m + 1)) i := by
  rw [coe_prod_reindex_finSumFinEquiv_trans_finCongr]
  funext l
  induction i using Fin.cases <;> induction l using Fin.cases <;>
    simp [Fin.append_left_eq_cons, Pi.single_apply]

/-- The product basis of {lean}`b` and {lean}`c` begins with {lean}`(b 0, 0)`: reindexed by
{lean}`Fin (m + n + 1)`, it is {lean}`(b 0, 0)` followed by
$`(b 1, 0), \ldots, (b m, 0), (0, c 0), \ldots, (0, c (n - 1))`. -/
theorem coe_prod_reindex_finSumFinEquiv_finCongr (b : Basis (Fin (m + 1)) R M)
    (c : Basis (Fin n) R N) :
    ⇑(((b.prod c).reindex finSumFinEquiv).reindex (finCongr (Nat.add_right_comm m 1 n))) =
      Fin.cons (b 0, 0) (Fin.append (fun i ↦ (b i.succ, 0)) (fun j ↦ (0, c j))) := by
  rw [coe_reindex, coe_prod_reindex_finSumFinEquiv, ← Fin.cons_self_tail fun i ↦ (b i, (0 : N)),
    Fin.append_cons]
  funext i
  simp [Fin.tail_def]

/-- Moving {lean}`(0, c 0)` to the front of the product basis of {lean}`b` and {lean}`c` with the
cycle {forward_lean}`Fin.cycleRange m` gives {lean}`(0, c 0)` followed by
$`(b 0, 0), \ldots, (b (m - 1), 0), (0, c 1), \ldots, (0, c n)`. -/
theorem coe_prod_reindex_finSumFinEquiv_cycleRange (b : Basis (Fin m) R M)
    (c : Basis (Fin (n + 1)) R N) :
    ⇑(((b.prod c).reindex finSumFinEquiv).reindex (⟨m, by omega⟩ : Fin (m + n + 1)).cycleRange) =
      Fin.cons (0, c 0) (Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j.succ))) := by
  set i₀ : Fin (m + n + 1) := ⟨m, by omega⟩
  funext i
  induction i using Fin.cases with
  | zero =>
    have : (finSumFinEquiv.symm i₀ : Fin m ⊕ Fin (n + 1)) = Sum.inr 0 := by
      rw [← finSumFinEquiv_symm_apply_natAdd]
      exact congrArg _ (Fin.ext (by simp [i₀]))
    simp [Fin.cycleRange_symm_zero, this, prod_apply]
  | succ i =>
    induction i using Fin.addCases with
    | left j =>
      have hlt : (Fin.castAdd n j).castSucc < i₀ := by simp [Fin.lt_def, i₀]
      have : (finSumFinEquiv.symm (Fin.castAdd n j).castSucc : Fin m ⊕ Fin (n + 1)) =
          Sum.inl j := by
        rw [← finSumFinEquiv_symm_apply_castAdd]
        exact congrArg _ (Fin.ext (by simp))
      simp [Fin.cycleRange_symm_succ, Fin.succAbove_of_castSucc_lt _ _ hlt, this, prod_apply]
    | right j =>
      have hle : i₀ ≤ (Fin.natAdd m j).castSucc := by simp [Fin.le_def, i₀]
      have : (finSumFinEquiv.symm (Fin.natAdd m j).succ : Fin m ⊕ Fin (n + 1)) =
          Sum.inr j.succ := by
        rw [← finSumFinEquiv_symm_apply_natAdd]
        exact congrArg _ (Fin.ext (by simp; omega))
      simp [Fin.cycleRange_symm_succ, Fin.succAbove_of_le_castSucc _ _ hle, this, prod_apply]

/-- A basis indexed by {lean}`Fin n × Fin 2`, reindexed by {lean}`Fin k` for $`n \cdot 2 = k`
through {name}`finProdFinEquiv`, lists its vectors in the interleaved order
$`d (0, 0), d (0, 1), \ldots, d (n - 1, 0), d (n - 1, 1)`. -/
theorem coe_reindex_finProdFinEquiv {k : ℕ} (d : Basis (Fin n × Fin 2) R M) (h : n * 2 = k) :
    ⇑(d.reindex (finProdFinEquiv.trans (finCongr h))) =
      fun r ↦ d (finProdFinEquiv.symm (Fin.cast h.symm r)) := by
  funext r
  simp only [coe_reindex, Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply]

/-- The product of bases {lean}`d₁` and {lean}`d₂` indexed by {lean}`Fin m × Fin 2` and
{lean}`Fin n × Fin 2`, reindexed by {lean}`(Fin m ⊕ Fin n) × Fin 2 ≃ Fin (m + n) × Fin 2` and then
interleaved, lists the interleaved {lean}`d₁` in the first factor followed by the interleaved
{lean}`d₂` in the second factor, read through {name}`Fin.cast` for $`k = k_1 + k_2`. -/
theorem coe_reindex_prod_finProdFinEquiv {k k₁ k₂ : ℕ} (d₁ : Basis (Fin m × Fin 2) R M)
    (d₂ : Basis (Fin n × Fin 2) R N) (h₁ : m * 2 = k₁) (h₂ : n * 2 = k₂) (h : (m + n) * 2 = k)
    (hk : k = k₁ + k₂) :
    ⇑(((d₁.prod d₂).reindex
        ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))).reindex
          (finProdFinEquiv.trans (finCongr h))) =
      fun r ↦ Fin.append
        (fun i ↦ (d₁.reindex (finProdFinEquiv.trans (finCongr h₁)) i, (0 : N)))
        (fun j ↦ ((0 : M), d₂.reindex (finProdFinEquiv.trans (finCongr h₂)) j))
        (Fin.cast hk r) := by
  subst h₁ h₂ hk
  funext r
  rw [coe_reindex_finProdFinEquiv, coe_reindex_finProdFinEquiv, coe_reindex_finProdFinEquiv]
  beta_reduce
  simp only [Fin.cast_eq_self]
  -- Both sides read off the pair `(⌊r / 2⌋, r mod 2)`, shifted by `m` in the second block.
  induction r using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    have : finProdFinEquiv.symm (Fin.cast h.symm (Fin.castAdd (n * 2) i)) =
        (Fin.castAdd n (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
    rw [this]
    simp [reindex_apply]
  | right j =>
    rw [Fin.append_right]
    have : finProdFinEquiv.symm (Fin.cast h.symm (Fin.natAdd (m * 2) j)) =
        (Fin.natAdd m (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
      omega
    rw [this]
    simp [reindex_apply]

end Prod

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {k : ℕ} {W : Submodule R V}
  {v : V}

/-- For a basis {lean}`c` of {lean}`V` beginning with {lean}`v` and continuing with a basis
{lean}`b` of {lean}`W`, and a family {lean}`u` in {lean}`W`, the determinant of
$`v, u 0, \ldots, u (k - 1)` with respect to {lean}`c` is that of {lean}`u` with respect to
{lean}`b`: $`u \mapsto \operatorname{det}_c(v, u)` is an alternating form on {lean}`W` taking the
value $`1` on {lean}`b`. -/
theorem det_finCons_eq_det (b : Basis (Fin k) R W) (c : Basis (Fin (k + 1)) R V)
    (hc : ⇑c = Fin.cons v (W.subtype ∘ b)) (u : Fin k → W) :
    c.det (Fin.cons v (W.subtype ∘ u)) = b.det u := by
  let f : W [⋀^Fin k]→ₗ[R] R := (c.det.curryLeft v).compLinearMap W.subtype
  have hf (u : Fin k → W) : f u = c.det (Fin.cons v (W.subtype ∘ u)) := by
    simp only [f, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
      Matrix.vecCons, Function.comp_def]
  have h1 : f b = 1 := by rw [hf, ← hc, c.det_self]
  rw [← hf, f.eq_smul_basis_det b, h1, one_smul]

end CommRing

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {k : ℕ}
  {W : Submodule K V}

/-- *A vector outside a hyperplane, followed by a basis of the hyperplane, is a basis.* For a space
{lean}`V` of dimension $`k + 1`, a basis {lean}`b` of a subspace {lean}`W` indexed by {lean}`Fin k`
and $`v \notin W`, the vectors $`v, b 0, \ldots, b (k - 1)` form a basis of {lean}`V`. -/
def mkFinConsOfNotMem (v : V) (b : Basis (Fin k) K W) (hv : v ∉ W) (hV : finrank K V = k + 1) :
    Basis (Fin (k + 1)) K V :=
  basisOfLinearIndependentOfCardEqFinrank
    ((b.linearIndependent.map' W.subtype W.ker_subtype).finCons (by
      rwa [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]))
    (by rw [Fintype.card_fin, hV])

@[simp]
theorem coe_mkFinConsOfNotMem (v : V) (b : Basis (Fin k) K W) (hv : v ∉ W)
    (hV : finrank K V = k + 1) : ⇑(mkFinConsOfNotMem v b hv hV) = Fin.cons v (W.subtype ∘ b) :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

end DivisionRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ} {W : Submodule K V}

/-- *The vectors $`v, b 0, \ldots, b (k - 1)` form a basis.* For a basis {lean}`b` of a subspace
{lean}`W` of codimension one and $`v \notin W`, their determinant with respect to any basis of
{lean}`V` is nonzero. -/
theorem det_finCons_ne_zero (e : Basis (Fin (k + 1)) K V) (b : Basis (Fin k) K W) {v : V}
    (hv : v ∉ W) : e.det (Fin.cons v (W.subtype ∘ b)) ≠ 0 := by
  have hV : finrank K V = k + 1 := e.finrank_eq_of_fin
  rw [← coe_mkFinConsOfNotMem v b hv hV]
  exact (e.isUnit_det _).ne_zero

/-- A nonzero vector of a finite-dimensional space of dimension $`k + 1` has nonzero zeroth
coordinate in some basis indexed by {lean}`Fin (k + 1)`. -/
theorem exists_repr_zero_ne_zero [FiniteDimensional K V] (hk : finrank K V = k + 1) {v : V}
    (hv : v ≠ 0) : ∃ b : Basis (Fin (k + 1)) K V, b.repr v 0 ≠ 0 := by
  let b₀ := Module.finBasisOfFinrankEq K V hk
  obtain ⟨i₀, hi₀⟩ : ∃ i, b₀.repr v i ≠ 0 := by
    by_contra! h
    exact hv (b₀.repr.injective (by ext i; simp [h i]))
  exact ⟨b₀.reindex (Equiv.swap i₀ 0), by simpa using hi₀⟩

end Field

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a linear functional {lean}`f` takes the value one on {lean}`v`, then {lean}`v` followed by
any basis {lean}`b` of the kernel of {lean}`f` is a basis: {lean}`M` is the direct sum of
{lean}`R ∙ v` and the kernel of {lean}`f`. -/
theorem exists_basis_finCons_of_apply_eq_one {f : M →ₗ[R] R} {v : M} (hf : f v = 1) {m : ℕ}
    (b : Basis (Fin m) R (LinearMap.ker f)) :
    ∃ c : Basis (Fin (m + 1)) R M, c 0 = v ∧ ∀ i, c i.succ = b i := by
  refine ⟨.mkFinCons v b (fun a x hx hax ↦ ?_) (fun z ↦ ⟨-f z, by simp [hf]⟩), by simp, by simp⟩
  simpa [hf, LinearMap.mem_ker.1 hx] using congrArg f hax

end Ring

end Module.Basis
