/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag-lowering subgroup of a unitary position

Given a matrix {forward_lean (ns := TauCeti)}`(v : Matrix n (Fin (d + 1)) R)`,
$`\operatorname{LowersFlag}(v, Y, \sigma)` expresses that $`Y` maps the flag of columns of $`v`
strictly downwards with superdiagonal sum $`\sigma`. Over a semiring $`R`, this file proves closure
of {name}`TauCeti.LowersFlag` under $`0`, addition, multiplication (with sum $`0`), higher powers
($`k \ge 2`, sum $`0`), and nilpotence $`Y^{d + 1} \cdot v = 0`. Over a ring $`R`, it adds negation,
partial geometric sums, multiplicative shifts $`g \cdot h - 1`, and inversion $`g^{-1} - 1`
($`g : \operatorname{GL}(n, R)`), and defines the *flag-lowering subgroup*
{forward}`TauCeti.flagLoweringSubgroup` $`v`, a {name}`Subgroup` of $`\operatorname{GL}(n, R)`. Over
a ring with involution {name}`StarRing` $`R`, it defines its restriction, the *position group*
{forward}`TauCeti.positionGroup` $`J` $`v`, a {name}`Subgroup` of {name}`Matrix.unitaryGroupOf`
$`J`.

For a position $`(v, i_0)` of $`U(J')` in $`U(J)`, {forward}`TauCeti.positionGroup` $`J` $`v` is the
group of the position over which periods of discrete-series matrix coefficients are integrated: for
every $`g` in this subgroup, $`g - 1` lowers the flag of $`v` with a superdiagonal sum
{forward}`TauCeti.positionSum` $`g` (unique and additive on
{forward (full := TauCeti.positionGroup)}`positionGroup` $`J` $`v` when the columns of $`v` are
linearly independent, e.g. for a unitary position), and $`g` acts on the image of $`i_0` modulo
$`v_1, \ldots, v_d` by $`i_0^\dagger \cdot g \cdot i_0`, defining a surjective group homomorphism
{forward}`TauCeti.IsUnitaryPosition.inducedHom` from
{forward (full := TauCeti.positionGroup)}`positionGroup` $`J` $`v` to {name}`Matrix.unitaryGroupOf`
$`J'`. The matrices $`g - 1` and $`\operatorname{inducedHom}(g) - 1` have equal trace, and in a
stationary position with $`J`-self-adjoint $`\mu`,
$`tr(\mu(g - 1)) - tr(\mu'(\operatorname{inducedHom}(g) - 1)) = \sigma - \operatorname{star}(\sigma)`
for $`\sigma = \operatorname{positionSum}(g)`.

## Main definitions and results

* {forward}`TauCeti.LowersFlag.zero`, {forward}`TauCeti.LowersFlag.neg`,
  {forward}`TauCeti.LowersFlag.add`: additive closure.
* {forward}`TauCeti.LowersFlag.mul`, {forward}`TauCeti.LowersFlag.pow`: products and powers
  $`k \ge 2` have sum $`0`.
* {forward}`TauCeti.LowersFlag.pow_mul_eq_zero`: $`Y^{d + 1} \cdot v = 0` when $`Y` lowers the flag
  of $`v`.
* {forward}`TauCeti.LowersFlag.geom_sum_sub_one`: partial geometric sums
  $`\sum_{k \in \operatorname{range}(m + 2)} Y^k - 1` lower the flag with sum $`\sigma`.
* {forward}`TauCeti.LowersFlag.mul_sub_one`, {forward}`TauCeti.LowersFlag.inv_sub_one`: closure
  under $`g \cdot h - 1` and $`g^{-1} - 1` ($`g : \operatorname{GL}(n, R)`, over a ring $`R`).
* {forward}`TauCeti.flagLoweringSubgroup`, {forward}`TauCeti.mem_flagLoweringSubgroup_iff`,
  {forward}`TauCeti.inv_mul_mul_mem_flagLoweringSubgroup_iff`: over a ring $`R`, the subgroup of
  $`\operatorname{GL}(n, R)` of matrices $`g` with $`g - 1` flag-lowering, and its covariance under
  conjugation.
* {forward}`TauCeti.positionGroup`, {forward}`TauCeti.mem_positionGroup_iff`,
  {forward}`TauCeti.frameEquiv_mem_positionGroup_iff`: over a ring with involution ({name}`Ring` and
  {name}`StarRing` on $`R`), its restriction to {name}`Matrix.unitaryGroupOf` $`J`, the position
  group, and its covariance under {name}`Matrix.unitaryGroupOf.frameEquiv`.
* {forward}`TauCeti.positionSum`, {forward}`TauCeti.lowersFlag_positionSum`,
  {forward}`TauCeti.positionSum_eq`: the superdiagonal flag-lowering sum on
  {forward (full := TauCeti.positionGroup)}`positionGroup` $`J` $`v`, additive when the columns of
  $`v` are linearly independent ({forward (full := TauCeti.positionSum_one)}`positionSum_one`,
  {forward (full := TauCeti.positionSum_mul)}`positionSum_mul`,
  {forward (full := TauCeti.positionSum_inv)}`positionSum_inv`).
* {forward}`TauCeti.IsUnitaryPosition.inducesModFlag`,
  {forward}`TauCeti.IsUnitaryPosition.inducedHom`,
  {forward}`TauCeti.IsUnitaryPosition.exists_inducedHom_eq`,
  {forward}`TauCeti.IsUnitaryPosition.inducedHom_surjective`: the induced surjective homomorphism
  from {forward (full := TauCeti.positionGroup)}`positionGroup` $`J` $`v` to
  {name}`Matrix.unitaryGroupOf` $`J'` given by $`g \mapsto i_0^\dagger \cdot g \cdot i_0`.
* {forward}`TauCeti.IsUnitaryPosition.trace_sub_one_eq_trace_inducedHom_sub_one`,
  {forward}`TauCeti.IsStationaryPosition.trace_mul_sub_one_sub_trace_mul_inducedHom_sub_one_eq`:
  trace and phase identities on {forward (full := TauCeti.positionGroup)}`positionGroup` $`J` $`v`.
* {forward}`TauCeti.lowersFlag_conj_fromBlocksInl_sub_one`,
  {forward}`TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one`:
  $`w \cdot \operatorname{fromBlocksInl}(J, D, g) \cdot w^{-1} - 1`
  lowers the flag of {name}`Matrix.toCols₂` of $`w`
  with sum $`0` and induces $`g - 1` on {name}`Matrix.toCols₁` of $`w`.

## References

* H. He, _On the Gan–Gross–Prasad conjecture for $`U(p, q)`_, Invent. Math. 209 (2017),
  837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the {name (full := TauCeti.LowersFlag)}`LowersFlag`
  closure lemmas, the Neumann-series inverse proof {forward}`TauCeti.LowersFlag.inv_sub_one`,
  {forward}`TauCeti.positionGroup`, {forward}`TauCeti.positionSum`,
  {forward}`TauCeti.positionSum_mul`,
  {forward}`TauCeti.IsUnitaryPosition.conjTranspose_mul_mul_sub_one_mul_eq_zero`,
  {forward}`TauCeti.IsUnitaryPosition.inducesModFlag`,
  {forward}`TauCeti.IsUnitaryPosition.formAdjoint_conj_mul`,
  {forward}`TauCeti.IsUnitaryPosition.inducedHom_eq_of_inducesModFlag`,
  {forward}`TauCeti.IsUnitaryPosition.inducedHom`, and
  {forward}`TauCeti.IsUnitaryPosition.exists_inducedHom_eq` are adapted from the source's lemma on
  inverses of flag-lowering matrices, the source's position group, the source's position sum, the
  source's multiplicativity lemma for the position sum, the source's orthogonality lemma for
  $`g - 1`, the source's induced-action predicate, the source's multiplicativity lemma for the
  compression, the source's uniqueness lemma for the induced homomorphism, the source's induced
  homomorphism, and the source's existence lemma for the induced homomorphism, generalized to
  arbitrary fields with involution and arbitrary invertible Hermitian Gram matrices $`J`, $`J'`, and
  {forward}`TauCeti.lowersFlag_conj_fromBlocksInl_sub_one` and
  {forward}`TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one` are adapted from the source's
  flag-lowering lemma for block conjugates and the source's induced-action lemma for block
  conjugates, all in [src/New/Appendix/DiscreteSeries/PositionGroup.lean][PositionGroup].

[PositionGroup]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/PositionGroup.lean
-/

public section

open Finset Matrix

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R] {n : Type*} [Fintype n] {d : ℕ} {v : Matrix n (Fin (d + 1)) R}

/-- The zero matrix lowers any flag with sum $`0`. -/
theorem LowersFlag.zero : LowersFlag v 0 0 :=
  lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by simp, by simp⟩

/-- The sum of two flag-lowering matrices lowers the flag with the sum of their sums. -/
theorem LowersFlag.add {Y₁ Y₂ : Matrix n n R} {σ₁ σ₂ : R} (h₁ : LowersFlag v Y₁ σ₁)
    (h₂ : LowersFlag v Y₂ σ₂) : LowersFlag v (Y₁ + Y₂) (σ₁ + σ₂) := by
  obtain ⟨N₁, hN₁, hY₁, rfl⟩ := lowersFlag_iff.mp h₁
  obtain ⟨N₂, hN₂, hY₂, rfl⟩ := lowersFlag_iff.mp h₂
  exact lowersFlag_iff.mpr ⟨N₁ + N₂, fun a b hab ↦ by simp [hN₁ a b hab, hN₂ a b hab],
    by rw [Matrix.add_mul, hY₁, hY₂, Matrix.mul_add], by simp [Finset.sum_add_distrib]⟩

/-- The product of two flag-lowering matrices lowers the flag with sum $`0`. -/
theorem LowersFlag.mul {Y₁ Y₂ : Matrix n n R} {σ₁ σ₂ : R} (h₁ : LowersFlag v Y₁ σ₁)
    (h₂ : LowersFlag v Y₂ σ₂) : LowersFlag v (Y₁ * Y₂) 0 := by
  obtain ⟨N₁, hN₁, hY₁, -⟩ := lowersFlag_iff.mp h₁
  obtain ⟨N₂, hN₂, hY₂, -⟩ := lowersFlag_iff.mp h₂
  have hM (a : Fin d) (b : Fin (d + 1)) (hab : b.val ≤ a.val + 1) :
      (N₁.submatrix id Fin.castSucc * N₂) a b = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦
      if h : k.val ≤ a.val then by simp [hN₁ a k.castSucc h] else by simp [hN₂ k b (by omega)]
  have hY₁' : Y₁ * v.submatrix id Fin.castSucc =
      v.submatrix id Fin.castSucc * N₁.submatrix id Fin.castSucc := by
    rw [Matrix.mul_submatrix_id_left, hY₁, ← Matrix.mul_submatrix_id_left]
  exact lowersFlag_iff.mpr ⟨N₁.submatrix id Fin.castSucc * N₂,
    fun a b hab ↦ hM a b (by omega),
    by rw [Matrix.mul_assoc, hY₂, ← Matrix.mul_assoc, hY₁', Matrix.mul_assoc],
    Finset.sum_eq_zero fun a _ ↦ hM a a.succ le_rfl⟩

variable [DecidableEq n]

/-- Any power $`Y^k` ($`k \ge 2`) of a flag-lowering matrix lowers the flag with sum $`0`. -/
theorem LowersFlag.pow {Y : Matrix n n R} {σ : R} (h : LowersFlag v Y σ) {k : ℕ}
    (hk : 2 ≤ k) : LowersFlag v (Y ^ k) 0 := by
  induction k, hk using Nat.le_induction with
  | base => simpa [pow_two] using h.mul h
  | succ k _ ih => rw [pow_succ]; exact ih.mul h

/-- If {lean}`Y` lowers the flag of {lean}`v : Matrix n (Fin (d + 1)) R`, then
$`Y^{d + 1} \cdot v = 0`. -/
theorem LowersFlag.pow_mul_eq_zero {Y : Matrix n n R} {σ : R} (h : LowersFlag v Y σ) :
    Y ^ (d + 1) * v = 0 := by
  obtain ⟨N, hN, hYv, -⟩ := lowersFlag_iff.mp h
  suffices ∀ k : ℕ, ∀ i (j : Fin (d + 1)), j.val < k → (Y ^ k * v) i j = 0 from
    Matrix.ext fun i j ↦ this (d + 1) i j j.isLt
  intro k; induction k with
  | zero => intro _ _ hj; omega
  | succ k ih =>
    intro i j hj; rw [pow_succ, Matrix.mul_assoc, hYv, ← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ if haj : j.val ≤ a.val then by simp [hN a j haj] else by
      have h0 := ih i a.castSucc (by simp only [Fin.val_castSucc]; omega)
      simp only [Matrix.mul_apply] at h0 ⊢; simp [h0]

end Semiring

section Ring

variable {R : Type*} [Ring R] {n : Type*} [Fintype n] {d : ℕ} {v : Matrix n (Fin (d + 1)) R}

/-- Negating a flag-lowering matrix negates its sum. -/
theorem LowersFlag.neg {Y : Matrix n n R} {σ : R} (h : LowersFlag v Y σ) :
    LowersFlag v (-Y) (-σ) := by
  obtain ⟨N, hN, hYv, rfl⟩ := lowersFlag_iff.mp h
  exact lowersFlag_iff.mpr ⟨-N, fun a b hab ↦ by simp [hN a b hab], by simp [hYv], by simp⟩

variable [DecidableEq n]

/-- If $`g - 1` and $`h - 1` lower the flag with sums {lean}`σ₁` and {lean}`σ₂`, then
$`g \cdot h - 1` lowers the flag with sum $`\sigma_1 + \sigma_2`. -/
theorem LowersFlag.mul_sub_one {g h : Matrix n n R} {σ₁ σ₂ : R}
    (hg : LowersFlag v (g - 1) σ₁) (hh : LowersFlag v (h - 1) σ₂) :
    LowersFlag v (g * h - 1) (σ₁ + σ₂) := by
  have hmul : g * h - 1 = (g - 1) * (h - 1) + ((g - 1) + (h - 1)) := by noncomm_ring
  rw [hmul]
  simpa using (hg.mul hh).add (hg.add hh)

/-- If {lean}`Y` lowers the flag with sum {lean}`σ`, then the shifted partial geometric sum
{lean}`∑ k ∈ range (m + 2), Y ^ k - 1` also lowers the flag with sum {lean}`σ`. -/
theorem LowersFlag.geom_sum_sub_one {Y : Matrix n n R} {σ : R} (h : LowersFlag v Y σ) (m : ℕ) :
    LowersFlag v (∑ k ∈ range (m + 2), Y ^ k - 1) σ := by
  induction m with
  | zero => simpa [sum_range_succ] using h
  | succ m ih =>
    rw [sum_range_succ, add_sub_right_comm]
    simpa using ih.add (h.pow (by omega))

/-- For {lean}`g : GL n R`, if $`g - 1` lowers the flag with sum {lean}`σ`, then $`g^{-1} - 1` has
sum $`-\sigma`. -/
theorem LowersFlag.inv_sub_one {g : GL n R} {σ : R}
    (hg : LowersFlag v ((g : Matrix n n R) - 1) σ) :
    LowersFlag v ((g⁻¹ : GL n R) - 1) (-σ) := by
  set Y : Matrix n n R := (g : Matrix n n R) - 1
  set S : Matrix n n R := ∑ k ∈ range (d + 1), (-Y) ^ k
  have hgeom : (g : Matrix n n R) * S * v = v := by
    have hmul : (g : Matrix n n R) * S = 1 - (-Y) ^ (d + 1) := by
      simpa [Y, S, sub_neg_eq_add] using mul_neg_geom_sum (-Y) (d + 1)
    rw [hmul, Matrix.sub_mul, Matrix.one_mul, hg.neg.pow_mul_eq_zero, sub_zero]
  have hS : ((g⁻¹ : GL n R) : Matrix n n R) * v = S * v := by
    conv_lhs => rw [← hgeom, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp
  have hT : LowersFlag v (S - 1) (-σ) := by
    rcases d with _ | d'
    · obtain ⟨_, _, _, rfl⟩ := lowersFlag_iff.mp hg; simpa [S] using LowersFlag.zero (v := v)
    · exact hg.neg.geom_sum_sub_one d'
  obtain ⟨N, hN, hSv, hσ⟩ := lowersFlag_iff.mp hT
  exact lowersFlag_iff.mpr ⟨N, hN, by rw [Matrix.sub_mul, hS, ← Matrix.sub_mul, hSv], hσ⟩

/-- The *flag-lowering subgroup* of {lean}`v` in {lean}`GL n R`: the invertible matrices $`g` such
that $`g - 1` lowers the flag of {lean}`v`. -/
def flagLoweringSubgroup (v : Matrix n (Fin (d + 1)) R) : Subgroup (GL n R) where
  carrier := {g | ∃ σ, LowersFlag v ((g : Matrix n n R) - 1) σ}
  one_mem' := ⟨0, by simpa using LowersFlag.zero⟩
  mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ + σ₂, h₁.mul_sub_one h₂⟩
  inv_mem' := fun ⟨σ, h⟩ ↦ ⟨-σ, h.inv_sub_one⟩

/-- Membership in {lean}`flagLoweringSubgroup v`. -/
@[simp] theorem mem_flagLoweringSubgroup_iff {g : GL n R} :
    g ∈ flagLoweringSubgroup v ↔ ∃ σ, LowersFlag v ((g : Matrix n n R) - 1) σ :=
  Iff.rfl

/-- Conjugation $`g \mapsto y^{-1} \cdot g \cdot y` by {lean}`y : GL n R` carries
{lean}`flagLoweringSubgroup ((y : Matrix n n R) * v)` onto {lean}`flagLoweringSubgroup v`. -/
@[simp high]
theorem inv_mul_mul_mem_flagLoweringSubgroup_iff {y g : GL n R} :
    y⁻¹ * g * y ∈ flagLoweringSubgroup v ↔
      g ∈ flagLoweringSubgroup ((y : Matrix n n R) * v) := by
  have hmp (a b : GL n R) (w : Matrix n (Fin (d + 1)) R)
      (h : b ∈ flagLoweringSubgroup ((a : Matrix n n R) * w)) :
      a⁻¹ * b * a ∈ flagLoweringSubgroup w := by
    obtain ⟨σ, hσ⟩ := mem_flagLoweringSubgroup_iff.mp h
    refine mem_flagLoweringSubgroup_iff.mpr ⟨σ, ?_⟩
    have hsub : (((a⁻¹ * b * a : GL n R) : Matrix n n R) - 1) =
        ((a⁻¹ : GL n R) : Matrix n n R) * ((b : Matrix n n R) - 1) * (a : Matrix n n R) := by
      simpa [ConjAct.units_smul_def, smul_one, Matrix.mul_assoc] using
        (smul_sub (ConjAct.toConjAct a⁻¹) (b : Matrix n n R) 1).symm
    rw [hsub]
    exact hσ.conj_of_mul (Units.inv_mul a)
  refine ⟨fun h ↦ ?_, hmp y g v⟩
  have h' := hmp y⁻¹ (y⁻¹ * g * y) ((y : Matrix n n R) * v) (by
    simpa [← Matrix.mul_assoc] using h)
  simpa [mul_assoc] using h'

/-- The *position group* of {lean}`v` in {lean}`unitaryGroupOf J`: the subgroup of {name}`J`-unitary
matrices $`g` such that $`g - 1` lowers the flag of {lean}`v`, i.e. {lean}`flagLoweringSubgroup v`
restricted to {lean}`unitaryGroupOf J`. -/
def positionGroup [StarRing R] (J : Matrix n n R) (v : Matrix n (Fin (d + 1)) R) :
    Subgroup (unitaryGroupOf J) :=
  (flagLoweringSubgroup v).subgroupOf (unitaryGroupOf J)

/-- Membership in {lean}`positionGroup J v`. -/
@[simp] theorem mem_positionGroup_iff [StarRing R] {J : Matrix n n R} {g : unitaryGroupOf J} :
    g ∈ positionGroup J v ↔ ∃ σ, LowersFlag v (((g : GL n R) : Matrix n n R) - 1) σ := by
  rw [positionGroup, Subgroup.mem_subgroupOf, mem_flagLoweringSubgroup_iff]

/-- {lean}`unitaryGroupOf.frameEquiv hy` identifies
{lean}`positionGroup J₁ ((y : Matrix n n R) * v)` with {lean}`positionGroup J₂ v`. -/
@[simp high]
theorem frameEquiv_mem_positionGroup_iff [StarRing R] {J₁ J₂ : Matrix n n R} {y : GL n R}
    (hy : star (y : Matrix n n R) * J₁ * y = J₂) {g : unitaryGroupOf J₁} :
    unitaryGroupOf.frameEquiv hy g ∈ positionGroup J₂ v ↔
      g ∈ positionGroup J₁ ((y : Matrix n n R) * v) := by
  rw [positionGroup, positionGroup, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    unitaryGroupOf.coe_frameEquiv, inv_mul_mul_mem_flagLoweringSubgroup_iff]

end Ring

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
  {v : Matrix n (Fin (d + 1)) K}

/-- When $`w \in U(\operatorname{fromBlocks}(J, 0, 0, D))` has second column block {lean}`v`, the
difference $`w \cdot \operatorname{fromBlocksInl}(J, D, g) \cdot w^{-1} - 1` lowers the flag
{lean}`v` with sum $`0`. -/
theorem lowersFlag_conj_fromBlocksInl_sub_one [StarRing K] {J : Matrix n n K}
    {D : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {v : Matrix (n ⊕ Fin (d + 1)) (Fin (d + 1)) K}
    {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Fin (d + 1)) K) :
      Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K).toCols₂ = v)
    (g : unitaryGroupOf J) :
    LowersFlag v
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Fin (d + 1)) K) : Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K) - 1) 0 :=
  lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by
    rw [Matrix.mul_zero, ← hw]; exact unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₂ w g,
    by simp⟩

/-- When $`w \in U(\operatorname{fromBlocks}(J, 0, 0, D))` has first column block {lean}`i₀`, the
difference $`w \cdot \operatorname{fromBlocksInl}(J, D, g) \cdot w^{-1} - 1` induces $`g - 1` on the
image of {lean}`i₀`. -/
theorem inducesModFlag_conj_fromBlocksInl_sub_one [StarRing K] {J : Matrix n n K}
    {D : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {v : Matrix (n ⊕ Fin (d + 1)) (Fin (d + 1)) K}
    {i₀ : Matrix (n ⊕ Fin (d + 1)) n K} {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Fin (d + 1)) K) :
      Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K).toCols₁ = i₀)
    (g : unitaryGroupOf J) :
    InducesModFlag v i₀
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Fin (d + 1)) K) : Matrix (n ⊕ Fin (d + 1)) (n ⊕ Fin (d + 1)) K) - 1)
      (((g : GL n K) : Matrix n n K) - 1) :=
  inducesModFlag_iff.mpr ⟨0, by
    rw [Matrix.mul_zero, add_zero, ← hw]
    exact unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₁ w g⟩

section PositionHom

variable [StarRing K] {J : Matrix n n K}

/-- The superdiagonal sum $`\sigma` of $`g - 1` for {lean}`g` in {lean}`positionGroup J v`. When the
columns of {lean}`v` are linearly independent (in particular for a unitary position), this sum is
unique and additive in {lean}`g`. -/
noncomputable def positionSum (g : positionGroup J v) : K :=
  (mem_positionGroup_iff.mp g.property).choose

/-- For $`g \in \operatorname{positionGroup}(J, v)`, $`g - 1` lowers the flag of {lean}`v` with sum
{lean}`positionSum g`. -/
theorem lowersFlag_positionSum (g : positionGroup J v) :
    LowersFlag v (((g.val : GL n K) : Matrix n n K) - 1) (positionSum g) :=
  (mem_positionGroup_iff.mp g.property).choose_spec

/-- When the columns of {lean}`v` are linearly independent, {lean}`positionSum g` is the unique sum
{lean}`σ` with which $`g - 1` lowers the flag of {lean}`v`. -/
theorem positionSum_eq (hv : LinearIndependent K v.col) {g : positionGroup J v} {σ : K}
    (h : LowersFlag v (((g.val : GL n K) : Matrix n n K) - 1) σ) : positionSum g = σ :=
  (lowersFlag_positionSum g).sum_eq_of_linearIndependent hv h

/-- When the columns of {lean}`v` are linearly independent,
{lean}`positionSum (1 : positionGroup J v) = 0`. -/
@[simp] theorem positionSum_one (hv : LinearIndependent K v.col) :
    positionSum (1 : positionGroup J v) = 0 :=
  positionSum_eq hv (by simpa using LowersFlag.zero (v := v))

/-- When the columns of {lean}`v` are linearly independent, {name}`positionSum` is additive. -/
@[simp] theorem positionSum_mul (hv : LinearIndependent K v.col) (g₁ g₂ : positionGroup J v) :
    positionSum (g₁ * g₂) = positionSum g₁ + positionSum g₂ :=
  positionSum_eq hv ((lowersFlag_positionSum g₁).mul_sub_one (lowersFlag_positionSum g₂))

/-- When the columns of {lean}`v` are linearly independent,
{lean}`positionSum g⁻¹ = -positionSum g`. -/
@[simp] theorem positionSum_inv (hv : LinearIndependent K v.col) (g : positionGroup J v) :
    positionSum g⁻¹ = -positionSum g :=
  positionSum_eq hv (by simpa using (lowersFlag_positionSum g).inv_sub_one)

/-- For invertible {name}`J` and $`g \in \operatorname{positionGroup}(J, v)`, the form adjoint
$`g^{-1} - 1` of $`g - 1` lowers the flag of {lean}`v` with sum {lean}`positionSum g⁻¹`. -/
theorem lowersFlag_formAdjoint_sub_one (hJu : IsUnit J.det) (g : positionGroup J v) :
    LowersFlag v (formAdjoint J J (((g.val : GL n K) : Matrix n n K) - 1)) (positionSum g⁻¹) := by
  rw [Matrix.formAdjoint_val_sub_one hJu g.val.property]
  exact lowersFlag_positionSum g⁻¹

variable {m : Type*} [Fintype m] {J' : Matrix m m K} {i₀ : Matrix n m K}

namespace IsUnitaryPosition

/-- For a unitary position $`(v, i_0)` and $`g \in \operatorname{positionGroup}(J, v)`,
$`(g - 1) \cdot i_0` is {name}`J`-orthogonal to all columns of {lean}`v`. -/
theorem conjTranspose_mul_mul_sub_one_mul_eq_zero (hP : IsUnitaryPosition J J' d v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (g : positionGroup J v) :
    vᴴ * J * ((((g.val : GL n K) : Matrix n n K) - 1) * i₀) = 0 := by
  set Y : Matrix n n K := ((g.val : GL n K) : Matrix n n K) - 1
  obtain ⟨N, -, hN, -⟩ := lowersFlag_iff.mp (lowersFlag_formAdjoint_sub_one hJu g)
  have h0 : (v.submatrix id Fin.castSucc)ᴴ * J * i₀ = 0 :=
    conjTranspose_submatrix_mul_mul_eq_zero (hP.conjTranspose_mul_mul_eq_zero hJ)
  have hJadj : (formAdjoint J J Y)ᴴ * J = J * Y := by
    have h := congrArg conjTranspose (mul_formAdjoint (J := J) (J' := J) (T := Y) hJu)
    simpa [conjTranspose_mul, hJ.eq] using h
  calc vᴴ * J * (Y * i₀) = vᴴ * ((formAdjoint J J Y)ᴴ * J) * i₀ := by
        rw [hJadj]; simp only [Matrix.mul_assoc]
    _ = (formAdjoint J J Y * v)ᴴ * J * i₀ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Nᴴ * ((v.submatrix id Fin.castSucc)ᴴ * J * i₀) := by
        rw [hN, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero]

end IsUnitaryPosition

variable [DecidableEq m]

namespace IsUnitaryPosition

/-- For every $`g \in \operatorname{positionGroup}(J, v)`, $`g - 1` induces
$`i_0^\dagger \cdot g \cdot i_0 - 1` on the image of {lean}`i₀` modulo $`v_1, \ldots, v_d`. -/
theorem inducesModFlag (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : IsUnit J'.det) (g : positionGroup J v) :
    InducesModFlag v i₀ (((g.val : GL n K) : Matrix n n K) - 1)
      (formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀ - 1) := by
  set Y : Matrix n n K := ((g.val : GL n K) : Matrix n n K) - 1
  have horth : vᴴ * J * (Y * i₀) = 0 := hP.conjTranspose_mul_mul_sub_one_mul_eq_zero hJ hJu g
  obtain ⟨T, hT_cols⟩ :=
    hP.exists_eq_mul_of_orthogonal hJ hJu hJ' (conjTranspose_submatrix_mul_mul_eq_zero horth)
  have hT : Y * i₀ = i₀ * toRows₁ T + v * toRows₂ T := by
    conv_lhs => rw [hT_cols, ← fromRows_toRows T, fromCols_mul_fromRows]
  have htop : formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀ - 1 = toRows₁ T :=
    calc _ = formAdjoint J' J i₀ * (Y * i₀) := by
          simp [Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hP.formAdjoint_mul_self hJ']
      _ = toRows₁ T := by
          simp [hT, Matrix.mul_add, ← Matrix.mul_assoc, hP.formAdjoint_mul_self hJ',
            hP.formAdjoint_mul_eq_zero]
  have hlast (j : m) : T (Sum.inr (Fin.last d)) j = 0 := by
    have hgram : vᴴ * J * v * toRows₂ T = 0 := by
      rwa [hT, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hP.conjTranspose_mul_mul_eq_zero hJ, Matrix.zero_mul, zero_add] at horth
    have hentry : (vᴴ * J * v) (Fin.last d) (Fin.last d) * T (Sum.inr (Fin.last d)) j = 0 := by
      simpa [Matrix.mul_apply (M := vᴴ * J * v), hP.gram_eq_zero, Fin.sum_univ_castSucc,
        Fin.castSucc_ne_last] using congrFun₂ hgram (Fin.last d) j
    rcases hP.gram_last with h1 | h1 <;> simpa [h1] using hentry
  refine inducesModFlag_iff.mpr ⟨(toRows₂ T).submatrix Fin.castSucc id, ?_⟩
  rw [hT, htop, add_right_inj]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hlast]

/-- The compression $`g \mapsto i_0^\dagger \cdot g \cdot i_0` is multiplicative on
{lean}`positionGroup J v`. -/
private theorem formAdjoint_conj_mul (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : IsUnit J'.det) (g₁ g₂ : positionGroup J v) :
    formAdjoint J' J i₀ * (((g₁ * g₂).val : GL n K) : Matrix n n K) * i₀ =
      formAdjoint J' J i₀ * ((g₁.val : GL n K) : Matrix n n K) * i₀ *
        (formAdjoint J' J i₀ * ((g₂.val : GL n K) : Matrix n n K) * i₀) := by
  obtain ⟨N, -, hN, -⟩ := lowersFlag_iff.mp (lowersFlag_positionSum g₁)
  obtain ⟨C, hC⟩ := inducesModFlag_iff.mp (hP.inducesModFlag hJ hJu hJ' g₂)
  have hact : ((g₂.val : GL n K) : Matrix n n K) * i₀ =
      i₀ * (formAdjoint J' J i₀ * ((g₂.val : GL n K) : Matrix n n K) * i₀) +
        v.submatrix id Fin.castSucc * C := by
    simpa [Matrix.sub_mul, Matrix.mul_sub, sub_add_eq_add_sub] using hC
  have hg₁v : ((g₁.val : GL n K) : Matrix n n K) * v.submatrix id Fin.castSucc =
      v.submatrix id Fin.castSucc * (1 + N.submatrix id Fin.castSucc) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_submatrix_id_left (v.submatrix id Fin.castSucc),
      ← hN, ← Matrix.mul_submatrix_id_left, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hzero : formAdjoint J' J i₀ * ((g₁.val : GL n K) : Matrix n n K) *
      v.submatrix id Fin.castSucc = 0 := by
    rw [Matrix.mul_assoc, hg₁v, ← Matrix.mul_assoc, hP.formAdjoint_mul_submatrix_eq_zero,
      Matrix.zero_mul]
  calc formAdjoint J' J i₀ * (((g₁ * g₂).val : GL n K) : Matrix n n K) * i₀
      = formAdjoint J' J i₀ * ((g₁.val : GL n K) : Matrix n n K) *
          (((g₂.val : GL n K) : Matrix n n K) * i₀) := by simp [Matrix.mul_assoc]
    _ = formAdjoint J' J i₀ * ((g₁.val : GL n K) : Matrix n n K) * i₀ *
          (formAdjoint J' J i₀ * ((g₂.val : GL n K) : Matrix n n K) * i₀) := by
        rw [hact, Matrix.mul_add, ← Matrix.mul_assoc _ _ C, hzero, Matrix.zero_mul, add_zero,
          ← Matrix.mul_assoc]

/-- For $`g \in \operatorname{positionGroup}(J, v)`, the {lean}`J'`-adjoint of
$`i_0^\dagger \cdot g \cdot i_0` is a left inverse of it. -/
private theorem formAdjoint_formAdjoint_conj_mul_self (hP : IsUnitaryPosition J J' d v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det)
    (g : positionGroup J v) :
    formAdjoint J' J' (formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀) *
      (formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀) = 1 := by
  have hadj : formAdjoint J' J' (formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀) =
      formAdjoint J' J i₀ * ((g⁻¹.val : GL n K) : Matrix n n K) * i₀ := by
    rw [formAdjoint_mul hJu, formAdjoint_mul hJu, formAdjoint_formAdjoint hJ' hJ hJ'u hJu,
      ← Matrix.val_inv_eq_formAdjoint hJu g.val.property, Matrix.mul_assoc,
      Subgroup.coe_inv, Subgroup.coe_inv]
  rw [hadj, ← hP.formAdjoint_conj_mul hJ hJu hJ'u g⁻¹ g]
  simp [hP.formAdjoint_mul_self hJ'u]

/-- The induced group homomorphism $`g \mapsto i_0^\dagger \cdot g \cdot i_0` from
{lean}`positionGroup J v` to {lean}`Matrix.unitaryGroupOf J'`. -/
noncomputable def inducedHom (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) :
    positionGroup J v →* unitaryGroupOf J' :=
  MonoidHom.mk'
    (fun g ↦ unitaryGroupOf.ofMatrix ((isUnit_iff_isUnit_det J').2 hJ'u) _
      (Matrix.star_mul_mul_eq_of_formAdjoint_mul_self
        (hP.formAdjoint_formAdjoint_conj_mul_self hJ hJu hJ' hJ'u g)))
    fun g₁ g₂ ↦ Subtype.ext (Units.ext (by
      simpa [unitaryGroupOf.val_ofMatrix] using hP.formAdjoint_conj_mul hJ hJu hJ'u g₁ g₂))

/-- The underlying matrix of {lean}`hP.inducedHom hJ hJu hJ' hJ'u g` is
$`i_0^\dagger \cdot g \cdot i_0`. -/
@[simp] theorem coe_inducedHom (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) (g : positionGroup J v) :
    ((hP.inducedHom hJ hJu hJ' hJ'u g : GL m K) : Matrix m m K) =
      formAdjoint J' J i₀ * ((g.val : GL n K) : Matrix n n K) * i₀ :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- Uniqueness of {name}`inducedHom`: if $`g - 1` induces $`y - 1` on {lean}`i₀` modulo
$`v_1, \ldots, v_d`, then {lean}`hP.inducedHom hJ hJu hJ' hJ'u g = y`. -/
theorem inducedHom_eq_of_inducesModFlag (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) {g : positionGroup J v}
    {y : unitaryGroupOf J'}
    (h : InducesModFlag v i₀ (((g.val : GL n K) : Matrix n n K) - 1)
      (((y : GL m K) : Matrix m m K) - 1)) :
    hP.inducedHom hJ hJu hJ' hJ'u g = y := by
  obtain ⟨C, hC⟩ := inducesModFlag_iff.mp h
  have hadj : formAdjoint J' J i₀ * ((((g.val : GL n K) : Matrix n n K) - 1) * i₀) =
      ((y : GL m K) : Matrix m m K) - 1 := by
    simp [hC, Matrix.mul_add, ← Matrix.mul_assoc, hP.formAdjoint_mul_self hJ'u,
      hP.formAdjoint_mul_submatrix_eq_zero]
  refine Subtype.ext (Units.ext ?_)
  simpa [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hP.formAdjoint_mul_self hJ'u] using hadj

/-- Surjectivity of {name}`inducedHom`: every $`y \in \operatorname{unitaryGroupOf}(J')` is the
image of an element $`g \in \operatorname{positionGroup}(J, v)` acting by {lean}`y` on {lean}`i₀`
and trivially on its orthogonal complement. -/
theorem exists_inducedHom_eq (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) (y : unitaryGroupOf J') :
    ∃ g : positionGroup J v, hP.inducedHom hJ hJu hJ' hJ'u g = y ∧
      ((g.val : GL n K) : Matrix n n K) - 1 =
        i₀ * (((y : GL m K) : Matrix m m K) - 1) * formAdjoint J' J i₀ := by
  let A (z : unitaryGroupOf J') : Matrix n n K :=
    1 - i₀ * (1 - ((z : GL m K) : Matrix m m K)) * formAdjoint J' J i₀
  have hcancel (M : Matrix m n K) : formAdjoint J' J i₀ * (i₀ * M) = M := by
    rw [← Matrix.mul_assoc, hP.formAdjoint_mul_self hJ'u, Matrix.one_mul]
  have hsub : A y - 1 = i₀ * (((y : GL m K) : Matrix m m K) - 1) * formAdjoint J' J i₀ := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul]
  have hadj : formAdjoint J J (A y) = A y⁻¹ := by
    simp only [A, formAdjoint_sub, formAdjoint_one hJu, formAdjoint_one hJ'u,
      formAdjoint_mul hJ'u, formAdjoint_formAdjoint hJ' hJ hJ'u hJu,
      ← Matrix.val_inv_eq_formAdjoint hJ'u y.property, Matrix.mul_assoc, Subgroup.coe_inv]
  have hmul : formAdjoint J J (A y) * A y = 1 := by
    have hinv (M : Matrix m n K) :
        (((y⁻¹ : unitaryGroupOf J') : GL m K) : Matrix m m K) *
          (((y : GL m K) : Matrix m m K) * M) = M := by
      rw [← Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.one_mul]
    rw [hadj]
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hcancel, hinv, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hlowers : LowersFlag v (A y - 1) 0 :=
    lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl,
      by simp [hsub, Matrix.mul_assoc, hP.formAdjoint_mul_eq_zero], by simp⟩
  have hind : formAdjoint J' J i₀ * A y * i₀ = ((y : GL m K) : Matrix m m K) := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hP.formAdjoint_mul_self hJ'u,
      hcancel]
  exact ⟨⟨unitaryGroupOf.ofMatrix ((isUnit_iff_isUnit_det J).2 hJu) (A y)
      (Matrix.star_mul_mul_eq_of_formAdjoint_mul_self hmul),
      mem_positionGroup_iff.mpr ⟨0, by simpa [unitaryGroupOf.val_ofMatrix] using hlowers⟩⟩,
    Subtype.ext (Units.ext (by simpa [unitaryGroupOf.val_ofMatrix] using hind)),
    by simpa [unitaryGroupOf.val_ofMatrix] using hsub⟩

/-- {name}`inducedHom` is surjective. -/
theorem inducedHom_surjective (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian)
    (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) :
    Function.Surjective (hP.inducedHom hJ hJu hJ' hJ'u) :=
  fun y ↦ (hP.exists_inducedHom_eq hJ hJu hJ' hJ'u y).imp fun _ h ↦ h.1

/-- On {lean}`positionGroup J v`, $`g - 1` and $`\operatorname{inducedHom}(g) - 1` have the same
trace. -/
theorem trace_sub_one_eq_trace_inducedHom_sub_one (hP : IsUnitaryPosition J J' d v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det)
    (g : positionGroup J v) :
    (((g.val : GL n K) : Matrix n n K) - 1).trace =
      (((hP.inducedHom hJ hJu hJ' hJ'u g : GL m K) : Matrix m m K) - 1).trace := by
  rw [coe_inducedHom]
  exact hP.trace_eq hJ hJu hJ'u (lowersFlag_positionSum g) (hP.inducesModFlag hJ hJu hJ'u g)
    (lowersFlag_formAdjoint_sub_one hJu g)

end IsUnitaryPosition

namespace IsStationaryPosition

/-- On {lean}`positionGroup J v` of a stationary position with {name}`J`-self-adjoint {lean}`μ`, the
phase difference $`tr(\mu(g - 1)) - tr(\mu'(\operatorname{inducedHom}(g) - 1))` equals
{lean}`positionSum g - star (positionSum g)`. -/
theorem trace_mul_sub_one_sub_trace_mul_inducedHom_sub_one_eq {X : Type*} {μ : Matrix n n K}
    {μ' : Matrix m m K} {ι : X → n} {ι' : X → m} (hP : IsStationaryPosition J J' μ μ' ι ι' d v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det)
    (hμ : formAdjoint J J μ = μ) (g : positionGroup J v) :
    (μ * (((g.val : GL n K) : Matrix n n K) - 1)).trace -
        (μ' * (((hP.inducedHom hJ hJu hJ' hJ'u g : GL m K) : Matrix m m K) - 1)).trace =
      positionSum g - star (positionSum g) := by
  have h := hP.trace_mul_sub_trace_mul_eq hJ hJu hJ'u hμ (lowersFlag_positionSum g)
    (hP.inducesModFlag hJ hJu hJ'u g) (lowersFlag_formAdjoint_sub_one hJu g)
  simpa [positionSum_inv hP.linearIndependent, sub_eq_add_neg] using h

end IsStationaryPosition

end PositionHom

end TauCeti
