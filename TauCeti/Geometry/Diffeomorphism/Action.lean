/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions by diffeomorphisms

The self-diffeomorphism group $`M \simeq_{m}^{n}\langle I, I\rangle M` acts on the underlying
manifold by evaluation: $`\varphi \cdot x = \varphi x`. This file records that action, its
faithfulness, and continuity in the point.

The action formalization mirrors Mathlib's {name}`Homeomorph.applyMulAction`
({module}`Mathlib.Topology.Algebra.ConstMulAction`, added in Kim Morrison's mathlib4#40135), which
generalizes {name}`Equiv.Perm.applyMulAction`.

The evaluation action and the forgetful homomorphism
$`\operatorname{Diff}(M) \to \operatorname{Homeomorph}(M)` are the basic API relating the abstract
group $`\operatorname{Diff}(M)` to the space it acts on: faithfulness identifies a diffeomorphism
with the permutation of $`M` it induces, and continuity in the point records that each
diffeomorphism acts by a homeomorphism.

Conversely, whenever each element of a group acts by a $`C^n` map, the action defines a
homomorphism to the group of self-diffeomorphisms. No topology on the acting group is needed.

## Main definitions

* {forward}`Diffeomorph.applyMulAction`: the {name}`MulAction` of
  $`M \simeq_{m}^{n}\langle I, I\rangle M` on $`M` with $`\varphi \cdot x = \varphi x`.
* {forward}`Diffeomorph.applyFaithfulSMul`: the action is faithful.
* {forward}`Diffeomorph.applyContinuousConstSMul`: each diffeomorphism acts continuously.
* {forward}`Diffeomorph.applySubgroupContinuousConstSMul`: subgroups inherit continuity in the
  point.
* {forward}`Diffeomorph.smulMonoidHom`: the homomorphism to the diffeomorphism group induced by an
  action by $`C^n` maps.

## Main statements

* {forward}`Diffeomorph.isFixedPt_zpow_iff_minimalPeriod_dvd`: a point is fixed by $`f^k` exactly
  when its minimal period under $`f` divides $`k`.
* {forward}`Diffeomorph.exists_zpow_apply_eq_iff`: the orbit of a periodic point under the integer
  powers of $`f` consists of its iterates below the minimal period.
* {forward}`Diffeomorph.apply_zpow_apply_of_invariant`: a function invariant under $`f` is invariant
  under every integer power of $`f`.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}

section Evaluation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The tautological action of the self-diffeomorphism group on the manifold by evaluation. -/
instance applyMulAction : MulAction (M ≃ₘ^n⟮I, I⟯ M) M where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The tautological action of {lean}`M ≃ₘ^n⟮I, I⟯ M` on {lean}`M` is given by evaluation. -/
@[simp]
theorem smul_def (f : M ≃ₘ^n⟮I, I⟯ M) (x : M) : f • x = f x := rfl

/-- The action homomorphism of the tautological diffeomorphism action is the forgetful homomorphism
to permutations. -/
@[simp]
theorem toPermHom_eq_toPerm :
    MulAction.toPermHom (M ≃ₘ^n⟮I, I⟯ M) M = toPerm := by
  ext f x
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_def, toPerm_apply,
    coe_toEquiv]

/-- A point {lean}`x` is a fixed point of the power $`f^k` of a self-diffeomorphism exactly when the
minimal period of {lean}`x` under {lean}`f` divides {lean}`k`. -/
theorem isFixedPt_zpow_iff_minimalPeriod_dvd (f : M ≃ₘ^n⟮I, I⟯ M) (x : M) (k : ℤ) :
    Function.IsFixedPt (f ^ k) x ↔ (Function.minimalPeriod f x : ℤ) ∣ k := by
  simpa [Function.IsFixedPt] using MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := f) (b := x)
    (n := k)

/-- For a periodic point {lean}`x` of a self-diffeomorphism {lean}`f`, the points $`(f^k) x` with
$`k \in \mathbb{Z}` are the iterates $`f^j x` with $`j` below the least period of {lean}`x`. -/
theorem exists_zpow_apply_eq_iff {f : M ≃ₘ^n⟮I, I⟯ M} {x : M} (hx : x ∈ Function.periodicPts f)
    {y : M} : (∃ k : ℤ, (f ^ k) x = y) ↔ ∃ j < Function.minimalPeriod f x, f^[j] x = y := by
  have hm := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hiter (j : ℕ) : (f ^ (j : ℤ)) x = f^[j] x := by rw [zpow_natCast, coe_pow]
  constructor
  · rintro ⟨k, rfl⟩
    -- Reduce the exponent modulo the least period.
    have hk := MulAction.zpow_smul_mod_minimalPeriod f x k
    simp only [smul_def] at hk
    have hnn : 0 ≤ k % (Function.minimalPeriod f x : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : k % (Function.minimalPeriod f x : ℤ) < Function.minimalPeriod f x :=
      Int.emod_lt_of_pos _ (by omega)
    refine ⟨(k % (Function.minimalPeriod f x : ℤ)).toNat, by omega, ?_⟩
    rw [← hiter, Int.toNat_of_nonneg hnn, hk]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, hiter j⟩

/-- A function invariant under a self-diffeomorphism {lean}`f` is invariant under every integer
power of {lean}`f`. -/
theorem apply_zpow_apply_of_invariant {β : Type*} {g : M → β} (f : M ≃ₘ^n⟮I, I⟯ M)
    (hg : ∀ x, g (f x) = g x) (k : ℤ) (x : M) : g ((f ^ k) x) = g x := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, mul_apply, ih, hg]
  | pred k ih => rw [zpow_sub_one, mul_apply, ih, inv_apply, ← hg, apply_symm_apply]

/-- The tautological action of {lean}`M ≃ₘ^n⟮I, I⟯ M` on {lean}`M` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (M ≃ₘ^n⟮I, I⟯ M) M :=
  ⟨fun h => Diffeomorph.ext h⟩

/-- The action of each self-diffeomorphism on {lean}`M` is continuous. -/
instance applyContinuousConstSMul : ContinuousConstSMul (M ≃ₘ^n⟮I, I⟯ M) M :=
  ⟨fun f => f.continuous⟩

/-- A subgroup of the self-diffeomorphism group acts continuously on {lean}`M` in the point, by the
generic subgroup transfer for {name}`ContinuousConstSMul`. -/
abbrev applySubgroupContinuousConstSMul (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) :
    ContinuousConstSMul G M :=
  inferInstance

end Evaluation

variable {n : ℕ∞ω} {G M : Type*} [Group G] [TopologicalSpace M] [ChartedSpace H M]
  [MulAction G M] [ContMDiffConstSMul I n G M]

variable (I n G M) in
/-- An action by $`C^n` maps defines a homomorphism into the group of $`C^n` self-diffeomorphisms.
The individual maps are {name}`Diffeomorph.constSmul`, with inverses given by the inverse elements.
-/
def smulMonoidHom : G →* (M ≃ₘ^n⟮I, I⟯ M) where
  toFun := constSmul I n
  map_one' := constSmul_one.trans one_def.symm
  map_mul' g h := (constSmul_mul g h).trans (mul_def _ _).symm

/-- The action homomorphism sends each element to its fixed-action diffeomorphism. -/
theorem smulMonoidHom_apply (g : G) :
    smulMonoidHom I n G M g = constSmul I n g := (rfl)

/-- The diffeomorphism attached to a group element acts by scalar multiplication. -/
@[simp]
theorem smulMonoidHom_apply_apply (g : G) (x : M) :
    smulMonoidHom I n G M g x = g • x := by
  rw [smulMonoidHom_apply, constSmul_apply]

end Diffeomorph
