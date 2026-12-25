/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Submodule.CardFinrank

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Pi.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of $`\operatorname{GL}_n(k)` on the subspaces of $`k^n`

The group $`\operatorname{GL}_n(k)` of a field $`k` acts on the subspaces of $`k^n` by the pointwise
action, $`g \cdot W = \{g v : v \in W\}`. Through {name}`Matrix.GeneralLinearGroup.toLin` this is
the action of the automorphisms of $`k^n`
({forward}`Matrix.GeneralLinearGroup.toLin_smul_submodule`), so the general results of
{module}`TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit` apply: the action preserves the
dimension, and it is transitive on the subspaces of each fixed dimension. By the orbit-stabilizer
theorem the index of the stabilizer of $`W` is the number of subspaces of the dimension of $`W`,
which over a finite field with $`q` elements is the Gaussian binomial coefficient $`[n, \dim W]_q`
({name}`TauCeti.card_submodule_finrank_eq_gaussianBinomial`).

## Main results

* {forward}`Matrix.GeneralLinearGroup.toLin_smul_submodule`: $`g` acts on subspaces as the
  automorphism $`\operatorname{toLin}(g)`.
* {forward}`Matrix.GeneralLinearGroup.finrank_smul_submodule`: $`\dim (g \cdot W) = \dim W`.
* {forward}`Matrix.GeneralLinearGroup.exists_smul_eq_of_finrank_eq`: subspaces of the same dimension
  are carried to one another by some $`g \in \operatorname{GL}_n(k)`.
* {forward}`Matrix.GeneralLinearGroup.orbit_submodule_eq`: the orbit of $`W` is the set of subspaces
  of the dimension of $`W`.
* {forward}`Matrix.GeneralLinearGroup.index_stabilizer_submodule_eq_gaussianBinomial`: over a field
  with $`q` elements the stabilizer of $`W` has index $`[n, \dim W]_q`.
* {forward}`TauCeti.zeroPrefixSubspace` of $`k`, $`n` and $`j`: the subspace $`S_j` of $`k^n` of
  vectors whose first $`j` coordinates vanish, of dimension $`n - j`.
* {forward}`TauCeti.zeroPrefixSubspace_eq_pi`: $`S_j` is a {name}`Submodule.pi`, the form used by
  the general entry criterion {name}`Matrix.GeneralLinearGroup.smul_pi_le_pi_iff`.
* {forward}`Matrix.GeneralLinearGroup.mem_stabilizer_zeroPrefixSubspace_iff`: the stabilizer of
  $`S_j` is the block upper triangular group with vanishing block in rows $`< j` and columns
  $`\ge j`.
-/

public section

open Module
open scoped Pointwise

namespace Matrix.GeneralLinearGroup

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The pointwise action of $`g \in \operatorname{GL}_n(k)` on vectors is multiplication by its
matrix. -/
theorem smul_eq_mulVec (g : GL n k) (v : n → k) : g • v = (g : Matrix n n k) *ᵥ v :=
  (rfl)

/-- An invertible matrix acts on the subspaces of $`k^n` as the automorphism {lean}`toLin g`. -/
theorem toLin_smul_submodule (g : GL n k) (W : Submodule k (n → k)) : toLin g • W = g • W :=
  (rfl)

/-- The action of $`\operatorname{GL}_n(k)` on the subspaces of $`k^n` preserves the dimension. -/
theorem finrank_smul_submodule (g : GL n k) (W : Submodule k (n → k)) :
    finrank k ↥(g • W) = finrank k W := by
  rw [← toLin_smul_submodule]
  exact Submodule.finrank_units_smul _ W

/-- *$`\operatorname{GL}_n(k)` acts transitively on the subspaces of $`k^n` of each dimension.* Two
subspaces of the same dimension are carried to one another by some invertible matrix. -/
theorem exists_smul_eq_of_finrank_eq {W W' : Submodule k (n → k)}
    (h : finrank k W = finrank k W') : ∃ g : GL n k, g • W = W' := by
  obtain ⟨g, hg⟩ := Submodule.mem_orbit_units_iff.2 h.symm
  exact ⟨toLin.symm g, by rw [← toLin_smul_submodule, MulEquiv.apply_symm_apply]; exact hg⟩

/-- The orbit of a subspace {lean}`W` of $`k^n` under $`\operatorname{GL}_n(k)` consists of the
subspaces of the dimension of {lean}`W`. -/
theorem orbit_submodule_eq (W : Submodule k (n → k)) :
    MulAction.orbit (GL n k) W = {W' : Submodule k (n → k) | finrank k W' = finrank k W} := by
  ext W'
  refine ⟨?_, fun h ↦ exists_smul_eq_of_finrank_eq h.symm⟩
  rintro ⟨g, rfl⟩
  exact finrank_smul_submodule g W

/-- *The index of the stabilizer of a subspace* {lean}`W` of $`k^n` in $`\operatorname{GL}_n(k)` is
the number of subspaces of the dimension of {lean}`W`. -/
theorem index_stabilizer_submodule_eq_natCard (W : Submodule k (n → k)) :
    (MulAction.stabilizer (GL n k) W).index =
      Nat.card {W' : Submodule k (n → k) // finrank k W' = finrank k W} := by
  rw [MulAction.index_stabilizer, orbit_submodule_eq, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- *The index of the stabilizer of a subspace over a finite field.* If {lean}`k` has $`q` elements,
the stabilizer of a subspace {lean}`W` of $`k^n` has index the Gaussian binomial coefficient
$`[n, \dim W]_q`. -/
theorem index_stabilizer_submodule_eq_gaussianBinomial [Fintype k] (W : Submodule k (n → k)) :
    (MulAction.stabilizer (GL n k) W).index =
      TauCeti.gaussianBinomial (Fintype.card k) (Fintype.card n) (finrank k W) := by
  rw [index_stabilizer_submodule_eq_natCard, TauCeti.card_submodule_finrank_eq_gaussianBinomial,
    finrank_fintype_fun_eq_card]

end Matrix.GeneralLinearGroup

/-! ### The zero-prefix subspaces -/

namespace TauCeti

variable (k : Type*) [Field k] (n j : ℕ)

/-- The subspace $`S_j` of $`k^n` of vectors whose first {lean}`j` coordinates vanish: the kernel of
the restriction to the coordinates $`i < j`. Its stabilizer in $`\operatorname{GL}_n(k)` is the
block upper triangular group with vanishing block in rows $`< j` and columns $`\ge j`
({forward (full := Matrix.GeneralLinearGroup.mem_stabilizer_zeroPrefixSubspace_iff)}`mem_stabilizer_zeroPrefixSubspace_iff`).
-/
def zeroPrefixSubspace : Submodule k (Fin n → k) :=
  LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {i : Fin n // (i : ℕ) < j} → Fin n))

/-- The defining equation of {name}`zeroPrefixSubspace`, for modules that import it: the definition
is not exposed. -/
theorem zeroPrefixSubspace_def :
    zeroPrefixSubspace k n j =
      LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {i : Fin n // (i : ℕ) < j} → Fin n)) :=
  (rfl)

variable {k n j}

/-- A vector lies in $`S_j` exactly when its first {lean}`j` coordinates vanish. -/
@[simp]
theorem mem_zeroPrefixSubspace {v : Fin n → k} :
    v ∈ zeroPrefixSubspace k n j ↔ ∀ i : Fin n, (i : ℕ) < j → v i = 0 := by
  rw [zeroPrefixSubspace_def, LinearMap.mem_ker_funLeft, Subtype.forall]

/-- $`S_j` is {lean}`(Submodule.pi {b | b < j} (fun _ ↦ ⊥) : Submodule k (Fin n → k))`, the form
used by the general entry criterion {name}`Matrix.GeneralLinearGroup.smul_pi_le_pi_iff`. -/
theorem zeroPrefixSubspace_eq_pi :
    zeroPrefixSubspace k n j = Submodule.pi {b : Fin n | (b : ℕ) < j} fun _ ↦ ⊥ := by
  ext v
  simp [Submodule.mem_pi]

/-- The subspace $`S_j` has dimension $`n - j` (it is $`0` for $`j \ge n`). -/
theorem finrank_zeroPrefixSubspace :
    finrank k (zeroPrefixSubspace k n j) = n - j := by
  rw [zeroPrefixSubspace_def, LinearMap.finrank_ker_funLeft_of_injective Subtype.val_injective,
    Fintype.card_fin, Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti (zeroPrefixSubspace zeroPrefixSubspace_eq_pi)

variable {k : Type*} [Field k] {n j : ℕ}

/-- $`g \cdot S_j \le S_i` exactly when the entries $`g_{ab}` with $`a < i` and $`j \le b` vanish.
-/
theorem smul_zeroPrefixSubspace_le_iff {i : ℕ} (g : GL (Fin n) k) :
    g • zeroPrefixSubspace k n j ≤ zeroPrefixSubspace k n i ↔
      ∀ a b : Fin n, (a : ℕ) < i → j ≤ (b : ℕ) → (g : Matrix (Fin n) (Fin n) k) a b = 0 := by
  rw [zeroPrefixSubspace_eq_pi, zeroPrefixSubspace_eq_pi, smul_pi_le_pi_iff]
  simp only [Set.mem_ofPred_eq, not_lt, Submodule.mem_bot]
  exact ⟨fun h a b ha hb ↦ h a ha b hb, fun h a ha b hb ↦ h a b ha hb⟩

/-- $`S_j \le g \cdot S_i` exactly when the entries $`(g^{-1})_{ab}` with $`a < i` and $`j \le b`
vanish. -/
theorem le_smul_zeroPrefixSubspace_iff {i : ℕ} (g : GL (Fin n) k) :
    zeroPrefixSubspace k n j ≤ g • zeroPrefixSubspace k n i ↔
      ∀ a b : Fin n, (a : ℕ) < i → j ≤ (b : ℕ) →
        ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) a b = 0 := by
  rw [← smul_zeroPrefixSubspace_le_iff]
  -- `Set.subset_smul_set_iff` on the carriers, which are `↑(g • W) = g • ↑W` by definition
  -- (`Submodule.coe_pointwise_smul`)
  exact Set.subset_smul_set_iff (a := g)

/-- *The stabilizer of $`S_j`* in $`\operatorname{GL}_n(k)` consists of the matrices whose entries
$`g_{ab}` with $`a < j \le b` vanish. -/
theorem mem_stabilizer_zeroPrefixSubspace_iff (g : GL (Fin n) k) :
    g ∈ MulAction.stabilizer (GL (Fin n) k) (zeroPrefixSubspace k n j) ↔
      ∀ a b : Fin n, (a : ℕ) < j → j ≤ (b : ℕ) → (g : Matrix (Fin n) (Fin n) k) a b = 0 := by
  rw [MulAction.mem_stabilizer_iff, ← smul_zeroPrefixSubspace_le_iff]
  exact ⟨le_of_eq, fun h ↦ Submodule.eq_of_le_of_finrank_eq h
    (finrank_smul_submodule g _)⟩

end Matrix.GeneralLinearGroup
