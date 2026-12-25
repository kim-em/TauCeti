/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
public import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Matrix
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.Basic
import TauCeti.GroupTheory.Coxeter.Basic
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.CoxeterSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl group of a Kac–Moody realization is a Coxeter group

Let $`A`, a {forward_lean (ns := TauCeti)}`Matrix I I ℤ` be a generalized Cartan matrix
({forward_lean (ns := TauCeti)}`(A : Matrix I I ℤ) i i = 2`, $`A i j \le 0` for $`i \ne j`, and
$`A i j = 0 \leftrightarrow A j i = 0`) and let $`R`, a
{forward_lean (ns := TauCeti)}`CartanRealization ((A : Matrix I I ℤ).map (Int.cast : ℤ → K)) H` be a
realization of $`A` over a field $`K`. No symmetrizability, nonsingularity, finiteness of $`I`, or
finite dimensionality of $`H` is assumed.

The simple reflections satisfy the Coxeter relations of
{name}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` $`A` over any field
({name}`TauCeti.CartanRealization.pow_simpleReflection_mul_simpleReflection_eq_one`), so the
homomorphism {name}`TauCeti.CartanRealization.coxeterHom` from the Coxeter group corestricts to a
surjection onto the Weyl group. From the sign criterion
{name}`TauCeti.CartanRealization.coxeterHom_apply_root_mem_posRootCone`, this file proves Kac's
*Lemma 3.11* and *Proposition 3.13* over any field of characteristic zero:

* $`\mathcal{l}(w s_i) < \mathcal{l}(w)` if and only if $`-w(\alpha_i) \in Q_+`, and
  $`\mathcal{l}(w s_i) = \mathcal{l}(w) + 1` if and only if $`w(\alpha_i) \in Q_+`;
* the surjection from {name}`CoxeterMatrix.Group` of
  {name}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` $`A` onto
  {name}`TauCeti.CartanRealization.weylGroup` of $`R` is an isomorphism of groups, equipping
  {name}`TauCeti.CartanRealization.weylGroup` of $`R` with a {name}`CoxeterSystem` whose Coxeter
  length agrees with {name}`TauCeti.CartanRealization.weylLength` of $`R`;
* the action of {name}`TauCeti.CartanRealization.weylGroup` of $`R` on the root lattice $`Q` is
  faithful even when $`A` is singular or $`H` has central directions, and any two
  characteristic-zero realizations of $`A` have canonically isomorphic Weyl groups matching simple
  reflections index-by-index.

## Main definitions

* {forward}`TauCeti.CartanRealization.weylCoxeterHom`: the corestriction of
  {name}`TauCeti.CartanRealization.coxeterHom` to the Weyl group, over any field.
* {forward}`TauCeti.CartanRealization.weylCoxeterEquiv`,
  {forward}`TauCeti.CartanRealization.weylCoxeterSystem`: the Coxeter group isomorphism and
  {name}`CoxeterSystem` on {name}`TauCeti.CartanRealization.weylGroup` of $`R` in characteristic
  zero.
* {forward}`TauCeti.CartanRealization.weylGroupEquiv`: the canonical isomorphism between the Weyl
  groups of any two characteristic-zero realizations of $`A`.

## Main results

* {forward}`TauCeti.CartanRealization.weylCoxeterHom_surjective`,
  {forward}`TauCeti.CartanRealization.weylCoxeterHom_injective`: the Coxeter group maps onto the
  Weyl group over any field, and injectively in characteristic zero.
* {forward}`TauCeti.CartanRealization.weylLength_mul_weylSimple_lt_iff`,
  {forward}`TauCeti.CartanRealization.weylLength_mul_weylSimple_eq_add_one_iff`: Kac's Lemma 3.11.
* {forward}`TauCeti.CartanRealization.weylCoxeterSystem_length`: Coxeter length equals
  {name}`TauCeti.CartanRealization.weylLength` of $`R`.
* {forward}`TauCeti.CartanRealization.rootLatticeAction_injective`: $`W` acts faithfully on $`Q`.

## References

* V. G. Kac, _Infinite-dimensional Lie algebras_, third edition, Cambridge University Press, 1990,
  §§3.7–3.13 (Lemma 3.11 and Proposition 3.13).
-/

public section

open Module

namespace TauCeti

namespace CartanRealization

/-! ### The Coxeter group onto the Weyl group over an arbitrary field -/

section ArbitraryField

variable {I K H : Type*} [DecidableEq I] [Field K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

/-- The canonical group homomorphism from the Coxeter group of
{lean}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix A` onto {lean}`R.weylGroup`, sending each
generator $`i` to {lean}`R.weylSimple _` $`i`: the corestriction of
{name}`TauCeti.CartanRealization.coxeterHom` to its range. -/
noncomputable def weylCoxeterHom (hdiag : ∀ i, A i i = 2)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    (coxeterMatrixOfGeneralizedCartanMatrix A).Group →* R.weylGroup (diag_map_intCast hdiag) :=
  (R.coxeterHom (diag_map_intCast hdiag) hzero).codRestrict _ fun g ↦
    R.range_coxeterHom (diag_map_intCast hdiag) hzero ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩

@[simp]
theorem coe_weylCoxeterHom (hdiag : ∀ i, A i i = 2) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (g : (coxeterMatrixOfGeneralizedCartanMatrix A).Group) :
    (R.weylCoxeterHom hdiag hzero g : Dual K H ≃ₗ[K] Dual K H) =
      R.coxeterHom (diag_map_intCast hdiag) hzero g := (rfl)

@[simp]
theorem weylCoxeterHom_simple (hdiag : ∀ i, A i i = 2)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (i : I) :
    R.weylCoxeterHom hdiag hzero ((coxeterMatrixOfGeneralizedCartanMatrix A).simple i) =
      R.weylSimple (diag_map_intCast hdiag) i :=
  Subtype.ext <| by rw [coe_weylCoxeterHom, coxeterHom_simple, coe_weylSimple]

@[simp]
theorem weylCoxeterHom_wordProd (hdiag : ∀ i, A i i = 2)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (l : List I) :
    R.weylCoxeterHom hdiag hzero
        ((coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.wordProd l) =
      (l.map (R.weylSimple (diag_map_intCast hdiag))).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (congrArg (fun f ↦ l.map f)
    (funext (R.weylCoxeterHom_simple hdiag hzero)))

/-- {name}`weylCoxeterHom` is surjective onto {lean}`R.weylGroup`. -/
theorem weylCoxeterHom_surjective (hdiag : ∀ i, A i i = 2)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    Function.Surjective (R.weylCoxeterHom hdiag hzero) := fun w ↦ by
  obtain ⟨l, rfl⟩ := R.exists_word_prod_eq (diag_map_intCast hdiag) w
  exact ⟨(coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.wordProd l,
    R.weylCoxeterHom_wordProd hdiag hzero l⟩

/-- Key step of Kac's Lemma 3.11: if {lean}`i` is not a right descent of {lean}`w` in the presented
Coxeter group, then $`w(\alpha_i) \in Q_+` (over any field {lean}`K`!). This is the sign criterion
{name}`TauCeti.CartanRealization.coxeterHom_apply_root_mem_posRootCone`. -/
private theorem apply_root_mem_posRootCone_of_not_isRightDescent
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) {w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group}
    {i : I}
    (hwi : ¬(coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i) :
    ((R.weylCoxeterHom hdiag hzero w : Dual K H ≃ₗ[K] Dual K H) (R.root i)) ∈
      R.posRootCone :=
  R.coxeterHom_apply_root_mem_posRootCone (diag_map_intCast hdiag) hzero hoff hwi

end ArbitraryField

/-! ### Kac's Lemma 3.11 and the Coxeter presentation in characteristic zero -/

section CoxeterPresentation

variable {I K H : Type*} [DecidableEq I] [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

private theorem isRightDescent_toCoxeterSystem_iff
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group) (i : I) :
    (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i ↔
      -((R.weylCoxeterHom hdiag hzero w : Dual K H ≃ₗ[K] Dual K H) (R.root i)) ∈
        R.posRootCone := by
  let cs₀ := (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem
  have hne : ((R.weylCoxeterHom hdiag hzero w :
      Dual K H ≃ₗ[K] Dual K H) (R.root i)) ≠ 0 :=
    (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr (R.root_linearIndependent.ne_zero i)
  refine ⟨fun hd ↦ ?_, fun hneg ↦ ?_⟩
  · have hnd : ¬cs₀.IsRightDescent (w * cs₀.simple i) i :=
      cs₀.isRightDescent_iff_not_isRightDescent_mul.mp hd
    have hpos := R.apply_root_mem_posRootCone_of_not_isRightDescent hdiag hoff hzero hnd
    dsimp only [cs₀] at hpos
    rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, R.weylCoxeterHom_simple, Subgroup.coe_mul,
      mul_apply_eq_comp, coe_weylSimple, simpleReflection_root_self, map_neg] at hpos
    exact hpos
  · by_contra hnd
    have hpos := R.apply_root_mem_posRootCone_of_not_isRightDescent hdiag hoff hzero hnd
    exact hne (R.isPointed_posRootCone _ hpos hneg)

/-- {name}`weylCoxeterHom` is injective over any field of characteristic zero. -/
theorem weylCoxeterHom_injective (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    Function.Injective (R.weylCoxeterHom hdiag hzero) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  by_contra hw1
  obtain ⟨i, hd⟩ :=
    (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.exists_rightDescent_of_ne_one hw1
  have hneg := (R.isRightDescent_toCoxeterSystem_iff hdiag hoff hzero w i).mp hd
  rw [hw, Subgroup.coe_one, one_apply_eq_self] at hneg
  exact R.root_linearIndependent.ne_zero i
    (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) hneg)

/-- *Kac's Proposition 3.13 (group isomorphism form).* The presented Coxeter group of
{lean}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix A` maps isomorphically onto the Weyl group
{lean}`R.weylGroup _`. -/
noncomputable def weylCoxeterEquiv (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    (coxeterMatrixOfGeneralizedCartanMatrix A).Group ≃* R.weylGroup (diag_map_intCast hdiag) :=
  MulEquiv.ofBijective (R.weylCoxeterHom hdiag hzero)
    ⟨R.weylCoxeterHom_injective hdiag hoff hzero, R.weylCoxeterHom_surjective hdiag hzero⟩

@[simp]
theorem weylCoxeterEquiv_simple (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (i : I) :
    R.weylCoxeterEquiv hdiag hoff hzero ((coxeterMatrixOfGeneralizedCartanMatrix A).simple i) =
      R.weylSimple (diag_map_intCast hdiag) i :=
  R.weylCoxeterHom_simple hdiag hzero i

@[simp]
theorem weylCoxeterEquiv_symm_weylSimple (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (i : I) :
    (R.weylCoxeterEquiv hdiag hoff hzero).symm (R.weylSimple (diag_map_intCast hdiag) i) =
      (coxeterMatrixOfGeneralizedCartanMatrix A).simple i :=
  (R.weylCoxeterEquiv hdiag hoff hzero).symm_apply_eq.mpr
    (R.weylCoxeterEquiv_simple hdiag hoff hzero i).symm

/-- *Kac's Proposition 3.13 ({name}`CoxeterSystem` form).* The Weyl group of a realization of a
generalized Cartan matrix over a characteristic-zero field forms a {name}`CoxeterSystem` with
Coxeter matrix {lean}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix A` and simple reflections
{lean}`R.weylSimple _`. -/
noncomputable def weylCoxeterSystem (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    CoxeterSystem (coxeterMatrixOfGeneralizedCartanMatrix A)
      (R.weylGroup (diag_map_intCast hdiag)) :=
  (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.map
    (R.weylCoxeterEquiv hdiag hoff hzero)

@[simp]
theorem weylCoxeterSystem_simple (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (i : I) :
    (R.weylCoxeterSystem hdiag hoff hzero).simple i =
      R.weylSimple (diag_map_intCast hdiag) i :=
  R.weylCoxeterEquiv_simple hdiag hoff hzero i

@[simp]
theorem weylCoxeterSystem_wordProd (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (l : List I) :
    (R.weylCoxeterSystem hdiag hoff hzero).wordProd l =
      (l.map (R.weylSimple (diag_map_intCast hdiag))).prod := by
  rw [weylCoxeterSystem, CoxeterSystem.wordProd_map]
  exact R.weylCoxeterHom_wordProd hdiag hzero l

/-- The Coxeter length of {lean}`R.weylCoxeterSystem` agrees with the generator word length
{lean}`R.weylLength`. -/
@[simp]
theorem weylCoxeterSystem_length (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) :
    (R.weylCoxeterSystem hdiag hoff hzero).length w =
      R.weylLength (diag_map_intCast hdiag) w := by
  let cs := R.weylCoxeterSystem hdiag hoff hzero
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hprod⟩ := R.exists_length_eq_weylLength (diag_map_intCast hdiag) w
    rw [← hl, ← hprod, ← R.weylCoxeterSystem_wordProd hdiag hoff hzero l]
    exact cs.length_wordProd_le l
  · obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
    rw [hred.eq]
    exact R.weylLength_le_of_prod_eq (diag_map_intCast hdiag)
      (R.weylCoxeterSystem_wordProd hdiag hoff hzero ω).symm

/-- *Kac's Lemma 3.11 (right-descent form).* Index {lean}`i` is a right descent of {lean}`w` if and
only if $`-w(\alpha_i) \in Q_+`. -/
theorem isRightDescent_weylCoxeterSystem_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) (i : I) :
    (R.weylCoxeterSystem hdiag hoff hzero).IsRightDescent w i ↔
      -((w : Dual K H ≃ₗ[K] Dual K H) (R.root i)) ∈ R.posRootCone := by
  let e := R.weylCoxeterEquiv hdiag hoff hzero
  obtain ⟨u, rfl⟩ : ∃ u, e u = w := ⟨e.symm w, e.apply_symm_apply w⟩
  have hdesc : (R.weylCoxeterSystem hdiag hoff hzero).IsRightDescent (e u) i ↔
      (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent u i := by
    rw [CoxeterSystem.IsRightDescent, CoxeterSystem.IsRightDescent,
      CoxeterMatrix.toCoxeterSystem_simple, R.weylCoxeterSystem_simple,
      ← R.weylCoxeterEquiv_simple hdiag hoff hzero, ← map_mul, weylCoxeterSystem,
      CoxeterSystem.length_map, CoxeterSystem.length_map]
  exact hdesc.trans (R.isRightDescent_toCoxeterSystem_iff hdiag hoff hzero u i)

/-- *Kac's Lemma 3.11 (right-ascent form).* Index {lean}`i` is not a right descent of {lean}`w` if
and only if $`w(\alpha_i) \in Q_+`. -/
theorem not_isRightDescent_weylCoxeterSystem_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) (i : I) :
    ¬(R.weylCoxeterSystem hdiag hoff hzero).IsRightDescent w i ↔
      (w : Dual K H ≃ₗ[K] Dual K H) (R.root i) ∈ R.posRootCone := by
  rw [(R.weylCoxeterSystem hdiag hoff hzero).isRightDescent_iff_not_isRightDescent_mul,
    not_not, R.isRightDescent_weylCoxeterSystem_iff, R.weylCoxeterSystem_simple]
  simp [mul_apply_eq_comp]

end CoxeterPresentation

/-! ### {forward_lean}`[DecidableEq I]`-free consequences and realization independence -/

section Consequences

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

/-- *Kac's Lemma 3.11 ({name}`weylLength` descent form)*:
$`\mathcal{l}(w s_i) < \mathcal{l}(w) \leftrightarrow -w(\alpha_i) \in Q_+`. -/
theorem weylLength_mul_weylSimple_lt_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) (i : I) :
    R.weylLength (diag_map_intCast hdiag) (w * R.weylSimple (diag_map_intCast hdiag) i) <
        R.weylLength (diag_map_intCast hdiag) w ↔
      -((w : Dual K H ≃ₗ[K] Dual K H) (R.root i)) ∈ R.posRootCone := by
  classical
  rw [← R.weylCoxeterSystem_length hdiag hoff hzero, ← R.weylCoxeterSystem_length hdiag hoff hzero,
    ← R.weylCoxeterSystem_simple hdiag hoff hzero]
  exact R.isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero w i

/-- *Kac's Lemma 3.11 ({name}`weylLength` ascent form)*:
$`\mathcal{l}(w s_i) = \mathcal{l}(w) + 1 \leftrightarrow w(\alpha_i) \in Q_+`. -/
theorem weylLength_mul_weylSimple_eq_add_one_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) (i : I) :
    R.weylLength (diag_map_intCast hdiag) (w * R.weylSimple (diag_map_intCast hdiag) i) =
        R.weylLength (diag_map_intCast hdiag) w + 1 ↔
      (w : Dual K H ≃ₗ[K] Dual K H) (R.root i) ∈ R.posRootCone := by
  classical
  rw [← R.weylCoxeterSystem_length hdiag hoff hzero, ← R.weylCoxeterSystem_length hdiag hoff hzero,
    ← R.weylCoxeterSystem_simple hdiag hoff hzero,
    ← (R.weylCoxeterSystem hdiag hoff hzero).not_isRightDescent_iff]
  exact R.not_isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero w i

/-- *Sign dichotomy of $`W`-translates of simple roots*: for every $`w \in W` and $`i : I`, either
$`w(\alpha_i) \in Q_+` or $`-w(\alpha_i) \in Q_+`. -/
theorem apply_root_mem_posRootCone_or_neg_mem_posRootCone (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (w : R.weylGroup (diag_map_intCast hdiag)) (i : I) :
    (w : Dual K H ≃ₗ[K] Dual K H) (R.root i) ∈ R.posRootCone ∨
      -((w : Dual K H ≃ₗ[K] Dual K H) (R.root i)) ∈ R.posRootCone := by
  classical
  by_cases hd : (R.weylCoxeterSystem hdiag hoff hzero).IsRightDescent w i
  · exact Or.inr ((R.isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero w i).mp hd)
  · exact Or.inl ((R.not_isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero w i).mp hd)

/-- *The action of the Weyl group on the root lattice $`Q` is faithful*, even when {lean}`A` is
singular or {lean}`H` has central directions. -/
theorem rootLatticeAction_injective (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    Function.Injective (R.rootLatticeAction (diag_map_intCast hdiag)) := by
  classical
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  by_contra hw1
  obtain ⟨i, hd⟩ :=
    (R.weylCoxeterSystem hdiag hoff hzero).exists_rightDescent_of_ne_one hw1
  have hneg := (R.isRightDescent_weylCoxeterSystem_iff hdiag hoff hzero w i).mp hd
  have hfix : (w : Dual K H ≃ₗ[K] Dual K H) (R.root i) = R.root i := by
    have hi := congrArg Subtype.val congr($(hw) ⟨R.root i, R.root_mem_rootLattice i⟩)
    simpa using hi
  rw [hfix] at hneg
  exact R.root_linearIndependent.ne_zero i
    (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) hneg)

/-- *Realization independence of the Weyl group.* Any two realizations of the same generalized
Cartan matrix {lean}`A` over fields of characteristic zero (even of different dimensions or over
different scalar fields) have canonically isomorphic Weyl groups matching simple reflections
index-by-index. -/
noncomputable def weylGroupEquiv {K' H' : Type*} [Field K'] [CharZero K'] [AddCommGroup H']
    [Module K' H'] (R' : CartanRealization (A.map (Int.cast : ℤ → K')) H')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    R.weylGroup (diag_map_intCast hdiag) ≃* R'.weylGroup (diag_map_intCast hdiag) := by
  classical
  exact (R.weylCoxeterEquiv hdiag hoff hzero).symm.trans (R'.weylCoxeterEquiv hdiag hoff hzero)

@[simp]
theorem weylGroupEquiv_weylSimple {K' H' : Type*} [Field K'] [CharZero K'] [AddCommGroup H']
    [Module K' H'] (R' : CartanRealization (A.map (Int.cast : ℤ → K')) H')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (i : I) :
    R.weylGroupEquiv R' hdiag hoff hzero (R.weylSimple (diag_map_intCast hdiag) i) =
      R'.weylSimple (diag_map_intCast hdiag) i := by
  simp [weylGroupEquiv]

@[simp]
theorem weylGroupEquiv_self (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    R.weylGroupEquiv R hdiag hoff hzero = MulEquiv.refl _ :=
  MulEquiv.toMonoidHom_injective <| R.weylGroup_hom_ext (diag_map_intCast hdiag) fun i ↦ by
    simp

@[simp]
theorem weylGroupEquiv_symm {K' H' : Type*} [Field K'] [CharZero K'] [AddCommGroup H']
    [Module K' H'] (R' : CartanRealization (A.map (Int.cast : ℤ → K')) H')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    (R.weylGroupEquiv R' hdiag hoff hzero).symm = R'.weylGroupEquiv R hdiag hoff hzero :=
  MulEquiv.toMonoidHom_injective <| R'.weylGroup_hom_ext (diag_map_intCast hdiag) fun i ↦ by
    simp [MulEquiv.symm_apply_eq]

@[simp]
theorem weylGroupEquiv_trans {K' H' K'' H'' : Type*} [Field K'] [CharZero K'] [AddCommGroup H']
    [Module K' H'] [Field K''] [CharZero K''] [AddCommGroup H''] [Module K'' H'']
    (R' : CartanRealization (A.map (Int.cast : ℤ → K')) H')
    (R'' : CartanRealization (A.map (Int.cast : ℤ → K'')) H'')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    (R.weylGroupEquiv R' hdiag hoff hzero).trans (R'.weylGroupEquiv R'' hdiag hoff hzero) =
      R.weylGroupEquiv R'' hdiag hoff hzero :=
  MulEquiv.toMonoidHom_injective <| R.weylGroup_hom_ext (diag_map_intCast hdiag) fun i ↦ by
    simp

theorem weylGroupEquiv_map {H' : Type*} [AddCommGroup H'] [Module K H'] (e : H ≃ₗ[K] H')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    R.weylGroupEquiv (R.map e) hdiag hoff hzero =
      R.mapWeylGroupEquiv (diag_map_intCast hdiag) e :=
  MulEquiv.toMonoidHom_injective <| R.weylGroup_hom_ext (diag_map_intCast hdiag) fun i ↦ by
    simp

theorem weylGroupEquiv_restrict (M : Submodule K H) (hc : R.corootSpan ≤ M)
    (hs : M ⊔ R.cartanCenter = ⊤) (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    R.weylGroupEquiv (R.restrict M hc hs) hdiag hoff hzero =
      R.restrictWeylGroupEquiv (diag_map_intCast hdiag) M hc hs :=
  MulEquiv.toMonoidHom_injective <| R.weylGroup_hom_ext (diag_map_intCast hdiag) fun i ↦ by
    simp

@[simp]
theorem weylLength_weylGroupEquiv {K' H' : Type*} [Field K'] [CharZero K'] [AddCommGroup H']
    [Module K' H'] (R' : CartanRealization (A.map (Int.cast : ℤ → K')) H')
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (w : R.weylGroup (diag_map_intCast hdiag)) :
    R'.weylLength (diag_map_intCast hdiag) (R.weylGroupEquiv R' hdiag hoff hzero w) =
      R.weylLength (diag_map_intCast hdiag) w :=
  R.weylLength_equiv (diag_map_intCast hdiag) (diag_map_intCast hdiag)
    (R.weylGroupEquiv R' hdiag hoff hzero) (R.weylGroupEquiv_weylSimple R' hdiag hoff hzero) w

end Consequences

/-- When the index type, scalar field, and ambient space lie in a common universe, the Weyl group
carries an {name}`IsCoxeterGroup` proof. -/
theorem isCoxeterGroup_weylGroup.{u} {I K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    IsCoxeterGroup (R.weylGroup (diag_map_intCast hdiag)) := by
  classical
  exact ⟨I, (coxeterMatrixOfGeneralizedCartanMatrix A), ⟨R.weylCoxeterSystem hdiag hoff hzero⟩⟩

/-! ### Concrete checks in type $`A_1` and in empty rank -/

section Examples

/-- Type `A₁`: the Weyl group is generated by a single involution `s₀`, so every element is `1`
or `s₀`, and `s₀` has order `2`. -/
example {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (R : CartanRealization ((CartanMatrix.A 1).map (Int.cast : ℤ → K)) H) :
    let hd := diag_map_intCast (K := K) (fun i ↦ by rw [CartanMatrix.A_one]; fin_cases i; rfl)
    orderOf (R.weylSimple hd 0) = 2 ∧
      ∀ w : R.weylGroup hd, w = 1 ∨ w = R.weylSimple hd 0 := by
  intro hd
  refine ⟨R.orderOf_weylSimple hd 0, ?_⟩
  refine R.weylGroup_induction hd (P := fun w ↦ w = 1 ∨ w = R.weylSimple hd 0)
    (Or.inl rfl) (fun i ↦ Or.inr (congrArg (R.weylSimple hd) (Subsingleton.elim i 0))) ?_
  rintro u v (rfl | rfl) (rfl | rfl) <;> simp

/-- Empty index set: the Weyl group is trivial and every element has word length `0`. -/
example {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (R : CartanRealization ((0 : Matrix (Fin 0) (Fin 0) ℤ).map (Int.cast : ℤ → K)) H) :
    let hdiag : ∀ i : Fin 0, (0 : Matrix (Fin 0) (Fin 0) ℤ) i i = 2 := isEmptyElim
    ∀ w : R.weylGroup (diag_map_intCast hdiag),
      R.weylLength (diag_map_intCast hdiag) w = 0 := by
  intro hdiag w
  simp [Subsingleton.elim w 1]

end Examples

end CartanRealization

end TauCeti
