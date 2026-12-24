/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Complete
import TauCeti.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: exhaustive, separated and complete filtrations of $`\mathbb{Z}`

An antitone family of submodules, read at $`\mathbb{Z}^{\mathrm{op}}`, is a decreasingly filtered
module ({name}`CategoryTheory.FilteredObject.ofSubmodules`), whose exhaustiveness and separatedness
read in the lattice of submodules. Checks on $`\mathbb{Z}` as a $`\mathbb{Z}`-module:

* the constant filtration $`F^p = \mathbb{Z}` is exhaustive and not separated
  ({forward (full := TauCeti.Examples.DecreasingFiltration.isExhaustive_const_top)}`isExhaustive_const_top`,
  {forward (full := TauCeti.Examples.DecreasingFiltration.not_isSeparated_const_top)}`not_isSeparated_const_top`);
* the zero filtration $`F^p = 0` is separated and not exhaustive
  ({forward (full := TauCeti.Examples.DecreasingFiltration.isSeparated_const_bot)}`isSeparated_const_bot`,
  {forward (full := TauCeti.Examples.DecreasingFiltration.not_isExhaustive_const_bot)}`not_isExhaustive_const_bot`);
* the $`\mathcal{l}`-adic filtration
  {forward_lean (ns := CategoryTheory.FilteredObject)}`adicFiltration (Ideal.span {(ℓ : ℤ)}) ℤ`,
  with $`F^p = \mathcal{l}^p \mathbb{Z}` for $`p \ge 0`, and $`\mathbb{Z}` for $`p \le 0`, is
  exhaustive ({name}`CategoryTheory.FilteredObject.isExhaustive_adicFiltration`), and separated for
  $`|\mathcal{l}| \ne 1`
  ({forward (full := TauCeti.Examples.DecreasingFiltration.isSeparated_adicFiltration)}`isSeparated_adicFiltration`):
  $`\mathbb{Z}` is $`(\mathcal{l})`-adically Hausdorff (Mathlib's {name}`IsHausdorff.of_isDomain`).
  For $`\mathcal{l} \ge 2` it is not complete
  ({forward (full := TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration)}`not_isComplete_adicFiltration`):
  the partial sums $`\sum_{i < p} (-\mathcal{l})^i` of the $`\mathcal{l}`-adic expansion of
  $`1 / (1 + \mathcal{l})` are a compatible family in the quotients $`\mathbb{Z} / \mathcal{l}^p`
  that no integer represents.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.Examples.DecreasingFiltration

open FilteredObject

/-! ## Constant filtrations of $`\mathbb{Z}` -/

/-- The constant filtration $`F^p = \mathbb{Z}` of $`\mathbb{Z}` is exhaustive. -/
theorem isExhaustive_const_top :
    (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊤ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl).IsExhaustive :=
  isExhaustive_of_step_eq_top _ (i := op (0 : ℤ)) (by rw [step_ofSubmodules, map_top])

/-- The constant filtration $`F^p = \mathbb{Z}` of $`\mathbb{Z}` is not separated. -/
theorem not_isSeparated_const_top :
    ¬ (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊤ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl).IsSeparated := by
  rw [isSeparated_ofSubmodules_iff]
  exact fun h ↦ top_ne_bot (h ⊤ fun _ ↦ le_rfl)

/-- The zero filtration $`F^p = 0` of $`\mathbb{Z}` is separated. -/
theorem isSeparated_const_bot :
    (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊥ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl).IsSeparated :=
  isSeparated_of_step_eq_bot _ (i := op (0 : ℤ)) (by rw [step_ofSubmodules, map_bot])

/-- The zero filtration $`F^p = 0` of $`\mathbb{Z}` is not exhaustive. -/
theorem not_isExhaustive_const_bot :
    ¬ (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊥ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl).IsExhaustive := by
  rw [isExhaustive_ofSubmodules_iff]
  exact fun h ↦ bot_ne_top (h ⊥ fun _ ↦ le_rfl)

/-! ### The $`\mathcal{l}`-adic filtration of $`\mathbb{Z}` -/

/-- The {lean}`ℓ`-adic filtration of $`\mathbb{Z}`, for $`|\mathcal{l}| \ne 1`, is separated:
$`\mathbb{Z}` is $`(\mathcal{l})`-adically Hausdorff, as $`(\mathcal{l})` is a proper ideal of a
domain. -/
theorem isSeparated_adicFiltration {ℓ : ℤ} (hℓ : ℓ.natAbs ≠ 1) :
    (adicFiltration (Ideal.span {ℓ}) ℤ).IsSeparated :=
  have : IsHausdorff (Ideal.span {ℓ}) ℤ := .of_isDomain _ <| by
    rwa [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff_natAbs_eq]
  FilteredObject.isSeparated_adicFiltration _ _

/-- The partial sums $`s_k = \sum_{i < k} (-\mathcal{l})^i` of the {lean}`ℓ`-adic expansion of
$`1 / (1 + \mathcal{l})`. -/
private def adicPartialSum (ℓ : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (-ℓ) ^ i

/-- $`(1 + \mathcal{l}) s_k = 1 - (-\mathcal{l})^k`. -/
private theorem one_add_mul_adicPartialSum (ℓ : ℤ) (k : ℕ) :
    (1 + ℓ) * adicPartialSum ℓ k = 1 - (-ℓ) ^ k := by
  have := geom_sum_mul (-ℓ) k
  rw [adicPartialSum]
  linear_combination -this

/-- The partial sums are compatible: $`\mathcal{l}^j \mid s_k - s_j` for $`j \le k`. -/
private theorem pow_dvd_adicPartialSum_sub (ℓ : ℤ) {j k : ℕ} (hjk : j ≤ k) :
    ℓ ^ j ∣ adicPartialSum ℓ k - adicPartialSum ℓ j := by
  rw [adicPartialSum, adicPartialSum, ← Finset.sum_range_add_sum_Ico _ hjk, add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [neg_pow]
  exact Dvd.dvd.mul_left (pow_dvd_pow ℓ (Finset.mem_Ico.1 hi).1) _

/-- The {lean}`ℓ`-adic filtration of $`\mathbb{Z}`, for $`\mathcal{l} \ge 2`, is not complete: the
partial sums of $`1 / (1 + \mathcal{l}) = \sum_i (-\mathcal{l})^i` form a compatible family of
classes in the quotients $`\mathbb{Z} / \mathcal{l}^p`, which no integer $`n` represents, since
$`(1 + \mathcal{l}) n - 1` would be divisible by every power of {lean}`ℓ`. -/
theorem not_isComplete_adicFiltration {ℓ : ℤ} (hℓ : 2 ≤ ℓ) :
    ¬ (adicFiltration (Ideal.span {ℓ}) ℤ).IsComplete := by
  rw [FilteredObject.isComplete_iff]
  rintro ⟨hL⟩
  set s := adicPartialSum ℓ
  -- The maps `ℤ ⟶ ℤ`, `1 ↦ sₖ`, into the vertex of the cone of quotients.
  let g (k : ℕ) : ModuleCat.of ℤ ℤ ⟶ (adicFiltration (Ideal.span {ℓ}) ℤ).quotientCone.pt :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (s k))
  let c : Limits.Cone (adicFiltration (Ideal.span {ℓ}) ℤ).quotientDiagram :=
    { pt := ModuleCat.of ℤ ℤ
      π :=
        { app p := g p.unop.toNat ≫ (adicFiltration (Ideal.span {ℓ}) ℤ).quotientCone.π.app p
          naturality p q f := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              Category.assoc, Limits.Cone.w]
            rw [quotientCone_π_app]
            refine (comp_cokernel_π_stepι_ofSubmodules_eq_iff _ _ q (g _) (g _)).2 fun a ↦ ?_
            have h : s q.unop.toNat - s p.unop.toNat ∈
                Ideal.span {ℓ} ^ q.unop.toNat • (⊤ : Submodule ℤ ℤ) := by
              rw [Ideal.mem_span_singleton_pow_smul_top_iff, ← dvd_neg, neg_sub]
              exact pow_dvd_adicPartialSum_sub ℓ (Int.toNat_le_toNat (leOfHom f.unop))
            simp only [g, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, ← smul_sub]
            exact Submodule.smul_mem _ a h } }
  -- The vertex `quotientCone.pt` of the cone of quotients is the filtered module `X`
  -- (`quotientCone_pt`, which holds by unfolding `quotientCone`).
  let φ : ModuleCat.of ℤ ℤ ⟶ (adicFiltration (Ideal.span {ℓ}) ℤ).X := hL.lift c
  set n : ℤ := φ.hom (1 : ℤ)
  have hdvd (k : ℕ) : ℓ ^ k ∣ (1 + ℓ) * n - 1 := by
    -- The leg of `c` at `op k` is `g k` followed by the projection, as `(k : ℤ).toNat = k`; the
    -- rewrite closes this by `rfl`.
    have hfac :
        hL.lift c ≫ (adicFiltration (Ideal.span {ℓ}) ℤ).quotientCone.π.app (op (k : ℤ)) =
          g k ≫ (adicFiltration (Ideal.span {ℓ}) ℤ).quotientCone.π.app (op (k : ℤ)) := by
      rw [hL.fac c (op (k : ℤ))]
    rw [quotientCone_π_app] at hfac
    have h' := (comp_cokernel_π_stepι_ofSubmodules_eq_iff _ _ (op (k : ℤ)) φ (g k)).1 hfac 1
    simp only [g, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h'
    rw [Int.toNat_natCast, Ideal.mem_span_singleton_pow_smul_top_iff] at h'
    have : (1 + ℓ) * n - 1 = (1 + ℓ) * (n - s k) - (-ℓ) ^ k := by
      have := one_add_mul_adicPartialSum ℓ k
      linear_combination this
    rw [this, neg_pow]
    exact dvd_sub (h'.mul_left _) (dvd_mul_left _ _)
  have h1 : (1 + ℓ) * n = 1 := by
    by_contra h0
    exact FiniteMultiplicity.not_iff_forall.2 hdvd
      (Int.finiteMultiplicity_iff.2 ⟨by omega, sub_ne_zero.2 h0⟩)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega

end TauCeti.Examples.DecreasingFiltration
