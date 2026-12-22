/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Lie.BaseChange.Cartan
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.MaximallySplit
import scripts.DocRoles

set_option doc.verso true

/-!
# The real rank and the rank of the complexification

Let $`\theta` be a Cartan involution of a real Lie algebra $`L`, with fixed subalgebra
$`\mathfrak{k}` and $`-1`-eigenspace $`\mathfrak{p}`, let $`\mathfrak{a}` be a maximal abelian
subspace of $`\mathfrak{p}`, with centralizer $`\mathfrak{g}_0 = \mathfrak{m} \oplus \mathfrak{a}`,
where $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}`, and let $`\mathfrak{t}` be a maximal
abelian subspace of $`\mathfrak{m}`. This file compares $`\dim \mathfrak{a}` with the rank
$`\operatorname{rank}_{\mathbb{C}} (\mathbb{C} \otimes L)` of the complexification, the dimension of
its Cartan subalgebras.

The maximally split Cartan subalgebra $`\mathfrak{h} = \mathfrak{a} \oplus \mathfrak{t}` of $`L`
({name}`LieEquiv.IsMaximalAbelianInM.isCartanSubalgebra_cartanSubalgebra`) complexifies to a Cartan
subalgebra of $`\mathbb{C} \otimes_{\mathbb{R}} L`
({name}`LieSubalgebra.isCartanSubalgebra_baseChange`), so

$`\dim \mathfrak{a} + \dim \mathfrak{t} = \dim \mathfrak{h} = \operatorname{rank}_{\mathbb{C}} (\mathbb{C} \otimes L)`.

Hence $`\dim \mathfrak{a} \le \operatorname{rank}_{\mathbb{C}} (\mathbb{C} \otimes L)`, with
equality exactly when $`\mathfrak{t} = 0`, that is when $`\mathfrak{m} = 0`, the split case. Taking
the supremum over all choices of $`\theta` and $`\mathfrak{a}`, the real rank is at most the rank of
the complexification; and if $`\mathfrak{m} = 0` for one choice, then that choice attains the real
rank, which is the rank of the complexification.

## Main results

* {forward}`LieEquiv.IsMaximalAbelianInM.finrank_add_finrank_eq_rank`:
  $`\dim \mathfrak{a} + \dim \mathfrak{t}` is the rank of $`\mathbb{C} \otimes_{\mathbb{R}} L`.
* {forward}`LieEquiv.IsMaximalAbelianInP.finrank_le_rank`:
  $`\dim \mathfrak{a} \le \operatorname{rank}_{\mathbb{C}} (\mathbb{C} \otimes L)`.
* {forward}`LieEquiv.IsMaximalAbelianInP.finrank_eq_rank_iff`: equality holds exactly when
  $`\mathfrak{m} = 0`.
* {forward}`LieAlgebra.realRank_le_rank`: the real rank of $`L` is at most the rank of
  $`\mathbb{C} \otimes_{\mathbb{R}} L`.
* {forward}`LieEquiv.IsMaximalAbelianInP.realRank_eq_rank` and
  {forward}`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank_of_eq_bot`: if $`\mathfrak{m} = 0`, the
  real rank is the rank of $`\mathbb{C} \otimes_{\mathbb{R}} L`, and $`\dim \mathfrak{a}` is the
  real rank.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra Module TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔱 : Submodule ℝ L}

namespace LieEquiv

/-- *$`\dim \mathfrak{a} + \dim \mathfrak{t}` is the rank of the complexification.* For a Cartan
involution {lean}`θ`, a maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` and a maximal abelian
subspace {lean}`𝔱` of $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}`, the dimension of the
maximally split Cartan subalgebra $`\mathfrak{a} \oplus \mathfrak{t}` is the rank of
$`\mathbb{C} \otimes_{\mathbb{R}} L`. -/
theorem IsMaximalAbelianInM.finrank_add_finrank_eq_rank [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    finrank ℝ 𝔞 + finrank ℝ 𝔱 = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) := by
  have := hθ.isKilling
  have := h𝔱.isCartanSubalgebra_cartanSubalgebra hθ h𝔞
  rw [(h𝔱.cartanSubalgebra h𝔞).rank_baseChange_eq_finrank ℂ,
    h𝔱.finrank_cartanSubalgebra two_ne_zero h𝔞]

namespace IsMaximalAbelianInP

/-- *$`\dim \mathfrak{a}` is at most the rank of the complexification.* For a Cartan involution
{lean}`θ`, every maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` has dimension at most the
rank of $`\mathbb{C} \otimes_{\mathbb{R}} L`. -/
theorem finrank_le_rank [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : finrank ℝ 𝔞 ≤ LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) := by
  obtain ⟨𝔱, h𝔱⟩ := θ.exists_isMaximalAbelianInM 𝔞
  rw [← h𝔱.finrank_add_finrank_eq_rank hθ h𝔞]
  exact Nat.le_add_right _ _

/-- *$`\dim \mathfrak{a}` is the rank of the complexification exactly when $`\mathfrak{m} = 0`.* For
a Cartan involution {lean}`θ` and a maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}`,
{lean}`finrank ℝ 𝔞` is the rank of $`\mathbb{C} \otimes_{\mathbb{R}} L` exactly when the centralizer
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}` of {lean}`𝔞` in $`\mathfrak{k}` is zero. By
{name}`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff`, this is also when {lean}`𝔞` is a Cartan
subalgebra. -/
theorem finrank_eq_rank_iff [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    finrank ℝ 𝔞 = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) ↔
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  obtain ⟨𝔱, h𝔱⟩ := θ.exists_isMaximalAbelianInM 𝔞
  rw [← h𝔱.finrank_add_finrank_eq_rank hθ h𝔞,
    ← (θ.isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).eq_bot_iff, Nat.left_eq_add,
    Submodule.finrank_eq_zero]

end IsMaximalAbelianInP

end LieEquiv

namespace LieAlgebra

/-- *The real rank is at most the rank of the complexification.* The real rank of a
finite-dimensional real Lie algebra {lean}`L` is at most the rank of
$`\mathbb{C} \otimes_{\mathbb{R}} L`, the dimension of its Cartan subalgebras. -/
theorem realRank_le_rank [FiniteDimensional ℝ L] : realRank L ≤ LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) :=
  realRank_le_iff.mpr fun _ hθ _ h𝔞 ↦ h𝔞.finrank_le_rank hθ

end LieAlgebra

namespace LieEquiv.IsMaximalAbelianInP

/-- *The real rank of a split form is the rank of its complexification.* If some Cartan involution
{lean}`θ` and maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` have
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k} = 0`, then the real rank of {lean}`L` is the rank
of $`\mathbb{C} \otimes_{\mathbb{R}} L`. -/
theorem realRank_eq_rank [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔪 : 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥) :
    realRank L = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) :=
  le_antisymm realRank_le_rank
    (((h𝔞.finrank_eq_rank_iff hθ).mpr h𝔪).symm.le.trans (finrank_le_realRank hθ h𝔞))

/-- *A maximal abelian subspace with $`\mathfrak{m} = 0` attains the real rank.* If a Cartan
involution {lean}`θ` and a maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` have
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k} = 0`, then {lean}`finrank ℝ 𝔞` is the real rank of
{lean}`L`. -/
theorem finrank_eq_realRank_of_eq_bot [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔪 : 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥) :
    finrank ℝ 𝔞 = realRank L := by
  rw [h𝔞.realRank_eq_rank hθ h𝔪, h𝔞.finrank_eq_rank_iff hθ]
  exact h𝔪

end LieEquiv.IsMaximalAbelianInP
