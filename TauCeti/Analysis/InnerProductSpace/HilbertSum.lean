/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Lp.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of direct sums of operators on Hilbert sums

For Hilbert spaces $`E(i)`, the space $`\operatorname{lp}(E, 2)` is their Hilbert direct sum, with
inner product $`\langle x, y\rangle = \sum_i \langle x(i), y(i)\rangle`. A uniformly bounded family
$`T(i)`, continuous $`\Bbbk`-linear maps from $`E(i)` to $`F(i)`, of operators between Hilbert
spaces has the direct sum $`\oplus T i`, which is {name}`lp.mapCLM` applied to $`2`, $`T`, $`hK` and
$`hTK`, a continuous $`\Bbbk`-linear map from $`\operatorname{lp}(E, 2)` to
$`\operatorname{lp}(F, 2)`, whose coordinate, algebraic and norm laws are in
{module}`TauCeti.Analysis.Normed.Lp.MapCLM`.

This file proves that the adjoint of a direct sum is the direct sum of the adjoints,
$`(\oplus T i)^\dagger = \oplus (T i)^\dagger`. Together with the additive and multiplicative laws,
this makes $`T \mapsto \oplus T i` compatible with the star operation on bounded operators, so that
direct sums of star representations are star representations; in particular $`\oplus T i` is
self-adjoint exactly when every summand is. For the ampliation $`\oplus_{i \in \iota} T`, that is
{name}`lp.ampliation` applied to $`\iota`, $`2` and $`T` of a single operator this reads
$`(\oplus T)^\dagger = \oplus T^\dagger`, and its matrix coefficients are the sums
$`\sum_i \langle \eta(i), T(\xi(i))\rangle`.

## Main results

* {forward}`lp.adjoint_mapCLM`: $`(\oplus T i)^\dagger = \oplus (T i)^\dagger`.
* {forward}`lp.star_mapCLM`: the same identity for families of endomorphisms, stated with
  {name}`star`.
* {forward}`lp.isSelfAdjoint_mapCLM_iff`: $`\oplus T i` is self-adjoint iff every $`T(i)` is.
* {forward}`lp.inner_ampliation_apply`, {forward}`lp.adjoint_ampliation`: matrix coefficients and
  adjoints of ampliations.
* {forward}`lp.ampliationStarAlgHom`: the ampliation as a star algebra homomorphism.
* {forward}`lp.exists_inner_ampliation_apply_eq_sum`: a finite sum of matrix coefficients of
  ampliations to $`\mathcal{l}^2(\mathbb{N}, \cdot)` is a single matrix coefficient of the
  ampliation.
* {forward}`lp.summable_inner_prod`, {forward}`lp.inner_eq_tsum_prod`: summability and product-sum
  formula for inner products in iterated $`\mathcal{l}^2` Hilbert sums.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer GTM 96, 1990, §II.1.
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace lp

namespace lp

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)]

/-- *Adjoint of a direct sum.* The adjoint of the direct sum $`\oplus T i` on the Hilbert sums is
the direct sum of the adjoints, $`(\oplus T i)^\dagger = \oplus (T i)^\dagger`. -/
theorem adjoint_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖(T i)†‖ ≤ L) :
    (mapCLM 2 T hK hTK)† = mapCLM 2 (fun i ↦ (T i)†) hL hTL := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left]

/-- *Star of a direct sum.* For families of endomorphisms,
$`\operatorname{star}(\oplus T(i)) = \oplus \operatorname{star}(T(i))`. -/
theorem star_mapCLM (T : ∀ i, E i →L[𝕜] E i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖star (T i)‖ ≤ L) :
    star (mapCLM 2 T hK hTK) = mapCLM 2 (fun i ↦ star (T i)) hL hTL := by
  simp only [ContinuousLinearMap.star_eq_adjoint] at hTL ⊢
  exact adjoint_mapCLM T hK hTK hL hTL

/-- A direct sum of endomorphisms is self-adjoint exactly when every summand is. -/
theorem isSelfAdjoint_mapCLM_iff (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) :
    IsSelfAdjoint (mapCLM 2 T hK hTK) ↔ ∀ i, IsSelfAdjoint (T i) := by
  have hTK' : ∀ i, ‖star (T i)‖ ≤ K := fun i ↦ (norm_star (T i)).trans_le (hTK i)
  simp only [isSelfAdjoint_iff, star_mapCLM T hK hTK hK hTK', mapCLM_inj, funext_iff]

section Ampliation

variable {ι 𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [InnerProductSpace 𝕜 Y]

section Coefficients

variable [NormedSpace 𝕜 X]

/-- The matrix coefficients of an ampliation are the sums of the matrix coefficients of the
operator over the coordinates. -/
theorem inner_ampliation_apply (T : X →L[𝕜] Y) (x : ℓ²(ι, X)) (y : ℓ²(ι, Y)) :
    ⟪y, ampliation ι 2 T x⟫_𝕜 = ∑' i, ⟪y i, T (x i)⟫_𝕜 := by
  simp [lp.inner_eq_tsum]

/-- *Finite sums of ampliation coefficients.* A finite sum of matrix coefficients of ampliations to
$`\mathcal{l}^2(\mathbb{N}, \cdot)` is a single such coefficient, simultaneously for all operators:
interleaving the vectors turns $`\sum_{i \in s} \langle \eta(i), (\oplus T)(\xi(i))\rangle` into
$`\langle \eta', (\oplus T)(\xi')\rangle`. -/
theorem exists_inner_ampliation_apply_eq_sum {κ : Type*} (s : Finset κ) (ξ : κ → ℓ²(ℕ, X))
    (η : κ → ℓ²(ℕ, Y)) : ∃ (ξ' : ℓ²(ℕ, X)) (η' : ℓ²(ℕ, Y)), ∀ T : X →L[𝕜] Y,
      ⟪η', ampliation ℕ 2 T ξ'⟫_𝕜 = ∑ i ∈ s, ⟪η i, ampliation ℕ 2 T (ξ i)⟫_𝕜 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun T ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨ξ', η', h⟩ := ih
    -- interleave the new pair with the pair representing the sum over `s`
    refine ⟨⟨_, (lp.memℓp (ξ i)).interleave (lp.memℓp ξ')⟩,
      ⟨_, (lp.memℓp (η i)).interleave (lp.memℓp η')⟩, fun T ↦ ?_⟩
    rw [Finset.sum_insert hi, ← h]
    refine (lp.hasSum_inner _ _).unique (HasSum.even_add_odd ?_ ?_)
    · simpa using lp.hasSum_inner (η i) (ampliation ℕ 2 T (ξ i))
    · have hk (k : ℕ) : (2 * k + 1) / 2 = k := by omega
      simpa [hk] using lp.hasSum_inner η' (ampliation ℕ 2 T ξ')

end Coefficients

variable [InnerProductSpace 𝕜 X] [CompleteSpace X] [CompleteSpace Y]

/-- *Adjoint of an ampliation.* $`(\oplus T)^\dagger = \oplus T^\dagger`. -/
@[simp]
theorem adjoint_ampliation (T : X →L[𝕜] Y) : (ampliation ι 2 T)† = ampliation ι 2 (T†) := by
  rw [ampliation_eq_mapCLM, ampliation_eq_mapCLM]
  exact adjoint_mapCLM (fun _ ↦ T) (norm_nonneg T) (fun _ ↦ le_rfl) (norm_nonneg (T†))
    fun _ ↦ le_rfl

/-- *Star of an ampliation.* $`\operatorname{star}(\oplus T) = \oplus \operatorname{star}(T)`. -/
@[simp]
theorem star_ampliation (T : X →L[𝕜] X) : star (ampliation ι 2 T) = ampliation ι 2 (star T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_ampliation]

variable (ι 𝕜 X) in
/-- The ampliation $`T \mapsto \oplus_{i \in \iota} T` of bounded endomorphisms of a Hilbert space
to $`\mathcal{l}^2(\iota, X)`, bundled as a star algebra homomorphism. -/
noncomputable def ampliationStarAlgHom :
    (X →L[𝕜] X) →⋆ₐ[𝕜] (ℓ²(ι, X) →L[𝕜] ℓ²(ι, X)) where
  toFun := ampliation ι 2
  map_one' := ampliation_one
  map_mul' := ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := (star_ampliation T).symm

@[simp]
theorem coe_ampliationStarAlgHom :
    ⇑(ampliationStarAlgHom ι 𝕜 X) = ampliation ι 2 :=
  (rfl)

theorem ampliationStarAlgHom_apply (T : X →L[𝕜] X) :
    ampliationStarAlgHom ι 𝕜 X T = ampliation ι 2 T :=
  (rfl)

end Ampliation

section Iterated
variable {ι₁ ι₂ 𝕜 : Type*} [RCLike 𝕜] {G : ι₁ → ι₂ → Type*}
  [∀ i j, NormedAddCommGroup (G i j)] [∀ i j, InnerProductSpace 𝕜 (G i j)]

/-- For $`f, g` in an iterated $`\mathcal{l}^2` Hilbert sum,
{lean}`fun p : ι₁ × ι₂ ↦ ⟪f p.1 p.2, g p.1 p.2⟫_𝕜` is summable over $`\iota_1 \times \iota_2`. -/
theorem summable_inner_prod (f g : lp (fun i ↦ lp (G i) 2) 2) :
    Summable fun p : ι₁ × ι₂ ↦ ⟪f p.1 p.2, g p.1 p.2⟫_𝕜 :=
  lp.summable_inner (G := fun p : ι₁ × ι₂ ↦ G p.1 p.2)
    ⟨fun p ↦ f p.1 p.2, lp.memℓp_prod f⟩ ⟨fun p ↦ g p.1 p.2, lp.memℓp_prod g⟩

/-- The inner product on an iterated $`\mathcal{l}^2` Hilbert sum is the sum over
$`\iota_1 \times \iota_2`. -/
theorem inner_eq_tsum_prod (f g : lp (fun i ↦ lp (G i) 2) 2) :
    ⟪f, g⟫_𝕜 = ∑' p : ι₁ × ι₂, ⟪f p.1 p.2, g p.1 p.2⟫_𝕜 :=
  ((summable_inner_prod (𝕜 := 𝕜) f g).tsum_prod' fun i ↦ lp.summable_inner (f i) (g i)).symm
end Iterated

end lp
