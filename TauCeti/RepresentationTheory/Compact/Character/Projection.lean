/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Basic
public import TauCeti.RepresentationTheory.Compact.Integrated
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import scripts.DocRoles

set_option doc.verso true

/-!
# The character projections

The conjugate $`\operatorname{conj}(\chi_{\pi})` of the character of a finite-dimensional continuous
representation $`\pi` of a compact group is a class function. This file records the two resulting
*character projections*:

* for $`\pi` irreducible over an algebraically closed $`\mathbb{k}`, the kernel
  $`\dim V_{\pi} \cdot \operatorname{conj}(\chi_{\pi})` acts as the identity on $`V_{\pi}` itself.
  Here $`\operatorname{conj}(\chi_{\pi})` acts on $`V_{\pi}` by a scalar
  ({name}`ContRepresentation.integratedOperator_eq_smul_id`, from
  {module}`TauCeti.RepresentationTheory.Compact.Integrated`), and the first character orthogonality
  relation of {module}`TauCeti.RepresentationTheory.Compact.Character.Basic` evaluates it;
* $`\operatorname{conj}(\chi_{\pi})` acts as zero on a representation $`\rho` admitting no nonzero
  continuous intertwiner $`\rho \to \pi`, where $`\rho` need not be finite-dimensional, irreducible,
  or an inner product space and $`\mathbb{k}` need not be algebraically closed.

Neither identity asks $`\pi` to be unitary or its carrier to be an inner product space.

These are the two blockwise identities from which the isotypic projectors are built. Their assembly
on a reducible representation is carried out in
{module -checked}`TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic`.

## Main results

* {forward}`ContRepresentation.integral_star_character_mul_character`: pairing a character with the
  conjugate of another one is the $`L^2` inner product of the two characters.
* {forward}`ContRepresentation.integratedOperator_star_character_self`: over an algebraically closed
  $`\mathbb{k}`, $`\operatorname{conj}(\chi_{\pi})` acts on an irreducible $`V_{\pi}` by the scalar
  $`(\dim V_{\pi})^{-1}`, so that, by
  {forward}`ContRepresentation.finrank_smul_integratedOperator_star_character_self`, the kernel
  $`\dim V_{\pi} \cdot \operatorname{conj}(\chi_{\pi})` acts as the identity on $`V_{\pi}`.
* {forward}`ContRepresentation.integratedOperator_star_character_eq_zero`:
  $`\operatorname{conj}(\chi_{\pi})` acts as zero on a representation admitting no nonzero
  continuous intertwiner into $`\pi`.

## Implementation notes

The scalar in {name}`ContRepresentation.integratedOperator_eq_smul_id` is
$`(\dim V)^{-1} \cdot \int f \cdot \chi_{\pi}`, not $`\int f \cdot \operatorname{conj}(\chi_{\pi})`:
the integrand pairs the acting function with the character itself, and the conjugation appears only
here, where the acting function is specialized to $`\operatorname{conj}(\chi_{\pi})` and
{forward}`ContRepresentation.integral_star_character_mul_character` identifies the integral with
Mathlib's sesquilinear $`L^2` inner product of the two characters.

The self-action identity reads the scalar off the first character orthogonality relation, which
holds for any finite-dimensional irreducible $`\pi` over an algebraically closed $`\mathbb{k}`. The
vanishing identity passes from intertwiners to integrals of matrix coefficients, which needs a
unitary representation on an inner product space; it is brought to bear on a general $`\pi` by
replacing it with a unitary conjugate on the standard model
$`\operatorname{EuclideanSpace}(\mathbb{k}, \operatorname{Fin}(\dim V))`
({name}`ContRepresentation.exists_isUnitary_congr_euclideanSpace`), which has the same character
({name}`ContinuousLinearEquiv.character_congr`) and, up to that conjugation, the same intertwiners
from $`\rho`. The vanishing on $`\rho` is detected by continuous linear functionals on its carrier,
which need not be an inner product space.

## References

These character-weighted averages give the operators used for isotypic projection and
class-function completeness. The mathematical development follows Daniel Bump, _Lie Groups_, second
edition, Chapter 2, and T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_,
Springer GTM 98 (1985), Chapter II.
-/

public section

open _root_.ContRepresentation

open MeasureTheory
open scoped InnerProductSpace

open TauCeti

namespace ContRepresentation

section Projection

variable {𝕜 G V W : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [FiniteDimensional 𝕜 W]

local instance instCompleteSpaceProjectionSource : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

local instance instCompleteSpaceProjectionTarget : CompleteSpace W :=
  FiniteDimensional.completeSpace 𝕜 W

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
  (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)

include hπ

omit [IsAlgClosed 𝕜] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] in
/-- The conjugate of a character is a class function: the hypothesis in the shape that
{name}`ContRepresentation.integratedOperator_eq_smul_id` takes. -/
private theorem star_character_conj (g h : G) :
    (star (character π hπ)) (h * g * h⁻¹) = (star (character π hπ)) g := by
  rw [ContinuousMap.star_apply, ContinuousMap.star_apply, character_conj π hπ g h]

include hρ in
omit [IsAlgClosed 𝕜] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] [NormedSpace ℝ W]
  [SMulCommClass ℝ 𝕜 W] in
/-- Pairing a representation's character with the conjugate of another one's is the $`L^2` inner
product of the two characters, in Mathlib's convention
$`\langle F, H \rangle = \int H \cdot \operatorname{conj}(F)`. This is what turns the character
orthogonality relations into statements about {name}`ContRepresentation.integratedOperator`. -/
theorem integral_star_character_mul_character :
    ∫ g, (star (character π hπ)) g * character ρ hρ g ∂haarProb G
      = ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 := by
  rw [characterLp_def, characterLp_def, ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  -- `integral_congr_ae` leaves the two integrands applied but unreduced.
  beta_reduce
  rw [ContinuousMap.star_apply, RCLike.star_def, mul_comm]

include hρ in
omit [IsAlgClosed 𝕜] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- *The character projection kills an inequivalent representation.* If there is no nonzero
continuous intertwiner $`\rho \to \pi`, the conjugate character of {lean}`π` acts as zero on
{lean}`ρ`. Neither unitarity of {lean}`π`, irreducibility or finite-dimensionality of {lean}`ρ`, nor
algebraic closedness of {lean}`𝕜` is assumed.

Schur's lemma is not invoked for the intertwiner hypothesis; it is what supplies it for a pair of
inequivalent irreducibles. -/
theorem integratedOperator_star_character_eq_zero
    (hdistinct : ∀ φ : ContIntertwiningMap ρ π, φ.toContinuousLinearMap = 0) :
    integratedOperator ρ hρ (star (character π hπ)) = 0 := by
  -- `π` is replaced by a unitary conjugate `π'` on a standard model, which has the same character
  -- and still admits no nonzero intertwiner from `ρ`. The operator is not evaluated as a scalar --
  -- which would need Schur's scalar lemma, hence an algebraically closed `𝕜` -- but paired against
  -- a continuous functional `ℓ` on `W`: the diagonal matrix coefficients that make up `conj χ_π'`
  -- (`ContRepresentation.star_character`) pair with `g ↦ ℓ (ρ g v)` to matrix entries of the
  -- averages of the rank-one operators `w ↦ ℓ w • bᵢ`, which are intertwiners `ρ → π'`.
  obtain ⟨f, hunitary⟩ := exists_isUnitary_congr_euclideanSpace π hπ
  have hπ' := f.continuous_congr hπ
  rw [← f.character_congr hπ']
  set π' := ContinuousLinearEquiv.congr f π
  let b := EuclideanSpace.basisFun (Fin (Module.finrank 𝕜 V)) 𝕜
  refine ContinuousLinearMap.ext fun v ↦ ?_
  by_cases hW : CompleteSpace W
  swap
  · rw [integratedOperator_apply, integral_of_not_completeSpace hW]
    rfl
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun ℓ ↦ ?_
  have hterm (i : Fin (Module.finrank 𝕜 V)) :
      ∫ g, matrixCoeff π' hπ' (b i) (b i) g * ℓ (ρ g v) ∂haarProb G = 0 := by
    have hρs : ∀ w, Continuous fun g ↦ ρ g w := fun _ ↦ hρ.clm_apply continuous_const
    have hπs' : ∀ v, Continuous fun g ↦ π' g v := fun _ ↦ hπ'.clm_apply continuous_const
    have hzero : averageOperator ρ hρs π' hπs' (ℓ.smulRight (b i)) v = 0 := by
      have h := congr($(hdistinct (((π.congrEquiv f).symm.toContIntertwiningMap).comp
        (averageIntertwiner ρ hρs π' hπs' (ℓ.smulRight (b i))))) v)
      simpa using h
    have h := congrArg (fun x ↦ ⟪b i, x⟫_𝕜) hzero
    simp only [inner_zero_right] at h
    rw [inner_averageOperator_of_isUnitary ρ hρs π' hπs' hunitary _ v (b i)] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)) h
    -- `integral_congr_ae` leaves the two integrands applied but unreduced.
    beta_reduce
    rw [ContinuousLinearMap.smulRight_apply, inner_smul_right, matrixCoeff_apply, mul_comm]
  have hint : Integrable (fun g ↦ (star (character π' hπ')) g • ρ g v) (haarProb G) :=
    integrable_continuousMap G ⟨fun g ↦ (star (character π' hπ')) g • ρ g v,
      (star (character π' hπ')).continuous.smul (hρ.clm_apply continuous_const)⟩
  rw [integratedOperator_apply, ← ℓ.integral_comp_comm hint]
  simp only [map_smul, smul_eq_mul, star_character π' hπ' b, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · exact Finset.sum_eq_zero fun i _ ↦ hterm i
  · exact integrable_continuousMap G ⟨fun g ↦ matrixCoeff π' hπ' (b i) (b i) g * ℓ (ρ g v),
      (matrixCoeff π' hπ' (b i) (b i)).continuous.mul
        (ℓ.continuous.comp (hρ.clm_apply continuous_const))⟩

/-- *The conjugate character acts on its own representation by the inverse dimension.* For a
finite-dimensional irreducible representation of dimension $`d` over an algebraically closed field,
the integrated operator of $`\operatorname{conj}(\chi_{\pi})` on $`V_{\pi}` is $`d^{-1} \cdot id`.
Neither unitarity of {lean}`π` nor an inner product on its carrier is assumed.

The scalar is $`d^{-1}` rather than $`1` exactly because the character has $`L^2` norm one: the
projection kernel that acts as the identity is $`d \cdot \operatorname{conj}(\chi_{\pi})`, which is
{forward}`ContRepresentation.finrank_smul_integratedOperator_star_character_self`. -/
theorem integratedOperator_star_character_self
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    integratedOperator π hπ (star (character π hπ))
      = (Module.finrank 𝕜 V : 𝕜)⁻¹ • ContinuousLinearMap.id 𝕜 V := by
  rw [integratedOperator_eq_smul_id π hπ (star_character_conj π hπ) hirr,
    integral_star_character_mul_character π hπ π hπ, character_orthonormal_self π hπ hirr, mul_one]

/-- *The block projection, normalized.* For a finite-dimensional irreducible {lean}`π` over an
algebraically closed field, the kernel $`\dim V_{\pi} \cdot \operatorname{conj}(\chi_{\pi})` acts as
the identity on $`V_{\pi}`; together with
{name}`ContRepresentation.integratedOperator_star_character_eq_zero`, which makes it act as zero on
a representation with no nonzero intertwiner into {lean}`π`, these are the two blockwise identities
that characterize the isotypic projector attached to {lean}`π`. Assembling them into a projector on
a reducible representation is done in
{module -checked}`TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic`. -/
theorem finrank_smul_integratedOperator_star_character_self
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    (Module.finrank 𝕜 V : 𝕜) • integratedOperator π hπ (star (character π hπ))
      = ContinuousLinearMap.id 𝕜 V := by
  let : Representation.IsIrreducible π.toRepresentation := hirr
  have hdim : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  rw [integratedOperator_star_character_self π hπ hirr, smul_smul,
    mul_inv_cancel₀ hdim, one_smul]

end Projection

end ContRepresentation
