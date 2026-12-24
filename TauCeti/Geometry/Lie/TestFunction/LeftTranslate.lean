/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.TestFunction.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of left translation of test functions on a Lie group

Left translation $`\lambda_g a(x) = a(g^{-1} x)` does not commute with left differentiation
$`L_X a(y) = \frac{d}{dt}\Big|_0 a(\exp(tX) y)`: since
$`g^{-1} \exp(tX) y = \exp(t \operatorname{Ad}(g^{-1}) X) g^{-1} y`,

$`L_X (\lambda_g a) = \lambda_g (L_{\operatorname{Ad}(g^{-1}) X} a)`
({forward}`TauCeti.LieTestFunction.leftDeriv_leftTranslate`).

On vector fields this is the statement that the derivative of left multiplication by $`g` carries
the right-invariant field of $`X` to that of $`\operatorname{Ad}(g) X`: the right-invariant fields
are the fundamental vector fields of $`G` acting on itself by left multiplication
({name}`TauCeti.fundamentalVectorField_eq_mulRightInvariantVectorField`), and these are equivariant
({name}`TauCeti.mfderiv_smul_fundamentalVectorField`).

Consequently the fixed-support seminorm of $`\lambda_g a` along a word $`w` is that of $`a` along
the word $`\operatorname{Ad}(g^{-1}) w`
({forward}`TauCeti.LieTestFunction.fixedSupportSeminorm_leftTranslate`), and left translation is a
continuous linear map from the test functions supported in $`C` to those supported in $`g C`
({forward}`TauCeti.LieTestFunction.FixedSupport.leftTranslate`), hence continuous for the LF
topology ({forward}`TauCeti.LieTestFunction.continuous_leftTranslate`).

## Main results

* {forward}`TauCeti.LieTestFunction.leftDeriv_leftTranslate`:
  $`L_X (\lambda_g a) = \lambda_g (L_{\operatorname{Ad}(g^{-1}) X} a)`.
* {forward}`TauCeti.LieTestFunction.fixedSupportSeminorm_leftTranslate`: the seminorms of a left
  translate.
* {forward}`TauCeti.LieTestFunction.FixedSupport.leftTranslate`: left translation on fixed-support
  spaces.
* {forward}`TauCeti.LieTestFunction.continuous_leftTranslate`: left translation is continuous for
  the LF topology.

## References

* J. Getz, _An introduction to automorphic representations_, course notes, §3.3, pp. 17–18.
-/

public section

open scoped ContDiff Manifold Topology Pointwise

namespace TauCeti

open TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace LieTestFunction

/-- *Left differentiation of a left translate*:
$`L_X (\lambda_g a) = \lambda_g (L_{\operatorname{Ad}(g^{-1}) X} a)`. -/
theorem leftDeriv_leftTranslate (X : GroupLieAlgebra I G) (g : G) (a : LieTestFunction I G) :
    leftDeriv X (leftTranslate g a) =
      leftTranslate g (leftDeriv (adjointContinuousLinearMap (I := I) g⁻¹ X) a) := by
  have hreg : (1 : ℕ∞ω) ≠ 0 := by simp
  ext y
  have hcoe : ⇑(leftTranslate g a) = a ∘ (g⁻¹ * ·) := funext fun x ↦ leftTranslate_apply g a x
  have : ContMDiffSMul I I 1 G G := ⟨contMDiff_mul I 1⟩
  -- For `G` acting on itself by left multiplication, right-invariant fields are fundamental
  -- vector fields, which left multiplication by `g⁻¹` transports through `Ad(g⁻¹)`.
  have h := mfderiv_smul_fundamentalVectorField (M := G) (I' := I) g⁻¹ X y
  rw [fundamentalVectorField_eq_mulRightInvariantVectorField,
    fundamentalVectorField_eq_mulRightInvariantVectorField] at h
  rw [leftDeriv_apply, leftTranslate_apply, leftDeriv_apply, hcoe,
    mvfderiv_comp_apply y (a.contMDiff.mdifferentiableAt (by simp))
      (contMDiffAt_mul_left.mdifferentiableAt hreg)]
  -- `g⁻¹ • x` is `g⁻¹ * x` by definition of the action of a monoid on itself.
  exact congrArg _ h

/-- Iterated left differentiation of a left translate:
$`L_{X_w} (\lambda_g a) = \lambda_g (L_{\operatorname{Ad}(g^{-1}) X_w} a)`. -/
theorem leftDerivWord_leftTranslate (w : List (GroupLieAlgebra I G)) (g : G)
    (a : LieTestFunction I G) :
    leftDerivWord w (leftTranslate g a) =
      leftTranslate g (leftDerivWord (w.map (adjointContinuousLinearMap (I := I) g⁻¹)) a) := by
  induction w with
  | nil => simp
  | cons X w ih =>
    rw [leftDerivWord_cons, LinearMap.comp_apply, ih, leftDeriv_leftTranslate, List.map_cons,
      leftDerivWord_cons, LinearMap.comp_apply]

/-- *The seminorms of a left translate*: the fixed-support seminorm of $`\lambda_g a` along
{lean}`w` is that of {lean}`a` along $`\operatorname{Ad}(g^{-1}) w`. -/
@[simp]
theorem fixedSupportSeminorm_leftTranslate (w : List (GroupLieAlgebra I G)) (g : G)
    (a : LieTestFunction I G) :
    fixedSupportSeminorm w (leftTranslate g a) =
      fixedSupportSeminorm (w.map (adjointContinuousLinearMap (I := I) g⁻¹)) a := by
  refine le_antisymm ((fixedSupportSeminorm_le_iff w _ (apply_nonneg _ _)).2 fun x ↦ ?_)
    ((fixedSupportSeminorm_le_iff _ _ (apply_nonneg _ _)).2 fun x ↦ ?_)
  · rw [leftDerivWord_leftTranslate, leftTranslate_apply]
    exact norm_leftDerivWord_le _ a _
  · have h := norm_leftDerivWord_le w (leftTranslate g a) (g * x)
    rwa [leftDerivWord_leftTranslate, leftTranslate_apply, inv_mul_cancel_left] at h

namespace FixedSupport

variable {C : Set G}

/-- *Left translation* by {lean}`g`, from the fixed-support space of {lean}`C` to that of $`g C`, a
continuous linear map: the seminorm along $`w` of a translate is the seminorm along
$`\operatorname{Ad}(g^{-1}) w`. -/
noncomputable def leftTranslate (g : G) : FixedSupport I G C →L[ℂ] FixedSupport I G (g • C) :=
  mkCLM (LieTestFunction.leftTranslate g)
    (fun a ha ↦ by
      rw [tsupport_leftTranslate]
      exact Set.smul_set_mono ha)
    fun w ↦ ⟨{w.map (adjointContinuousLinearMap (I := I) g⁻¹)}, 1, fun a _ ↦ by
      rw [Finset.sum_singleton, one_mul]
      exact (fixedSupportSeminorm_leftTranslate w g a).le⟩

@[simp]
theorem inclusion_leftTranslate (g : G) (a : FixedSupport I G C) :
    inclusion I G (g • C) (leftTranslate g a) =
      LieTestFunction.leftTranslate g (inclusion I G C a) :=
  inclusion_mkCLM _ _ _ a

end FixedSupport

/-- *Left translation is continuous* for the LF topology. -/
theorem continuous_leftTranslate (g : G) :
    Continuous (leftTranslate (I := I) (G := G) g) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact continuous_of_fixedSupport_lift _ fun C ↦
    ⟨⟨g • (C : Set G), C.isCompact.smul _⟩, FixedSupport.leftTranslate g,
      FixedSupport.inclusion_leftTranslate g⟩

end LieTestFunction

end TauCeti
