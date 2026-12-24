/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.CentralCharge
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import scripts.DocRoles

set_option doc.verso true

/-!
# The support property and stability conditions

Let $`C` be an essentially small pretriangulated category, $`\Lambda` an additive commutative group
and $`v` (an additive homomorphism from $`K_0(C)` to $`\Lambda`) a class map. Write
$`\Lambda_{\mathbb{R}} = \mathbb{R} \otimes_{\mathbb{Z}} \Lambda` and, for a pre-stability condition
$`\sigma` with central charge $`Z` (an additive homomorphism from $`\Lambda` to $`\mathbb{C}`),
write $`Z_{\mathbb{R}}` = {forward}`TauCeti.PreStabilityCondition.realCharge` $`\sigma`, an
$`\mathbb{R}`-linear map from $`\Lambda_{\mathbb{R}}` to $`\mathbb{C}`, for the real-linear
extension of $`Z` ({name}`LinearMap.liftBaseChange` to $`\mathbb{R}` of
{name}`AddMonoidHom.toIntLinearMap` applied to $`Z`). The pre-stability condition $`\sigma` has the
*support property* with respect to a quadratic form $`Q` on $`\Lambda_{\mathbb{R}}`
(Bayer–Macrì–Stellari, Definition A.3; Bayer, Definition 1.1) when $`Q` is negative definite on the
kernel of $`Z_{\mathbb{R}}` and $`Q (1 \otimes v[E]) \ge 0` for every object $`E` of every slice. A
_stability condition_ is a pre-stability condition with the support property for some quadratic form
(Bayer, Definition 2.7).

For $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` finite-dimensional, for instance for $`\Lambda`
finitely generated, the support property for some quadratic form is the support property in the norm
form of Kontsevich–Soibelman (Bayer–Macrì–Stellari, Definition A.2 and Lemma A.4): for a norm on
$`\Lambda_{\mathbb{R}}`, given as $`x \mapsto \|L x\|` for an injective linear map $`L` into a
normed space, there is $`K > 0` with $`\|L (1 \otimes v[E])\| \le K |Z(v[E])|` for every object $`E`
of every slice. Since the first condition does not mention a norm, the second holds for one norm
exactly when it holds for every norm.

## Main definitions

* {forward}`TauCeti.PreStabilityCondition.realCharge` $`\sigma`: the real-linear extension
  $`Z_{\mathbb{R}}` of the central charge.
* {forward}`TauCeti.PreStabilityCondition.SupportProperty` $`\sigma` $`Q`: the support property of
  $`\sigma` with respect to the quadratic form $`Q`.
* {forward}`TauCeti.StabilityCondition` $`v`: the stability conditions with respect to $`v`.

## Main results

* {forward}`TauCeti.PreStabilityCondition.exists_supportProperty_iff_exists_norm_le`: the support
  property in its norm form.
* {forward}`TauCeti.PreStabilityCondition.supportProperty_comp_iff_injective`: for a nonnegative
  quadratic form $`Q_0` on $`\mathbb{C}`, such as $`z \mapsto |z|^2`, the form
  $`Q_0 \circ Z_{\mathbb{R}}` gives the support property exactly when $`Z_{\mathbb{R}}` is
  injective.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A, Definitions A.2 and A.3 and
  Lemma A.4.
* A. Bayer, _A short proof of the deformation property of Bridgeland stability conditions_,
  Math. Ann. 375 (2019), Definitions 1.1 and 2.7.
* M. Kontsevich, Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants and
  cluster transformations*, arXiv:0811.2435, §1.2.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ]

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)

/-- The real-linear extension $`Z_{\mathbb{R}}`, an $`\mathbb{R}`-linear map from
$`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` to $`\mathbb{C}`, of the central charge $`Z` (an additive
homomorphism from $`\Lambda` to $`\mathbb{C}`) of a pre-stability condition. -/
noncomputable def realCharge : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ :=
  σ.Z.toIntLinearMap.liftBaseChange ℝ

theorem realCharge_def : σ.realCharge = σ.Z.toIntLinearMap.liftBaseChange ℝ := (rfl)

@[simp]
theorem realCharge_tmul (r : ℝ) (x : Λ) : σ.realCharge (r ⊗ₜ x) = r • σ.Z x := by
  simp [realCharge_def]

/-- The support property of a pre-stability condition {lean}`σ` with respect to a quadratic form
{lean}`Q` on $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` (Bayer–Macrì–Stellari, Definition A.3;
Bayer, Definition 1.1): {lean}`Q` is negative definite on the kernel of the real-linear extension
$`Z_{\mathbb{R}}` of the central charge, and $`Q (1 \otimes v[E]) \ge 0` for every object $`E` of
every slice of {lean}`σ`. -/
structure SupportProperty (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Prop where
  /-- {lean}`Q` is negative definite on the kernel of the real-linear extension of the central
  charge. -/
  Z_mem_negDefKernelCharges : σ.Z ∈ negDefKernelCharges Q
  /-- {lean}`Q` is nonnegative at the class of every object of every slice. -/
  nonneg_of_mem {φ : ℝ} {E : C} (hE : σ.slicing.P φ E) :
    0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))

variable {σ}

/-- The support property of {lean}`σ` with respect to {lean}`Q` in terms of $`Z_{\mathbb{R}}` =
{lean}`σ.realCharge`: $`Q(x) < 0` for every nonzero $`x` with $`Z_{\mathbb{R}} x = 0`, and
$`Q (1 \otimes v[E]) \ge 0` for every object $`E` of every slice. -/
theorem supportProperty_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    σ.SupportProperty Q ↔ (∀ x, σ.realCharge x = 0 → x ≠ 0 → Q x < 0) ∧
      ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E → 0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E)) := by
  rw [realCharge_def, ← mem_negDefKernelCharges]
  exact ⟨fun h ↦ ⟨h.Z_mem_negDefKernelCharges, h.nonneg_of_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- *The support property in its norm form* (Bayer–Macrì–Stellari, Definition A.2 and Lemma A.4).
Let $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` be finite-dimensional
({lean}`[FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)]`, which holds for {lean}`Λ` finitely generated) and let
{lean}`L` be an injective linear map from $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` into a normed
space, so that $`x \mapsto \|L x\|` is a norm on $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda`. Then
{lean}`σ` has the support property with respect to some quadratic form exactly when there is
$`K > 0` with $`\|L (1 \otimes v[E])\| \le K |Z(v[E])|` for every object $`E` of every slice of
{lean}`σ`. -/
theorem exists_supportProperty_iff_exists_norm_le [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V} (hL : Function.Injective L) :
    (∃ Q, σ.SupportProperty Q) ↔ ∃ K, 0 < K ∧ ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E →
      ‖L ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))‖ ≤ K * ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  -- Transport to the range of `L`, a finite-dimensional normed space.
  let e := LinearEquiv.ofInjective L hL
  let T := σ.realCharge ∘ₗ e.symm.toLinearMap
  have he (x : ℝ ⊗[ℤ] Λ) : ‖e x‖ = ‖L x‖ := by simp [e]
  have hT (x : ℝ ⊗[ℤ] Λ) : T (e x) = σ.realCharge x := by simp [T]
  have hT₁ (x : Λ) : T (e ((1 : ℝ) ⊗ₜ x)) = σ.Z x := by simp [hT]
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · obtain ⟨hneg, hnonneg⟩ := supportProperty_iff.1 hQ
    obtain ⟨K, hK, h⟩ := (Q.comp e.symm.toLinearMap).exists_norm_le_of_negDef_on_ker (T := T)
      fun y hy hy₀ ↦ by
        simpa using hneg (e.symm y) (by simpa [T] using hy) (by simpa using hy₀)
    refine ⟨K, hK, fun hE ↦ ?_⟩
    have := h (e ((1 : ℝ) ⊗ₜ _)) (by simpa using hnonneg hE)
    rwa [he, hT₁] at this
  · obtain ⟨Q, hQ, hQ'⟩ := T.exists_negDef_on_ker_nonneg_of_norm_le K
    refine ⟨Q.comp e.toLinearMap, supportProperty_iff.2
      ⟨fun x hx hx₀ ↦ by simpa using hQ (e x) (by rwa [hT]) (by simpa using hx₀), fun hE ↦ ?_⟩⟩
    simpa using hQ' (e _) (by rw [he, hT₁]; exact hK hE)

/-- For a quadratic form $`Q_0 \ge 0` on $`\mathbb{C}`, such as $`z \mapsto |z|^2`, a pre-stability
condition has the support property with respect to $`Q_0 \circ Z_{\mathbb{R}}`, for
$`Z_{\mathbb{R}}` the real-linear extension of its central charge, exactly when $`Z_{\mathbb{R}}` is
injective. -/
theorem supportProperty_comp_iff_injective {Q₀ : QuadraticForm ℝ ℂ} (hQ₀ : ∀ z, 0 ≤ Q₀ z) :
    σ.SupportProperty (Q₀.comp σ.realCharge) ↔ Function.Injective σ.realCharge := by
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun h ↦ ⟨mem_negDefKernelCharges_of_injective _ (by rwa [realCharge_def] at h),
      fun _ ↦ by rw [QuadraticMap.comp_apply]; exact hQ₀ _⟩⟩
  by_contra hx₀
  simpa [hx] using (supportProperty_iff.1 h).1 x hx hx₀

end PreStabilityCondition

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A stability condition with respect to the class map $`v` (an additive homomorphism from
$`K_0(C)` to $`\Lambda`) (Bayer, Definition 2.7): a pre-stability condition with the support
property with respect to some quadratic form on $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda`. -/
@[ext]
structure StabilityCondition extends PreStabilityCondition v where
  /-- The pre-stability condition has the support property with respect to some quadratic form. -/
  exists_supportProperty :
    ∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ), toPreStabilityCondition.SupportProperty Q

end TauCeti
