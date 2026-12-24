/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
public import TauCeti.Geometry.Manifold.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Conjugate
import TauCeti.Topology.VectorBundle.Orientation.Complex.Conjugate
import TauCeti.Topology.VectorBundle.Orientation.Complex.DisjointZeros
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of the bundle of $`(0,1)`-forms on a Riemann surface

Let $`M` be a Riemann surface and $`L \to M` a smooth complex line bundle. The $`(0,1)`-forms with
values in $`L`, the real linear maps $`\eta : T_x M \to L_x` with $`\eta(i v) = -i \eta(v)`, form a
smooth complex line bundle $`\Lambda^{0,1} \otimes L`
({name}`TauCeti.SmoothAlmostComplexStructure.zeroOneFormSubmodule`, with its bundle structure
{name}`TauCeti.SmoothAlmostComplexStructure.zeroOneFiberBundle`). It is the target bundle of a real
Cauchy–Riemann operator on $`L`. This file computes its first Chern class: for $`M` compact,

$`c_1(\Lambda^{0,1} \otimes L) = c_1(L) + c_1(TM)`

({forward}`TauCeti.complexEulerClass_zeroOneFormSubmodule`), where the first Chern class of a
complex line bundle is its Euler class {name}`TauCeti.complexEulerClass` and $`TM` is the
holomorphic tangent bundle. Evaluated on the fundamental class,
$`c_1(\Lambda^{0,1} \otimes L)[M] = c_1(L)[M] + \chi(M)`
({forward}`TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`), since
$`c_1(TM)[M] = \chi(M)`.

On a tangent plane $`\mathbb{C}` a $`(0,1)`-form is conjugate linear,
$`\eta(v) = \operatorname{conj}(v) \cdot \eta(1)`
({name}`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_eq_conj_smul`), so a nonzero one
vanishes only at $`0` ({name}`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_ne_zero`).
Hence evaluation $`(\eta, v) \mapsto \eta v` is a complex bilinear pairing of
$`\Lambda^{0,1} \otimes L` with the conjugate $`\operatorname{conj}(TM)` of the tangent bundle
({name}`TauCeti.ConjugateBundle`) into $`L`, nondegenerate in each variable. Choose a vector field
$`X` with finitely many zeros and a $`(0,1)`-form $`\eta_0` with finitely many zeros, none of them a
zero of $`X` ({name}`TauCeti.exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero`). Off
the zeros of $`X`, evaluation at $`X` is an isomorphism $`\Lambda^{0,1} \otimes L \simeq L` carrying
$`\eta_0` to $`\eta_0 X`; off the zeros of $`\eta_0`, the map
$`\operatorname{conj}(v) \mapsto \eta_0(v)` is an isomorphism $`\operatorname{conj}(TM) \simeq L`
carrying $`\operatorname{conj}(X)` to $`\eta_0 X`. Additivity of the Euler class for sections with
disjoint zero sets ({name}`TauCeti.complexEulerClass_eq_add_of_disjoint`) gives
$`c_1(L) = c_1(\Lambda^{0,1} \otimes L) + c_1(\operatorname{conj}(TM))`, and
$`c_1(\operatorname{conj}(TM)) = -c_1(TM)`
({name}`TauCeti.complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one`).

This is the Euler number used in the surjectivity half of the vanishing theorem for real
Cauchy–Riemann operators on line bundles (McDuff–Salamon, Theorem C.1.10 (iii)): the cokernel is
read through the kernel of the formal adjoint, whose elements are sections of
$`\Lambda^{0,1} \otimes L`, and it vanishes when $`c_1(L)[M] + \chi(M) > 0`.

## Main results

* {forward}`TauCeti.complexEulerClass_zeroOneFormSubmodule`:
  $`c_1(\Lambda^{0,1} \otimes L) = c_1(L) + c_1(TM)`.
* {forward}`TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`:
  $`c_1(\Lambda^{0,1} \otimes L)[M] = c_1(L)[M] + \chi(M)`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, AMS
  Colloquium Publications 52 (2012), Appendix C.1, Theorem C.1.10 and its proof (p. 603).
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

local instance instVectorBundleRealZeroOneEulerClass : VectorBundle ℝ ℂ V :=
  VectorBundle.restrictScalars ℝ ℂ ℂ V

/-- The model fibre {lean}`Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ` of the bundle of $`(0,1)`-forms
with values in a line bundle on a Riemann surface has complex dimension one. -/
theorem SmoothAlmostComplexStructure.finrank_zeroOneFormSubmodule_model_eq_one :
    finrank ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) = 1 := by
  simp [Complex.finrank_real_complex]

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] in
/-- Evaluation of $`(0,1)`-forms at a tangent vector {lean}`v`, a complex linear map
$`(\Lambda^{0,1} \otimes L)_b \to L_b`. -/
private def evalCLM (b : M) (v : TangentSpace 𝓘(ℝ, ℂ) b) :
    (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b →L[ℂ] V b where
  toFun η := (η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const v).comp continuous_subtypeVal

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] in
/-- A $`(0,1)`-form {lean}`η` read on the conjugate of the holomorphic tangent plane,
$`\operatorname{conj}(v) \mapsto \eta(v)`, which is complex linear because {lean}`η` is conjugate
linear. -/
private def conjApplyCLM (b : M) {η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) :
    Conjugate (TangentSpace 𝓘(ℂ, ℂ) b) →L[ℂ] V b where
  toFun v := η (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v)
  map_add' v w := map_add _ _ _
  map_smul' c v := by
    rw [RingHom.id_apply, Conjugate.ofConj_smul]
    have h := hη.apply_mul (starRingEnd ℂ c) (Conjugate.ofConj v)
    rw [Complex.conj_conj] at h
    -- The scalar action of `ℂ` on the tangent plane `ℂ` is multiplication.
    exact h
  cont := η.continuous

variable [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]

/-- Off the zeros of a continuous vector field {lean}`X`, evaluation at {lean}`X` is a continuous
family of isomorphisms $`\Lambda^{0,1} \otimes L \simeq L`. -/
private theorem exists_zeroOneForm_equiv_of_ne_zero
    {X : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x} (hX : Continuous fun x ↦ TotalSpace.mk' ℂ x (X x)) :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {Z : Set M} (_ : ∀ x ∉ Z, X x ≠ 0),
      ∃ φ : ∀ b, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b ≃L[ℂ] V b,
        ContinuousOn (fun p : TotalSpace (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) ↦
            TotalSpace.mk' ℂ p.proj (φ p.proj p.snd)) (π _ _ ⁻¹' Zᶜ) ∧
        ∀ b ∉ Z, ∀ η, φ b η = (η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b) (X b) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  intro Z hX₀
  -- Evaluation at a nonzero vector is nonzero, since a nonzero `(0,1)`-form vanishes only at `0`.
  have hev (b : M) (hb : b ∉ Z) : evalCLM (V := V) b (X b) ≠ 0 := by
    have := Module.nontrivial_of_finrank_eq_succ ((VectorBundle.finrank_eq ℂ
      (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
        (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) b).trans
          finrank_zeroOneFormSubmodule_model_eq_one)
    obtain ⟨η, hη⟩ := exists_ne (0 : (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b)
    exact fun h ↦ (((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff b _).1
      η.property).apply_ne_zero (fun h' ↦ hη (Subtype.ext h')) (w := X b) (hX₀ b hb)
        (DFunLike.congr_fun h η)
  -- Continuity is that of evaluation in the real Hom bundle.
  have hincl : Continuous fun p : TotalSpace (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun x ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) p.proj
        (p.snd : TangentSpace 𝓘(ℝ, ℂ) p.proj →L[ℝ] V p.proj) :=
    (isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous
  exact exists_continuousLinearEquiv_eq_of_ne_zero finrank_zeroOneFormSubmodule_model_eq_one
    (finrank_self ℂ)
    (f := fun b ↦ evalCLM (V := V) b (X b))
    (hincl.clm_bundle_apply (hX.comp (FiberBundle.continuous_proj _ _))).continuousOn hev

/-- Off the zeros of a continuous $`(0,1)`-form {lean}`η₀`, the maps
$`\operatorname{conj}(v) \mapsto \eta_0(v)` are a continuous family of isomorphisms
$`\operatorname{conj}(TM) \simeq L`. -/
private theorem exists_conjugateBundle_equiv_of_ne_zero :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {η₀ : ∀ x, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x}
      (_ : Continuous fun x ↦
        TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) x (η₀ x))
      {Z : Set M} (_ : ∀ x ∉ Z, η₀ x ≠ 0),
      ∃ φ : ∀ b, Conjugate (TangentSpace 𝓘(ℂ, ℂ) b) ≃L[ℂ] V b,
        ContinuousOn (fun p : TotalSpace (Conjugate ℂ)
          (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) ↦
            TotalSpace.mk' ℂ p.proj (φ p.proj p.snd)) (π _ _ ⁻¹' Zᶜ) ∧
        ∀ b ∉ Z, ∀ v, φ b v = (η₀ b : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b)
          (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  intro η₀ hη Z hη₀
  have hη01 (x : M) := ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).1 (η₀ x).property
  -- A nonzero `(0,1)`-form does not vanish at `1`.
  have hmul (b : M) (hb : b ∉ Z) : conjApplyCLM b (hη01 b) ≠ 0 := fun h ↦
    (hη01 b).apply_ne_zero (fun h' ↦ hη₀ b hb (Subtype.ext h')) one_ne_zero
      (DFunLike.congr_fun h (Conjugate.toConj (1 : ℂ)))
  -- Continuity is that of evaluation in the real Hom bundle, along the identity of tangent
  -- spaces from the conjugate holomorphic tangent bundle to the real tangent bundle.
  have hconj : Continuous fun p : TotalSpace (Conjugate ℂ)
      (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) ↦
        TotalSpace.mk' ℂ (E := (TangentSpace 𝓘(ℝ, ℂ) : M → Type)) p.proj
          (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) p.proj) p.snd) :=
    ((TangentBundle.restrictScalarsHomeomorph ℝ M).continuous.comp
      (ConjugateBundle.toConjHomeomorph ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type)).symm.continuous).congr
        fun p ↦ by
          rw [Function.comp_apply, ConjugateBundle.toConjHomeomorph_symm_apply,
            TangentBundle.restrictScalarsHomeomorph_apply]
          -- `tangentSpaceCastModel` is the identity of `ℂ`.
          rfl
  have hηhom : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
      (E := fun x ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) x
        (η₀ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) :=
    (isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous.comp hη
  exact exists_continuousLinearEquiv_eq_of_ne_zero
    (Conjugate.finrank_complex.trans (finrank_self ℂ)) (finrank_self ℂ)
    (f := fun b ↦ conjApplyCLM b (hη01 b))
    ((hηhom.comp (FiberBundle.continuous_proj _ _)).clm_bundle_apply hconj).continuousOn hmul

/-- *Euler classes from a vector field and a $`(0,1)`-form with disjoint zeros.* If a continuous
vector field {lean}`X` and a continuous $`(0,1)`-form {lean}`η₀` with values in $`L` have their
zeros in disjoint closed sets, then
$`c_1(L) = c_1(\Lambda^{0,1} \otimes L) + c_1(\operatorname{conj}(TM))`: evaluation at {lean}`X`
identifies $`\Lambda^{0,1} \otimes L` with $`L` off the zeros of {lean}`X`, and
$`\operatorname{conj}(v) \mapsto \eta_0(v)` identifies $`\operatorname{conj}(TM)` with $`L` off the
zeros of {lean}`η₀`, both carrying their sections to $`\eta_0 X`. -/
private theorem complexEulerClass_eq_add_conjugateBundle_of_disjoint
    {X : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x} (hX : Continuous fun x ↦ TotalSpace.mk' ℂ x (X x)) :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {η₀ : ∀ x, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x}
      (_ : Continuous fun x ↦
        TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) x (η₀ x))
      {Z₁ Z₂ : Set M} (_ : IsClosed Z₁) (_ : IsClosed Z₂) (_ : Disjoint Z₁ Z₂)
      (_ : ∀ x ∉ Z₁, η₀ x ≠ 0) (_ : ∀ x ∉ Z₂, X x ≠ 0),
      complexEulerClass ℂ V (finrank_self ℂ) =
        complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
          finrank_zeroOneFormSubmodule_model_eq_one +
        complexEulerClass (Conjugate ℂ) (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
          (Conjugate.finrank_complex.trans (finrank_self ℂ)) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  intro η₀ hη Z₁ Z₂ hZ₁ hZ₂ hZ hη₀ hX₀
  obtain ⟨φ₁, hc₁, hφ₁⟩ := exists_zeroOneForm_equiv_of_ne_zero (V := V) hX hX₀
  obtain ⟨φ₂, hc₂, hφ₂⟩ := exists_conjugateBundle_equiv_of_ne_zero hη hη₀
  -- The section `conj X` of the conjugate holomorphic tangent bundle.
  have hs₂ : Continuous fun x ↦ TotalSpace.mk' (Conjugate ℂ)
      (E := ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) x
        (Conjugate.toConj (V := TangentSpace 𝓘(ℂ, ℂ) x) (X x)) :=
    ((ConjugateBundle.toConjHomeomorph ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type)).continuous.comp
      ((TangentBundle.restrictScalarsHomeomorph ℝ M).symm.continuous.comp hX)).congr fun x ↦ by
        rw [Function.comp_apply, Function.comp_apply,
          TangentBundle.restrictScalarsHomeomorph_symm_apply,
          ConjugateBundle.toConjHomeomorph_apply]
        -- `tangentSpaceCastModel` is the identity of `ℂ`.
        rfl
  have hη₀X : Continuous fun x ↦
      TotalSpace.mk' ℂ x ((η₀ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) (X x)) :=
    ((isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous.comp hη).clm_bundle_apply hX
  exact complexEulerClass_eq_add_of_disjoint (r := 0) finrank_zeroOneFormSubmodule_model_eq_one
    (Conjugate.finrank_complex.trans (finrank_self ℂ)) (finrank_self ℂ) hZ₁ hZ₂ hZ hη hη₀ hs₂
    (fun x hx h ↦ hX₀ x hx (Conjugate.toConj.injective h)) hη₀X hc₁
    (fun b hb ↦ hφ₁ b hb (η₀ b)) hc₂ (fun b hb ↦ hφ₂ b hb _)

variable [T2Space M] [CompactSpace M]

/-- *The first Chern class of the bundle of $`(0,1)`-forms.* On a compact Riemann surface {lean}`M`,
the complex line bundle $`\Lambda^{0,1} \otimes L` of $`(0,1)`-forms with values in a smooth complex
line bundle $`L` has first Chern class $`c_1(L) + c_1(TM)`, with $`TM` the holomorphic tangent
bundle. First Chern classes are the Euler classes {name}`TauCeti.complexEulerClass`. -/
theorem complexEulerClass_zeroOneFormSubmodule :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
        (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
        finrank_zeroOneFormSubmodule_model_eq_one =
      complexEulerClass ℂ V (finrank_self ℂ) +
        complexEulerClass ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) (finrank_self ℂ) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  let := VectorBundle.restrictScalars ℝ ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
  let := (ofComplexManifold ℂ M).zeroOneContMDiffVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ (m := ∞) (by simp) ‹_›
  have : Nontrivial (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) :=
    Module.nontrivial_of_finrank_eq_succ finrank_zeroOneFormSubmodule_model_eq_one
  -- A vector field `X` with finitely many zeros, and a `(0,1)`-form `η₀` with finitely many zeros,
  -- none of them a zero of `X`.
  obtain ⟨X, -, hXfin, -⟩ := exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero
    (n := 1) (X := ℂ) (F := ℂ) (V := (TangentSpace 𝓘(ℝ, ℂ) : M → Type)) rfl
    (Set.countable_empty (α := M))
  obtain ⟨η₀, -, hηfin, hηX⟩ := exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero
    (n := 1) (X := ℂ) (F := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (V := fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]) hXfin.countable
  have key := complexEulerClass_eq_add_conjugateBundle_of_disjoint X.contMDiff.continuous
    η₀.contMDiff.continuous hηfin.isClosed hXfin.isClosed
    (Set.disjoint_left.2 fun x hx hx' ↦ hηX x hx' hx) (fun _ hx ↦ hx) (fun _ hx ↦ hx)
  rw [complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one] at key
  rw [key, neg_add_cancel_right]

/-- *The first Chern number of the bundle of $`(0,1)`-forms.* On a compact Riemann surface
{lean}`M`, the complex line bundle $`\Lambda^{0,1} \otimes L` of $`(0,1)`-forms with values in a
smooth complex line bundle $`L` has first Chern number $`c_1(L)[M] + \chi(M)`. -/
theorem evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) (r := 0)
          finrank_zeroOneFormSubmodule_model_eq_one)).down =
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down + eulerChar M := by
  rw [complexEulerClass_zeroOneFormSubmodule, map_add, ULift.add_down,
    evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar]

end TauCeti
