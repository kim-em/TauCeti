/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.AbelianDeformation
public import TauCeti.Analysis.PDE.SeibergWitten.DeformationSymbol
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import TauCeti.LinearAlgebra.Determinant.Line
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import TauCeti.Geometry.Manifold.Riemannian.DegreeOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atiyah–Hitchin–Singer deformation operator and symbol commutator

On an oriented Riemannian four-manifold $`(M, g, o)`, the gauge-fixed linearization of the
anti-self-dual equations is the first-order Atiyah–Hitchin–Singer operator

$`\delta_0 : \Omega^1(M) \to \Omega^0(M) \oplus \Omega^+(M)`,
$`\delta_0(a) = (-d^{*} a, \sqrt{2}\,(da)^{+})`.

With the $`\sqrt{2}` normalization on the self-dual two-forms $`\Omega^+(M)`, the principal symbol
of $`\delta_0` at a covector $`\xi` is $`\|\xi\|` times a linear isometry
$`T_x M \to \mathbb{R} \oplus \Lambda^+_x`
({name}`TauCeti.SeibergWitten.deformationSymbol_fst_sq_add_norm_snd_sq`) and becomes
$`(J, J')`-complex linear whenever $`J` is an orthogonal almost complex structure inducing $`o`.

This file defines $`\delta_0` on smooth differential forms and proves two foundational bridges:

1. *Determinant line equivalence with {name}`TauCeti.SeibergWitten.abelianDeformationOperator`:* the
   diagonal target rescaling $`(g, \eta) \mapsto (2 g, (\sqrt{2} / 2) \eta)`
   ({forward}`TauCeti.SeibergWitten.deformationTargetRescale`) intertwines $`\delta_0` with the
   Seiberg–Witten abelian deformation operator $`T(a) = (-2\, d^{*} a, (da)^{+})`, inducing a
   canonical $`\mathbb{R}`-linear equivalence of determinant lines
   {forward}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`, from
   $`\operatorname{detLine}(\delta_0)` to $`\operatorname{detLine}(T)`.
2. *Principal symbol via the $`C^{\infty}(M)`-commutator:* for any smooth function
   $`f \in \Omega^0(M)` and smooth one-form $`a \in \Omega^1(M)`, the commutator
   $`\delta_0(a \land f) - \delta_0(a) \land f` evaluates at $`x : M` to the pointwise algebraic
   symbol {name}`TauCeti.SeibergWitten.deformationSymbol` for the orientation
   {name}`TauCeti.Manifold.Orientation.orientationAt` of $`T_x M`, applied to $`(df_x)^{\sharp}` and
   $`(a_x)^{\sharp}`
   ({forward}`TauCeti.SeibergWitten.asdDeformationOperator_commutator_eq_deformationSymbol`).

## Main definitions

* {forward}`TauCeti.SeibergWitten.asdDeformationOperator`: the operator
  $`\delta_0(a) = (-d^{*} a, \sqrt{2}\,(da)^{+})`.
* {forward}`TauCeti.SeibergWitten.deformationTargetRescale`,
  {forward}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`: target rescaling intertwining
  $`\delta_0` with {name}`TauCeti.SeibergWitten.abelianDeformationOperator` and the induced
  isomorphism of determinant lines.
* {forward}`TauCeti.SeibergWitten.deformationTargetMulRight`: right multiplication by
  $`f \in \Omega^0(M)` on $`\Omega^0(M) \times \Omega^+(M)`.

## Main results

* {forward}`TauCeti.SeibergWitten.deformationTargetRescale_comp_asdDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv_def`:
  $`\operatorname{deformationTargetRescale} \circ \delta_0 = \operatorname{abelianDeformationOperator}`
  and the induced determinant-line transport.
* {forward}`TauCeti.SeibergWitten.ker_asdDeformationOperator`: on a closed oriented four-manifold,
  $`\ker \delta_0 = \ker d \sqcap \ker d^*`.
* {forward}`TauCeti.SeibergWitten.asdDeformationOperator_commutator_eq_deformationSymbol`: the
  commutator of $`\delta_0` with $`\cdot \land f` computes
  {name}`TauCeti.SeibergWitten.deformationSymbol` fibrewise.
* {forward}`TauCeti.SeibergWitten.abelianDeformationOperator_commutator_eq_abelianDeformationSymbol`:
  the commutator with $`\cdot \land f` at $`x` equals {name}`Orientation.abelianDeformationSymbol`
  at $`(df)_x` applied to $`a_x`, using the Riesz and
  {forward_lean (ns := TauCeti.SeibergWitten)}`alternatingFormEquiv` identifications.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

open Bundle Module Real exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### The Atiyah–Hitchin–Singer operator $`\delta_0` and its determinant line -/

section ASDDeformation

private theorem sqrt_two_div_two_mul_sqrt_two : √2 / 2 * √2 = (1 : ℝ) := by
  linear_combination (2⁻¹ : ℝ) * Real.mul_self_sqrt zero_le_two

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- *Taubes's Atiyah–Hitchin–Singer deformation operator*
$`\delta_0(a) = (-d^{*} a, \sqrt{2}\,(da)^{+})` on an oriented Riemannian four-manifold, mapping
smooth one-forms to pairs of a smooth zero-form and a smooth self-dual two-form. With the
$`\sqrt{2}` normalization on $`\Omega^+`, its principal symbol is an isometry up to $`\|\xi\|` and
intertwines the domain and target almost complex structures of a compatible almost-Kähler metric. -/
def asdDeformationOperator :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o :=
  (-SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl)).prod
    ((√2 • (SmoothForm.selfDualPart o ∘ₗ mextDerivₗ I 1)).codRestrict _ fun a ↦ by
      rw [LinearMap.smul_apply, LinearMap.comp_apply]
      exact Submodule.smul_mem _ _ (SmoothForm.selfDualPart_mem_selfDualForms o even_two _))

/-- The function component of $`\delta_0(a)` is $`-d\cdot a`. -/
@[simp]
theorem asdDeformationOperator_apply_fst (a : SmoothForm I M ℝ 1) :
    (asdDeformationOperator o a).1 =
      -SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a :=
  (rfl)

/-- The self-dual two-form component of $`\delta_0(a)` is $`\sqrt{2} (da)^+`. -/
@[simp]
theorem coe_asdDeformationOperator_apply_snd (a : SmoothForm I M ℝ 1) :
    ((asdDeformationOperator o a).2 : SmoothForm I M ℝ 2) =
      √2 • SmoothForm.selfDualPart o (mextDerivₗ I 1 a) :=
  (rfl)

/-- The diagonal target rescaling $`(g, \eta) \mapsto (2 g, (\sqrt{2} / 2) \eta)` intertwining
$`\delta_0` with the Seiberg–Witten {name}`abelianDeformationOperator`
$`T(a) = (-2\, d^{*} a, (da)^{+})`. -/
def deformationTargetRescale :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) ≃ₗ[ℝ]
      (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :=
  (LinearEquiv.smulOfUnit (Units.mkOfMulEqOne (2 : ℝ) 2⁻¹ (by norm_num))).prodCongr
    (LinearEquiv.smulOfUnit
      (Units.mkOfMulEqOne (√2 / 2 : ℝ) √2 sqrt_two_div_two_mul_sqrt_two))

@[simp]
theorem deformationTargetRescale_apply_fst
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationTargetRescale o p).1 = (2 : ℝ) • p.1 :=
  (rfl)

@[simp]
theorem coe_deformationTargetRescale_apply_snd
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    ((deformationTargetRescale o p).2 : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • (p.2 : SmoothForm I M ℝ 2) :=
  (rfl)

@[simp]
theorem deformationTargetRescale_symm_apply_fst
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    ((deformationTargetRescale o).symm p).1 = (2⁻¹ : ℝ) • p.1 :=
  (rfl)

@[simp]
theorem coe_deformationTargetRescale_symm_apply_snd
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (((deformationTargetRescale o).symm p).2 : SmoothForm I M ℝ 2) =
      √2 • (p.2 : SmoothForm I M ℝ 2) :=
  (rfl)

/-- *Target rescaling intertwines $`\delta_0` with {name}`abelianDeformationOperator`:*
$`\operatorname{deformationTargetRescale} \circ \delta_0 = T`. -/
theorem deformationTargetRescale_comp_asdDeformationOperator :
    (deformationTargetRescale o).toLinearMap ∘ₗ asdDeformationOperator o =
      abelianDeformationOperator o := by
  ext a : 1
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      deformationTargetRescale_apply_fst,
      asdDeformationOperator_apply_fst, abelianDeformationOperator_apply_fst]
    module
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_deformationTargetRescale_apply_snd,
      coe_asdDeformationOperator_apply_snd, coe_abelianDeformationOperator_apply_snd, smul_smul,
      sqrt_two_div_two_mul_sqrt_two, one_smul]

/-- *Canonical isomorphism of determinant lines* between $`\delta_0` and
{name}`abelianDeformationOperator`, induced by the identity on $`\Omega^1(M)` and
{name}`deformationTargetRescale` on $`\Omega^0(M) \times \Omega^+(M)`. -/
def asdDeformationDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ] (abelianDeformationOperator o).detLine :=
  LinearMap.detLineCongr (asdDeformationOperator o) (LinearEquiv.refl ℝ _)
    (deformationTargetRescale o)
    (by rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
      deformationTargetRescale_comp_asdDeformationOperator])

/-- Unfolding {name}`asdDeformationDetLineEquiv` as determinant-line transport along the identity on
$`\Omega^1(M)` and {name}`deformationTargetRescale` on $`\Omega^0(M) \times \Omega^+(M)`. -/
theorem asdDeformationDetLineEquiv_def :
    asdDeformationDetLineEquiv o =
      LinearMap.detLineCongr (asdDeformationOperator o) (LinearEquiv.refl ℝ _)
        (deformationTargetRescale o)
        (by rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
          deformationTargetRescale_comp_asdDeformationOperator]) :=
  (rfl)

section ClosedManifold

variable [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- On a closed oriented Riemannian four-manifold, $`\delta_0(a) = (-d^{*} a, \sqrt{2}\,(da)^{+})`
vanishes if and only if {lean}`a` is closed and coclosed. -/
theorem asdDeformationOperator_eq_zero_iff (a : SmoothForm I M ℝ 1) :
    asdDeformationOperator o a = 0 ↔
      mextDerivₗ I 1 a = 0 ∧
        SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a = 0 := by
  rw [← abelianDeformationOperator_eq_zero_iff o a,
    ← deformationTargetRescale_comp_asdDeformationOperator o, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]

/-- On a closed oriented Riemannian four-manifold,
$`\ker \delta_0 = \ker T = \ker d \sqcap \ker d^*`. -/
theorem ker_asdDeformationOperator :
    LinearMap.ker (asdDeformationOperator o) =
      LinearMap.ker (mextDerivₗ I (F := ℝ) 1) ⊓
        LinearMap.ker (SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl)) := by
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_inf, asdDeformationOperator_eq_zero_iff]

end ClosedManifold

end ASDDeformation

/-! ### $`C^{\infty}(M)`-commutator and identification with {name}`deformationSymbol` -/

section SymbolCommutator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- Right multiplication $`(g, \eta) \mapsto (g \land f, \eta \land f)` by a smooth function
$`f \in \Omega^0(M)` on the target $`\Omega^0(M) \times \Omega^+(M)` of the deformation operator. -/
def deformationTargetMulRight (f : SmoothForm I M ℝ 0) :
    Module.End ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :=
  (SmoothForm.wedge.flip f).prodMap <|
    (SmoothForm.wedge.flip f).restrict fun _ hη ↦ by
      rw [LinearMap.flip_apply, SmoothForm.mem_selfDualForms,
        SmoothForm.hodgeStar_wedge_zero_right, SmoothForm.mem_selfDualForms.1 hη]

@[simp]
theorem deformationTargetMulRight_apply_fst (f : SmoothForm I M ℝ 0)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationTargetMulRight o f p).1 = SmoothForm.wedge p.1 f :=
  (rfl)

@[simp]
theorem coe_deformationTargetMulRight_apply_snd (f : SmoothForm I M ℝ 0)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    ((deformationTargetMulRight o f p).2 : SmoothForm I M ℝ 2) =
      SmoothForm.wedge (p.2 : SmoothForm I M ℝ 2) f :=
  (rfl)

/-- Right multiplication by a smooth function commutes with the diagonal rescaling. -/
theorem deformationTargetMulRight_rescale (f : SmoothForm I M ℝ 0)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    deformationTargetMulRight o f (deformationTargetRescale o p) =
      deformationTargetRescale o (deformationTargetMulRight o f p) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [deformationTargetMulRight_apply_fst, deformationTargetRescale_apply_fst,
      SmoothForm.wedge.map_smul, LinearMap.smul_apply]
  · simp only [coe_deformationTargetMulRight_apply_snd, coe_deformationTargetRescale_apply_snd,
      SmoothForm.wedge.map_smul, LinearMap.smul_apply]

/-- *Function component of $`[\delta_0, \cdot \land f]`:*
$`-d\cdot(a \land f) - (-d\cdot a) \land f = \langle df, a\rangle` at every point. -/
theorem asdDeformationOperator_wedge_sub_fst_apply (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) (x : M) (u : Fin 0 → TangentSpace I x) :
    ((asdDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (asdDeformationOperator o a)).1).val x u =
      alternatingFormInner (TangentSpace I x) 1 ((mextDerivₗ I 0 f).val x) (a.val x) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ := o.fact_finrank_tangentSpace x
  have h13 : 0 + 1 + 3 = 2 + 2 := rfl
  let g : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ f.val y 0, isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction f.val ▸
        f.isSmoothForm)⟩
  have hwa : SmoothForm.wedge a f = SmoothForm.funSMulₗ g a := by
    apply Subtype.ext
    rw [SmoothForm.coe_wedge, RoughForm.eq_ofFunction f.val, RoughForm.wedge_ofFunction,
      SmoothForm.coe_funSMulₗ]
    simp only [g, ContMDiffMap.coeFn_mk]
  have hgrad : Manifold.mgradient I g x =
      Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x) := by
    simp only [Manifold.mgradient_def, SmoothForm.degreeOneEquiv_mextDerivₗ, g,
      ContMDiffMap.coeFn_mk]
  have hξ := SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv (mextDerivₗ I 0 f) x
  obtain rfl : u = ![] := Subsingleton.elim u ![]
  -- Expand `[-d*, · ∧ f]` via `coe_codifferential_funSMulₗ` and match `ι_(grad g) a`
  -- with `⟨df, a⟩`.
  rw [Prod.fst_sub, asdDeformationOperator_apply_fst, deformationTargetMulRight_apply_fst,
    asdDeformationOperator_apply_fst, hwa, Submodule.coe_sub, Pi.sub_apply,
    sub_apply, Submodule.coe_neg, Pi.neg_apply,
    neg_apply, SmoothForm.wedge_apply_zero_right, Submodule.coe_neg,
    Pi.neg_apply, neg_apply,
    congrFun (SmoothForm.coe_codifferential_funSMulₗ o h13 g a) x, Pi.sub_apply,
    sub_apply, smul_apply, smul_eq_mul,
    RoughForm.interior_apply, alternatingFormInner_comm, alternatingFormInner_apply, ← hξ,
    LinearEquiv.symm_apply_apply, inner_alternatingFormEquiv_symm_ιMulti, ← hgrad]
  simp only [g, ContMDiffMap.coeFn_mk]
  ring

/-- *Self-dual two-form component of $`[\delta_0, \cdot \land f]`:*
$`\sqrt{2} (d(a \land f))^+ - \sqrt{2} (da)^+ \land f = \sqrt{2} (df \land a)^+`. -/
theorem coe_asdDeformationOperator_wedge_sub_snd (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) :
    ((asdDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (asdDeformationOperator o a)).2 : SmoothForm I M ℝ 2) =
      √2 • SmoothForm.selfDualPart o (SmoothForm.wedge (mextDerivₗ I 0 f) a) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hwcomm : SmoothForm.wedge a (mextDerivₗ I 0 f) =
      -SmoothForm.wedge (mextDerivₗ I 0 f) a := by
    rw [SmoothForm.wedge_eq_smul_cast_wedge_comm, LinearEquiv.cast_apply, cast_eq]
    have hpow : (-1 : ℝ) ^ (1 * (0 + 1)) = -1 := by norm_num
    rw [hpow]
    module
  have hneg : (-1 : ℝ) ^ 1 • (-SmoothForm.wedge (mextDerivₗ I 0 f) a) =
      SmoothForm.wedge (mextDerivₗ I 0 f) a := by module
  rw [Prod.snd_sub, Submodule.coe_sub, coe_asdDeformationOperator_apply_snd,
    coe_deformationTargetMulRight_apply_snd, coe_asdDeformationOperator_apply_snd,
    SmoothForm.mextDerivₗ_wedge (I := I) (k := 1) (l := 0), LinearEquiv.cast_apply, cast_eq,
    LinearEquiv.cast_apply, cast_eq, hwcomm, hneg, map_add, smul_add,
    SmoothForm.selfDualPart_wedge_zero_right, SmoothForm.wedge.map_smul, LinearMap.smul_apply,
    add_sub_cancel_left]

/-- *The $`C^{\infty}(M)`-commutator of $`\delta_0` computes {name}`deformationSymbol` fibrewise:*
at every $`x : M`, reading $`(df)_x` and $`a_x` as tangent vectors via
{name}`Riemannian.Tensor.rieszDual` and two-forms as bivectors via
{lean}`(alternatingFormEquiv (TangentSpace I x) 2).symm`, the commutator
$`\delta_0(a \land f) - \delta_0(a) \land f` equals {name}`deformationSymbol` for the
orientation {lean}`o.orientationAt x`, applied to $`(df_x)^{\sharp}` and $`(a_x)^{\sharp}`. -/
theorem asdDeformationOperator_commutator_eq_deformationSymbol (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     (((asdDeformationOperator o (SmoothForm.wedge a f) -
          deformationTargetMulRight o f (asdDeformationOperator o a)).1).val x 0,
       (alternatingFormEquiv (TangentSpace I x) 2).symm
         (((asdDeformationOperator o (SmoothForm.wedge a f) -
            deformationTargetMulRight o f
              (asdDeformationOperator o a)).2 : SmoothForm I M ℝ 2).val x))) =
      (letI := o.fact_finrank_tangentSpace x
       deformationSymbol (o.orientationAt x) (o.fact_finrank_tangentSpace x).out.symm
         (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x))
         (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x))) := by
  let _ := o.fact_finrank_tangentSpace x
  set ξ := Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x)
  set v := Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x)
  have hξ := SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv (mextDerivₗ I 0 f) x
  have hv := SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv a x
  have hzv : (alternatingFormEquiv (TangentSpace I x) 2).symm
      ((SmoothForm.wedge (mextDerivₗ I 0 f) a).val x) = ιMulti ℝ 2 ![ξ, v] := by
    apply (alternatingFormEquiv (TangentSpace I x) 2).injective
    rw [LinearEquiv.apply_symm_apply]
    ext w
    have hw : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hw, SmoothForm.wedge_apply_one_one, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, ← Riemannian.Tensor.inner_rieszDual, ξ, v]
    ring
  refine Prod.ext ?_ ?_
  · rw [asdDeformationOperator_wedge_sub_fst_apply, deformationSymbol_apply_fst,
      ← hξ, ← hv, alternatingFormInner_alternatingFormEquiv, inner_ιMulti_ιMulti,
      Matrix.det_fin_one]
    simp only [Matrix.of_apply, Matrix.cons_val_fin_one, ξ, v]
  · rw [coe_asdDeformationOperator_wedge_sub_snd, Submodule.coe_smul, Pi.smul_apply, map_smul,
      SmoothForm.alternatingFormEquiv_symm_selfDualPart, hzv, smul_smul, ← div_eq_mul_inv,
      deformationSymbol_apply_snd]

/-- The commutator of {name}`abelianDeformationOperator` with multiplication by {lean}`f` computes
{name}`Orientation.abelianDeformationSymbol` at $`(df)_x` applied to $`a_x`, using the Riesz
identification for one-forms and {name}`alternatingFormEquiv` for two-forms. -/
theorem abelianDeformationOperator_commutator_eq_abelianDeformationSymbol
    (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) (x : M) :
    (((abelianDeformationOperator o (SmoothForm.wedge a f) -
        deformationTargetMulRight o f (abelianDeformationOperator o a)).1).val x 0,
      (alternatingFormEquiv (TangentSpace I x) 2).symm
        (((abelianDeformationOperator o (SmoothForm.wedge a f) -
          deformationTargetMulRight o f
            (abelianDeformationOperator o a)).2 : SmoothForm I M ℝ 2).val x)) =
    @Orientation.abelianDeformationSymbol _ _ _ (o.fact_finrank_tangentSpace x) (o.orientationAt x)
      (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x))
      (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv a x)) := by
  have hrescale (b : SmoothForm I M ℝ 1) :
      abelianDeformationOperator o b = deformationTargetRescale o (asdDeformationOperator o b) :=
    (LinearMap.congr_fun (deformationTargetRescale_comp_asdDeformationOperator o) b).symm
  simp only [hrescale, deformationTargetMulRight_rescale, ← map_sub]
  let _ := o.fact_finrank_tangentSpace x
  have hsymbol := asdDeformationOperator_commutator_eq_deformationSymbol o a f x
  rw [_root_.Orientation.abelianDeformationSymbol_apply, ← hsymbol]
  refine Prod.ext ?_ ?_
  · simp only [deformationTargetRescale_apply_fst, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      smul_apply]
  · simp only [coe_deformationTargetRescale_apply_snd, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      map_smul]

end SymbolCommutator

end TauCeti.SeibergWitten
