/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity of a two-form split along a unit vector field

Let $`M` be an oriented Riemannian four-manifold with a unit vector field $`T` and its dual one-form
$`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle`; on a product $`S^1 \times Y` with the
product metric these are $`T = \partial_s` and $`\sigma = ds`. For a real two-form $`F`, write
$`\iota_T F` for its interior product with $`T` and $`F^+ = (F + \star F) / 2` for its self-dual
part. Pointwise,

$`2 \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} = |\iota_T F|^2 \operatorname{vol} + (F \land F) / 2`

({forward}`TauCeti.RoughForm.two_smul_inner_wedge_interior_selfDualPart_smul_riemannianVolumeForm`).
This is the identity of $`\bigwedge^2 V` proved in
{name}`Orientation.inner_ιMulti_twoVectorContraction_add_hodgeStar`, read on the fibres of the
bundle of forms: for alternating forms on an oriented four-dimensional inner product space it says
$`\langle\sigma \land \iota_T F, F + \star F\rangle = |\iota_T F|^2 + \langle F, \star F\rangle / 2`
({name}`Orientation.alternatingFormInner_wedge_curryLeft_add_formHodgeStar`), and
$`F \land F = \langle F, \star F\rangle \operatorname{vol}`.

Integrating over $`M`, for a compactly supported two-form $`F`,

$`2 \int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} = \int_M |\iota_T F|^2 \operatorname{vol} + \left(\int_M F \land F\right) / 2`

({forward}`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`). When $`F`
is moreover closed and $`M` is boundaryless, $`\int_M F \land F = \langle[F] \cup [F], [M]\rangle`
is the Poincaré pairing of the de Rham class of $`F` with itself
({forward (full := TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart_eq_add_poincarePairing)}`SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart_eq_add_poincarePairing`).

This is the curvature half of the energy identity for the unperturbed Seiberg–Witten equations on a
product $`S^1 \times Y`. There the Dirac operator splits as $`c(ds) \nabla_T + B_A`. When $`\psi`
solves $`F_A^+ = q(\psi)`, $`D_A \psi = 0`, the real curvature $`F = -i F_A` has $`F^+ = q(\psi)`,
so
$`2 \langle ds \land \iota_T F, F^+\rangle = \operatorname{Re}\langle\!\langle \psi, C(i (ds \land \iota_T F)) \psi \rangle\!\rangle / 2`,
the pairing with $`\psi` of the curvature term of $`D_A^2`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.QuadraticTwoForm")}`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`;
the fibrewise evaluation of that term is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.Energy")}`TauCeti.SeibergWitten.re_inner_I_div_two_smul_ι_mul_ι_twoVectorContraction`).
With $`[F] = -2\pi c_1(L)` the topological term $`\langle[F] \cup [F], [M]\rangle / 2` is
$`2\pi^2 \langle c_1(L)^2, [M]\rangle`. The Weitzenböck formula for the split Dirac operator, which
turns the integrated identity into
$`0 = \|\nabla_T \psi\|^2 + \|B_A \psi\|^2 + \|\iota_T F_A\|^2 + 2\pi^2 \langle c_1(L)^2, [M]\rangle`,
is not part of this file. When $`\langle c_1(L)^2, [S^1 \times Y]\rangle \ge 0`, that identity
forces $`\iota_T F_A = 0` and $`\langle c_1(L)^2, [S^1 \times Y]\rangle = 0`, which rules out
solutions on $`\operatorname{Spin}^c` structures whose determinant class is not pulled back from
$`Y`.

## Main results

* {forward}`TauCeti.RoughForm.two_smul_inner_wedge_interior_selfDualPart_smul_riemannianVolumeForm`:
  the pointwise identity of top forms on an oriented Riemannian four-manifold.
* {forward}`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`: the
  integrated identity for a compactly supported two-form.
* {forward (full := TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart_eq_add_poincarePairing)}`SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart_eq_add_poincarePairing`:
  the integrated identity for a compactly supported closed two-form on a boundaryless manifold, with
  the Poincaré pairing of $`[F]` with itself.
* {forward (full := TauCeti.SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos)}`SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos`:
  if $`\int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} \le 0` and
  $`\int_M F \land F \ge 0`, then $`\iota_T F = 0` and $`\int_M F \land F = 0`.
* {forward (full := TauCeti.SmoothForm.interior_eq_zero_and_poincarePairing_eq_zero_of_integralTopForm_nonpos)}`SmoothForm.interior_eq_zero_and_poincarePairing_eq_zero_of_integralTopForm_nonpos`:
  the same with the Poincaré pairing $`\langle[F] \cup [F], [M]\rangle` in place of
  $`\int_M F \land F`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Module Bundle
open scoped RealInnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]

namespace RoughForm

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) {T : (x : M) → TangentSpace I x}
  {σ : RoughForm I M ℝ 1}

/-- *The pointwise energy identity of a two-form split along a unit vector field.* On an
oriented Riemannian four-manifold, let {lean}`T` be a unit vector field with dual one-form
$`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle` and let {lean}`F` be a two-form. Then

$`2 \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} = |\iota_T F|^2 \operatorname{vol} + (F \land F) / 2`,

where $`F^+ = (F + \star F) / 2` is the self-dual part of {lean}`F` and $`\operatorname{vol}` the
Riemannian volume form. On a product $`S^1 \times Y` with $`T = \partial_s` and $`\sigma = ds`, this
evaluates the curvature term of the square of the Dirac operator at a Seiberg–Witten solution. -/
theorem two_smul_inner_wedge_interior_selfDualPart_smul_riemannianVolumeForm
    (hT : ∀ x, ‖T x‖ = 1)
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    (F : RoughForm I M ℝ 2) :
    ((2 : ℝ) • fun x ↦ alternatingFormInner (TangentSpace I x) 2 ((σ.wedge (F.interior T)) x)
        (selfDualPart o F x) • riemannianVolumeForm o x) =
      (fun x ↦ alternatingFormInner (TangentSpace I x) 1 (F.interior T x) (F.interior T x) •
        riemannianVolumeForm o x) + (2⁻¹ : ℝ) • F.wedge F := by
  funext x
  ext v
  let := o.fact_finrank_tangentSpace x
  have hkk : 2 + 2 = finrank ℝ (TangentSpace I x) := (o.fact_finrank_tangentSpace x).out.symm
  -- The wedge square is `⟨F, ⋆F⟩ vol`, and `σ ∧ ι_T F` is taken pointwise.
  have hFF := wedge_self_apply_eq_alternatingFormInner_hodgeStar o F x v
  have hint : F.interior T x = (F x).curryLeft (T x) := interior_apply_eq_curryLeft T F x
  have hwedge : (σ.wedge (F.interior T)) x =
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0
        (innerSL ℝ (T x))).wedge ((F x).curryLeft (T x)) := by
    rw [wedge_def, wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, hσ, hint]
  have key := (o.orientationAt x).alternatingFormInner_wedge_curryLeft_add_formHodgeStar hkk
    (hT x) (F x)
  simp only [Pi.smul_apply, Pi.add_apply, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul, hFF, selfDualPart_apply, hwedge, hint,
    map_smul, map_add, hodgeStar_apply] at key ⊢
  linear_combination riemannianVolumeForm o x v * key

end RoughForm

namespace SmoothForm

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) {T : (x : M) → TangentSpace I x}
  {σ : RoughForm I M ℝ 1}

/-- *The integrated energy identity of a two-form split along a unit vector field.* On an oriented
Riemannian four-manifold, let {lean}`T` be a smooth unit vector field with dual one-form
$`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle` and let {lean}`F` be a compactly supported
two-form. Then

$`2 \int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} = \int_M |\iota_T F|^2 \operatorname{vol} + \left(\int_M F \land F\right) / 2`,

where $`F^+` is the self-dual part of {lean}`F`. -/
theorem two_mul_integralTopForm_inner_wedge_interior_selfDualPart
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2) :
    2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((σ.wedge (RoughForm.interior T F.val)) x) ((selfDualPart o F).val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) • riemannianVolumeForm o x) +
      integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  -- The interior product `ι_T F` is a smooth one-form.
  let ιF : SmoothForm I M ℝ 1 :=
    ⟨RoughForm.interior T F.val, (F.isSmoothForm.interior hTs).mem_smoothBundleForms⟩
  have hB : IsSmoothForm I 0 (fun x ↦ alternatingFormInner (TangentSpace I x) 1
      (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) • riemannianVolumeForm o x) :=
    (isSmoothForm_inner_smul_riemannianVolumeForm o (show 1 + 3 = 2 + 2 from rfl) ιF ιF).of_le
      bot_le
  have hW : IsSmoothForm I 0 ((2⁻¹ : ℝ) • RoughForm.wedge F.val F.val) := by
    rw [← coe_wedge]
    exact ((wedge F F).isSmoothForm.of_le bot_le).smul _
  have hww := (mem_compactlySupportedForms I).mp (wedge_mem_compactlySupportedForms F hF)
  rw [coe_wedge] at hww
  rw [← integralTopForm_smul, coe_selfDualPart,
    RoughForm.two_smul_inner_wedge_interior_selfDualPart_smul_riemannianVolumeForm o hT hσ,
    integralTopForm_add o hB hW
      (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o _ _
        (RoughForm.isCompact_tsupport_interior T ((mem_compactlySupportedForms I).mp hF)))
      (by rw [RoughForm.tsupport_smul _ _ (by norm_num)]; exact hww),
    integralTopForm_smul]
  ring

/-- *Vanishing from the integrated energy identity.* On an oriented Riemannian four-manifold, let
{lean}`T` be a smooth unit vector field with dual one-form
$`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle` and let {lean}`F` be a compactly supported
two-form. If $`\int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} \le 0` and
$`\int_M F \land F \ge 0`, then $`\iota_T F = 0` and $`\int_M F \land F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    (hneg : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((σ.wedge (RoughForm.interior T F.val)) x) ((selfDualPart o F).val x) •
          riemannianVolumeForm o x) ≤ 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  have h := two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT hTs hσ hF
  have hB := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o
    (RoughForm.interior T F.val)
  refine ⟨?_, by linarith⟩
  -- The energy `∫_M |ι_T F|² vol` vanishes, and it is the `L²` norm of a smooth form.
  let ιF : SmoothForm I M ℝ 1 :=
    ⟨RoughForm.interior T F.val, (F.isSmoothForm.interior hTs).mem_smoothBundleForms⟩
  have hιc : ιF ∈ compactlySupportedForms I M 1 := (mem_compactlySupportedForms I).mpr
    (RoughForm.isCompact_tsupport_interior T ((mem_compactlySupportedForms I).mp hF))
  have h0 := (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
    (show 1 + 3 = 2 + 2 from rfl) hιc).mp (by linarith)
  exact congrArg Subtype.val h0

section Closed

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- *The integrated energy identity of a closed two-form split along a unit vector field.* On an
oriented boundaryless Riemannian four-manifold, let {lean}`T` be a smooth unit vector field with
dual one-form $`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle` and let {lean}`F` be a
compactly supported closed two-form. Then

$`2 \int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} = \int_M |\iota_T F|^2 \operatorname{vol} + \langle[F] \cup [F], [M]\rangle / 2`,

where $`F^+` is the self-dual part of {lean}`F` and the last term is the Poincaré pairing of the de
Rham class of {lean}`F` with itself. For the real curvature $`F = -i F_A` of a unitary connection on
a line $`L` over a closed four-manifold, $`[F] = -2\pi c_1(L)` and the last term is
$`2\pi^2 \langle c_1(L)^2, [M]\rangle`. -/
theorem two_mul_integralTopForm_inner_wedge_interior_selfDualPart_eq_add_poincarePairing
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedClosedForms I M 2) :
    2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((σ.wedge (RoughForm.interior T F.val)) x) ((selfDualPart o F).val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) • riemannianVolumeForm o x) +
      poincarePairing I M o
          (deRhamCohomology.mk I 2 ⟨F, ((mem_compactlySupportedClosedForms I).mp hF).2⟩)
          (compactlySupportedDeRhamCohomology.mk I 2 ⟨F, hF⟩) / 2 := by
  rw [poincarePairing_mk]
  exact two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT hTs hσ
    ((mem_compactlySupportedClosedForms I).mp hF).1

/-- *Vanishing from the integrated energy identity of a closed two-form.* On an oriented
boundaryless Riemannian four-manifold, let {lean}`T` be a smooth unit vector field with dual
one-form $`\sigma = \langle\!\langle T, \cdot \rangle\!\rangle` and let {lean}`F` be a compactly
supported closed two-form. If
$`\int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol} \le 0` and
$`\langle[F] \cup [F], [M]\rangle \ge 0`, then $`\iota_T F = 0` and
$`\langle[F] \cup [F], [M]\rangle = 0`.

For an unperturbed Seiberg–Witten solution on $`S^1 \times Y` with $`T = \partial_s`, $`\sigma = ds`
and $`F = -i F_A`, the Weitzenböck formula for the split Dirac operator identifies
$`2 \int_M \langle\sigma \land \iota_T F, F^+\rangle \operatorname{vol}` with
$`-\|\nabla_T \psi\|^2 - \|B_A \psi\|^2 \le 0`, and
$`\langle[F] \cup [F], [M]\rangle = 4\pi^2 \langle c_1(L)^2, [M]\rangle`, a positive multiple of the
expected dimension of the moduli space. -/
theorem interior_eq_zero_and_poincarePairing_eq_zero_of_integralTopForm_nonpos
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedClosedForms I M 2)
    (hneg : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((σ.wedge (RoughForm.interior T F.val)) x) ((selfDualPart o F).val x) •
          riemannianVolumeForm o x) ≤ 0)
    (hpos : 0 ≤ poincarePairing I M o
      (deRhamCohomology.mk I 2 ⟨F, ((mem_compactlySupportedClosedForms I).mp hF).2⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨F, hF⟩)) :
    RoughForm.interior T F.val = 0 ∧ poincarePairing I M o
      (deRhamCohomology.mk I 2 ⟨F, ((mem_compactlySupportedClosedForms I).mp hF).2⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨F, hF⟩) = 0 := by
  rw [poincarePairing_mk] at hpos ⊢
  exact interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos o hT hTs hσ
    ((mem_compactlySupportedClosedForms I).mp hF).1 hneg hpos

end Closed

end SmoothForm

end TauCeti
