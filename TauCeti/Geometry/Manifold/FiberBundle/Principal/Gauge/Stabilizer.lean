/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of a form in the gauge group

Let $`P \to B` be a smooth principal $`G`-bundle. Its gauge group acts on the right on the forms on
the total space by pullback, $`\varphi \mapsto \Phi_u^* \varphi` along $`\Phi_u(x) = x \cdot u(x)`.
The *stabilizer* of a form $`\varphi` ({forward}`TauCeti.PrincipalBundle.gaugeStabilizer`) is the
subgroup of gauge functions $`u` with $`\Phi_u^* \varphi = \varphi`: the preimage of the stabilizer
of $`\varphi` in the diffeomorphism group ({name}`TauCeti.SmoothForm.diffeomorphStabilizer`) under
$`u \mapsto \Phi_u`. For a connection form $`A` it is the isotropy group of the gauge action at
$`A`. Since $`\Phi_v \circ \Phi_u \circ \Phi_v^{-1} = \Phi_{v u v^{-1}}`
({forward}`TauCeti.PrincipalBundle.diffCongr_gaugeDiffeomorph`), stabilizers along an orbit are
conjugate ({forward}`TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`). The
ineffective kernel of the gauge action on connections is the intersection of the stabilizers of all
connection forms
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel")}`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`,
in the module
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel`).

*Parallel gauge functions.* Since $`\Phi_u^* A = \operatorname{Ad}(u^{-1}) A + u^* \theta` for the
left Maurer–Cartan form $`\theta`, a gauge function fixes a connection form $`A` exactly when

$`u^* \theta + \operatorname{Ad}(u^{-1}) A - A = 0`

({forward (full := TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_add_sub_eq_zero)}`mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`,
in the namespace {name}`TauCeti.PrincipalBundle.IsConnectionForm`). For a matrix group the left side
is $`u^{-1} (du + [A, u])`, the covariant derivative of $`u` read as a section of the group bundle
$`P \times_{\operatorname{conj}} G`: the stabilizer of $`A` is the group of $`A`-parallel gauge
functions. Its Lie algebra $`H^0_A(ad P)` is described in the module
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieAlgebra`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.gaugeStabilizer`: the stabilizer of a form on the total space in
  the gauge group.

## Main results

* {forward}`TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`: stabilizers along a
  gauge orbit are conjugate.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_add_sub_eq_zero)}`mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`,
  in the namespace {name}`TauCeti.PrincipalBundle.IsConnectionForm`: the stabilizer of a connection
  form $`A` consists of the gauge functions with
  $`u^* \theta + \operatorname{Ad}(u^{-1}) A - A = 0`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the stabilizer of
  a connection).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Conjugating the automorphism of {lean}`u` by that of {lean}`v` gives the automorphism of
$`v u v^{-1}`, $`\Phi_v \circ \Phi_u \circ \Phi_v^{-1} = \Phi_{v u v^{-1}}`. -/
theorem diffCongr_gaugeDiffeomorph (u v : gaugeGroup G P IB IG) :
    Diffeomorph.diffCongr (gaugeDiffeomorph v) (gaugeDiffeomorph u) =
      gaugeDiffeomorph (v * u * v⁻¹) := by
  simp only [Diffeomorph.diffCongr_apply, gaugeDiffeomorph_symm, gaugeDiffeomorph_mul,
    Diffeomorph.trans_assoc]

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The *stabilizer of a form in the gauge group*: the gauge functions $`u` with
$`\Phi_u^* \varphi = \varphi`, for the pullback along $`\Phi_u(x) = x \cdot u(x)`, the preimage of
the stabilizer of {lean}`φ` in the diffeomorphism group under $`u \mapsto \Phi_u`. For a connection
form $`A` this is the isotropy group of the gauge action on connections at $`A`. -/
def gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    Subgroup (gaugeGroup G P IB IG) :=
  (SmoothForm.diffeomorphStabilizer φ).comap (gaugeDiffeomorphHom G P IB IG)

/-- A gauge function lies in the stabilizer of {lean}`φ` exactly when its automorphism $`\Phi_u`
does. -/
theorem mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ gaugeDiffeomorph u ∈ SmoothForm.diffeomorphStabilizer φ := by
  rw [gaugeStabilizer, Subgroup.mem_comap, gaugeDiffeomorphHom_apply]

/-- A gauge function lies in the stabilizer of {lean}`φ` exactly when it fixes {lean}`φ`. -/
@[simp]
theorem mem_gaugeStabilizer_iff {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k}
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ = φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mpullback_congr _ (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
      (coe_gaugeDiffeomorph u)]

/-- *Stabilizers along a gauge orbit are conjugate*: {lean}`u` fixes $`\Phi_v^* \varphi` exactly
when $`v u v^{-1}` fixes {lean}`φ`, since $`\Phi_v \circ \Phi_u = \Phi_{v u v^{-1}} \circ \Phi_v`.
-/
theorem mem_gaugeStabilizer_mpullback_gaugeMap_iff
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u v : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer (SmoothForm.mpullback (gaugeMap v)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) φ) ↔
      v * u * v⁻¹ ∈ gaugeStabilizer φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem,
    ← diffCongr_gaugeDiffeomorph]
  exact (Diffeomorph.diffCongr_mem_diffeomorphStabilizer_iff _
    (SmoothForm.mpullback_congr _ _ (coe_gaugeDiffeomorph v) φ)).symm

end Form

/-! ### Parallel gauge functions -/

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *The stabilizer of a connection form consists of its parallel gauge functions*: a gauge function
{lean}`u` fixes {lean}`A` exactly when $`u^* \theta + \operatorname{Ad}(u^{-1}) A - A = 0` at every
tangent vector, where $`\theta` is the left Maurer–Cartan form. For a matrix group the left side is
$`u^{-1} (du + [A, u])`, the covariant derivative of {lean}`u` as a section of the group bundle
$`P \times_{\operatorname{conj}} G`. -/
theorem mem_gaugeStabilizer_iff_forall_add_sub_eq_zero (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer A ↔ ∀ (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      -- The values are read in the model space `EG` of the Lie algebra.
      (show EG from (SmoothForm.mpullback (u : ManifoldTotalSpace G P → G)
          (contMDiff_of_mem_gaugeGroup u.property) (leftMaurerCartanForm IG G)).val x ![v]) +
        (show EG from Lie.adjointContinuousLinearMap (I := IG)
          ((u : ManifoldTotalSpace G P → G) x)⁻¹ (A.val x ![v])) - A.val x ![v] = 0 := by
  rw [mem_gaugeStabilizer_iff, SmoothBundleForm.ext_eval₁_iff]
  refine forall₂_congr fun x v ↦ ?_
  -- `Φ_u^* A = Ad(u⁻¹) A + u^* θ`.
  rw [← hA.mpullback_gaugeMap_apply_sub_mpullback_apply (contMDiff_of_mem_gaugeGroup u.property),
    add_sub_cancel, sub_eq_zero]

end IsConnectionForm

end TauCeti.PrincipalBundle
