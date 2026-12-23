/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Basic
public import TauCeti.LinearAlgebra.Determinant.Complement
import TauCeti.LinearAlgebra.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The target rescaling preserves the harmonic orientation of the deformation operator

On an oriented Riemannian four-manifold, Taubes's normalized deformation operator
$`\delta_0 a = (-d^* a, \sqrt{2} (da)^+)` and the Seiberg–Witten abelian deformation operator
$`T a = (-2 d^* a, (da)^+)` differ by the positive diagonal rescaling
$`R (g, \eta) = (2 g, (\sqrt{2} / 2) \eta)` of their common target $`\Omega^0 \oplus \Omega^+`:
$`R \circ \delta_0 = T`
({name}`TauCeti.SeibergWitten.deformationTargetRescale_comp_asdDeformationOperator`). Transport
along this square identifies their determinant lines
({name}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`). This file compares that transport with
the harmonic model through which a homology orientation orients these determinant lines.

Let $`H_0 \subseteq \Omega^0` and $`\mathit{Hplus} \subseteq \Omega^+` be finite-dimensional
subspaces such that $`H_0 \oplus \mathit{Hplus}` is a complement of the range of $`\delta_0`. On a
closed manifold the expected complement is the kernel of the formal adjoint $`\delta_0^*`, that is
the closed functions and the closed self-dual forms, which represent $`H^0 \oplus H^+`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic")}`TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint`
identifies this kernel). Its complementarity to the range of $`\delta_0`, the Hodge decomposition,
holds on closed manifolds modelled on $`\mathbb{R}^n`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition")}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`);
the theorems below take complementarity as the hypothesis hH, so they apply to every such
complement. Since $`R` preserves $`H_0 \oplus \mathit{Hplus}`
({forward}`TauCeti.SeibergWitten.map_deformationTargetRescale_prod`), the same space is a complement
of the range of $`T`, which is the image of the range of $`\delta_0` under $`R`
({forward}`TauCeti.SeibergWitten.range_abelianDeformationOperator_eq_map_range_asdDeformationOperator`,
{forward}`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`), and the kernels
agree
({forward}`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`). So
both determinant lines are identified with
$`\det(\ker \delta_0) \otimes (\det(H_0 \oplus \mathit{Hplus}))^*`, kernel factor first
({name}`LinearMap.detLineEquivOfIsCompl`). In these identifications the transport is multiplication
by the positive number

$`\det(R^{-1}|_{H_0 \oplus \mathit{Hplus}}) = (2^{-1})^{\dim H_0} \cdot \sqrt{2}^{\dim \mathit{Hplus}}`

({forward}`TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv`). Hence the
orientation of the determinant line of $`\delta_0` given by orientations of its kernel and of
$`H_0 \oplus \mathit{Hplus}` is carried to the orientation of the determinant line of $`T` given by
the same orientations
({forward}`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`): the
rescaling from $`\delta_0` to $`T` does not change the comparison of the canonical orientation with
the homology orientation.

## Main results

* {forward}`TauCeti.SeibergWitten.range_abelianDeformationOperator_eq_map_range_asdDeformationOperator`
  and {forward}`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`:
  the range of $`T` is the image of the range of $`\delta_0` under $`R`, and the kernels of $`T` and
  $`\delta_0` agree.
* {forward}`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`: a product
  $`H_0 \oplus \mathit{Hplus}` complements the range of $`T` exactly when it complements the range
  of $`\delta_0`.
* {forward}`TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv`: read through a
  complement $`H_0 \oplus \mathit{Hplus}`, the transport of determinant lines from $`\delta_0` to
  $`T` is multiplication by $`(2^{-1})^{\dim H_0} \cdot \sqrt{2}^{\dim \mathit{Hplus}}`.
* {forward}`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`,
  {forward}`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv`: it
  preserves the orientations induced by the kernel and the complement.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the normalized deformation operator and its canonical orientation.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §4.2 and §7.1.6: the abelian deformation complex and orientations through harmonic forms.
-/

public section

noncomputable section

open Bundle LinearMap Module Real
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))
  {H₀ : Submodule ℝ (SmoothForm I M ℝ 0)}
  {Hplus : Submodule ℝ (SmoothForm.selfDualForms (I := I) (M := M) o)}

/-- The target rescaling $`(g, \eta) \mapsto (2 g, (\sqrt{2} / 2) \eta)` preserves every product
{lean}`H₀ ⊕ Hplus` of a space of functions and a space of self-dual forms. -/
theorem map_deformationTargetRescale_prod :
    (H₀.prod Hplus).map (deformationTargetRescale o).toLinearMap = H₀.prod Hplus := by
  ext p
  have hsnd : ((deformationTargetRescale o).symm p).2 = √2 • p.2 :=
    Subtype.ext (coe_deformationTargetRescale_symm_apply_snd o p)
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_prod,
    LinearEquiv.coe_toLinearMap, deformationTargetRescale_symm_apply_fst, hsnd,
    Submodule.smul_mem_iff _ (inv_ne_zero (two_ne_zero' ℝ)),
    Submodule.smul_mem_iff _ (Real.sqrt_ne_zero'.2 two_pos)]

/-- The range of $`T = R \circ \delta_0` is the image of the range of $`\delta_0` under the target
rescaling $`R`. -/
theorem range_abelianDeformationOperator_eq_map_range_asdDeformationOperator :
    range (abelianDeformationOperator o) =
      (range (asdDeformationOperator o)).map (deformationTargetRescale o).toLinearMap := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, range_comp]

/-- A subspace {lean}`H₀ ⊕ Hplus` of $`\Omega^0 \oplus \Omega^+` complements the range of
$`T = (-2 d^*, d^+)` exactly when it complements the range of $`\delta_0 = (-d^*, \sqrt{2} d^+)`,
since the rescaling carrying $`\delta_0` to $`T` preserves it. -/
theorem isCompl_range_abelianDeformationOperator_iff :
    IsCompl (range (abelianDeformationOperator o)) (H₀.prod Hplus) ↔
      IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus) := by
  conv_lhs =>
    rw [range_abelianDeformationOperator_eq_map_range_asdDeformationOperator,
      ← map_deformationTargetRescale_prod o]
  exact (Submodule.orderIsoMapComap (deformationTargetRescale o)).isCompl_iff.symm

/-- The kernels of $`\delta_0 = (-d^*, \sqrt{2} d^+)` and of $`T = (-2 d^*, d^+)` agree, on every
oriented Riemannian four-manifold. -/
theorem ker_abelianDeformationOperator_eq_ker_asdDeformationOperator :
    ker (abelianDeformationOperator o) = ker (asdDeformationOperator o) := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, LinearEquiv.ker_comp]

/-- The determinant lines of the kernels of $`\delta_0 = (-d^*, \sqrt{2} d^+)` and of
$`T = (-2 d^*, d^+)`, identified along their equality
({name}`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`). -/
def asdDeformationKerDetLineEquiv :
    TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ≃ₗ[ℝ]
      TauCeti.detLine ℝ (ker (abelianDeformationOperator o)) :=
  LinearEquiv.detLineCongr
    (LinearEquiv.ofEq _ _ (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o).symm)

/-- Unfolding {name}`asdDeformationKerDetLineEquiv` as determinant-line transport along the equality
of the kernels of $`\delta_0` and $`T`. -/
theorem asdDeformationKerDetLineEquiv_def :
    asdDeformationKerDetLineEquiv o =
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
          (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o).symm) :
        TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ≃ₗ[ℝ]
          TauCeti.detLine ℝ (ker (abelianDeformationOperator o))) :=
  (rfl)

/-- The inverse of the target rescaling acts on {lean}`H₀ ⊕ Hplus` with determinant
$`(2^{-1})^{\dim H_0} \cdot \sqrt{2}^{\dim \mathit{Hplus}}`. -/
private theorem det_ofSubmodules_deformationTargetRescale_symm [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] :
    LinearMap.det (A := ℝ) (M := H₀.prod Hplus) ((deformationTargetRescale o).ofSubmodules _ _
        (map_deformationTargetRescale_prod (H₀ := H₀) (Hplus := Hplus) o)).symm.toLinearMap =
      (2⁻¹ : ℝ) ^ finrank ℝ H₀ * √2 ^ finrank ℝ Hplus := by
  have : Module.Free ℝ H₀ := Module.Free.of_divisionRing ℝ H₀
  have : Module.Free ℝ Hplus := Module.Free.of_divisionRing ℝ Hplus
  refine LinearMap.det_eq_pow_mul_pow_of_coe_apply_eq _ _ _ fun x ↦ Prod.ext ?_ (Subtype.ext ?_)
  · exact deformationTargetRescale_symm_apply_fst o _
  · exact coe_deformationTargetRescale_symm_apply_snd o _

/-- *The target rescaling in the harmonic model.* Let {lean}`H₀ ⊕ Hplus` be a finite-dimensional
complement of the range of $`\delta_0 = (-d^*, \sqrt{2} d^+)`, such as the harmonic functions and
harmonic self-dual forms on a closed manifold
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition")}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`).
Identify the determinant lines of $`\delta_0` and of $`T = (-2 d^*, d^+)` with
$`\det(\ker \delta_0) \otimes (\det(H_0 \oplus \mathit{Hplus}))^*` through this complement, using
$`\ker T = \ker \delta_0`. Then the transport of determinant lines along the rescaling
$`(g, \eta) \mapsto (2 g, (\sqrt{2} / 2) \eta)` is multiplication by
$`(2^{-1})^{\dim H_0} \cdot \sqrt{2}^{\dim \mathit{Hplus}}`. -/
theorem detLineEquivOfIsCompl_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (z : (asdDeformationOperator o).detLine) :
    detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH)
        (asdDeformationDetLineEquiv o z) =
      ((2⁻¹ : ℝ) ^ finrank ℝ H₀ * √2 ^ finrank ℝ Hplus) •
        (asdDeformationKerDetLineEquiv o).rTensor _ (detLineEquivOfIsCompl hH z) := by
  have : Module.Free ℝ (H₀.prod Hplus) := Module.Free.of_divisionRing ℝ (H₀.prod Hplus)
  rw [asdDeformationDetLineEquiv_def, ← det_ofSubmodules_deformationTargetRescale_symm]
  exact detLineEquivOfIsCompl_detLineCongr_of_map_eq_self (LinearEquiv.refl ℝ _) _ hH _
    (map_deformationTargetRescale_prod o) z

/-- *The target rescaling preserves the harmonic orientation.* Read through a finite-dimensional
complement {lean}`H₀ ⊕ Hplus` of the range of $`\delta_0`, the transport of determinant lines from
$`\delta_0` to $`T = (-2 d^*, d^+)` is a positive multiple of the identity on
$`\det(\ker \delta_0) \otimes (\det(H_0 \oplus \mathit{Hplus}))^*`. So it carries the orientation of
the determinant line of $`\delta_0` given by orientations of $`\ker \delta_0` and of
{lean}`H₀ ⊕ Hplus` to the orientation of the determinant line of $`T` given by the same
orientations. -/
theorem sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (z : (asdDeformationOperator o).detLine) :
    SameRay ℝ
      (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH)
        (asdDeformationDetLineEquiv o z))
      ((asdDeformationKerDetLineEquiv o).rTensor _ (detLineEquivOfIsCompl hH z)) := by
  rw [detLineEquivOfIsCompl_asdDeformationDetLineEquiv]
  exact SameRay.sameRay_pos_smul_left _ (by positivity)

/-- *The target rescaling preserves the harmonic orientation*, for orientations: read through a
finite-dimensional complement {lean}`H₀ ⊕ Hplus` of the range of $`\delta_0`, an orientation of the
determinant line of $`\delta_0` and its transport to $`T = (-2 d^*, d^+)` are the same orientation
of $`\det(\ker \delta_0) \otimes (\det(H_0 \oplus \mathit{Hplus}))^*`, up to the identification of
the kernels of $`\delta_0` and $`T`. -/
theorem map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (x : Module.Ray ℝ (asdDeformationOperator o).detLine) :
    Module.Ray.map (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH))
        (Module.Ray.map (asdDeformationDetLineEquiv o) x) =
      Module.Ray.map ((asdDeformationKerDetLineEquiv o).rTensor _)
        (Module.Ray.map (detLineEquivOfIsCompl hH) x) := by
  induction x using Module.Ray.ind with
  | h z hz =>
    simp only [Module.Ray.map_apply]
    exact (ray_eq_iff _ _).2 (sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv o hH z)

end TauCeti.SeibergWitten
