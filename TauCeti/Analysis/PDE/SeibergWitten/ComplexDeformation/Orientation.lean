/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex-positive frames for the complex orientation of $`\delta_{\omega}`

On an oriented Riemannian four-manifold with a compatible almost complex structure $`J` and Kähler
form $`\omega`, Taubes's complex-linear deformation operator
$`\delta_{\omega} : \Omega^1(M) \to \Omega^0(M) \times \Omega^+(M)`
({name}`TauCeti.SeibergWitten.complexDeformationOperator`) intertwines $`J_1` on one-forms with the
target structure
$`J'(f, \eta) = (-(\sqrt{2} / 2) \langle\omega, \eta\rangle, (\sqrt{2} / 2) f \omega - D_J \eta / 2)`
({name}`TauCeti.SeibergWitten.deformationTargetComplexStructure`). Its determinant line therefore
carries the complex orientation, the canonical orientation from which Taubes's homology orientation
is built. This file reads that orientation in frames of the kernel and of a complement of the range,
the model of the harmonic forms $`H^1` and $`H^0 \oplus H^+`.

*The target frame.* On functions $`J'` is multiplication by the Kähler form:
$`J'(g, 0) = (0, (\sqrt{2} / 2) g \omega)`
({forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`). For $`g = 1` this
is $`J'(1, 0) = (0, \omega_u)` with $`\omega_u = \omega / \sqrt{2}`, so $`(1, \omega_u)` is a frame
$`(c, J' c)` of a complex line.

*The calibration.* Let $`C` be a complement of the range of $`\delta_{\omega}` which is
$`J'`-stable, of dimension $`2 c + 2`, and contains $`(g, 0)`. Let the kernel of $`\delta_{\omega}`
have dimension $`2 n`. For a family $`a` of $`n` vectors of the kernel with linearly independent
complex frame $`(a_0, J_1 a_0, \ldots, a_{n-1}, J_1 a_{n-1})`
({name}`TauCeti.AlmostComplexStructure.complexRealFrame`), and a family $`u` of $`c` vectors of
$`C`, the element of the determinant line corresponding to
$`(a_0 \land J_1 a_0 \land \cdots) \otimes \varphi` under {name}`LinearMap.detLineEquivOfIsCompl`
lies in the complex orientation of $`\delta_{\omega}`, for any functional $`\varphi` positive on
$`(g, 0) \land (0, (\sqrt{2} / 2) g \omega) \land u_0 \land J' u_0 \land \cdots`
({forward (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`).
With $`g = 1`, when $`C = H^0 \oplus H^+` is $`J'`-stable (as the hypothesis on $`C` requires) and
$`u_i = (0, \rho_i)` with each $`\rho_i` pointwise orthogonal to $`\omega`, the vector
$`J' u_i = (0, -D_J \rho_i / 2)` has no $`H^0` component and lies in $`C`, so
$`-D_J \rho_i / 2 \in H^+`. The frame of $`C` is then the frame $`1` of $`H^0` followed by the frame
$`(\omega_u, \rho_0, -D_J \rho_0 / 2, \ldots)` of $`H^+`: this is the complex orientation in the
order $`H^1`, then $`H^0 \oplus H^+`. For $`S^1 \times S^1 \times S^2` with its product Kähler
structure and $`J \partial_s = \partial_t`, $`H^1` has the frame $`(ds, dt)` with $`J_1 ds = dt` and
$`H^0 \oplus H^+` the frame $`(1, \omega_u)`. The statement here takes the complement $`C` as a
hypothesis, as
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Orientation")}`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`
does for $`\delta_0`. The Hodge decomposition
$`\Omega^0 \times \Omega^+ = \delta_{\omega} \Omega^1 \oplus \ker \delta_{\omega}^*` supplies
$`C = \ker \delta_{\omega}^*`, which meets the hypotheses on $`C` when $`\omega` is closed
({module -checked}`TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Decomposition`).

## Main results

* {forward}`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`:
  $`J'(g, 0) = (0, \eta)` for the self-dual form $`\eta = (\sqrt{2} / 2) g \omega`.
* {forward}`TauCeti.SeibergWitten.zero_mk_mem_of_mk_zero_mem`: a $`J'`-stable submodule containing
  $`(g, 0)` contains $`(0, \eta)`.
* {forward (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`:
  complex frames $`(a_0, J_1 a_0, \ldots)` of the kernel and
  $`(g, 0), (0, (\sqrt{2} / 2) g \omega), u_0, J' u_0, \ldots` of a complement are complex positive
  for the complex orientation of $`\delta_{\omega}`.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

noncomputable section

open Bundle Module Real exteriorPower
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- *$`J'` on functions is multiplication by the Kähler form.* For a function {lean}`g` and the
self-dual form $`\eta = (\sqrt{2} / 2) g \omega`, $`J'(g, 0) = (0, \eta)`. For $`g = 1` this is
$`J'(1, 0) = (0, \omega_u)` with $`\omega_u = \omega / \sqrt{2}`. -/
theorem deformationTargetComplexStructure_mk_zero_eq {g : SmoothForm I M ℝ 0}
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) :
    deformationTargetComplexStructure o J hJo (g, 0) = (0, η) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp
  · simp [hη]

/-- A $`J'`-stable submodule containing $`(g, 0)` contains $`(0, \eta)` for the self-dual form
$`\eta = (\sqrt{2} / 2) g \omega`, since $`J'(g, 0) = (0, \eta)`. -/
theorem zero_mk_mem_of_mk_zero_mem
    {C : Submodule ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)}
    (hCJ : ∀ y ∈ C, deformationTargetComplexStructure o J hJo y ∈ C)
    {g : SmoothForm I M ℝ 0} (hg : (g, 0) ∈ C) {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) :
    ((0, η) : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) ∈ C := by
  rw [← deformationTargetComplexStructure_mk_zero_eq o J hJo hη]
  exact hCJ _ hg

/-- *The Kähler calibration of the complex orientation of $`\delta_{\omega}`.* Let the kernel of
$`\delta_{\omega}` have dimension $`2 n`, and let {lean}`C` be a complement of its range of
dimension $`2 c + 2`, stable under $`J'` and containing $`(g, 0)` for a function {lean}`g`. Put
$`\eta = (\sqrt{2} / 2) g \omega`, so that $`J'(g, 0) = (0, \eta)`. Let {lean}`a` be a family of
{lean}`n` vectors of the kernel whose complex frame $`(a_0, J_1 a_0, \ldots)` is linearly
independent, and let {lean}`u` be a family of {lean}`c` vectors of {lean}`C`. Then the element of
the determinant line corresponding under {name}`LinearMap.detLineEquivOfIsCompl` to
$`(a_0 \land J_1 a_0 \land \cdots) \otimes \varphi`, for a functional {lean}`φ` positive on
$`(g, 0) \land (0, \eta) \land u_0 \land J' u_0 \land \cdots`, lies in the complex orientation of
$`\delta_{\omega}`.

For $`g = 1` the frame of {lean}`C` begins with $`(1, \omega_u)`. When $`C = H^0 \oplus H^+` is
$`J'`-stable (as {lean}`hCJ` requires) and $`u_i = (0, \rho_i)` with each $`\rho_i` pointwise
orthogonal to $`\omega`, the vector $`J' u_i = (0, -D_J \rho_i / 2)` has no $`H^0` component and
lies in {lean}`C`, so the frame of {lean}`C` is the frame $`1` of $`H^0` followed by the frame
$`(\omega_u, \rho_0, -D_J \rho_0 / 2, \ldots)` of $`H^+`. For $`S^1 \times S^1 \times S^2` with its
product Kähler structure and $`J \partial_s = \partial_t`, $`n = 1`, $`c = 0`, and $`H^1` has the
frame $`(ds, dt)` with $`J_1 ds = dt`. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul
    [FiniteDimensional ℝ (LinearMap.ker (complexDeformationOperator o J hJo))]
    {C : Submodule ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)}
    (hC : IsCompl (LinearMap.range (complexDeformationOperator o J hJo)) C)
    (hCJ : ∀ y ∈ C, deformationTargetComplexStructure o J hJo y ∈ C) {n c : ℕ}
    (hK : finrank ℝ (LinearMap.ker (complexDeformationOperator o J hJo)) = 2 * n)
    (hCc : finrank ℝ C = 2 * c + 2) {a : Fin n → LinearMap.ker (complexDeformationOperator o J hJo)}
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a))
    {g : SmoothForm I M ℝ 0} (hg : (g, 0) ∈ C)
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g)
    {u : Fin c → C} {φ : Dual ℝ (detLine ℝ C)}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons ⟨(g, 0), hg⟩ (Fin.cons
      ⟨(0, η), zero_mk_mem_of_mk_zero_mem o J hJo hCJ hg hη⟩
        (((deformationTargetComplexStructure o J hJo).restrict C hCJ).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc))) :
    (isComplexLinearMap_complexDeformationOperator o J hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl hC).symm
        (ιMulti ℝ _ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
          (isComplexLinearMap_complexDeformationOperator o J hJo
            ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame a ∘ Fin.cast hK) ⊗ₜ
              φ)) := by
  have : FiniteDimensional ℝ C := .of_finrank_pos (by omega)
  set JC := (deformationTargetComplexStructure o J hJo).restrict C hCJ
  -- The frame of `C` is the complex frame of `(g, 0), u₀, …`, since `J′(g, 0) = (0, η)`.
  have hmem := zero_mk_mem_of_mk_zero_mem o J hJo hCJ hg hη
  have hc : JC ⟨(g, 0), hg⟩ = ⟨(0, η), hmem⟩ :=
    Subtype.ext ((AlmostComplexStructure.coe_restrict_apply _ _ _ _).trans
      (deformationTargetComplexStructure_mk_zero_eq o J hJo hη))
  have hframe : (Fin.cons ⟨(g, 0), hg⟩ (Fin.cons ⟨(0, η), hmem⟩ (JC.complexRealFrame u)) :
      Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc =
      JC.complexRealFrame (Fin.cons ⟨(g, 0), hg⟩ u) ∘ Fin.cast (hCc.trans (by ring)) := by
    rw [AlmostComplexStructure.complexRealFrame_cons, hc]
    funext j
    simp
  rw [hframe] at hφ
  exact (isComplexLinearMap_complexDeformationOperator o J hJo
    ).isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul hC hCJ hK
      (hCc.trans (by ring)) ha hφ

end TauCeti.SeibergWitten
