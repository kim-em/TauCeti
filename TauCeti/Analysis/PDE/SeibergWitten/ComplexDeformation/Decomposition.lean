/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Fredholm
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Adjoint
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DeRham.Wedge
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge decomposition along the homotopy from $`\delta_0` to $`\delta_{\omega}`

On a closed oriented Riemannian four-manifold $`(M, g, o)` with a compatible almost complex
structure $`J`, the operators
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega} : \Omega^1(M) \to \Omega^0(M) \times \Omega^+(M)`
of the straight path from the Atiyah–Hitchin–Singer operator $`\delta_0` to Taubes's complex-linear
operator $`\delta_{\omega}` ({name}`TauCeti.SeibergWitten.deformationHomotopy`) all have the
commutator of $`\delta_0`
({name}`TauCeti.SeibergWitten.hasAsdDeformationCommutator_deformationHomotopy`), and
$`\delta_t^* = (1 - t) \delta_0^* + t \delta_{\omega}^*` is a formal adjoint of $`\delta_t` for the
Gram inner products of forms
({forward}`TauCeti.SeibergWitten.isGramFormalAdjoint_deformationHomotopyFormalAdjoint`, from Green's
formula
{name (full := TauCeti.SeibergWitten.integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint)}`integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint`).
So the Fredholm alternative for such operators
({name}`TauCeti.SeibergWitten.HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint`)
applies to every $`\delta_t`:

$`\Omega^0 \times \Omega^+ = \delta_t \Omega^1 \oplus \ker \delta_t^*`,

with $`\ker \delta_t` and $`\ker \delta_t^*` finite-dimensional. Read on the copies of $`\Lambda^1`
and $`\Lambda^0 \oplus \Lambda^+` carrying the Gram metrics, $`\delta_t^*` is a formal adjoint of
$`\delta_t` for the Riemannian volume measure
({name}`TauCeti.SeibergWitten.isFormalAdjoint_deformationOperatorGramSection`).

At $`t = 1` this is the decomposition for $`\delta_{\omega}`: $`\ker \delta_{\omega}^*` complements
the range of $`\delta_{\omega}`, and it is stable under the complex structure $`J'` of
$`\Omega^0 \times \Omega^+`, since $`\delta_{\omega}^*` is complex-linear
({name}`TauCeti.SeibergWitten.isComplexLinearMap_complexDeformationFormalAdjoint`). When the Kähler
form $`\omega` is closed, $`\ker \delta_{\omega}^*` contains $`(g, 0)` for every closed function
$`g`, such as $`g = 1`
({forward}`TauCeti.SeibergWitten.mk_zero_mem_ker_complexDeformationFormalAdjoint`):
$`\delta_0\cdot(g, 0) = -dg = 0`, and $`J'(g, 0) = (0, (\sqrt{2} / 2) g \omega)` is a closed
self-dual form. These are the hypotheses hC, hCJ and hg on the complement $`C` of the Kähler
calibration of the complex orientation of $`\delta_{\omega}`
({name (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`,
in the namespace TauCeti.SeibergWitten), so for symplectic $`\omega` the calibration holds with
$`C = \ker \delta_{\omega}^*`, the cokernel model given by the Hodge decomposition
({forward (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`).
The remaining hypotheses fix the frames: the ranks $`2 k` of $`\ker \delta_{\omega}` and $`2 c + 2`
of $`\ker \delta_{\omega}^*`, and the families $`a`, $`u` and the functional $`\varphi`.

## Main results

* {forward}`TauCeti.SeibergWitten.isGramFormalAdjoint_deformationHomotopyFormalAdjoint`: Green's
  formula for $`\delta_t` in the form of {name}`TauCeti.SeibergWitten.IsGramFormalAdjoint`.
* {forward}`TauCeti.SeibergWitten.isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint`:
  $`\Omega^0 \times \Omega^+ = \delta_t \Omega^1 \oplus \ker \delta_t^*` for every $`t`.
* {forward}`TauCeti.SeibergWitten.finiteDimensional_ker_deformationHomotopy`,
  {forward}`TauCeti.SeibergWitten.finiteDimensional_ker_deformationHomotopyFormalAdjoint`:
  $`\ker \delta_t` and $`\ker \delta_t^*` are finite-dimensional.
* {forward (full := TauCeti.SeibergWitten.isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint)}`isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint`,
  in the namespace TauCeti.SeibergWitten:
  $`\Omega^0 \times \Omega^+ = \delta_{\omega} \Omega^1 \oplus \ker \delta_{\omega}^*`.
* {forward}`TauCeti.SeibergWitten.finiteDimensional_ker_complexDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.finiteDimensional_ker_complexDeformationFormalAdjoint`:
  $`\ker \delta_{\omega}` and $`\ker \delta_{\omega}^*` are finite-dimensional.
* {forward}`TauCeti.SeibergWitten.mk_zero_mem_ker_complexDeformationFormalAdjoint`: if $`\omega` is
  closed, $`(g, 0) \in \ker \delta_{\omega}^*` for every closed function $`g`.
* {forward (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`,
  in the namespace TauCeti.SeibergWitten: if $`\omega` is closed, the Kähler calibration of the
  complex orientation of $`\delta_{\omega}`, read in the complement $`\ker \delta_{\omega}^*`.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

open Bundle LinearMap Module Real exteriorPower
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
  (hJo : J.IsCompatibleOrientation o)

/-! ### The homotopy $`\delta_t` -/

/-- *Green's formula for $`\delta_t`*: $`\delta_t^* = (1 - t) \delta_0^* + t \delta_{\omega}^*` is a
formal adjoint of $`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}` for the Gram inner products of
forms, on a closed oriented Riemannian four-manifold. -/
theorem isGramFormalAdjoint_deformationHomotopyFormalAdjoint (t : ℝ) :
    IsGramFormalAdjoint (deformationHomotopy o J hJo t)
      (deformationHomotopyFormalAdjoint o J hJo t) :=
  isGramFormalAdjoint_iff.2
    (integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint o J hJo t)

/-- *The kernel of $`\delta_t` is finite-dimensional* on a closed oriented Riemannian four-manifold,
for every {lean}`t`. -/
instance finiteDimensional_ker_deformationHomotopy (t : ℝ) :
    FiniteDimensional ℝ (ker (deformationHomotopy o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t).finiteDimensional_ker

/-- *The Hodge decomposition along the homotopy from $`\delta_0` to $`\delta_{\omega}`.* On a closed
oriented Riemannian four-manifold with a compatible almost complex structure, the range of
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}` and the kernel of its formal adjoint
$`(1 - t) \delta_0^* + t \delta_{\omega}^*` are complementary, for every {lean}`t`. -/
theorem isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint (t : ℝ) :
    IsCompl (range (deformationHomotopy o J hJo t))
      (ker (deformationHomotopyFormalAdjoint o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t
    ).isCompl_range_ker_of_isGramFormalAdjoint
    (isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo t)

/-- *The kernel of the formal adjoint of $`\delta_t` is finite-dimensional* on a closed oriented
Riemannian four-manifold, for every {lean}`t`. -/
instance finiteDimensional_ker_deformationHomotopyFormalAdjoint (t : ℝ) :
    FiniteDimensional ℝ (ker (deformationHomotopyFormalAdjoint o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t
    ).finiteDimensional_ker_of_isGramFormalAdjoint
    (isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo t)

/-! ### Taubes's complex-linear operator $`\delta_{\omega}` -/

/-- *The kernel of $`\delta_{\omega}` is finite-dimensional* on a closed oriented Riemannian
four-manifold with a compatible almost complex structure. -/
instance finiteDimensional_ker_complexDeformationOperator :
    FiniteDimensional ℝ (ker (complexDeformationOperator o J hJo)) := by
  rw [← deformationHomotopy_one]
  exact finiteDimensional_ker_deformationHomotopy o J hJo 1

/-- *The Hodge decomposition for $`\delta_{\omega}`.* On a closed oriented Riemannian four-manifold
with a compatible almost complex structure, the range of Taubes's complex-linear operator
$`\delta_{\omega}` and the kernel of its formal adjoint $`\delta_{\omega}^*` are complementary:
$`\Omega^0 \times \Omega^+ = \delta_{\omega} \Omega^1 \oplus \ker \delta_{\omega}^*`. -/
theorem isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint :
    IsCompl (range (complexDeformationOperator o J hJo))
      (ker (complexDeformationFormalAdjoint o J hJo)) := by
  rw [← deformationHomotopy_one, ← deformationHomotopyFormalAdjoint_one]
  exact isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint o J hJo 1

/-- *The kernel of $`\delta_{\omega}^*` is finite-dimensional* on a closed oriented Riemannian
four-manifold with a compatible almost complex structure. -/
instance finiteDimensional_ker_complexDeformationFormalAdjoint :
    FiniteDimensional ℝ (ker (complexDeformationFormalAdjoint o J hJo)) := by
  rw [← deformationHomotopyFormalAdjoint_one]
  exact finiteDimensional_ker_deformationHomotopyFormalAdjoint o J hJo 1

/-! ### The complex orientation of $`\delta_{\omega}` read in $`\ker \delta_{\omega}^*` -/

/-- *Closed functions lie in $`\ker \delta_{\omega}^*` when $`\omega` is closed.* On a closed
oriented Riemannian four-manifold with a compatible almost complex structure whose Kähler form
$`\omega` is closed, $`(g, 0)` lies in the kernel of $`\delta_{\omega}^*` for every closed function
{lean}`g`, such as $`g = 1`. -/
theorem mk_zero_mem_ker_complexDeformationFormalAdjoint
    (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed)
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hg : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 g = 0) :
    ((g, 0) : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 ×
      SmoothForm.selfDualForms (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) o) ∈
      ker (complexDeformationFormalAdjoint o J hJo) := by
  -- `J′(g, 0) = (0, η)` for the self-dual form `η = (√2 / 2) ω ∧ g`.
  obtain ⟨η, hη⟩ : ∃ η : SmoothForm.selfDualForms (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) o,
      (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
        (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g :=
    ⟨(deformationTargetComplexStructure o J hJo (g, 0)).2, by simp⟩
  -- `η` is closed, since `ω ∧ g` is the wedge of closed forms.
  have hdη :
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 2 (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) = 0 := by
    rw [hη, map_smul, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (SmoothForm.wedge_mem_closedForms hω.mem_closedForms
        ((mem_closedForms_iff_mextDerivₗ_eq_zero _ g).2 hg)), smul_zero]
  -- `δ₀*` annihilates `(g, 0)` and `(0, η)`, as `g` and `η` are closed.
  rw [mem_ker, complexDeformationFormalAdjoint_apply,
    (asdDeformationFormalAdjoint_eq_zero_iff o _).2 ⟨hg, by simp⟩,
    deformationTargetComplexStructure_mk_zero_eq o J hJo hη,
    (asdDeformationFormalAdjoint_eq_zero_iff o _).2 ⟨map_zero _, hdη⟩, map_zero, sub_zero,
    smul_zero]

/-- *The Kähler calibration of the complex orientation of $`\delta_{\omega}`, read in
$`\ker \delta_{\omega}^*`.* On a closed oriented Riemannian four-manifold with a compatible almost
complex structure whose Kähler form $`\omega` is closed, take the complement
$`C = \ker \delta_{\omega}^*` of the range of $`\delta_{\omega}` given by the Hodge decomposition.
Let the kernel of $`\delta_{\omega}` have dimension $`2 k` and $`\ker \delta_{\omega}^*` dimension
$`2 c + 2`, and let {lean}`g` be a closed function, so that $`(g, 0) \in \ker \delta_{\omega}^*`;
put $`\eta = (\sqrt{2} / 2) g \omega`. For a family {lean}`a` of {lean}`k` vectors of the kernel
whose complex frame $`(a_0, J_1 a_0, \ldots)` is linearly independent, a family {lean}`u` of
{lean}`c` vectors of $`\ker \delta_{\omega}^*`, and a functional {lean}`φ` positive on
$`(g, 0) \land (0, \eta) \land u_0 \land J' u_0 \land \cdots`, the element
$`(a_0 \land J_1 a_0 \land \cdots) \otimes \varphi` of the determinant line lies in the complex
orientation of $`\delta_{\omega}`. This is
{name}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul` with its
complement hypotheses discharged. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul
    (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed) {k c : ℕ}
    (hK : finrank ℝ (ker (complexDeformationOperator o J hJo)) = 2 * k)
    (hCc : finrank ℝ (ker (complexDeformationFormalAdjoint o J hJo)) = 2 * c + 2)
    {a : Fin k → ker (complexDeformationOperator o J hJo)}
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a))
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hg : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 g = 0)
    {η : SmoothForm.selfDualForms (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) o}
    (hη : (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g)
    {u : Fin c → ker (complexDeformationFormalAdjoint o J hJo)}
    {φ : Dual ℝ (detLine ℝ (ker (complexDeformationFormalAdjoint o J hJo)))}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons ⟨(g, 0), mk_zero_mem_ker_complexDeformationFormalAdjoint
        o J hJo hω hg⟩ (Fin.cons ⟨(0, η), zero_mk_mem_of_mk_zero_mem o J hJo
          (fun _ hp ↦
            (isComplexLinearMap_complexDeformationFormalAdjoint o J
              hJo).apply_apply_eq_zero_of_apply_eq_zero hp)
          (mk_zero_mem_ker_complexDeformationFormalAdjoint o J hJo hω hg) hη⟩
        (((deformationTargetComplexStructure o J hJo).restrict _
          (fun _ hp ↦
            (isComplexLinearMap_complexDeformationFormalAdjoint o J
              hJo).apply_apply_eq_zero_of_apply_eq_zero hp)).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → ker (complexDeformationFormalAdjoint o J hJo)) ∘
            Fin.cast hCc))) :
    (isComplexLinearMap_complexDeformationOperator o J hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl
          (isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint
            o J hJo)).symm
        (ιMulti ℝ _ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
          (isComplexLinearMap_complexDeformationOperator o J hJo
            ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame a ∘ Fin.cast hK) ⊗ₜ
              φ)) :=
  isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul o J hJo
    (isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint o J hJo)
    (fun _ hp ↦ (isComplexLinearMap_complexDeformationFormalAdjoint o J hJo
      ).apply_apply_eq_zero_of_apply_eq_zero hp)
    hK hCc ha (mk_zero_mem_ker_complexDeformationFormalAdjoint o J hJo hω hg) hη hφ

end TauCeti.SeibergWitten
