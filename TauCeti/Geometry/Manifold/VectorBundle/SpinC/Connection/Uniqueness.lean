/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Clifford
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of the $`\operatorname{Spin}^c` connection form

Let $`E \to B` be a smooth Riemannian vector bundle of rank $`n`, with orthonormal frame bundle
$`\operatorname{Fr}(E)`, and let $`s` be a smooth $`\operatorname{Spin}^c` structure on $`E`: a
principal $`\operatorname{Spin}^c(n)`-bundle $`P` with a smooth frame map
$`f : P \to \operatorname{Fr}(E)`, equivariant along the rotation part
$`\pi : \operatorname{Spin}^c(n) \to O(n)`, and with determinant circle bundle
$`Q = P \times_{\det} U(1)` and canonical map $`\iota : p \mapsto [p, 1]` from $`P` to $`Q`. A
connection form $`A` on $`\operatorname{Fr}(E)`, such as the Levi-Civita connection form, and a
connection form $`A'` on $`Q`, a unitary connection on the determinant line, give the
$`\operatorname{Spin}^c` connection form $`\omega` on $`P`
({name}`TauCeti.SpinCStructure.connectionForm`). It is compatible with both: its rotation part is
$`f^* A = d\pi \circ \omega`
({name}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`), and
its determinant part is $`\iota^* A' = d\det \circ \omega`
({name}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm`).

This file proves that these two compatibilities characterize $`\omega` among all
$`\mathfrak{spin}^c(n)`-valued one-forms on $`P`
({forward}`TauCeti.SpinCStructure.eq_connectionForm_iff`). The differentials $`d\pi` and $`d\det` at
the identity are the two components of the isomorphism
$`\mathfrak{spin}^c(n) \simeq \mathfrak{o}(n) \times \mathfrak{u}(1)` induced by
$`[s, z] \mapsto (\pi(s), z^2)`
({name}`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp`,
{name}`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det`), so a one-form is determined by its
rotation and determinant parts, and $`\omega` is the lift of $`A` and $`A'` determined by its
components ({name}`TauCeti.PrincipalBundle.FiberProd.eq_liftForm_iff`). So the
$`\operatorname{Spin}^c` connection compatible with a given frame connection and a given unitary
connection on the determinant line is unique, and every connection that it induces on an associated
bundle, such as the spinor bundles, is determined by these two connections.

## Main results

* {forward}`TauCeti.SpinCStructure.eq_connectionForm_iff`: a one-form on $`P` is the
  $`\operatorname{Spin}^c` connection form of $`A` and $`A'` exactly when its rotation part is
  $`f^* A` and its determinant part is $`\iota^* A'`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- *Uniqueness of the $`\operatorname{Spin}^c` connection form.* A $`\mathfrak{spin}^c(n)`-valued
one-form {lean}`C` on the principal bundle of {lean}`s` is the $`\operatorname{Spin}^c` connection
form $`\omega` of {lean}`A` and {lean}`A'` exactly when it is compatible with both: its rotation
part, read through the differential $`d\pi` of the rotation part
$`\pi : \operatorname{Spin}^c(n) \to O(n)`, is the pullback of {lean}`A` along the frame map $`f`,
and its determinant part, read through the differential $`d\det` of the determinant character, is
the pullback of {lean}`A'` along the canonical map $`\iota : p \mapsto [p, 1]` to the determinant
circle bundle:

$`C = \omega \iff f^* A = d\pi \circ C \land \iota^* A' = d\det \circ C`. -/
theorem eq_connectionForm_iff
    {C : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) s.P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1} :
    C = s.connectionForm hs A A' ↔
      SmoothForm.mpullback _ hs A =
          SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
            (G := OrthogonalLieAlgebra(n)) (rot(n).groupLieAlgebraMap IC(n) IO(n)) C ∧
        SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
            A' =
          SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
            (G := EuclideanSpace ℝ (Fin 1))
            ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1)) C := by
  constructor
  · rintro rfl
    exact ⟨s.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm hs A A',
      s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm hs A A'⟩
  · rintro ⟨h₁, h₂⟩
    have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
    -- `C` and `ω` have the same rotation and determinant parts, which are the two components of
    -- `e : spinᶜ(n) ≃ o(n) × u(1)`.
    have h₁' := (h₁.symm.trans (s.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm
      hs A A')).trans (congrArg (fun L ↦ SmoothForm.mapCoeff L (s.connectionForm hs A A'))
        (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp n hQ))
    have h₂' := (h₂.symm.trans (s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm
      hs A A')).trans (congrArg (fun L ↦ SmoothForm.mapCoeff L (s.connectionForm hs A A'))
        (groupLieAlgebraMap_det n hQ))
    -- `ω` is the lift of `A` and `A'`, which its components under `e` determine.
    have hω := s.connectionForm_eq_liftForm hs A A'
    refine ((FiberProd.eq_liftForm_iff hf _ A A').2 ⟨?_, ?_⟩).trans hω.symm
    · refine ((congrArg (fun L ↦ SmoothForm.mapCoeff L C)
        (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp n hQ)).symm.trans
          h₁').trans ?_
      rw [hω]
      exact FiberProd.mapCoeff_fst_comp_liftForm hf _ A A'
    · refine ((congrArg (fun L ↦ SmoothForm.mapCoeff L C) (groupLieAlgebraMap_det n hQ)).symm.trans
        h₂').trans ?_
      rw [hω]
      exact FiberProd.mapCoeff_snd_comp_liftForm hf _ A A'

end TauCeti.SpinCStructure
