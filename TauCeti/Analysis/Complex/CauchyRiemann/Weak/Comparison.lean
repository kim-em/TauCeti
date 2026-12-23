/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Floer
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.CauchyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak Cauchy–Riemann equation: comparisons

This file compares the planar weak equation {name}`TauCeti.IsWeakCauchyRiemannOn` of
{module}`TauCeti.Analysis.Complex.CauchyRiemann.Weak` with three existing notions.

* {forward}`TauCeti.isWeakCauchyRiemannOn_iff_isPseudoholomorphicOn`: for a smooth almost complex
  structure $`J` on a finite-dimensional real normed space $`V`, the standard structure $`i` on the
  domain $`\mathbb{C}`, and $`u` of class $`C^1` on an open set, the homogeneous weak equation with
  the field $`J(u)` is Tau Ceti's {name}`TauCeti.IsPseudoholomorphicOn`. Testing on $`\partial_s`
  suffices because the two coordinate vectors are related by $`i`;
  {name}`LinearMap.forall_apply_I_mul_eq_iff` is the linear algebra.
* {forward}`TauCeti.IsWeakCauchyRiemannOn.hasWeakConjWirtingerDerivOn`: for the constant structure
  $`i` on a complex space, a weak solution has weak conjugate Wirtinger derivative $`\eta(z, u)/2`;
  in particular the homogeneous equation is $`\bar\partial u = 0` weakly. Conversely
  ({forward}`TauCeti.isWeakCauchyRiemannOn_I_smul_id_iff`), on an open set a continuous
  $`W^{1,p}_{\mathrm{loc}}` map with this weak conjugate Wirtinger derivative is a weak solution, so
  for the constant structure the weak equation is exactly $`\bar\partial u = \eta(z, u)/2` weakly
  ({forward}`TauCeti.isWeakCauchyRiemannOn_I_smul_id_zero_iff` for $`\eta = 0`). In particular a
  holomorphic map on an open set is a weak solution of the homogeneous equation with every exponent
  ({forward}`DifferentiableOn.isWeakCauchyRiemannOn`).
* {forward}`TauCeti.isWeakCauchyRiemannOn_floer_iff`: Floer's equation
  $`\partial_s u + J(u)(\partial_t u - X(u)) = 0` is the inhomogeneous equation whose term is twice
  the value on $`\partial_s` of the normalized Floer forcing term
  {name}`TauCeti.InhomogeneousTerm.floer`, namely $`J X`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Sections 2.1 and 8.1.
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ENNReal} {Ω : Opens ℂ}
  {u : ℂ → V}

section Pseudoholomorphic

variable [FiniteDimensional ℝ V]

/-- *Comparison with {name}`IsPseudoholomorphicOn`.* For a smooth almost complex structure {lean}`J`
on a finite-dimensional space {lean}`V`, the standard structure on $`\mathbb{C}`, and {lean}`u` of
class $`C^1` on an open set {lean}`Ω`, the homogeneous weak equation for the field $`J(u)`, for any
exponent, is pseudoholomorphy of {lean}`u` on {lean}`Ω`. -/
theorem isWeakCauchyRiemannOn_iff_isPseudoholomorphicOn
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, V) V) (hu : ContDiffOn ℝ 1 u Ω) :
    IsWeakCauchyRiemannOn p Ω (fun _ x => J.toEndomorphism x) (fun _ _ => 0) u ↔
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u Ω := by
  rw [isWeakCauchyRiemannOn_iff_of_contDiffOn hu
    (J.contDiff_toEndomorphism.continuous.comp_continuousOn hu.continuousOn) continuousOn_const,
    isPseudoholomorphicOn_iff]
  refine forall₂_congr fun z hz => ?_
  have hdiff : DifferentiableAt ℝ u z :=
    (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hz)
  have hnhds : (Ω : Set ℂ) ∈ nhds z := Ω.isOpen.mem_nhds hz
  have hj : ∀ w : ℂ, (AlmostComplexStructure.ofComplexModule ℂ).constSmooth z w = I * w :=
    fun w => (AlmostComplexStructure.constSmooth_apply _ z w).trans
      (by rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul])
  refine (LinearMap.forall_apply_I_mul_eq_iff (fderiv ℝ u z : ℂ →ₗ[ℝ] V)
    (A := (J.toEndomorphism (u z) : V →L[ℝ] V).toLinearMap) (J.apply_apply (u z))).symm.trans ?_
  constructor
  · intro h
    refine IsPseudoholomorphicAt.isPseudoholomorphicWithinAt
      ((isPseudoholomorphicAt_iff_isJHolomorphicAt _ _ _ _).2
        ((isJHolomorphicAt_iff _ _ _ _).2 ⟨fderiv ℝ u z, hdiff.hasFDerivAt, ?_⟩))
    exact (SmoothAlmostComplexStructure.isComplexLinearMap_almostComplexStructureAt_model_iff
      _ _ _ _ _).2 fun w => (congrArg (fderiv ℝ u z) (hj w)).trans (h w)
  · intro h
    obtain ⟨f', hf', hlin⟩ := (isJHolomorphicAt_iff _ _ _ _).1
      ((isPseudoholomorphicAt_iff_isJHolomorphicAt _ _ _ _).1
        (h.isPseudoholomorphicAt_of_mem_nhds hnhds))
    rw [hf'.fderiv]
    intro w
    exact (congrArg f' (hj w)).symm.trans
      ((SmoothAlmostComplexStructure.isComplexLinearMap_almostComplexStructureAt_model_iff
        _ _ _ _ _).1 hlin w)

end Pseudoholomorphic

section Wirtinger

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {η : ℂ → F → F} {w : ℂ → F}

/-- *The constant structure $`i`.* For multiplication by $`i` on a complex space, a weak solution
of the equation with inhomogeneous term {lean}`η` has weak conjugate Wirtinger derivative
$`\eta(z, w(z))/2`, the normalization $`\bar\partial = (\partial_s + i \partial_t)/2`. -/
theorem IsWeakCauchyRiemannOn.hasWeakConjWirtingerDerivOn
    (h : IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ F) η w) :
    HasWeakConjWirtingerDerivOn volume Ω w (fun z => (2 : ℂ)⁻¹ • η z (w z)) := by
  obtain ⟨-, -, D, hD, -, hae⟩ := isWeakCauchyRiemannOn_iff_of_isOpen.1 h
  refine hD.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
  filter_upwards [hae] with z hz
  rw [← hz]
  simp

/-- For the constant structure $`i`, the homogeneous weak equation gives $`\bar\partial w = 0`
weakly. -/
theorem IsWeakCauchyRiemannOn.hasWeakConjWirtingerDerivOn_zero
    (h : IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ F) (fun _ _ => 0) w) :
    HasWeakConjWirtingerDerivOn volume Ω w 0 := by
  have h' := h.hasWeakConjWirtingerDerivOn
  simp only [smul_zero] at h'
  exact h'

/-- *The constant structure $`i`, characterized.* For multiplication by $`i` on a complex space and
an open set {lean}`Ω`, a map is a weak solution with inhomogeneous term {lean}`η` exactly when it is
continuous, of class $`W^{1,p}_{\mathrm{loc}}` on {lean}`Ω`, and has weak conjugate Wirtinger
derivative $`\eta(z, w(z))/2`. The converse direction uses that a weak Fréchet derivative determines
the weak conjugate Wirtinger derivative, which is unique almost everywhere. -/
theorem isWeakCauchyRiemannOn_I_smul_id_iff :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ F) η w ↔
      ContinuousOn w Ω ∧ MemWkpLoc p Ω 1 w ∧
        HasWeakConjWirtingerDerivOn volume Ω w (fun z => (2 : ℂ)⁻¹ • η z (w z)) := by
  refine ⟨fun h => ⟨h.continuousOn, h.memWkpLoc_one, h.hasWeakConjWirtingerDerivOn⟩, ?_⟩
  rintro ⟨hc, hW, hη⟩
  obtain ⟨hw, D, hD, hDp⟩ := memWkpLoc_succ_iff_of_isOpen.1 hW
  refine isWeakCauchyRiemannOn_iff_of_isOpen.2
    ⟨hc, hw, D, hD, memWkpLoc_zero_iff.1 hDp, ?_⟩
  filter_upwards [hD.hasWeakConjWirtingerDerivOn.ae_eq hη] with z hz
  have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  simpa using smul_right_injective F h2 hz

/-- *$`\bar\partial w = 0` weakly.* For multiplication by $`i` on a complex space and an open set
{lean}`Ω`, the homogeneous weak equation says exactly that {lean}`w` is continuous, of class
$`W^{1,p}_{\mathrm{loc}}` on {lean}`Ω`, and satisfies $`\bar\partial w = 0` weakly. -/
theorem isWeakCauchyRiemannOn_I_smul_id_zero_iff :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ F) (fun _ _ => 0) w ↔
      ContinuousOn w Ω ∧ MemWkpLoc p Ω 1 w ∧ HasWeakConjWirtingerDerivOn volume Ω w 0 := by
  rw [isWeakCauchyRiemannOn_I_smul_id_iff]
  simp only [smul_zero]
  rfl

/-- *Holomorphic maps are weak solutions.* A holomorphic map on an open set {lean}`Ω`, with values
in a complete complex normed space, solves the homogeneous weak equation for the structure $`J = i`
with every exponent: it is $`C^1`, hence $`W^{1,p}_{\mathrm{loc}}`, and satisfies
$`\bar\partial w = 0`, so {name}`TauCeti.isWeakCauchyRiemannOn_I_smul_id_zero_iff` applies. -/
theorem _root_.DifferentiableOn.isWeakCauchyRiemannOn [CompleteSpace F]
    (hw : DifferentiableOn ℂ w Ω) :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ F) (fun _ _ => 0) w :=
  isWeakCauchyRiemannOn_I_smul_id_zero_iff.2 ⟨hw.continuousOn,
    ((hw.contDiffOn (n := 1) Ω.isOpen).restrict_scalars ℝ).memWkpLoc subset_rfl,
    hw.hasWeakConjWirtingerDerivOn_zero⟩

end Wirtinger

section Floer

variable {n : ℕ∞}
  (J : ContMDiffAlmostComplexStructureFamily 𝓘(ℝ, V) V 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n)
  (X : (ℝ × ℝ) × V → V) (hX : ContDiff ℝ n X)

/-- *Floer's equation.* With the planar field of a domain-dependent structure {lean}`J` on the strip
coordinates $`(s, t)`, the inhomogeneous equation whose term is twice the value on $`\partial_s` of
the normalized Floer forcing term is Floer's equation
$`\partial_s u + J(u)(\partial_t u - X(u)) = 0`. The term is $`2 \cdot \tfrac{1}{2} J X = J X`. -/
theorem isWeakCauchyRiemannOn_floer_iff :
    IsWeakCauchyRiemannOn p Ω
        (fun z x => show V →L[ℝ] V from J.toEndomorphism ((z.re, z.im), x))
        (fun z x => (2 : ℝ) • (InhomogeneousTerm.floer J X hX).val.tangentHom
          ((z.re, z.im), x) (1, 0)) u ↔
      ContinuousOn u Ω ∧ MemLpLoc p Ω u ∧ ∃ D : ℂ → ℂ →L[ℝ] V,
        HasWeakFDerivOn volume Ω u D ∧ MemLpLoc p Ω D ∧
          ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), D z 1 +
            (show V →L[ℝ] V from J.toEndomorphism ((z.re, z.im), u z))
              (D z I - X ((z.re, z.im), u z)) = 0 := by
  refine isWeakCauchyRiemannOn_iff_of_isOpen.trans ?_
  refine and_congr_right' (and_congr_right' (exists_congr fun D =>
    and_congr_right' (and_congr_right' (Filter.eventually_congr
      (Filter.Eventually.of_forall fun z => ?_)))))
  have key : ∀ (A : V →L[ℝ] V) (a b x : V),
      a + A b = (2 : ℝ) • (2⁻¹ : ℝ) • A x ↔ a + A (b - x) = 0 := fun A a b x => by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, map_sub, ← add_sub_assoc, sub_eq_zero]
  rw [InhomogeneousTerm.floer_apply_real]
  exact key _ _ _ _

end Floer

end TauCeti
