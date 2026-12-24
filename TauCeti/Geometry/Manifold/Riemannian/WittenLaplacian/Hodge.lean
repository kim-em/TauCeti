/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Regularity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge theorem for the Witten Laplacian

Let $`M` be a compact oriented Riemannian manifold without boundary, of dimension $`m`, let $`f` be
a smooth function on $`M` and $`t` a real parameter. Witten's deformation
$`d_t = e^{-t f} d e^{t f}` of the exterior derivative ({name}`TauCeti.wittenExtDerivₗ`), its formal
adjoint $`d_t^*` ({name}`TauCeti.wittenCodifferential`) and the Witten Laplacian
$`\Delta_t = d_t^* d_t + d_t d_t^*` ({name}`TauCeti.wittenLaplacian`) play the roles of $`d`, $`d^*`
and the Hodge Laplacian. This file proves the Hodge theorem for them: the *Witten-harmonic*
$`k`-forms, the smooth forms with $`\Delta_t \alpha = 0` ({forward}`TauCeti.wittenHarmonicForms`),
represent the de Rham cohomology, in every degree $`k \le m` and for every $`t`. A Witten-harmonic
form $`\alpha` is $`d_t`-closed, so $`e^{t f} \alpha` is closed, and
$`\alpha \mapsto [e^{t f} \alpha]` is a linear isomorphism onto the de Rham cohomology
({forward}`TauCeti.wittenHarmonicFormsEquivDeRhamCohomology`). In particular the space of
Witten-harmonic $`k`-forms has dimension the $`k`-th Betti number, whatever $`f` and $`t`
({forward}`TauCeti.finrank_wittenHarmonicForms`).

This is the half of Witten's analytic proof of the Morse inequalities that does not depend on
$`t`: the multiplicity of the eigenvalue $`0` of $`\Delta_t` is the Betti number, and the low-lying
spectrum of $`\Delta_t` is counted by the critical points of $`f` as $`t \to \infty`.

The proof follows the Hodge theorem for the Hodge Laplacian
({name}`TauCeti.harmonicFormsEquivDeRhamCohomology`):

* *Injectivity.* A Witten-harmonic form $`\alpha` satisfies $`d_t \alpha = 0` and
  $`d_t^* \alpha = 0` ({forward}`TauCeti.mem_wittenHarmonicForms_add_one_iff`). If $`e^{t f} \alpha`
  is exact then $`\alpha = d_t g`
  ({name}`TauCeti.exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms`), and
  $`\int_M |\alpha|^2 \operatorname{vol} = \int_M \langle g, d_t^* \alpha \rangle \operatorname{vol} = 0`,
  so $`\alpha = 0`.
* *The Poisson equation.* For a smooth form $`\alpha` there are a Witten-harmonic form $`h` and a
  smooth form $`\beta` with $`\Delta_t \beta = \alpha - h`
  ({forward}`TauCeti.exists_mem_wittenHarmonicForms_wittenLaplacian_eq_sub`). Indeed the
  self-adjoint Witten Laplacian on $`L^2` forms has compact resolvent
  ({name}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`), hence closed range, so the $`L^2`
  class of $`\alpha` is the sum of an element of its kernel and an element of its range. The former
  is an eigenform with eigenvalue $`0`, hence a smooth Witten-harmonic form
  ({name}`TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`), and the latter is
  $`\Delta_t` of an element of the domain, which is smooth by elliptic regularity
  ({name}`TauCeti.L2Form.mem_range_toL2Form_iff_wittenLaplacian`).
* *Surjectivity.* If $`\varphi` is closed then $`\alpha = e^{-t f} \varphi` is $`d_t`-closed, so in
  $`\Delta_t \beta = \alpha - h` the summand $`d_t^* d_t \beta` is both $`d_t`-closed and in the
  image of $`d_t^*`, hence zero ({forward}`TauCeti.expSMulEquiv_wittenLaplacian_mem_exactForms`).
  Thus $`\alpha - h = d_t(d_t^* \beta)`, and $`e^{t f} h` represents the class of $`\varphi`.

## Main definitions

* {forward}`TauCeti.wittenHarmonicForms`: the Witten-harmonic $`k`-forms, the kernel of $`\Delta_t`.
* {forward}`TauCeti.wittenHarmonicForms.toDeRhamCohomology`: the map
  $`\alpha \mapsto [e^{t f} \alpha]` to de Rham cohomology.
* {forward}`TauCeti.wittenHarmonicFormsEquivDeRhamCohomology`: the Witten–Hodge isomorphism.

## Main results

* {forward}`TauCeti.mem_wittenHarmonicForms_zero_iff`,
  {forward}`TauCeti.mem_wittenHarmonicForms_add_one_iff`: on a closed manifold a form is
  Witten-harmonic exactly when it is annihilated by $`d_t` and, in positive degree, by $`d_t^*`.
* {forward}`TauCeti.wittenHarmonicForms_zero`: at $`t = 0` the Witten-harmonic forms are the
  harmonic forms.
* {forward}`TauCeti.exists_mem_wittenHarmonicForms_wittenLaplacian_eq_sub`: the Poisson equation for
  $`\Delta_t`.
* {forward}`TauCeti.wittenHarmonicForms.toDeRhamCohomology_bijective`: the Hodge theorem for
  $`\Delta_t`.
* {forward}`TauCeti.finrank_wittenHarmonicForms`,
  {forward}`TauCeti.finiteDimensional_wittenHarmonicForms`: the Witten-harmonic $`k`-forms have
  dimension the $`k`-th Betti number.
* {forward}`TauCeti.L2Form.ker_wittenLaplacian_eq_map_wittenHarmonicForms`: the kernel of the
  self-adjoint Witten Laplacian on $`L^2` forms consists of the classes of the Witten-harmonic
  forms.
* {forward}`TauCeti.L2Form.finrank_ker_wittenLaplacian`: so this kernel has dimension the $`k`-th
  Betti number.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2 (the zero modes of $`\Delta_t` and the Betti numbers).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.8–6.11 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

/-! ### Witten-harmonic forms -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)

/-- The *Witten-harmonic* {lean}`k`-forms on an oriented Riemannian manifold of dimension
$`m = k + l`: the kernel of the Witten Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*` of the smooth
function {lean}`f` and the parameter {lean}`t`. On a closed manifold they represent the de Rham
cohomology ({forward}`TauCeti.wittenHarmonicFormsEquivDeRhamCohomology`). -/
def wittenHarmonicForms (hkl : k + l = m) : Submodule ℝ (SmoothForm I M ℝ k) :=
  LinearMap.ker (wittenLaplacian o f t hkl)

/-- A form is Witten-harmonic precisely when its Witten Laplacian vanishes. -/
@[simp]
theorem mem_wittenHarmonicForms (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    α ∈ wittenHarmonicForms o f t hkl ↔ wittenLaplacian o f t hkl α = 0 :=
  LinearMap.mem_ker

/-- The Witten-harmonic forms do not depend on the orientation. -/
@[simp]
theorem wittenHarmonicForms_neg_orientation (hkl : k + l = m) :
    wittenHarmonicForms (-o) f t hkl = wittenHarmonicForms o f t hkl := by
  ext α
  simp

/-- At $`t = 0` the Witten-harmonic forms are the harmonic forms. -/
@[simp]
theorem wittenHarmonicForms_zero (hkl : k + l = m) :
    wittenHarmonicForms o f 0 hkl = harmonicForms o hkl := by
  ext α
  simp

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- *Witten-harmonic functions* on a closed manifold are the functions annihilated by $`d_t`. -/
theorem mem_wittenHarmonicForms_zero_iff (hl : 0 + l = m) (g : SmoothForm I M ℝ 0) :
    g ∈ wittenHarmonicForms o f t hl ↔ wittenExtDerivₗ f t 0 g = 0 := by
  rw [mem_wittenHarmonicForms, wittenLaplacian_eq_zero_iff_wittenExtDerivₗ_eq_zero o f t hl
    (by simp [compactlySupportedForms_eq_top])]

/-- *Witten-harmonic forms of positive degree* on a closed manifold are the forms annihilated by
both $`d_t` and $`d_t^*`. -/
theorem mem_wittenHarmonicForms_add_one_iff (hkl : k + 1 + l = m)
    (α : SmoothForm I M ℝ (k + 1)) :
    α ∈ wittenHarmonicForms o f t hkl ↔
      wittenExtDerivₗ f t (k + 1) α = 0 ∧ wittenCodifferential o f t hkl α = 0 := by
  rw [mem_wittenHarmonicForms, wittenLaplacian_eq_zero_iff o f t hkl
    (by simp [compactlySupportedForms_eq_top])]

/-- On a closed manifold, Witten-harmonic forms are annihilated by $`d_t`. -/
theorem wittenExtDerivₗ_eq_zero_of_mem_wittenHarmonicForms (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ wittenHarmonicForms o f t hkl) :
    wittenExtDerivₗ f t k α = 0 := by
  rcases k with _ | k
  · exact (mem_wittenHarmonicForms_zero_iff o f t hkl α).1 hα
  · exact ((mem_wittenHarmonicForms_add_one_iff o f t hkl α).1 hα).1

/-- On a closed manifold, Witten-harmonic forms of positive degree are annihilated by $`d_t^*`. -/
theorem wittenCodifferential_eq_zero_of_mem_wittenHarmonicForms (hkl : k + 1 + l = m)
    {α : SmoothForm I M ℝ (k + 1)} (hα : α ∈ wittenHarmonicForms o f t hkl) :
    wittenCodifferential o f t hkl α = 0 :=
  ((mem_wittenHarmonicForms_add_one_iff o f t hkl α).1 hα).2

/-- *A $`d_t`-closed form in the image of $`d_t^*` vanishes*: on a closed manifold, if
$`d_t(d_t^* \beta) = 0` then $`d_t^* \beta = 0`, since
$`\int_M |d_t^* \beta|^2 \operatorname{vol} = \int_M \langle d_t d_t^* \beta, \beta \rangle \operatorname{vol}`.
-/
theorem wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero
    (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)}
    (hβ : wittenExtDerivₗ f t k (wittenCodifferential o f t hkl β) = 0) :
    wittenCodifferential o f t hkl β = 0 := by
  have : NeZero m := ⟨by omega⟩
  refine (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
    (show k + (l + 1) = m by omega) (by simp [compactlySupportedForms_eq_top])).1 ?_
  rw [← integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t hkl _ β
    (.inl (by simp [compactlySupportedForms_eq_top])), hβ]
  exact SmoothForm.integralTopForm_inner_zero_left o β

/-- *A $`d_t^*`-closed form in the image of $`d_t` vanishes*: on a closed manifold, if
$`d_t^*(d_t g) = 0` then $`d_t g = 0`, since
$`\int_M |d_t g|^2 \operatorname{vol} = \int_M \langle g, d_t^* d_t g \rangle \operatorname{vol}`.
-/
theorem wittenExtDerivₗ_eq_zero_of_wittenCodifferential_wittenExtDerivₗ_eq_zero
    (hkl : k + 1 + l = m) {g : SmoothForm I M ℝ k}
    (hg : wittenCodifferential o f t hkl (wittenExtDerivₗ f t k g) = 0) :
    wittenExtDerivₗ f t k g = 0 := by
  have : NeZero m := ⟨by omega⟩
  refine (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    (by simp [compactlySupportedForms_eq_top])).1 ?_
  rw [integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t hkl g _
    (.inl (by simp [compactlySupportedForms_eq_top])), hg]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, zero_smul]
  exact integralTopForm_zero o

/-- On a closed manifold, $`e^{t f}` times a Witten-harmonic form is closed. -/
theorem expSMulEquiv_mem_closedForms_of_mem_wittenHarmonicForms (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ wittenHarmonicForms o f t hkl) :
    expSMulEquiv k f t α ∈ closedForms I M k := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, ← expSMulEquiv_wittenExtDerivₗ,
    wittenExtDerivₗ_eq_zero_of_mem_wittenHarmonicForms o f t hkl hα, map_zero]

/-- *A $`d_t`-closed Witten Laplacian is $`d_t`-exact*: on a closed manifold, if
$`d_t(\Delta_t \beta) = 0` then the summand $`d_t^* d_t \beta` of $`\Delta_t \beta` is $`d_t`-closed
and in the image of $`d_t^*`, hence zero, so $`\Delta_t \beta = d_t(d_t^* \beta)` and
$`e^{t f} \Delta_t \beta` is exact. -/
theorem expSMulEquiv_wittenLaplacian_mem_exactForms (hkl : k + l = m) {β : SmoothForm I M ℝ k}
    (hβ : wittenExtDerivₗ f t k (wittenLaplacian o f t hkl β) = 0) :
    expSMulEquiv k f t (wittenLaplacian o f t hkl β) ∈ exactForms I M k := by
  rcases k with _ | k
  · -- In degree `0` there are no exact forms, and `Δ_t β = d_t^* d_t β` vanishes.
    rcases l with _ | l
    · rw [wittenLaplacian_zero_zero, map_zero]
      exact zero_mem _
    have hkl' : 0 + 1 + l = m := by omega
    rw [wittenLaplacian_zero_add_one o f t hkl hkl'] at hβ ⊢
    rw [wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero o f t hkl' hβ,
      map_zero]
    exact zero_mem _
  refine (exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t _).1 ?_
  rcases l with _ | l
  · -- In the top degree, `Δ_t β = d_t d_t^* β`.
    exact ⟨_, (wittenLaplacian_add_one_zero o f t hkl β).symm⟩
  -- In between, `d_t Δ_t β = d_t d_t^* d_t β`, so the summand `d_t^* d_t β` vanishes.
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [wittenLaplacian_add_one_add_one o f t hkl hkl'] at hβ ⊢
  have hdd := LinearMap.congr_fun (wittenExtDerivₗ_comp_wittenExtDerivₗ f t k)
    (wittenCodifferential o f t hkl β)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
  rw [map_add, hdd, add_zero] at hβ
  rw [wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero o f t hkl' hβ,
    zero_add]
  exact ⟨_, rfl⟩

/-- The de Rham class of $`e^{t f} \alpha` for a Witten-harmonic form $`\alpha` on a closed
manifold. It is a linear isomorphism
({forward}`TauCeti.wittenHarmonicForms.toDeRhamCohomology_bijective`). -/
def wittenHarmonicForms.toDeRhamCohomology (hkl : k + l = m) :
    wittenHarmonicForms o f t hkl →ₗ[ℝ] deRhamCohomology I M k :=
  deRhamCohomology.mk I k ∘ₗ (expSMulEquiv k f t).toLinearMap.restrict
    fun _ ↦ expSMulEquiv_mem_closedForms_of_mem_wittenHarmonicForms o f t hkl

/-- A Witten-harmonic form {lean}`α` is sent to the de Rham class of $`e^{t f} \alpha`. -/
@[simp]
theorem wittenHarmonicForms.toDeRhamCohomology_apply (hkl : k + l = m)
    (α : wittenHarmonicForms o f t hkl) :
    wittenHarmonicForms.toDeRhamCohomology o f t hkl α =
      deRhamCohomology.mk I k ⟨expSMulEquiv k f t α,
        expSMulEquiv_mem_closedForms_of_mem_wittenHarmonicForms o f t hkl α.property⟩ :=
  (rfl)

/-- *Witten-harmonic representatives are unique*: on a closed manifold, a Witten-harmonic form
$`\alpha` for which $`e^{t f} \alpha` is exact vanishes. -/
theorem wittenHarmonicForms.toDeRhamCohomology_injective (hkl : k + l = m) :
    Function.Injective (wittenHarmonicForms.toDeRhamCohomology o f t hkl) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα ↦ ?_
  rw [wittenHarmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_zero_iff] at hα
  rcases k with _ | k
  · rw [exactForms_zero, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hα
    exact Subtype.ext hα
  -- `α = d_t g` is annihilated by `d_t^*`, hence zero.
  obtain ⟨g, hg⟩ := (exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t α.val).2 hα
  have hα' := wittenCodifferential_eq_zero_of_mem_wittenHarmonicForms o f t hkl α.property
  rw [← hg] at hα'
  exact Subtype.ext (hg.symm.trans
    (wittenExtDerivₗ_eq_zero_of_wittenCodifferential_wittenExtDerivₗ_eq_zero o f t hkl hα'))

end Smooth

/-! ### The Poisson equation and the Hodge theorem -/

section Hodge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms in
/-- On a compact oriented Riemannian manifold without boundary, the kernel of the self-adjoint
Witten Laplacian on the space $`L^2\Omega^k(M)` of square-integrable {lean}`k`-forms consists of the
$`L^2` classes of the smooth Witten-harmonic {lean}`k`-forms. -/
theorem L2Form.ker_wittenLaplacian_eq_map_wittenHarmonicForms [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hkl : k + l = m) :
    (L2Form.wittenLaplacian o f t hkl).ker = (wittenHarmonicForms o f t hkl).map
      (toL2Form _ M k ∘ₗ (ofCompactSpace _ M k).toLinearMap) := by
  ext u
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hu
    obtain ⟨h, hh, hΔh⟩ := L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul o f t hkl
      (u := a) (μ := 0) (by rw [zero_smul]; exact LinearMap.mem_ker.1 ha)
    exact ⟨h, by simpa using hΔh, hh⟩
  · rintro ⟨α, hα, rfl⟩
    refine Submodule.mem_map.2
      ⟨⟨toL2Form _ M k (ofCompactSpace _ M k α), toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩,
        LinearMap.mem_ker.2 ?_, rfl⟩
    have hα₀ : compactlySupportedForms.wittenLaplacian o f t hkl (ofCompactSpace _ M k α) = 0 :=
      Subtype.ext (by simpa using hα)
    rw [LinearPMap.toFun_eq_coe, L2Form.wittenLaplacian_toL2Form, hα₀, map_zero]

open compactlySupportedForms in
/-- *The Poisson equation for the Witten Laplacian.* On a compact oriented Riemannian manifold
without boundary, every smooth {lean}`k`-form {lean}`α` is the sum of a Witten-harmonic form $`h`
and of $`\Delta_t \beta` for a smooth form $`\beta`. -/
theorem exists_mem_wittenHarmonicForms_wittenLaplacian_eq_sub (hkl : k + l = m)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    ∃ h ∈ wittenHarmonicForms o f t hkl, ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      wittenLaplacian o f t hkl β = α - h := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  set A := L2Form.wittenLaplacian o f t hkl
  have hA : IsSelfAdjoint A := L2Form.isSelfAdjoint_wittenLaplacian o f t hkl
  -- The `L²` class of `α` is an element of the kernel of `Δ_t` plus an element of its range.
  obtain ⟨a, ha, b, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1
    (((hA.isCompl_ker_range
      (L2Form.hasCompactResolvent_wittenLaplacian o f t hkl).isClosed_range).sup_eq_top).symm ▸
        Submodule.mem_top (x := toL2Form _ M k (ofCompactSpace _ M k α)))
  -- The kernel part is the class of a smooth Witten-harmonic form.
  obtain ⟨h, hh, rfl⟩ := (L2Form.ker_wittenLaplacian_eq_map_wittenHarmonicForms o f t hkl).le ha
  -- The range part is `Δ_t v` with `Δ_t v` the class of the smooth form `α - h`, so `v` is smooth.
  have hv : A v = toL2Form _ M k (ofCompactSpace _ M k (α - h)) := by
    rw [toL2Form_ofCompactSpace_sub, ← hab, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearPMap.toFun_eq_coe, add_sub_cancel_left]
  obtain ⟨β, hβ⟩ := (L2Form.mem_range_toL2Form_iff_wittenLaplacian o f t hkl v).2
    (hv ▸ LinearMap.mem_range_self _ _)
  have hβv : (⟨_, hβ ▸ v.property⟩ : A.domain) = v := Subtype.ext hβ
  have hΔβ : toL2Form _ M k (compactlySupportedForms.wittenLaplacian o f t hkl β) =
      toL2Form _ M k (ofCompactSpace _ M k (α - h)) := by
    rw [← L2Form.wittenLaplacian_toL2Form o f t hkl β (hβ ▸ v.property), hβv, hv]
  exact ⟨h, hh, β, by simpa using congrArg Subtype.val (toL2Form_injective hΔβ)⟩

/-- *The Hodge theorem for the Witten Laplacian.* On a compact oriented Riemannian manifold without
boundary, of dimension {lean}`m`, for every smooth function {lean}`f`, every real {lean}`t` and
every degree $`k \le m`, each de Rham class is the class of $`e^{t f} \alpha` for exactly one
Witten-harmonic {lean}`k`-form $`\alpha`. -/
theorem wittenHarmonicForms.toDeRhamCohomology_bijective (hkl : k + l = m) :
    Function.Bijective (wittenHarmonicForms.toDeRhamCohomology o f t hkl) := by
  refine ⟨wittenHarmonicForms.toDeRhamCohomology_injective o f t hkl, fun c ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, CoordinateSpace n) k c
  -- `α = e^{-t f} φ` is annihilated by `d_t`; write `α = h + Δ_t β` with `h` Witten-harmonic.
  set α := expSMulEquiv k f (-t) φ.val with hα_def
  have hφα : expSMulEquiv k f t α = φ.val := by
    rw [hα_def, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]
  have hα : wittenExtDerivₗ f t k α = 0 := by
    refine (expSMulEquiv (k + 1) f t).injective ?_
    rw [expSMulEquiv_wittenExtDerivₗ, hφα, map_zero]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 φ.property
  obtain ⟨h, hh, β, hβ⟩ := exists_mem_wittenHarmonicForms_wittenLaplacian_eq_sub o f t hkl α
  refine ⟨⟨h, hh⟩, ?_⟩
  rw [wittenHarmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff]
  -- `e^{t f} h - φ = -e^{t f} Δ_t β` is exact, since `d_t Δ_t β = d_t α - d_t h = 0`.
  have heq : expSMulEquiv k f t h - φ.val = -expSMulEquiv k f t (wittenLaplacian o f t hkl β) := by
    rw [hβ, map_sub, hφα, neg_sub]
  rw [heq, neg_mem_iff]
  refine expSMulEquiv_wittenLaplacian_mem_exactForms o f t hkl ?_
  rw [hβ, map_sub, hα, wittenExtDerivₗ_eq_zero_of_mem_wittenHarmonicForms o f t hkl hh, sub_zero]

/-- *The Witten–Hodge isomorphism*: on a compact oriented Riemannian manifold without boundary,
$`\alpha \mapsto [e^{t f} \alpha]` is a linear isomorphism from the Witten-harmonic forms onto the
de Rham cohomology. -/
def wittenHarmonicFormsEquivDeRhamCohomology (hkl : k + l = m) :
    wittenHarmonicForms o f t hkl ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k :=
  LinearEquiv.ofBijective _ (wittenHarmonicForms.toDeRhamCohomology_bijective o f t hkl)

/-- The Witten–Hodge isomorphism sends a Witten-harmonic form {lean}`α` to the class of
$`e^{t f} \alpha`. -/
@[simp]
theorem wittenHarmonicFormsEquivDeRhamCohomology_apply (hkl : k + l = m)
    (α : wittenHarmonicForms o f t hkl) :
    wittenHarmonicFormsEquivDeRhamCohomology o f t hkl α =
      wittenHarmonicForms.toDeRhamCohomology o f t hkl α :=
  (rfl)

/-- *The Witten-harmonic forms have dimension the Betti number*: on a compact oriented Riemannian
manifold without boundary, the dimension of the space of Witten-harmonic {lean}`k`-forms is the
dimension of the {lean}`k`-th de Rham cohomology, for every smooth function {lean}`f` and every real
{lean}`t`. -/
theorem finrank_wittenHarmonicForms (hkl : k + l = m) :
    Module.finrank ℝ (wittenHarmonicForms o f t hkl) =
      Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) :=
  (wittenHarmonicFormsEquivDeRhamCohomology o f t hkl).finrank_eq

/-- On a compact oriented Riemannian manifold without boundary, the Witten-harmonic forms are
finite-dimensional. -/
theorem finiteDimensional_wittenHarmonicForms (hkl : k + l = m) :
    FiniteDimensional ℝ (wittenHarmonicForms o f t hkl) :=
  have := finiteDimensional_deRhamCohomology o hkl
  Module.Finite.equiv (wittenHarmonicFormsEquivDeRhamCohomology o f t hkl).symm

open compactlySupportedForms in
/-- *The $`L^2` Witten-harmonic forms have dimension the Betti number.* On a compact oriented
Riemannian manifold without boundary, the kernel of the self-adjoint Witten Laplacian on the space
$`L^2\Omega^k(M)` of square-integrable {lean}`k`-forms, the eigenspace of its eigenvalue $`0`, has
the dimension of the {lean}`k`-th de Rham cohomology, for every smooth function {lean}`f` and every
real {lean}`t`: its elements are the classes of the smooth Witten-harmonic forms. -/
theorem L2Form.finrank_ker_wittenLaplacian [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hkl : k + l = m) :
    Module.finrank ℝ (L2Form.wittenLaplacian o f t hkl).ker =
      Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) := by
  let F : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k →ₗ[ℝ] L2Form 𝓘(ℝ, CoordinateSpace n) M k :=
    toL2Form _ M k ∘ₗ (ofCompactSpace _ M k).toLinearMap
  have hF : Function.Injective F := toL2Form_comp_ofCompactSpace_injective
  rw [← finrank_wittenHarmonicForms o f t hkl,
    L2Form.ker_wittenLaplacian_eq_map_wittenHarmonicForms o f t hkl]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective F hF _)).symm

end Hodge

end TauCeti
