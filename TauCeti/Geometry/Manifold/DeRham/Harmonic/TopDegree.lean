/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The harmonic projection, Green operator and primitive selector in the top degree

Let $`M` be a compact oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`, of
dimension $`m = k + 1 \ge 1`. The Green operator and the primitive selector of
{module}`TauCeti.Geometry.Manifold.DeRham.Harmonic.Green` are built in the intermediate degrees.
This file builds them on the top-degree forms, where every form is closed and the Hodge Laplacian is
$`\Delta = dd^*`, so that together they give a primitive selector $`S = d^* \circ G` on smooth forms
of every positive degree. In dimension two this is the degree in which Moser's argument deforms area
forms.

*The harmonic projection.* Every top form $`\varphi` is closed, and by the Hodge theorem its de Rham
class has exactly one harmonic representative. The *harmonic projection*
$`H : \Omega^m(M) \to \mathcal{H}^m(M)` ({forward}`TauCeti.harmonicProjectionTop`) sends $`\varphi`
to that representative, so $`H \varphi` is the unique harmonic form with $`\varphi - H \varphi`
exact ({forward}`TauCeti.harmonicProjectionTop_eq_iff`), and $`H` vanishes exactly on the exact
forms ({forward}`TauCeti.ker_harmonicProjectionTop`). An exact form is orthogonal to the coclosed,
in particular to the harmonic, forms, so $`H` is the orthogonal projection onto the harmonic forms
for the pairing $`\int_M \langle\alpha, \beta\rangle \operatorname{vol}`
({forward}`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`). It preserves
integrals, $`\int_M H \varphi = \int_M \varphi`
({forward}`TauCeti.integralTopForm_harmonicProjectionTop`). On a connected manifold the harmonic top
forms are the constant multiples of the volume form
({name}`TauCeti.mem_harmonicForms_top_iff_of_preconnectedSpace`), so this determines $`H \varphi`.

*The Poisson equation.* An exact top form $`\eta = d\alpha` is $`\Delta\beta = dd^*\beta` for a top
form $`\beta` ({forward}`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`). Indeed, by the
Hodge decomposition in the degree $`m - 1`
({name}`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`, or
{name}`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero` when $`m = 1`), $`\alpha` is a closed
form plus a coexact form $`d\cdot\beta`, so $`d\alpha = dd^*\beta`.

*The Green operator and the primitive selector.* Hence $`\Delta` restricts to a linear automorphism
of the forms with zero harmonic projection, and the *Green operator* $`G`
({forward}`TauCeti.greenOperatorTop`) is its inverse applied to $`\varphi - H \varphi`: $`G \varphi`
is the unique top form with $`H(G(\varphi)) = 0` and $`\Delta(G(\varphi)) = \varphi - H(\varphi)`
({forward}`TauCeti.greenOperatorTop_eq_iff`). The *primitive selector* $`S = d^* \circ G`
({forward}`TauCeti.primitiveSelectorTop`) sends top forms to coexact forms of degree $`m - 1`, with
$`d(S(\varphi)) = dd^*G\varphi = \Delta G\varphi = \varphi - H(\varphi)`
({forward}`TauCeti.mextDerivₗ_primitiveSelectorTop`). So it is a linear right inverse of the
exterior derivative on exact forms
({forward}`TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`), and $`S \eta` is the only
coexact primitive of an exact form $`\eta`
({forward}`TauCeti.primitiveSelectorTop_eq_of_mem_coexactForms`). The Green operators of the two top
degrees commute with $`d` and $`d^*`: $`G(d\alpha) = d(G(\alpha))` and
$`G(d\cdot\beta) = d^*(G(\beta))` ({forward}`TauCeti.greenOperatorTop_mextDerivₗ`,
{forward}`TauCeti.greenOperator_codifferential_eq_codifferential_greenOperatorTop`).

*The $`L^2` classes.* The $`L^2` realization of $`\Delta = dd^*` on top forms is
$`(d^*_w)^\dagger d^*_w`, for the weak codifferential $`d^*_w`
({name}`TauCeti.L2Form.weakCodifferential`), and its kernel consists of the weakly coclosed forms. A
smooth top form is weakly coclosed exactly when it is harmonic
({forward}`TauCeti.toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms`), and exact forms are
orthogonal to the weakly coclosed forms. So the $`L^2` class of $`H \varphi` is the orthogonal
projection of the class of $`\varphi` onto the weakly coclosed forms
({forward}`TauCeti.toL2Form_harmonicProjectionTop`), and the class of $`G \varphi` is orthogonal to
them and is sent by $`(d^*_w)^\dagger d^*_w` to the class of $`\varphi - H \varphi`
({forward}`TauCeti.toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential`,
{forward}`TauCeti.toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential`).

## Main definitions

* {forward}`TauCeti.harmonicProjectionTop`: the harmonic projection of top forms.
* {forward}`TauCeti.greenOperatorTop`: the Green operator of the Hodge Laplacian on top forms.
* {forward}`TauCeti.primitiveSelectorTop`: the primitive selector $`S = d^* \circ G` on top forms.

## Main results

* {forward}`TauCeti.harmonicProjectionTop_eq_iff`,
  {forward}`TauCeti.sub_harmonicProjectionTop_mem_exactForms`: $`H \varphi` is the harmonic form
  cohomologous to $`\varphi`.
* {forward}`TauCeti.harmonicProjectionTop_eq_harmonicProjectionTop_iff`: cohomologous top forms are
  those with the same harmonic projection.
* {forward}`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`: $`\varphi - H \varphi`
  is orthogonal to the harmonic forms.
* {forward}`TauCeti.integralTopForm_harmonicProjectionTop`: $`\int_M H \varphi = \int_M \varphi`.
* {forward}`TauCeti.coe_harmonicProjectionTop_eq_smul`: on a connected manifold,
  $`H \varphi = (\int_M \varphi / \int_M \operatorname{vol}) \operatorname{vol}`.
* {forward}`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`: the Poisson equation
  $`\Delta\beta = \varphi` is solvable exactly when $`\varphi` is exact.
* {forward}`TauCeti.hodgeLaplacian_greenOperatorTop`,
  {forward}`TauCeti.harmonicProjectionTop_greenOperatorTop`,
  {forward}`TauCeti.greenOperatorTop_eq_iff`: $`\Delta(G(\varphi)) = \varphi - H(\varphi)` and
  $`H(G(\varphi)) = 0`, which characterize $`G \varphi`.
* {forward}`TauCeti.mextDerivₗ_primitiveSelectorTop`,
  {forward}`TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`:
  $`d(S(\varphi)) = \varphi - H(\varphi)`, and $`d(S(\eta)) = \eta` for exact $`\eta`.
* {forward}`TauCeti.primitiveSelectorTop_eq_of_mem_coexactForms`: $`S \eta` is the unique coexact
  primitive of an exact form $`\eta`.
* {forward}`TauCeti.toL2Form_harmonicProjectionTop`: the $`L^2` class of $`H \varphi` is the
  orthogonal projection of the class of $`\varphi` onto the weakly coclosed forms.
* {forward}`TauCeti.toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential`,
  {forward}`TauCeti.toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential`: the $`L^2`
  class of $`G \varphi` is the $`L^2` solution of $`\Delta w = \varphi - H \varphi` orthogonal to
  the harmonic top forms.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hk : k + 1 + 0 = m)

/-! ### The harmonic projection -/

/-- *The harmonic projection* of smooth top forms on a compact oriented Riemannian manifold
without boundary: the harmonic representative of the de Rham class of a top form, which is closed.
It is the orthogonal projection onto the harmonic forms
({forward}`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`). -/
def harmonicProjectionTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] harmonicForms o hk :=
  (harmonicFormsEquivDeRhamCohomology o hk).symm.toLinearMap ∘ₗ
    deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) ∘ₗ
      LinearMap.codRestrict _ LinearMap.id (mem_closedForms_top o hk.ge)

/-- The inverse of the Hodge isomorphism sends the de Rham class of a top form to its harmonic
projection. -/
@[simp]
theorem harmonicFormsEquivDeRhamCohomology_symm_mk_top
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    (harmonicFormsEquivDeRhamCohomology o hk).symm
        (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ) =
      harmonicProjectionTop o hk φ := by
  rw [harmonicProjectionTop, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  -- `codRestrict` sends `↑φ` back to `φ`.
  exact congrArg _ (congrArg _
    (Subtype.ext ((LinearMap.codRestrict_apply _ _ _).trans (LinearMap.id_apply _)).symm))

/-- *The harmonic projection of a top form represents its de Rham class.* -/
theorem harmonicForms.toDeRhamCohomology_harmonicProjectionTop
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    harmonicForms.toDeRhamCohomology o hk (harmonicProjectionTop o hk φ) =
      deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ := by
  rw [← harmonicFormsEquivDeRhamCohomology_symm_mk_top, ← harmonicFormsEquivDeRhamCohomology_apply,
    LinearEquiv.apply_symm_apply]

/-- *Characterization of the harmonic projection*: $`H \varphi` is the harmonic form {lean}`η` such
that $`\varphi - \eta` is exact. -/
theorem harmonicProjectionTop_eq_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    {η : harmonicForms o hk} :
    harmonicProjectionTop o hk φ = η ↔
      φ - η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have h :=
    harmonicForms.toDeRhamCohomology_harmonicProjectionTop o hk ⟨φ, mem_closedForms_top o hk.ge φ⟩
  rw [Subtype.coe_mk] at h
  rw [← (harmonicForms.toDeRhamCohomology_injective o hk).eq_iff, h,
    harmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff]

/-- *A top form differs from its harmonic projection by an exact form.* -/
theorem sub_harmonicProjectionTop_mem_exactForms
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    φ - harmonicProjectionTop o hk φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  (harmonicProjectionTop_eq_iff o hk).1 rfl

/-- *Cohomologous top forms have the same harmonic projection*, and conversely. -/
theorem harmonicProjectionTop_eq_harmonicProjectionTop_iff
    {φ ψ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjectionTop o hk φ = harmonicProjectionTop o hk ψ ↔
      φ - ψ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have h := sub_harmonicProjectionTop_mem_exactForms o hk ψ
  rw [harmonicProjectionTop_eq_iff]
  exact ⟨fun h' ↦ by simpa only [sub_sub_sub_cancel_right] using sub_mem h' h,
    fun h' ↦ by simpa only [sub_add_sub_cancel] using add_mem h' h⟩

/-- *The harmonic projection is the identity on harmonic forms.* -/
@[simp]
theorem harmonicProjectionTop_coe (α : harmonicForms o hk) :
    harmonicProjectionTop o hk α = α :=
  (harmonicProjectionTop_eq_iff o hk).2 (by rw [sub_self]; exact zero_mem _)

/-- *The harmonic projection fixes harmonic forms*, read as smooth forms. -/
theorem coe_harmonicProjectionTop_of_mem {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ harmonicForms o hk) :
    (harmonicProjectionTop o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = φ :=
  congrArg Subtype.val (harmonicProjectionTop_coe o hk ⟨φ, hφ⟩)

/-- The harmonic projection is onto the harmonic forms. -/
theorem harmonicProjectionTop_surjective : Function.Surjective (harmonicProjectionTop o hk) :=
  fun α ↦ ⟨α, harmonicProjectionTop_coe o hk α⟩

/-- *Harmonic projections are harmonic*: $`\Delta(H(\varphi)) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hk (harmonicProjectionTop o hk φ) = 0 :=
  (mem_harmonicForms o hk _).1 (Submodule.coe_mem _)

/-- *The harmonic projection vanishes exactly on the exact forms.* -/
theorem harmonicProjectionTop_eq_zero_iff
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjectionTop o hk φ = 0 ↔ φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  rw [harmonicProjectionTop_eq_iff, Submodule.coe_zero, sub_zero]

/-- The kernel of the harmonic projection is the space of exact forms. -/
theorem ker_harmonicProjectionTop :
    LinearMap.ker (harmonicProjectionTop o hk) = exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  Submodule.ext fun _ ↦ harmonicProjectionTop_eq_zero_iff o hk

/-- *Exact forms have zero harmonic projection.* -/
@[simp]
theorem harmonicProjectionTop_mextDerivₗ (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    harmonicProjectionTop o hk (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k α) = 0 :=
  (harmonicProjectionTop_eq_zero_iff o hk).2 ((exactForms_succ _ k).ge ⟨α, rfl⟩)

/-- *Hodge Laplacians have zero harmonic projection*: $`H(\Delta(\beta)) = H(d(d\cdot\beta)) = 0`.
-/
@[simp]
theorem harmonicProjectionTop_hodgeLaplacian
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (SmoothForm.hodgeLaplacian o hk β) = 0 := by
  rw [SmoothForm.hodgeLaplacian_add_one_zero, harmonicProjectionTop_mextDerivₗ]

/-- The remainder $`\beta - H \beta` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionTop_sub_harmonicProjectionTop
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (β - harmonicProjectionTop o hk β) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionTop_coe, sub_self]

/-- *$`\varphi - H \varphi` is orthogonal to the harmonic forms*: for every smooth top form
{lean}`φ` and harmonic top form {lean}`η`,
$`\int_M \langle\varphi - H \varphi, \eta\rangle \operatorname{vol} = 0`. So the harmonic projection
is the orthogonal projection onto the harmonic forms. -/
theorem integralTopForm_inner_sub_harmonicProjectionTop_eq_zero
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) (η : harmonicForms o hk) :
    integralTopForm o (fun x ↦ alternatingFormInner
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
      ((φ - harmonicProjectionTop o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x)
      ((η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x) •
        riemannianVolumeForm o x) = 0 := by
  obtain ⟨α, hα⟩ := (exactForms_succ _ k).le (sub_harmonicProjectionTop_mem_exactForms o hk φ)
  rw [← hα]
  exact SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero o hk α
    (codifferential_eq_zero_of_mem_harmonicForms o hk η.property)
    (.inl (by simp [compactlySupportedForms_eq_top]))

/-- *The harmonic projection preserves integrals*: $`\int_M H \varphi = \int_M \varphi`, since
$`\varphi - H \varphi` is exact and exact top forms have integral zero. On a connected manifold,
$`H \varphi` is therefore the constant multiple of the volume form with the same integral as
{lean}`φ`. -/
@[simp]
theorem integralTopForm_harmonicProjectionTop
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1)))
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    integralTopForm o
        (harmonicProjectionTop o rfl φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val =
      integralTopForm o φ.val := by
  obtain ⟨α, hα⟩ := (exactForms_succ _ k).le (sub_harmonicProjectionTop_mem_exactForms o rfl φ)
  have h := SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o α
  rw [hα, map_sub, sub_eq_zero, SmoothForm.integralTopFormₗ_apply,
    SmoothForm.integralTopFormₗ_apply] at h
  exact h.symm

/-! ### The Poisson equation -/

/-- A form of degree $`m - 1` is a closed form plus a coexact form $`d\cdot\beta`, by the Hodge
decomposition in degree $`m - 1`, or in degree zero when $`m = 1`. -/
private theorem exists_sub_codifferential_mem_closedForms
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      α - SmoothForm.codifferential o hk β ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M k := by
  rcases k with _ | k
  · -- In dimension one, `α = h + d*β` with `h` a harmonic, hence closed, function.
    have hl : 0 + (0 + 1) = m := by omega
    obtain ⟨h, hh, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_coexactForms_eq_top_zero o hl).ge (Submodule.mem_top (x := α)))
    obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1 hc
    exact ⟨β, by simpa using harmonicForms_le_closedForms o _ hh⟩
  · -- Otherwise `α = h + dγ + d*β` by the Hodge decomposition in the intermediate degree `m - 1`.
    have hl : k + 1 + (0 + 1) = m := by omega
    obtain ⟨hd, hhd, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_exactForms_sup_coexactForms_eq_top o hl).ge
        (Submodule.mem_top (x := α)))
    obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1 hc
    refine ⟨β, ?_⟩
    rw [add_sub_cancel_right]
    exact sup_le (harmonicForms_le_closedForms o _)
      (exactForms_le_closedForms 𝓘(ℝ, CoordinateSpace n) (k + 1)) hhd

/-- *Solvability of the Poisson equation for top forms.* On a compact oriented Riemannian manifold
without boundary, a smooth top form is the Hodge Laplacian $`\Delta\beta = dd^*\beta` of a smooth
top form exactly when its harmonic projection vanishes, that is when it is exact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionTop :
    LinearMap.range (SmoothForm.hodgeLaplacian o hk) =
      LinearMap.ker (harmonicProjectionTop o hk) := by
  refine le_antisymm ?_ fun η hη ↦ ?_
  · rintro _ ⟨β, rfl⟩
    exact harmonicProjectionTop_hodgeLaplacian o hk β
  · -- `η = dα` and `α - d*β` is closed, so `η = dd*β = Δβ`.
    obtain ⟨α, rfl⟩ := (exactForms_succ _ k).le ((harmonicProjectionTop_eq_zero_iff o hk).1 hη)
    obtain ⟨β, hβ⟩ := exists_sub_codifferential_mem_closedForms o hk α
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, sub_eq_zero] at hβ
    exact ⟨β, by rw [SmoothForm.hodgeLaplacian_add_one_zero, hβ]⟩

/-- *The Poisson equation for top forms*: for every smooth top form {lean}`φ` there is a smooth top
form $`\beta` with $`\Delta\beta = \varphi - H(\varphi)`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjectionTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      SmoothForm.hodgeLaplacian o hk β = φ - harmonicProjectionTop o hk φ :=
  (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk).ge
    (harmonicProjectionTop_sub_harmonicProjectionTop o hk φ)

/-- *A top form with zero harmonic projection and zero Hodge Laplacian vanishes*: such a form is
harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionTop_eq_zero
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hΔ : SmoothForm.hodgeLaplacian o hk β = 0) (hH : harmonicProjectionTop o hk β = 0) :
    β = 0 := by
  rw [← coe_harmonicProjectionTop_of_mem o hk ((mem_harmonicForms o hk β).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The Green operator -/

/-- *The Green operator* of the Hodge Laplacian on smooth top forms of a compact oriented Riemannian
manifold without boundary: $`G \varphi` is the unique smooth top form with zero harmonic projection
and $`\Delta(G(\varphi)) = \varphi - H(\varphi)` ({forward}`TauCeti.greenOperatorTop_eq_iff`). It is
the Green operator {name}`LinearMap.greenOperator` of $`\Delta` relative to the harmonic projection.
-/
def greenOperatorTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) :=
  (SmoothForm.hodgeLaplacian o hk).greenOperator (harmonicProjectionTop o hk)
    (fun _ ↦ coe_harmonicProjectionTop_of_mem o hk)
    (Submodule.ext fun φ ↦ LinearMap.mem_ker.trans (mem_harmonicForms o hk φ).symm)
    (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk)

/-- *The Green operator inverts the Hodge Laplacian up to the harmonic part*:
$`\Delta(G(\varphi)) = \varphi - H(\varphi)`. -/
@[simp]
theorem hodgeLaplacian_greenOperatorTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hk (greenOperatorTop o hk φ) =
      φ - harmonicProjectionTop o hk φ :=
  LinearMap.apply_greenOperator _ _ _ _ _ φ

/-- *The Green operator takes values orthogonal to the harmonic forms*: $`H(G(\varphi)) = 0`. -/
@[simp]
theorem harmonicProjectionTop_greenOperatorTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (greenOperatorTop o hk φ) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ φ

/-- *The Hodge decomposition $`\varphi = H(\varphi) + \Delta(G(\varphi))` of a top form.* -/
theorem harmonicProjectionTop_add_hodgeLaplacian_greenOperatorTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk φ +
      SmoothForm.hodgeLaplacian o hk (greenOperatorTop o hk φ) = φ := by
  rw [hodgeLaplacian_greenOperatorTop, add_sub_cancel]

/-- *Characterization of the Green operator*: $`G \varphi` is the unique smooth top form {lean}`β`
with zero harmonic projection and $`\Delta\beta = \varphi - H(\varphi)`. -/
theorem greenOperatorTop_eq_iff {φ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperatorTop o hk φ = β ↔
      harmonicProjectionTop o hk β = 0 ∧
        SmoothForm.hodgeLaplacian o hk β = φ - harmonicProjectionTop o hk φ :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- *The Green operator inverts the Hodge Laplacian on the complement of the harmonic forms*:
$`G(\Delta(\beta)) = \beta - H(\beta)`. -/
@[simp]
theorem greenOperatorTop_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperatorTop o hk (SmoothForm.hodgeLaplacian o hk β) =
      β - harmonicProjectionTop o hk β :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ β

/-- *The Green operator vanishes exactly on the harmonic forms.* -/
theorem greenOperatorTop_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperatorTop o hk φ = 0 ↔ φ ∈ harmonicForms o hk :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The Green operator kills harmonic forms. -/
@[simp]
theorem greenOperatorTop_coe (α : harmonicForms o hk) :
    greenOperatorTop o hk (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 :=
  (greenOperatorTop_eq_zero_iff o hk).2 α.property

/-- The kernel of the Green operator is the space of harmonic forms. -/
theorem ker_greenOperatorTop : LinearMap.ker (greenOperatorTop o hk) = harmonicForms o hk :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The range of the Green operator is the kernel of the harmonic projection, the exact top
forms. -/
theorem range_greenOperatorTop :
    LinearMap.range (greenOperatorTop o hk) = LinearMap.ker (harmonicProjectionTop o hk) :=
  LinearMap.range_greenOperator _ _ _ _ _

section Intermediate

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- *The Green operator commutes with the exterior derivative into the top degree*:
$`G(d\alpha) = d(G(\alpha))` for a form {lean}`α` of the intermediate degree $`m - 1`. -/
theorem greenOperatorTop_mextDerivₗ {j : ℕ} (hj : j + 1 + 1 + 0 = m) (hj' : j + 1 + (0 + 1) = m)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (j + 1)) :
    greenOperatorTop o hj (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) α) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) (greenOperator o hj hj' α) := by
  refine (greenOperatorTop_eq_iff o hj).2 ⟨harmonicProjectionTop_mextDerivₗ o hj _, ?_⟩
  -- `Δ (d G α) = d (Δ G α) = d (α - H α) = dα`, since harmonic forms are closed.
  have hH : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) (harmonicProjection o hj hj' α) = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (harmonicForms_le_closedForms o hj' (Submodule.coe_mem _))
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hj hj']
  simp [hH]

/-- *The Green operator commutes with the codifferential out of the top degree*:
$`G(d\cdot\beta) = d^*(G(\beta))` for a top form {lean}`β`, when $`m - 1` is an intermediate degree.
-/
theorem greenOperator_codifferential_eq_codifferential_greenOperatorTop {j : ℕ}
    (hj : j + 1 + 1 + 0 = m) (hj' : j + 1 + (0 + 1) = m)
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (j + 1 + 1)) :
    greenOperator o hj hj' (SmoothForm.codifferential o hj β) =
      SmoothForm.codifferential o hj (greenOperatorTop o hj β) := by
  refine (greenOperator_eq_iff o hj hj').2 ⟨harmonicProjection_codifferential o hj hj' _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hj (harmonicProjectionTop o hj β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hj (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hj hj']
  simp [hH]

end Intermediate

/-! ### The primitive selector -/

/-- *The primitive selector* $`S = d^* \circ G`, from smooth top forms to coexact forms of degree
$`m - 1` on a compact oriented Riemannian manifold without boundary. It is a linear right inverse of
the exterior derivative on exact forms
({forward}`TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`). -/
def primitiveSelectorTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k :=
  SmoothForm.codifferential o hk ∘ₗ greenOperatorTop o hk

/-- The primitive selector is $`S \varphi = d^* (G \varphi)`. -/
theorem primitiveSelectorTop_apply (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelectorTop o hk φ = SmoothForm.codifferential o hk (greenOperatorTop o hk φ) :=
  (rfl)

/-- The primitive selector takes coexact values. -/
theorem primitiveSelectorTop_mem_coexactForms (hk' : k + (0 + 1) = m)
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelectorTop o hk φ ∈ coexactForms o hk' :=
  (mem_coexactForms_add_one o hk' _).2 ⟨_, (primitiveSelectorTop_apply o hk φ).symm⟩

/-- The primitive selector kills harmonic forms. -/
@[simp]
theorem primitiveSelectorTop_coe (α : harmonicForms o hk) :
    primitiveSelectorTop o hk (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 := by
  rw [primitiveSelectorTop_apply, greenOperatorTop_coe, map_zero]

/-- *The primitive selector of a top form*:
$`d(S(\varphi)) = dd^*G\varphi = \Delta(G(\varphi)) = \varphi - H(\varphi)`. -/
@[simp]
theorem mextDerivₗ_primitiveSelectorTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk φ) =
      φ - harmonicProjectionTop o hk φ := by
  rw [primitiveSelectorTop_apply, ← SmoothForm.hodgeLaplacian_add_one_zero,
    hodgeLaplacian_greenOperatorTop]

/-- *The primitive selector is a right inverse of $`d` on exact forms*: if the top form {lean}`η` is
exact, then $`d(S(\eta)) = \eta`. -/
theorem mextDerivₗ_primitiveSelectorTop_of_mem_exactForms
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hη : η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk η) = η := by
  rw [mextDerivₗ_primitiveSelectorTop, (harmonicProjectionTop_eq_zero_iff o hk).2 hη,
    Submodule.coe_zero, sub_zero]

/-- *A top form is exact exactly when it is the differential of its primitive selector.* -/
theorem mextDerivₗ_primitiveSelectorTop_eq_self_iff
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk η) = η ↔
      η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  ⟨fun h ↦ (exactForms_succ _ k).ge ⟨_, h⟩, mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk⟩

/-- *Uniqueness of the coexact primitive*: a coexact primitive {lean}`β` of a top form {lean}`η`, so
that $`\eta = d\beta` is exact, is $`S \eta`. -/
theorem primitiveSelectorTop_eq_of_mem_coexactForms (hk' : k + (0 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k} (hβ : β ∈ coexactForms o hk')
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k β = η) :
    primitiveSelectorTop o hk η = β := by
  -- The difference `S η - β` is closed and coexact, hence zero.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (disjoint_closedForms_coexactForms o hk') _ ?_
    (sub_mem (primitiveSelectorTop_mem_coexactForms o hk hk' η) hβ)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub,
    mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk ((exactForms_succ _ k).ge ⟨β, hdβ⟩), hdβ,
    sub_self]

/-! ### The $`L^2` classes of the harmonic projection and the Green operator -/

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The $`L^2` space of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTopDegree :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- *The $`L^2` harmonic top forms are the smooth harmonic top forms*: the $`L^2` class of a smooth
top form is weakly coclosed exactly when the form is harmonic. -/
theorem toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker ↔ φ ∈ harmonicForms o hk := by
  have hd : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) φ = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 (mem_closedForms_top o hk.ge φ)
  rw [L2Form.toL2Form_mem_ker_weakCodifferential_iff o hk, mem_harmonicForms_add_one_iff o hk,
    Subtype.ext_iff, compactlySupportedForms.coe_codifferential,
    compactlySupportedForms.coe_ofCompactSpace, ZeroMemClass.coe_zero]
  exact (and_iff_right hd).symm

/-- *The harmonic projection is the orthogonal projection onto the $`L^2` harmonic top forms*: the
$`L^2` class of $`H \varphi` is the orthogonal projection of the class of {lean}`φ` onto the weakly
coclosed forms, the kernel of the Hodge Laplacian $`(d^*_w)^\dagger d^*_w` on $`L^2` top forms
({name}`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). -/
theorem toL2Form_harmonicProjectionTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (harmonicProjectionTop o hk φ)) =
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker.starProjection
        (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    ((toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk _).2 (Submodule.coe_mem _))
    ?_).symm
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub]
  exact toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms
    (sub_harmonicProjectionTop_mem_exactForms o hk φ)

/-- *The $`L^2` class of $`G \varphi` is orthogonal to the $`L^2` harmonic top forms*, since
$`G \varphi` has zero harmonic projection, so it is exact. -/
theorem toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperatorTop o hk φ)) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).kerᗮ :=
  toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms
    ((harmonicProjectionTop_eq_zero_iff o hk).1 (harmonicProjectionTop_greenOperatorTop o hk φ))

/-- *The $`L^2` Hodge Laplacian of the class of $`G \varphi` is the class of
$`\varphi - H \varphi`.* The $`L^2` class of $`G \varphi` lies in the domain of the Hodge Laplacian
$`(d^*_w)^\dagger d^*_w` on $`L^2` top forms, which sends it to the class of {lean}`φ` minus the
class of its harmonic projection. -/
theorem toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperatorTop o hk φ)),
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) -
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (harmonicProjectionTop o hk φ))) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.graph := by
  have hΔ : compactlySupportedForms.hodgeLaplacian o hk
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (greenOperatorTop o hk φ)) =
      compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (φ - harmonicProjectionTop o hk φ) :=
    Subtype.ext (by simp)
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub, ← hΔ]
  exact L2Form.toL2Form_mem_graph_adjointComp_weakCodifferential_top o hk _

end L2

/-! ### Connected manifolds -/

section Connected

variable [PreconnectedSpace M]

/-- *The harmonic projection on a connected manifold is the mean value times the volume form*:
$`H \varphi = (\int_M \varphi / \int_M \operatorname{vol}) \operatorname{vol}`. The harmonic top
forms of a connected manifold are the constant multiples of the volume form, and $`H` preserves
integrals. -/
theorem coe_harmonicProjectionTop_eq_smul
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1)))
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (harmonicProjectionTop o rfl φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val =
      (integralTopForm o φ.val / integralTopForm o (riemannianVolumeForm o)) •
        riemannianVolumeForm o := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact funext fun x ↦ isEmptyElim x
  obtain ⟨c, hc⟩ := (mem_harmonicForms_top_iff_of_preconnectedSpace o rfl _).1
    (harmonicProjectionTop o rfl φ).property
  have h := integralTopForm_harmonicProjectionTop o φ
  rw [hc, integralTopForm_smul] at h
  -- A smooth metric is continuous, which is what the positivity of the volume asks for.
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  rw [hc, ← h, mul_div_cancel_right₀ _ (integralTopForm_riemannianVolumeForm_pos o).ne']

end Connected

end TauCeti
