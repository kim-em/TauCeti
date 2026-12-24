/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser.Path
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Integral
import TauCeti.Geometry.Symplectic.Manifold.Surface
import scripts.DocRoles

set_option doc.verso true

/-!
# Moser's theorem for area forms on closed surfaces

On a surface, a symplectic form is an area form: a two-form that vanishes nowhere. Every two-form
on a surface is closed, since its exterior derivative is a three-form, and the two-forms are the
top-degree forms. This file proves Moser's theorem in this setting.

*The segment.* Two nondegenerate two-forms $`\sigma_0`, $`\sigma_1` on a surface with the same
symplectic orientation have values of the same sign on every tangent basis, so every form
$`\sigma_0 + s (\sigma_1 - \sigma_0)`, $`s \in [0, 1]`, on the segment between them is nondegenerate
({forward}`TauCeti.SmoothTwoForm.isNondegenerate_add_smul_sub_of_volumeOrientation_eq`), and
symplectic ({forward}`TauCeti.SmoothTwoForm.isSymplectic_add_smul_sub_of_volumeOrientation_eq`). In
higher dimensions a convex combination of symplectic forms inducing the same orientation can be
degenerate; this is special to surfaces.

*Equal areas.* On a compact connected surface, a nondegenerate two-form has nonzero integral,
positive for its own symplectic orientation. So two nondegenerate two-forms with the same integral,
for any orientation of the surface, have the same symplectic orientation
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq`). Their
difference is exact, because a top form on a compact connected manifold is exact exactly when its
integral vanishes ({name}`TauCeti.sub_mem_exactForms_iff_integralTopForm_eq`). Moser's theorem along
the segment ({name}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`)
then gives *Moser's theorem for area forms*: two area forms with the same total area on a compact
connected surface are related by a diffeomorphism isotopic to the identity
({forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_eq_of_integralTopForm_eq`, with the
isotopy in
{forward (full := TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq)}`exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq`).
Connectedness cannot be dropped: on two disjoint spheres of area $`1` for $`\sigma_0`, the form
$`\sigma_1` equal to $`-\sigma_0` on one sphere and to $`3 \sigma_0` on the other has the same total
integral $`2`, but no diffeomorphism pulls it back to $`\sigma_0`, since the second sphere has area
$`3` for $`\sigma_1`.

*The canonical primitive.* On a compact oriented Riemannian surface without boundary, the primitive
selector $`S = d^* \circ G` of the top degree ({name}`TauCeti.primitiveSelectorTop`) is a linear
right inverse of $`d` on the exact two-forms, and it chooses the primitive
$`S (\sigma_1 - \sigma_0)` of the difference. The Moser isotopy of the segment with this primitive
({name}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`) is then a definite function of
$`(\sigma_0, \sigma_1)`. It pulls the forms of the segment back to $`\sigma_0`
({forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelectorTop`), it is the
identity when $`\sigma_1 = \sigma_0`
({forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_primitiveSelectorTop_self`), and it is the
Moser isotopy of every coexact primitive of $`\sigma_1 - \sigma_0`
({forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_eq_of_mem_coexactForms_top`). This is the
two-dimensional case of {module -checked}`TauCeti.Geometry.Symplectic.Manifold.Moser.Cohomologous`,
whose primitive selector is defined only in intermediate degrees and so needs dimension at least
three.

## Main results

* {forward}`TauCeti.SmoothTwoForm.isNondegenerate_add_smul_sub_of_volumeOrientation_eq`: on a
  surface, the segment between two nondegenerate two-forms with the same symplectic orientation is
  nondegenerate.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq`: on a
  compact connected surface, nondegenerate two-forms with the same integral have the same symplectic
  orientation.
* {forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_eq_of_integralTopForm_eq`: Moser's
  theorem for area forms with the same total area on a compact connected surface, with its isotopy
  form
  {forward (full := TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq)}`exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq`.
* {forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelectorTop`: Moser's
  theorem along an exact segment on a surface, with the coexact primitive.

## References

* J. Moser, _On the volume elements on a manifold_, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

/-! ### The segment between two area forms -/

section Segment

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ₀ σ₁ : SmoothTwoForm I M}

/-- *The segment between two area forms is nondegenerate.* On a surface, if {lean}`σ₀` and
{lean}`σ₁` are nondegenerate two-forms with the same symplectic orientation, then every form
$`\sigma_0 + s (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is nondegenerate. -/
theorem isNondegenerate_add_smul_sub_of_volumeOrientation_eq (hn : finrank ℝ E = 2)
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (ho : h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsNondegenerate := by
  rw [isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two hn]
  intro x
  -- On a tangent basis `b`, the values of `σ₀` and `σ₁` are nonzero and of the same sign, so the
  -- value `(1 - s) σ₀(b) + s σ₁(b)` of the segment is nonzero.
  let b : Basis (Fin 2) ℝ (TangentSpace I x) := Module.finBasisOfFinrankEq ℝ E hn
  have hne (σ : SmoothTwoForm I M) (h : σ.IsNondegenerate) : σ.val x b ≠ 0 :=
    ((σ.val x).map_basis_ne_zero_iff b).mpr
      ((isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two hn).1 h x)
  have h₀b := hne σ₀ h₀
  have h₁b := hne σ₁ h₁
  have hsign := h₀.volumeForm_apply_pos_iff_of_volumeOrientation_eq (n := 1) h₁ hn ho b
  rw [volumeForm_one, volumeForm_one] at hsign
  intro h
  have hb : (σ₀ + s • (σ₁ - σ₀)).val x b = 0 := by rw [h, zero_apply]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply, sub_apply, smul_eq_mul] at hb
  -- The value `a + s (c - a)` lies between `a = σ₀(b)` and `c = σ₁(b)`.
  obtain ⟨hs₀, hs₁⟩ := hs
  rcases h₀b.lt_or_gt with hneg | hpos
  · have hneg₁ : σ₁.val x b < 0 :=
      h₁b.lt_or_gt.resolve_right fun hpos₁ ↦ hneg.not_gt (hsign.2 hpos₁)
    rcases le_total (σ₀.val x b) (σ₁.val x b) with hac | hca
    · nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hac)]
    · nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hca)]
  · have hpos₁ := hsign.1 hpos
    rcases le_total (σ₀.val x b) (σ₁.val x b) with hac | hca
    · nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hac)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hca)]

/-- *The segment between two area forms is symplectic.* On a surface, if {lean}`σ₀` and {lean}`σ₁`
are nondegenerate two-forms with the same symplectic orientation, then every form
$`\sigma_0 + s (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is symplectic: it is nondegenerate, and
every two-form on a surface is closed. -/
theorem isSymplectic_add_smul_sub_of_volumeOrientation_eq (hn : finrank ℝ E = 2)
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (ho : h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsSymplectic :=
  ⟨SmoothForm.isClosed_of_finrank_le hn.le _,
    isNondegenerate_add_smul_sub_of_volumeOrientation_eq hn h₀ h₁ ho hs⟩

/-- *Area forms with equal areas induce the same orientation.* On a compact connected surface, two
nondegenerate two-forms with the same integral, for any orientation {lean}`o` of the surface, have
the same symplectic orientation. -/
theorem IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq [CompactSpace M]
    [PreconnectedSpace M] (hn : finrank ℝ E = 2) (h₀ : σ₀.IsNondegenerate)
    (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact Manifold.Orientation.ext fun x ↦ isEmptyElim x
  -- Both forms have positive area for their own orientations, and the orientations agree up to
  -- sign; the sign is fixed by the equality of the integrals for `o`.
  have p₀ := h₀.integralTopForm_volumeForm_pos (n := 1) hn
  have p₁ := h₁.integralTopForm_volumeForm_pos (n := 1) hn
  rw [volumeForm_one] at p₀ p₁
  refine ((h₁.volumeOrientation (n := 1) hn).eq_or_eq_neg _).resolve_right fun hneg ↦ ?_
  have hneg' : h₀.volumeOrientation (n := 1) hn = -h₁.volumeOrientation (n := 1) hn := by
    rw [hneg, neg_neg]
  rw [hneg', integralTopForm_neg] at p₀
  rcases o.eq_or_eq_neg (h₁.volumeOrientation (n := 1) hn) with rfl | rfl
  · linarith
  · rw [integralTopForm_neg, integralTopForm_neg] at h
    linarith

/-- *The segment between two area forms with equal areas is symplectic.* On a compact connected
surface, if {lean}`σ₀` and {lean}`σ₁` are nondegenerate two-forms with the same integral for an
orientation {lean}`o`, then every form $`\sigma_0 + s (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is
symplectic. -/
theorem isSymplectic_add_smul_sub_of_integralTopForm_eq [CompactSpace M] [PreconnectedSpace M]
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsSymplectic := by
  have hn : finrank ℝ E = 2 := by simpa using o.card_eq.symm
  exact isSymplectic_add_smul_sub_of_volumeOrientation_eq hn h₀ h₁
    (h₀.volumeOrientation_eq_of_integralTopForm_eq hn h₁ o h) hs

end Segment

/-! ### Moser's theorem for area forms -/

section Moser

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {σ₀ σ₁ : SmoothTwoForm I M}

/-- *Moser's theorem for area forms.* Let {lean}`σ₀` and {lean}`σ₁` be nondegenerate two-forms on a
compact connected surface without boundary with the same integral for an orientation {lean}`o`. Then
there is an isotopy $`\psi_t`, jointly smooth in $`(t, x)`, with $`\psi_0 = id` and
$`\psi_t^* (\sigma_0 + c(t) \cdot (\sigma_1 - \sigma_0)) = \sigma_0` for every $`t`, where
{forward_lean}`c = Real.smoothTransition` runs from $`0` for $`t \le 0` to $`1` for $`t \ge 1`. -/
theorem exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  -- The difference of two top forms with the same integral is exact.
  obtain ⟨β, hβ⟩ := (exactForms_succ I 1).le ((sub_mem_exactForms_iff_integralTopForm_eq o).2 h)
  obtain ⟨ψ, hψ, h0, -, hpull⟩ := exists_isotopy_mpullback_add_smoothTransition_smul_eq σ₀ σ₁ β
    (by rw [← hβ, mextDerivₗ_apply])
    fun s hs ↦ isSymplectic_add_smul_sub_of_integralTopForm_eq h₀ h₁ o h hs
  exact ⟨ψ, hψ, h0, hpull⟩

/-- *Moser's theorem for area forms, at time one.* Let {lean}`σ₀` and {lean}`σ₁` be nondegenerate
two-forms on a compact connected surface without boundary with the same integral for an orientation
{lean}`o`. Then there is a diffeomorphism $`\varphi` of the surface with
$`\varphi^* \sigma_1 = \sigma_0`. -/
theorem exists_diffeomorph_mpullback_eq_of_integralTopForm_eq (h₀ : σ₀.IsNondegenerate)
    (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, SmoothForm.mpullback φ φ.contMDiff σ₁ = σ₀ := by
  obtain ⟨ψ, -, -, hψ⟩ :=
    exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq h₀ h₁ o h
  refine ⟨ψ 1, ?_⟩
  simpa [Real.smoothTransition.one] using hψ 1

end Moser

/-! ### The Moser isotopy with the coexact primitive -/

section PrimitiveSelector

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hk : 1 + 1 + 0 = m)
  {σ₀ σ₁ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}
  (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))

/-- *Moser's theorem along an exact segment on a surface, with the coexact primitive.* Let
$`\sigma_1 - \sigma_0` be exact, and the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` nondegenerate
for $`s \in [0, 1]`. Then the Moser isotopy $`\psi_t` of the segment with the primitive
$`S (\sigma_1 - \sigma_0)` pulls $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` back to {lean}`σ₀`, where
{forward_lean}`c = Real.smoothTransition`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) (t : ℝ) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t).contMDiff
        (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ :=
  mpullback_segmentMoserDiffeomorph hσ
    (SmoothForm.mem_closedForms_iff_isClosed.1 (mem_closedForms_top o hk.ge σ₀))
    (by rw [← mextDerivₗ_apply, mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk hex]) t

/-- *Moser's theorem for cohomologous forms on a surface, with the coexact primitive.* Let
$`\sigma_1 - \sigma_0` be exact, and the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` nondegenerate
for $`s \in [0, 1]`. Then the time-one map of the Moser isotopy of the segment with the primitive
$`S (\sigma_1 - \sigma_0)` pulls {lean}`σ₁` back to {lean}`σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ 1).contMDiff
        σ₁ = σ₀ := by
  simpa using mpullback_segmentMoserDiffeomorph_primitiveSelectorTop o hk hσ hex 1

/-- *A coexact primitive gives the canonical Moser isotopy on a surface.* If {lean}`β` is a coexact
primitive of $`\sigma_1 - \sigma_0`, then the Moser isotopy of the segment with the primitive
{lean}`β` is the one with the primitive $`S (\sigma_1 - \sigma_0)`. -/
theorem segmentMoserDiffeomorph_eq_of_mem_coexactForms_top (hk' : 1 + (0 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1} (hβ : β ∈ coexactForms o hk')
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 1 β = σ₁ - σ₀) (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t =
      segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t := by
  rw [primitiveSelectorTop_eq_of_mem_coexactForms o hk hk' hβ hdβ]

variable {σ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}

/-- *The canonical Moser isotopy from an area form to itself is the identity.* For a form {lean}`σ`,
the Moser isotopy of the constant segment from {lean}`σ` to {lean}`σ` with the primitive
$`S (\sigma - \sigma) = S 0 = 0` is the identity. -/
theorem segmentMoserDiffeomorph_primitiveSelectorTop_self
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ + s • (σ - σ))) (t : ℝ) :
    segmentMoserDiffeomorph σ σ (primitiveSelectorTop o hk (σ - σ)) hσ t =
      Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞ := by
  have h : primitiveSelectorTop o hk (σ - σ) = 0 := by rw [sub_self, map_zero]
  rw [h, segmentMoserDiffeomorph_zero_primitive]

end PrimitiveSelector

/-! ### Equal areas and the coexact primitive -/

section Area

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {σ₀ σ₁ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}

/-- *Moser's theorem for area forms with the coexact primitive.* On a compact connected oriented
Riemannian surface without boundary, let {lean}`σ₀` and {lean}`σ₁` have the same integral, and the
segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` be nondegenerate for $`s \in [0, 1]`; for
nondegenerate {lean}`σ₀` and {lean}`σ₁` the latter follows from the former
({name}`TauCeti.SmoothTwoForm.isSymplectic_add_smul_sub_of_integralTopForm_eq`). Then the time-one
map of the Moser isotopy of the segment with the primitive $`S (\sigma_1 - \sigma_0)` pulls
{lean}`σ₁` back to {lean}`σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one_of_integralTopForm_eq
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o rfl (σ₁ - σ₀)) hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o rfl (σ₁ - σ₀)) hσ 1).contMDiff
        σ₁ = σ₀ :=
  mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one o rfl hσ
    ((sub_mem_exactForms_iff_integralTopForm_eq o).2 h)

end Area

end SmoothTwoForm

end TauCeti
