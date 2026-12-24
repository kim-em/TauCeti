/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Relative.Primitive
public import TauCeti.Geometry.Symplectic.Manifold.Moser.Isotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import scripts.DocRoles

set_option doc.verso true

/-!
# Moser's theorem along an exact path

Let $`\sigma_0` and $`\sigma_1` be smooth two-forms on a compact boundaryless manifold $`M` whose
difference is exact, $`\sigma_1 - \sigma_0 = d\beta` for a smooth one-form $`\beta`, and such that
every form $`\sigma_s = \sigma_0 + s (\sigma_1 - \sigma_0)` on the segment between them,
$`s \in [0, 1]`, is symplectic. Moser's theorem gives a smooth isotopy $`\psi_t` of $`M`, starting
at the identity, which pulls the forms of the segment back to $`\sigma_0`.

Moser's argument is run on a family of two-forms parametrized by the whole real line. The segment is
nondegenerate only for $`s \in [0, 1]` in general, so it is traversed along the smooth step
{forward_lean}`c = Real.smoothTransition`, which is $`0` for $`t \le 0`, $`1` for $`t \ge 1` and
takes every value of $`[0, 1]`. The family $`\sigma_{c(t)}`
({name}`TauCeti.SmoothForm.lineMapFamily`) is nondegenerate at every time, and its velocity
$`c'(t) (\sigma_1 - \sigma_0) = d (c'(t) \beta)` is exact with the smooth family of primitives
$`c'(t) \beta`. The flow of its Moser vector field from time $`0` to time $`t`
({name}`TauCeti.SmoothTwoForm.moserDiffeomorph`) is the *Moser isotopy of the segment*
{forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`, a definite function of
$`(\sigma_0, \sigma_1, \beta)`. When $`\sigma_0` is closed it satisfies
$`\psi_t^* \sigma_{c(t)} = \sigma_0` for every $`t`
({forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`), and it is the identity when
$`\beta = 0`. So there is an isotopy with $`\psi_t^* \sigma_{c(t)} = \sigma_0`
({forward}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`), and every
form $`\sigma_s` with $`s \in [0, 1]` is pulled back to $`\sigma_0` by one of its maps
({forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_add_smul_eq`). The Moser vector field
vanishes wherever the primitive does, so these maps fix every zero of $`\beta`: when $`\beta`
vanishes near a set, Moser's theorem along the path is relative to that set. If
$`\sigma_1 = \sigma_0` on an open set $`U` without first de Rham cohomology, then $`\beta` is closed
on $`U`, and subtracting the differential of a cut-off primitive
({name}`TauCeti.exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero`) makes it vanish
near any closed $`K \subseteq U` without changing $`d\beta`; so $`\sigma_1` is pulled back to
$`\sigma_0` by a diffeomorphism fixing every point near $`K`
({forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`).

The primitive $`\beta` is part of the data. Equal de Rham classes of $`\sigma_0` and $`\sigma_1`
provide one; the hypotheses here ask for it explicitly.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`: the Moser isotopy of the segment from
  $`\sigma_0` to $`\sigma_1` with the primitive $`\beta` of $`\sigma_1 - \sigma_0`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`,
  {forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_one`: it pulls the forms of the
  segment back to $`\sigma_0`.
* {forward}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`: the Moser
  isotopy along the segment, traversed by the smooth step {name}`Real.smoothTransition`.
* {forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_add_smul_eq`: each form of the
  segment is diffeomorphic to $`\sigma_0`, by a diffeomorphism fixing the zeros of $`\beta`.
* {forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`: Moser's theorem
  along the path, relative to a closed subset of an open set without first cohomology on which
  $`\sigma_1 = \sigma_0`.

## References

* J. Moser, _On the volume elements on a manifold_, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-! ### The Moser isotopy of a segment -/

section Segment

variable {σ₀ σ₁ : SmoothTwoForm I M}

/-- The segment $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)`, with
{forward_lean}`c = Real.smoothTransition`, as a form on $`\mathbb{R} \times M`. -/
private abbrev segmentFamily (σ₀ σ₁ : SmoothTwoForm I M) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
  SmoothForm.lineMapFamily σ₀ σ₁ Real.smoothTransition.contDiff

/-- The primitives $`c'(t) \beta` of the velocity of the segment, as a form on
$`\mathbb{R} \times M`. -/
private abbrev segmentPrimitive (β : SmoothForm I M ℝ 1) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
  SmoothForm.lineMapFamily 0 β (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The slices of the segment family are nondegenerate when the segment is, for $`s \in [0, 1]`. -/
private theorem isNondegenerate_segmentFamily
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀))) (t : ℝ) :
    IsNondegenerate (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (segmentFamily σ₀ σ₁)) := by
  rw [SmoothForm.mpullback_prodMk_lineMapFamily]
  exact hσ _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

variable (σ₀ σ₁) (β : SmoothForm I M ℝ 1)
  (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))
include hσ

/-- *The Moser isotopy of a segment.* For two-forms {lean}`σ₀`, {lean}`σ₁` on a compact manifold
without boundary, nondegenerate along the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)`,
$`s \in [0, 1]`, and a one-form {lean}`β`, the Moser isotopy from time $`0` to time {lean}`t` of the
family $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)`, with {forward_lean}`c = Real.smoothTransition`, and
the primitives $`c'(t) \beta`. When {lean}`σ₀` is closed and $`\sigma_1 - \sigma_0 = d\beta`, it
pulls $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` back to {lean}`σ₀`
({forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`). -/
def segmentMoserDiffeomorph (t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  moserDiffeomorph (isNondegenerate_segmentFamily hσ) (segmentPrimitive β) 0 t

/-- The Moser isotopy of a segment is the Moser isotopy, from time $`0`, of the family
$`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` with the primitives $`c'(t) \beta`, where
{forward_lean}`c = Real.smoothTransition`. The nondegeneracy of the slices is passed as {lean}`hσ'`.
-/
theorem segmentMoserDiffeomorph_eq
    (hσ' : ∀ t, IsNondegenerate (SmoothForm.mpullback (Prod.mk t)
      (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.lineMapFamily σ₀ σ₁ Real.smoothTransition.contDiff)))
    (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t =
      moserDiffeomorph hσ' (SmoothForm.lineMapFamily 0 β
        (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2) 0 t :=
  (rfl)

/-- The Moser isotopy of a segment depends smoothly on the time and the point. -/
theorem contMDiff_segmentMoserDiffeomorph :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ segmentMoserDiffeomorph σ₀ σ₁ β hσ p.1 p.2) :=
  (contMDiff_moserDiffeomorph _ _).comp
    ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

/-- The Moser isotopy of a segment starts at the identity. -/
@[simp]
theorem segmentMoserDiffeomorph_zero :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ 0 = Diffeomorph.refl I M ∞ :=
  moserDiffeomorph_self _ _ 0

/-- The Moser isotopy of a segment fixes every zero of the primitive {lean}`β`. -/
theorem segmentMoserDiffeomorph_apply_eq_self_of_eq_zero {x : M} (hx : β.val x = 0) (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t x = x :=
  moserDiffeomorph_apply_eq_self_of_forall_eq_zero _ _
    (fun u ↦ by simp [SmoothForm.mpullback_prodMk_lineMapFamily, hx]) 0 t

/-- The Moser isotopy of a segment with the zero primitive is the identity. -/
@[simp]
theorem segmentMoserDiffeomorph_zero_primitive (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ 0 hσ t = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun _ ↦ segmentMoserDiffeomorph_apply_eq_self_of_eq_zero σ₀ σ₁ 0 hσ (by simp) t

variable {σ₀ σ₁ β}

/-- *Moser's theorem along an exact segment.* Let {lean}`σ₀` be closed with
$`\sigma_1 - \sigma_0 = d\beta`, and let the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` be
nondegenerate for $`s \in [0, 1]`. Then the Moser isotopy $`\psi_t` of the segment pulls
$`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` back to {lean}`σ₀`, where
{forward_lean}`c = Real.smoothTransition`. -/
theorem mpullback_segmentMoserDiffeomorph (hσ₀ : σ₀.IsClosed)
    (hβ : (σ₁ - σ₀).val = mextDeriv β.val) (t : ℝ) :
    SmoothForm.mpullback (segmentMoserDiffeomorph σ₀ σ₁ β hσ t)
        (segmentMoserDiffeomorph σ₀ σ₁ β hσ t).contMDiff
        (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- The slices `σ₀ + c(u) (σ₁ - σ₀)` are closed, since `σ₀` is and `σ₁ - σ₀ = dβ` is exact.
  have hσ₁ : σ₁.IsClosed := hσ₀.of_mextDeriv_eq_sub hβ.symm
  have hcl (u : ℝ) : SmoothForm.IsClosed (SmoothForm.mpullback (Prod.mk u)
      (contMDiff_const.prodMk contMDiff_id) (segmentFamily σ₀ σ₁)) := by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily]
    exact hσ₀.add ((hσ₁.sub hσ₀).smul _)
  -- The velocity `c'(u) (σ₁ - σ₀)` is the differential of the primitive `c'(u) β`.
  have hα (u : ℝ) : TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (segmentFamily σ₀ σ₁).val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
        (segmentPrimitive β)).val := by
    have h := congrArg Subtype.val
      (SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily σ₀ σ₁ hc u)
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv] at h
    rw [h, SmoothForm.mpullback_prodMk_lineMapFamily]
    simp [hβ]
  simpa [segmentMoserDiffeomorph, SmoothForm.mpullback_prodMk_lineMapFamily] using
    mpullback_moserDiffeomorph (isNondegenerate_segmentFamily hσ) hcl hα 0 t

/-- *Moser's theorem along an exact segment, at time one.* Let {lean}`σ₀` be closed with
$`\sigma_1 - \sigma_0 = d\beta`, and let the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` be
nondegenerate for $`s \in [0, 1]`. Then the time-one map of the Moser isotopy of the segment pulls
{lean}`σ₁` back to {lean}`σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_one (hσ₀ : σ₀.IsClosed)
    (hβ : (σ₁ - σ₀).val = mextDeriv β.val) :
    SmoothForm.mpullback (segmentMoserDiffeomorph σ₀ σ₁ β hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ β hσ 1).contMDiff σ₁ = σ₀ := by
  have h := mpullback_segmentMoserDiffeomorph hσ hσ₀ hβ 1
  rwa [Real.smoothTransition.one, one_smul, add_sub_cancel] at h

end Segment

/-- *Moser's theorem along an exact path.* Let {lean}`σ₀` and {lean}`σ₁` be smooth two-forms on a
compact boundaryless manifold with $`\sigma_1 - \sigma_0 = d\beta`, such that every
$`\sigma_0 + s \cdot (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is symplectic. Then there is an
isotopy $`\psi_t`, jointly smooth in $`(t, x)`, with $`\psi_0 = id` and
$`\psi_t^* (\sigma_0 + c(t) \cdot (\sigma_1 - \sigma_0)) = \sigma_0` for every $`t`, where
{forward_lean}`c = Real.smoothTransition` runs from $`0` for $`t \le 0` to $`1` for $`t \ge 1`.
Every $`\psi_t` fixes every zero of {lean}`β`.
-/
theorem exists_isotopy_mpullback_add_smoothTransition_smul_eq (σ₀ σ₁ : SmoothTwoForm I M)
    (β : SmoothForm I M ℝ 1) (hβ : (σ₁ - σ₀).val = mextDeriv β.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ t x, β.val x = 0 → ψ t x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  -- The Moser isotopy of the segment with the primitive `β` is such an isotopy.
  have hnd : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)) :=
    fun s hs ↦ (hσ s hs).isNondegenerate
  have hσ₀ : σ₀.IsClosed := by
    simpa using (hσ 0 ⟨le_rfl, zero_le_one⟩).isClosed
  refine ⟨segmentMoserDiffeomorph σ₀ σ₁ β hnd, contMDiff_segmentMoserDiffeomorph σ₀ σ₁ β hnd,
    fun x ↦ ?_, fun t x hx ↦ segmentMoserDiffeomorph_apply_eq_self_of_eq_zero σ₀ σ₁ β hnd hx t,
    mpullback_segmentMoserDiffeomorph hnd hσ₀ hβ⟩
  rw [segmentMoserDiffeomorph_zero, Diffeomorph.coe_refl, id]

/-- *Moser's theorem along an exact path, pointwise.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`, every form
$`\sigma_0 + s \cdot (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is pulled back to {lean}`σ₀` by a
diffeomorphism of {lean}`M`, one of the maps of a smooth isotopy starting at the identity, which
fixes every zero of {lean}`β`. -/
theorem exists_diffeomorph_mpullback_add_smul_eq (σ₀ σ₁ : SmoothTwoForm I M)
    (β : SmoothForm I M ℝ 1) (hβ : (σ₁ - σ₀).val = mextDeriv β.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ x, β.val x = 0 → φ x = x) ∧
      SmoothForm.mpullback φ φ.contMDiff (σ₀ + s • (σ₁ - σ₀)) = σ₀ := by
  obtain ⟨ψ, -, -, hfix, hψ⟩ := exists_isotopy_mpullback_add_smoothTransition_smul_eq σ₀ σ₁ β hβ hσ
  obtain ⟨t, -, rfl⟩ := Real.smoothTransition.surjOn_Icc hs
  exact ⟨ψ t, hfix t, hψ t⟩

/-- *Moser's theorem along an exact path, relative to a set.* Let {lean}`σ₀` and {lean}`σ₁` be
smooth two-forms on a compact boundaryless manifold with $`\sigma_1 - \sigma_0 = d\alpha`, such that
every $`\sigma_0 + s \cdot (\sigma_1 - \sigma_0)` with $`s \in [0, 1]` is symplectic. Suppose that
$`\sigma_1 = \sigma_0` on an open set {lean}`U` without first de Rham cohomology, and let
$`K \subseteq U` be closed. Then there is a diffeomorphism $`\varphi` of {lean}`M` which fixes every
point near {lean}`K` and pulls {lean}`σ₁` back to {lean}`σ₀`. -/
theorem exists_diffeomorph_eventually_fix_mpullback_eq (σ₀ σ₁ : SmoothTwoForm I M)
    {α : SmoothForm I M ℝ 1} (hα : (σ₁ - σ₀).val = mextDeriv α.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) {U : Opens M}
    (hU : Subsingleton (deRhamCohomology I U 1)) (hσU : ∀ x ∈ U, σ₁.val x = σ₀.val x)
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ᶠ x in 𝓝ˢ K, φ x = x) ∧ SmoothForm.mpullback φ φ.contMDiff σ₁ = σ₀ := by
  -- Since `dα = σ₁ - σ₀` vanishes on `U`, `α` is closed there, hence the differential of a
  -- function `μ` near `K`; the primitive `α - dμ` of `σ₁ - σ₀` vanishes near `K`.
  obtain ⟨μ, hμ⟩ := exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero hU hK hKU
    (η := α) fun x hx ↦ by
      rw [← hα, Submodule.coe_sub, Pi.sub_apply, hσU x hx, sub_self]
  have hα' : (σ₁ - σ₀).val = mextDeriv (α - mextDerivₗ I 0 μ).val := by
    -- `d (α - dμ) = dα - d(dμ) = dα`
    rw [← mextDerivₗ_apply, map_sub]
    simpa using hα
  obtain ⟨φ, hfix, hφ⟩ := exists_diffeomorph_mpullback_add_smul_eq σ₀ σ₁ _ hα' hσ
    (s := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, ?_, by simpa using hφ⟩
  filter_upwards [hμ] with x hx
  exact hfix x (by rw [Submodule.coe_sub, Pi.sub_apply, hx, sub_self])

end SmoothTwoForm

end TauCeti
