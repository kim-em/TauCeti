/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegeneracy of the integrated pairing of tensorial forms

Let $`P \to B` be a smooth principal $`G`-bundle over an oriented manifold $`B` of dimension $`m`,
and let $`\kappa` be a nondegenerate bilinear form on the Lie algebra $`\mathfrak{g}`, invariant
under the adjoint action. Tensorial forms of type {name}`TauCeti.Lie.Ad` are the forms on $`B` with
values in the adjoint bundle $`\operatorname{ad}(P)`, and $`\kappa` pairs a tensorial $`k`-form
$`\eta` and a tensorial $`l`-form $`\eta'` to the real form $`\kappa(\eta \land \eta')_B` on the
base ({name}`TauCeti.PrincipalBundle.adPairing`). This file proves that the integrated pairing
$`(\eta, \eta') \mapsto \int_B \kappa(\eta \land \eta')_B` is nondegenerate for $`k + l = m`: every
nonzero tensorial $`k`-form $`\eta` has a tensorial $`l`-form $`\eta'` with
$`\int_B \kappa(\eta \land \eta')_B \ne 0`
({forward}`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`). This is the
nondegeneracy behind the Atiyah–Bott form of the connections of a principal bundle and behind the
identification of the zero level of its curvature moment map with the flat connections.

The test forms are products $`(\pi^* c)\, \xi` of real forms $`c` on the base with sections $`\xi`
of $`\operatorname{ad}(P)` ({name}`TauCeti.PrincipalBundle.baseFormSMul`), for which

$`\kappa(\eta \land (\pi^* c)\, \xi)_B = \kappa(\eta, \xi)_B \land c`

({forward}`TauCeti.PrincipalBundle.adPairing_baseFormSMul`). If $`\eta` takes a nonzero value $`w`
at a point $`x` of the total space, choose $`z \in \mathfrak{g}` with $`\kappa(w, z) \ne 0` and a
section $`\xi` of $`\operatorname{ad}(P)` with $`\xi(x) = z` and compact support on the base
({name}`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`). Then the real $`k`-form
$`\kappa(\eta, \xi)_B` on the base is nonzero and compactly supported, so by the nondegeneracy of
the integrated wedge of real forms ({name}`TauCeti.SmoothForm.exists_integralTopForm_wedge_ne_zero`)
some real $`l`-form $`c` has $`\int_B \kappa(\eta, \xi)_B \land c \ne 0`, and
$`\eta' = (\pi^* c)\, \xi` works. No compactness of the base is needed.

## Main results

* {forward}`TauCeti.PrincipalBundle.adPairing_baseFormSMul`: the pairing with a product
  $`(\pi^* c)\, \xi`.
* {forward}`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`: the integrated
  pairing of tensorial forms of complementary degrees is nondegenerate.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans. Roy.
  Soc. London Ser. A 308 (1983), 523–615 (the invariant pairing of $`\operatorname{ad}(P)`-valued
  forms and the nondegeneracy of the symplectic form on the space of connections).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]
  {k l : ℕ} {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}

/-- *The pairing with a product by a form on the base*: for a tensorial form {lean}`η`, a real form
{lean}`c` on the base and a section {lean}`ξ` of the adjoint bundle,
$`\kappa(\eta \land (\pi^* c)\, \xi)_B = \kappa(\eta, \xi)_B \land c`. -/
theorem adPairing_baseFormSMul (η : adTensorialForms G P IB IG k) (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    adPairing κ hκ η (baseFormSMul c ξ) = SmoothForm.wedge (adPairing κ hκ η ξ) c := by
  refine (eq_adPairing_iff.2 ?_).symm
  have hp : SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
      (adPairing κ hκ η ξ) = SmoothForm.wedgeWith κ (η : SmoothForm _ _ EG k) ξ :=
    mpullback_proj_adPairing
  rw [SmoothForm.mpullback_wedge, hp, coe_baseFormSMul]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  simp only [SmoothForm.wedge_def, SmoothForm.wedgeWith_apply,
    SmoothForm.wedgeWith_apply_zero_right, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul, mul_comm]

/-- A pairing $`\kappa(\eta, \xi)_B` with a section {lean}`ξ` of the adjoint bundle vanishes at
every base point over which {lean}`ξ` vanishes. -/
private theorem adPairing_val_eq_zero (η : adTensorialForms G P IB IG k)
    (ξ : adTensorialForms G P IB IG 0) {b : B}
    (hξ : ∀ x, proj G P x = b →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = 0) :
    (adPairing κ hκ η ξ).val b = 0 := by
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  -- Every family of tangent vectors at the base point lifts along the derivative of `π`.
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  choose v hv using fun i ↦
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x (w i)
  have h := adPairing_apply_mfderiv (κ := κ) (hκ := hκ) (η := η) (η' := ξ) x v
  rw [SmoothForm.wedgeWith_apply_zero_right, hξ x rfl, map_zero] at h
  rw [show w = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i) from funext fun i ↦ (hv i).symm,
    h, zero_apply]

/-- *The integrated pairing of tensorial forms is nondegenerate.* Over an oriented manifold
{lean}`B` of positive dimension $`m = k + l`, for a nondegenerate bilinear form {lean}`κ` on the Lie
algebra invariant under the adjoint action, every nonzero tensorial {lean}`k`-form {lean}`η` pairs
nontrivially with some tensorial {lean}`l`-form $`\eta'`:
$`\int_B \kappa(\eta \land \eta')_B \ne 0`. -/
theorem exists_integralTopForm_adPairing_ne_zero [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] {m : ℕ} [NeZero m] (o : Manifold.Orientation IB B (Fin m))
    (hkl : k + l = m) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) {η : adTensorialForms G P IB IG k}
    (hη : η ≠ 0) :
    ∃ η' : adTensorialForms G P IB IG l, integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q) hkl
        (adPairing κ hκ η η') : RoughForm IB B ℝ m) ≠ 0 := by
  -- The form `η` takes a nonzero value `w` somewhere, and `κ(w, z) ≠ 0` for some `z`.
  obtain ⟨x, v, hxv⟩ :
      ∃ x v, (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v ≠ 0 := by
    by_contra! h
    exact hη (Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext (h x))))
  obtain ⟨z, hz⟩ :
      ∃ z, κ ((η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) z ≠ 0 := by
    by_contra! h
    exact hxv (hκ' _ h)
  -- A section `ξ` of `ad P` with `ξ(x) = z`, compactly supported on the base.
  obtain ⟨ξ, K, hK, hξx, hξK⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x z
  have hα : adPairing κ hκ η ξ ≠ 0 := by
    intro h0
    have h := adPairing_apply_mfderiv (κ := κ) (hκ := hκ) (η := η) (η' := ξ) x v
    rw [h0, SmoothForm.wedgeWith_apply_zero_right, hξx] at h
    exact hz h.symm
  have hαc : adPairing κ hκ η ξ ∈ compactlySupportedForms IB B (k + 0) := by
    rw [mem_compactlySupportedForms]
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun b hb ↦ ?_)
      hK.isClosed)
    by_contra hbK
    exact hb (adPairing_val_eq_zero η ξ fun y hy ↦ hξK y (hy ▸ hbK))
  obtain ⟨c, hc⟩ := SmoothForm.exists_integralTopForm_wedge_ne_zero o hkl hαc hα
  exact ⟨baseFormSMul c ξ, by rwa [adPairing_baseFormSMul]⟩

end TauCeti.PrincipalBundle
