/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser.Path
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# The Moser isotopy of cohomologous forms, with the coexact primitives

Let $`M` be a compact oriented Riemannian manifold without boundary, of dimension $`m \ge 3`, and
let $`\sigma_0`, $`\sigma_1` be smooth two-forms with $`\sigma_0` closed and $`\sigma_1 - \sigma_0`
exact, such that the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)`, $`s \in [0, 1]`, is
nondegenerate. Moser's argument along the segment needs a primitive of $`\sigma_1 - \sigma_0`. Hodge
theory supplies a canonical one, the coexact primitive $`S (\sigma_1 - \sigma_0)` given by the
primitive selector $`S = d^* \circ G` ({name}`TauCeti.primitiveSelector`), which is a linear right
inverse of $`d` on exact forms. With this primitive the Moser isotopy of the segment
({name}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`) is a definite function of the pair
$`(\sigma_0, \sigma_1)`, and:

* it pulls $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` back to $`\sigma_0`, where
  {forward_lean}`c = Real.smoothTransition`, and its time-one map pulls $`\sigma_1` back to
  $`\sigma_0` ({forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelector`,
  {forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelector_one`);
* it is the identity when $`\sigma_1 = \sigma_0`, because $`S` is linear, so $`S(0) = 0`
  ({forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_primitiveSelector_self`);
* it is the Moser isotopy of any coexact primitive of $`\sigma_1 - \sigma_0`, since that primitive
  is $`S (\sigma_1 - \sigma_0)`
  ({forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_eq_of_mem_coexactForms`).

Such a canonical choice is what turns Moser's theorem into a construction on spaces of forms: for
instance, a symplectomorphism $`g` of $`(M, \omega)` has $`g^* \omega = \omega`, so the Moser
isotopy from $`\omega` to $`g^* \omega` is the identity.

*Families.* The same choice works for a smooth family of cohomologous symplectic forms, given as a
smooth two-form $`\sigma` on $`\mathbb{R} \times M` whose slices $`\sigma_t` are closed,
nondegenerate and pairwise cohomologous. Their velocities $`\partial_t \sigma_t` are exact, and the
coexact primitives $`S(\partial_t \sigma_t)` form a smooth one-form on $`\mathbb{R} \times M`
({name}`TauCeti.primitiveSelectorFamily`). The Moser isotopy
({name}`TauCeti.SmoothTwoForm.moserDiffeomorph`) with these primitives pulls $`\sigma_t` back to
$`\sigma_s` ({forward}`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph_primitiveSelectorFamily`),
and it is the identity when the family does not move
({forward}`TauCeti.SmoothTwoForm.moserDiffeomorph_primitiveSelectorFamily_eq_refl`). Equal de Rham
classes of the slices are needed at every time, not only at the ends of the path.

The degree of $`\sigma_1 - \sigma_0`, and of the velocities, must be an intermediate degree for
{name}`TauCeti.primitiveSelector`, which is why the dimension is $`m = 3 + l`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelector`: Moser's
  theorem along an exact segment, with the coexact primitive.
* {forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_primitiveSelector_self`: for
  $`\sigma_1 = \sigma_0` the isotopy is the identity.
* {forward}`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_eq_of_mem_coexactForms`: any coexact
  primitive gives the same isotopy.
* {forward}`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph_primitiveSelectorFamily`: Moser's
  theorem for a smooth family of cohomologous symplectic forms, with the coexact primitives of the
  velocities.
* {forward}`TauCeti.SmoothTwoForm.moserDiffeomorph_primitiveSelectorFamily_eq_refl`: for a family
  with zero velocities the isotopy is the identity.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : 1 + 1 + 1 + l = m) (hkl' : 1 + 1 + (l + 1) = m)
  {σ₀ σ₁ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}
  (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))

/-- *Moser's theorem along an exact segment, with the coexact primitive.* Let {lean}`σ₀` be closed,
$`\sigma_1 - \sigma_0` exact, and the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` nondegenerate
for $`s \in [0, 1]`. Then the Moser isotopy $`\psi_t` of the segment with the primitive
$`S (\sigma_1 - \sigma_0)` pulls $`\sigma_0 + c(t) (\sigma_1 - \sigma_0)` back to {lean}`σ₀`, where
{forward_lean}`c = Real.smoothTransition`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelector (hσ₀ : σ₀.IsClosed)
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) (t : ℝ) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelector o hkl hkl' (σ₁ - σ₀)) hσ t)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelector o hkl hkl' (σ₁ - σ₀)) hσ t).contMDiff
        (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ :=
  mpullback_segmentMoserDiffeomorph hσ hσ₀
    (by rw [← mextDerivₗ_apply, mextDerivₗ_primitiveSelector_of_mem_exactForms o hkl hkl' hex]) t

/-- *Moser's theorem for cohomologous forms, with the coexact primitive.* Let {lean}`σ₀` be closed,
$`\sigma_1 - \sigma_0` exact, and the segment $`\sigma_0 + s (\sigma_1 - \sigma_0)` nondegenerate
for $`s \in [0, 1]`. Then the time-one map of the Moser isotopy of the segment with the primitive
$`S (\sigma_1 - \sigma_0)` pulls {lean}`σ₁` back to {lean}`σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelector_one (hσ₀ : σ₀.IsClosed)
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelector o hkl hkl' (σ₁ - σ₀)) hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelector o hkl hkl' (σ₁ - σ₀)) hσ 1).contMDiff
        σ₁ = σ₀ := by
  simpa using mpullback_segmentMoserDiffeomorph_primitiveSelector o hkl hkl' hσ hσ₀ hex 1

/-- *A coexact primitive gives the canonical Moser isotopy.* If {lean}`β` is a coexact primitive of
$`\sigma_1 - \sigma_0`, then the Moser isotopy of the segment with the primitive {lean}`β` is the
one with the primitive $`S (\sigma_1 - \sigma_0)`. -/
theorem segmentMoserDiffeomorph_eq_of_mem_coexactForms (hkl'' : 1 + (l + 1 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1} (hβ : β ∈ coexactForms o hkl'')
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 1 β = σ₁ - σ₀) (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t =
      segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelector o hkl hkl' (σ₁ - σ₀)) hσ t := by
  rw [primitiveSelector_eq_of_mem_coexactForms o hkl hkl' hkl'' hβ hdβ]

variable {σ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}

/-- *The canonical Moser isotopy from a form to itself is the identity.* For a form {lean}`σ`, the
Moser isotopy of the constant segment from {lean}`σ` to {lean}`σ` with the primitive
$`S (\sigma - \sigma) = S 0 = 0` is the identity. -/
theorem segmentMoserDiffeomorph_primitiveSelector_self
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ + s • (σ - σ))) (t : ℝ) :
    segmentMoserDiffeomorph σ σ (primitiveSelector o hkl hkl' (σ - σ)) hσ t =
      Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞ := by
  have h : primitiveSelector o hkl hkl' (σ - σ) = 0 := by rw [sub_self, map_zero]
  rw [h, segmentMoserDiffeomorph_zero_primitive]

/-! ### Families of cohomologous forms -/

section Family

variable [NeZero n] {σ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ 2}
  (hσ : ∀ t, IsNondegenerate (SmoothForm.mpullback (Prod.mk t)
    (contMDiff_const.prodMk contMDiff_id) σ))

/-- *Moser's theorem for a family of cohomologous forms, with the coexact primitives.* Let {lean}`σ`
be a smooth two-form on $`\mathbb{R} \times M` whose slices $`\sigma_t` are closed, nondegenerate
and pairwise cohomologous. Then the Moser isotopy $`\varphi_{s,t}` of {lean}`σ` with the coexact
primitives $`S(\partial_t \sigma_t)` of the velocities ({name}`TauCeti.primitiveSelectorFamily`)
pulls $`\sigma_t` back to $`\sigma_s`. -/
theorem mpullback_moserDiffeomorph_primitiveSelectorFamily
    (hcl : ∀ t, (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (hex : ∀ s t, SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ -
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ ∈
      exactForms 𝓘(ℝ, CoordinateSpace n) M 2) (s t : ℝ) :
    SmoothForm.mpullback (moserDiffeomorph hσ (primitiveSelectorFamily o hkl hkl' σ.timeDeriv) s t)
        (moserDiffeomorph hσ (primitiveSelectorFamily o hkl hkl' σ.timeDeriv) s t).contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ :=
  mpullback_moserDiffeomorph hσ hcl (fun u ↦ by
    rw [← mextDerivₗ_apply, mpullback_prodMk_primitiveSelectorFamily,
      mextDerivₗ_primitiveSelector_mpullback_prodMk_timeDeriv o hkl hkl' σ hcl hex u,
      SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv]) s t

/-- *The canonical Moser isotopy of a family that does not move is the identity.* If every velocity
$`\partial_t \sigma_t` of the family vanishes, the coexact primitives
$`S(\partial_t \sigma_t) = S(0)` vanish, and so the Moser isotopy with these primitives is the
identity. -/
theorem moserDiffeomorph_primitiveSelectorFamily_eq_refl
    (h : ∀ t,
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv = 0)
    (s t : ℝ) :
    moserDiffeomorph hσ (primitiveSelectorFamily o hkl hkl' σ.timeDeriv) s t =
      Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞ :=
  Diffeomorph.ext fun _ ↦
    moserDiffeomorph_apply_eq_self_of_forall_eq_zero hσ _ (fun u ↦ by simp [h u]) s t

end Family

end SmoothTwoForm

end TauCeti
