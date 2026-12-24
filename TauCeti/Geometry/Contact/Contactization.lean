/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Immersion.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# Contactization of an exact symplectic manifold

Let $`\theta` be a one-form on a manifold $`W` whose two-form $`\omega = -d\theta` is nondegenerate,
so that $`(W, \omega = -d\theta)` is an exact symplectic manifold. Its *contactization* is the
product $`W \times \mathbb{R}`, with real coordinate $`z`, carrying the one-form

$`\alpha = dz - \theta` ({forward_lean}`TauCeti.SmoothForm.contactization θ`),

where $`\theta` is pulled back along the projection to $`W`. Then $`d\alpha = \omega`, pulled back
along the same projection ({forward}`TauCeti.SmoothForm.mextDerivₗ_contactization`), and $`\alpha`
is a contact form exactly when $`\omega` is nondegenerate
({forward}`TauCeti.SmoothForm.isContactForm_contactization_iff`). The proof is linear algebra on
each tangent space $`T_w W \times \mathbb{R}`: the kernel of $`\alpha` is the graph
$`\{(v, \theta(v))\}` of $`\theta`
({forward}`TauCeti.SmoothForm.mem_kerDistribution_contactization`), which the projection identifies
with $`T_w W`, and on it $`d\alpha` is $`\omega`.

When $`W` has dimension $`2n`, the contact volume of $`\alpha` is the product volume:
$`\alpha \land (d\alpha)^n = dz \land \omega^n`
({forward}`TauCeti.SmoothForm.wedge_contactization_wedgePow_mextDerivₗ`). Indeed
$`\alpha \land (d\alpha)^n = dz \land \omega^n - \theta \land \omega^n`, and
$`\theta \land \omega^n` is pulled back from a form of degree $`2n + 1` on $`W`, which vanishes. So
$`dz \land \omega^n` vanishes nowhere when $`\omega` is nondegenerate
({forward}`TauCeti.SmoothForm.wedge_mpullback_realLineCoordForm_wedgePow_apply_ne_zero`).

For the cotangent bundle $`W = T\cdot Q` with its Liouville form $`\lambda_Q`, this is the standard
contact form $`dz - \lambda_Q` of the space of one-jets $`J^1 Q = T^*Q \times \mathbb{R}`
({forward}`TauCeti.CotangentBundle.isContactForm_contactization_liouvilleForm`).

The construction depends on the primitive $`\theta`, not only on $`\omega`. Changing $`\theta` by an
exact form $`dg` changes the coordinate $`z`: the diffeomorphism $`(w, z) \mapsto (w, z - g w)` of
$`W \times \mathbb{R}` ({forward}`TauCeti.contactizationShift`) pulls the contactization form of
$`\theta` back to the contactization form of $`\theta + dg`
({forward}`TauCeti.mpullback_contactizationShift_contactization`). So the two contact forms are
identified by a strict contactomorphism.

For smooth maps $`\iota : L \to W` and $`h : L \to \mathbb{R}`, the map $`x \mapsto (\iota x, h x)`
pulls $`dz - \theta` back to $`dh - \iota^* \theta`
({forward}`TauCeti.SmoothForm.mpullback_prodMk_contactization`). Hence it is horizontal for the
distribution $`\ker (dz - \theta)` exactly when $`\iota^* \theta = dh`
({forward}`TauCeti.SmoothForm.isHorizontalMap_contactization_iff`). This is the *Legendrian lift*:
when $`\omega = -d\theta` is nondegenerate, so that $`\ker (dz - \theta)` is a contact structure, an
exact Lagrangian map $`\iota` for $`\omega` with primitive $`h` lifts to the isotropic map
$`(\iota, h)`, which is a Legendrian immersion when $`\iota` is an immersion and a Legendrian
embedding when $`\iota` is an embedding
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.isLegendrianImmersion_contactization`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.isLegendrianEmbedding_contactization`).
Conversely, for maps of half the dimension with injective differentials, $`\iota` is exact
Lagrangian with primitive $`h` as soon as its lift is horizontal
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff_isHorizontalMap_contactization`),
the projection $`\iota` of any horizontal immersed lift $`(\iota, h)` is an immersion
({forward}`TauCeti.SmoothForm.isImmersion_of_isHorizontalMap_contactization`), and the projection of
any Legendrian immersion $`(\iota, h)` into the contactization is an exact Lagrangian immersion with
primitive $`h` ({forward}`TauCeti.IsLegendrianImmersion.isExactLagrangianMap_contactization`): the
Legendrian immersions into $`W \times \mathbb{R}` are exactly the lifts of the exact Lagrangian
immersions of $`W`.

## Main definitions

* {forward_lean}`TauCeti.SmoothForm.contactization θ`: the one-form $`dz - \theta` on
  $`W \times \mathbb{R}`.
* {forward}`TauCeti.contactizationShift`: the diffeomorphism $`(w, z) \mapsto (w, z - g w)`.

## Main results

* {forward}`TauCeti.SmoothForm.mextDerivₗ_contactization`: $`d(dz - \theta) = -d\theta`.
* {forward}`TauCeti.SmoothForm.mpullback_prodMk_contactization`:
  $`(\iota, h)^* (dz - \theta) = dh - \iota^* \theta`.
* {forward}`TauCeti.SmoothForm.isContactForm_contactization_iff`: $`dz - \theta` is a contact form
  exactly when $`-d\theta` is nondegenerate.
* {forward}`TauCeti.SmoothForm.wedge_contactization_wedgePow_mextDerivₗ`: the contact volume formula
  $`\alpha \land (d\alpha)^n = dz \land \omega^n` for $`\alpha = dz - \theta` and
  $`\omega = -d\theta`.
* {forward}`TauCeti.mpullback_contactizationShift_contactization`: change of primitive.
* {forward}`TauCeti.SmoothForm.isHorizontalMap_contactization_iff`: $`(\iota, h)` is horizontal
  exactly when $`\iota^* \theta = dh`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.isLegendrianImmersion_contactization`:
  the Legendrian lift of an exact Lagrangian immersion.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff_isHorizontalMap_contactization`:
  a half-dimensional map is exact Lagrangian exactly when its lift is horizontal.
* {forward}`TauCeti.SmoothForm.isImmersion_of_isHorizontalMap_contactization` and
  {forward}`TauCeti.IsLegendrianImmersion.isExactLagrangianMap_contactization`: the projection of a
  horizontal immersed lift is an immersion, and that of a Legendrian immersion into the
  contactization is an exact Lagrangian map.
* {forward}`TauCeti.CotangentBundle.isContactForm_contactization_liouvilleForm`: the one-jet space
  of a manifold is a contact manifold.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Chapter 2 (contact manifolds, including the space of one-jets).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (contact structures).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Appendix 4
  (Legendrian lifts of exact Lagrangian submanifolds).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

/-- The *contactization form* $`dz - \theta` on $`W \times \mathbb{R}` of a one-form {lean}`θ` on
{lean}`W`, where $`z` is the real coordinate and {lean}`θ` is pulled back along the projection to
{lean}`W`. When $`-d\theta` is nondegenerate it is a contact form
({forward}`TauCeti.SmoothForm.isContactForm_contactization_iff`). -/
def contactization (θ : SmoothForm I W ℝ 1) : SmoothForm (I.prod 𝓘(ℝ)) (W × ℝ) ℝ 1 :=
  mpullback Prod.snd contMDiff_snd realLineCoordForm - mpullback Prod.fst contMDiff_fst θ

/-- The contactization form is $`dz - \theta`, with $`dz` and {lean}`θ` pulled back along the two
projections of $`W \times \mathbb{R}`. -/
theorem contactization_def (θ : SmoothForm I W ℝ 1) :
    θ.contactization =
      mpullback Prod.snd contMDiff_snd realLineCoordForm - mpullback Prod.fst contMDiff_fst θ :=
  (rfl)

/-- The contactization form sends a tangent vector $`(v, c)` at $`(w, z)` to $`c - \theta_w(v)`. -/
@[simp]
theorem contactization_apply (θ : SmoothForm I W ℝ 1) (p : W × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ)) p) :
    θ.contactization.val p ![v] =
      NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 -
        θ.val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] := by
  simp only [contactization, Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply,
    mpullback_apply, mfderiv_fst, mfderiv_snd, realLineCoordForm_apply,
    Matrix.vec_single_eq_const, Manifold.tangentSpaceProdEquiv_apply,
    NormedSpace.fromTangentSpace_apply]
  -- Both sides read off the components of `v`.
  rfl

variable (I) in
/-- The exterior derivative of the contactization form $`dz - \theta` is $`-d\theta`, pulled back
along the projection $`W \times \mathbb{R} \to W`. -/
theorem mextDerivₗ_contactization (θ : SmoothForm I W ℝ 1) :
    mextDerivₗ (I.prod 𝓘(ℝ)) 1 θ.contactization =
      mpullback Prod.fst contMDiff_fst (-mextDerivₗ I 1 θ) := by
  have hdz : mextDerivₗ 𝓘(ℝ) 1 realLineCoordForm = 0 :=
    (isClosed_iff_mextDerivₗ_eq_zero _).1 isClosed_realLineCoordForm
  rw [contactization, map_sub, mextDerivₗ_mpullback, mextDerivₗ_mpullback, hdz, map_zero,
    zero_sub, map_neg]

/-- The exterior derivative of the contactization form evaluates on two tangent vectors of
$`W \times \mathbb{R}` as $`-d\theta` on their components in {lean}`W`. -/
theorem eval₂_mextDerivₗ_contactization (θ : SmoothForm I W ℝ 1) (p : W × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    (mextDerivₗ (I.prod 𝓘(ℝ)) 1 θ.contactization).eval₂ p v w =
      (-mextDerivₗ I 1 θ).eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1
        (Manifold.tangentSpaceProdEquiv p w).1 := by
  rw [mextDerivₗ_contactization, eval₂_mpullback_fst]

/-- The exterior derivative of the contactization form, evaluated as a rough form on two tangent
vectors, is $`-d\theta` on their components in {lean}`W`. -/
theorem mextDeriv_contactization_apply (θ : SmoothForm I W ℝ 1) (p : W × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    mextDeriv θ.contactization.val p ![v, w] =
      (-mextDerivₗ I 1 θ).eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1
        (Manifold.tangentSpaceProdEquiv p w).1 := by
  rw [← eval₂_mextDerivₗ_contactization, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

/-- The kernel of the contactization form $`dz - \theta` at $`(w, z)` is the graph of $`\theta_w`: a
tangent vector $`(v, c)` lies in it exactly when $`c = \theta_w(v)`. -/
theorem mem_kerDistribution_contactization {θ : SmoothForm I W ℝ 1} {p : W × ℝ}
    {v : TangentSpace (I.prod 𝓘(ℝ)) p} :
    v ∈ θ.contactization.kerDistribution p ↔
      NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 =
        θ.val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] := by
  rw [mem_kerDistribution, contactization_apply, sub_eq_zero]

/-- For smooth maps $`\iota : L \to W` and $`h : L \to \mathbb{R}`, the map
$`x \mapsto (\iota x, h x)` pulls the contactization form $`dz - \theta` back to
$`dh - \iota^* \theta`. -/
theorem mpullback_prodMk_contactization {E' H' L : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace L]
    [ChartedSpace H' L] [IsManifold J ∞ L] (θ : SmoothForm I W ℝ 1) {ι : L → W} {h : L → ℝ}
    (hι : ContMDiff J I ∞ ι) (hh : ContMDiff J 𝓘(ℝ) ∞ h) :
    (mpullback (fun x ↦ (ι x, h x)) (hι.prodMk hh) θ.contactization).val =
      mextDeriv (RoughForm.ofFunction J h) - (mpullback ι hι θ).val := by
  -- The two projections of `x ↦ (ι x, h x)` are `ι` and `h`.
  have hfst : Prod.fst ∘ (fun x ↦ (ι x, h x)) = ι := rfl
  have hsnd : Prod.snd ∘ (fun x ↦ (ι x, h x)) = h := rfl
  rw [contactization, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← mpullback_comp, ← mpullback_comp, Submodule.coe_sub, coe_mpullback]
  simp only [hfst, hsnd, SmoothForm.mpullback_realLineCoordForm]

/-- For a smooth map $`h : W \to W'`, the map $`h \times id` of the contactizations pulls the
contactization form $`dz - \theta'` of a one-form {lean}`θ'` on {lean}`W'` back to the
contactization form $`dz - h^* \theta'`. -/
theorem mpullback_prodMap_contactization {E' H' W' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I' ∞ W'] {h : W → W'} (hh : ContMDiff I I' ∞ h)
    (θ' : SmoothForm I' W' ℝ 1) :
    mpullback (Prod.map h id) (hh.prodMap contMDiff_id) θ'.contactization =
      (mpullback h hh θ').contactization := by
  -- The map `h × id` fixes the coordinate `z` and covers `h`.
  rw [contactization_def, contactization_def, map_sub, mpullback_mpullback, mpullback_mpullback,
    mpullback_mpullback]
  simp only [Prod.map_fst', Prod.map_snd', Function.id_comp]

/-- The tangent vector $`(v, \theta_w(v))` at $`(w, z)` lies in the kernel of the contactization
form. -/
private theorem contactization_apply_graph (θ : SmoothForm I W ℝ 1) (p : W × ℝ)
    (v : TangentSpace I p.1) :
    θ.contactization.val p ![(Manifold.tangentSpaceProdEquiv p).symm
      (v, (NormedSpace.fromTangentSpace p.2).symm (θ.val p.1 ![v]))] = 0 :=
  mem_kerDistribution.1 <| mem_kerDistribution_contactization.2 <| by
    simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- *Contactization.* For a one-form {lean}`θ` on {lean}`W`, the one-form $`dz - \theta` on
$`W \times \mathbb{R}` is a contact form exactly when $`-d\theta` is nondegenerate, that is when
$`(W, -d\theta)` is an exact symplectic manifold. -/
theorem isContactForm_contactization_iff {θ : SmoothForm I W ℝ 1} :
    θ.contactization.IsContactForm ↔ SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ) := by
  rw [isContactForm_iff, SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  constructor
  · -- A vector `a` in the kernel of `-dθ` at `w` lifts to the vector `(a, θ a)` at `(w, 0)`, which
    -- is in the kernel of `dz - θ` and `d(dz - θ)`-orthogonal to that kernel.
    intro h w a ha
    set e := Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (w, (0 : ℝ))
    have hv := (h (w, 0)).2 (e.symm (a, (NormedSpace.fromTangentSpace 0).symm (θ.val w ![a])))
      (contactization_apply_graph θ (w, 0) a) fun u _ ↦ by
        rw [mextDeriv_contactization_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact ha _
    simpa using congrArg (fun u ↦ (e u).1) hv
  · intro h p
    refine ⟨⟨(Manifold.tangentSpaceProdEquiv p).symm (0, (NormedSpace.fromTangentSpace p.2).symm 1),
      ?_⟩, fun v hv hvw ↦ ?_⟩
    · simp only [contactization_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [(θ.val p.1).map_coord_zero 0 rfl, sub_zero]
      exact one_ne_zero
    rw [contactization_apply, sub_eq_zero] at hv
    set e := Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
    -- The `W`-component of `v` is in the kernel of `-dθ`, by testing against the lifts
    -- `(b, θ b)` of all tangent vectors `b` of `W`.
    have h₁ : (e v).1 = 0 := h p.1 _ fun b ↦ by
      have := hvw (e.symm (b, (NormedSpace.fromTangentSpace p.2).symm (θ.val p.1 ![b])))
        (contactization_apply_graph θ p b)
      rwa [mextDeriv_contactization_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    -- Its real component is then `θ` of the zero vector.
    have h₂ : (e v).2 = 0 := by
      rw [h₁, (θ.val p.1).map_coord_zero 0 rfl] at hv
      exact (NormedSpace.fromTangentSpace p.2).map_eq_zero_iff.1 hv
    exact e.injective (by rw [map_zero]; exact Prod.ext h₁ h₂)

/-! ### The contact volume -/

variable [FiniteDimensional ℝ E] {n : ℕ}

variable (I) in
/-- *The contact volume of a contactization.* If the model space of {lean}`W` has dimension at most
$`2n`, the contactization form $`\alpha = dz - \theta` on $`W \times \mathbb{R}` satisfies
$`\alpha \land (d\alpha)^n = dz \land \omega^n` with $`\omega = -d\theta`, where $`dz` and
$`\omega^n` are pulled back along the two projections. -/
theorem wedge_contactization_wedgePow_mextDerivₗ (hn : Module.finrank ℝ E ≤ 2 * n)
    (θ : SmoothForm I W ℝ 1) :
    wedge θ.contactization ((mextDerivₗ (I.prod 𝓘(ℝ)) 1 θ.contactization).wedgePow n) =
      wedge (mpullback Prod.snd contMDiff_snd realLineCoordForm)
        (mpullback Prod.fst contMDiff_fst ((-mextDerivₗ I 1 θ).wedgePow n)) := by
  -- `α ∧ (dα)ⁿ = dz ∧ ωⁿ - θ ∧ ωⁿ`, and `θ ∧ ωⁿ` has degree `2 n + 1` on `W`, so it vanishes.
  rw [mextDerivₗ_contactization, ← mpullback_wedgePow, contactization, map_sub,
    LinearMap.sub_apply, ← mpullback_wedge,
    eq_zero_of_finrank_lt (by omega) (wedge θ ((-mextDerivₗ I 1 θ).wedgePow n)), map_zero,
    sub_zero]

/-- *The contactization volume vanishes nowhere.* If {lean}`W` has dimension $`2n` and
$`\omega = -d\theta` is nondegenerate, the volume form $`dz \land \omega^n` on
$`W \times \mathbb{R}`, which is the contact volume $`\alpha \land (d\alpha)^n` of the
contactization form $`\alpha = dz - \theta`, vanishes nowhere. -/
theorem wedge_mpullback_realLineCoordForm_wedgePow_apply_ne_zero (hn : Module.finrank ℝ E = 2 * n)
    {θ : SmoothForm I W ℝ 1} (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ))
    (p : W × ℝ) :
    (wedge (mpullback Prod.snd contMDiff_snd realLineCoordForm)
      (mpullback Prod.fst contMDiff_fst ((-mextDerivₗ I 1 θ).wedgePow n))).val p ≠ 0 := by
  have hn' : Module.finrank ℝ (E × ℝ) = 2 * n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, hn]
  rw [← wedge_contactization_wedgePow_mextDerivₗ I hn.le]
  exact (isContactForm_iff_wedge_wedgePow_apply_ne_zero hn' _).1
    (isContactForm_contactization_iff.2 hθ) p

end SmoothForm

/-! ### Change of primitive -/

section Shift

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {g : W → ℝ}

variable (I) in
/-- The diffeomorphism $`(w, z) \mapsto (w, z - g w)` of $`W \times \mathbb{R}`, for a smooth
function {lean}`g` on {lean}`W`. It pulls the contactization form of a one-form $`\theta` back to
the contactization form of $`\theta + dg`
({forward}`TauCeti.mpullback_contactizationShift_contactization`). -/
def contactizationShift (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    (W × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (W × ℝ) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub (hg.comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add (hg.comp contMDiff_fst))

omit [IsManifold I ∞ W] in
@[simp]
theorem contactizationShift_apply (hg : ContMDiff I 𝓘(ℝ) ∞ g) (p : W × ℝ) :
    contactizationShift I hg p = (p.1, p.2 - g p.1) :=
  (rfl)

omit [IsManifold I ∞ W] in
@[simp]
theorem contactizationShift_symm_apply (hg : ContMDiff I 𝓘(ℝ) ∞ g) (p : W × ℝ) :
    (contactizationShift I hg).symm p = (p.1, p.2 + g p.1) :=
  (rfl)

/-- *Change of primitive.* If $`\theta' = \theta + dg` for a smooth function {lean}`g` on {lean}`W`,
then the diffeomorphism $`(w, z) \mapsto (w, z - g w)` of $`W \times \mathbb{R}` pulls the
contactization form $`dz - \theta` back to $`dz - \theta'`. When $`-d\theta` is nondegenerate, so
that both forms are contact forms, it is therefore a strict contactomorphism between the two
contactizations. -/
theorem mpullback_contactizationShift_contactization (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {θ θ' : SmoothForm I W ℝ 1} (hθ' : θ'.val = θ.val + mextDeriv (RoughForm.ofFunction I g)) :
    SmoothForm.mpullback (contactizationShift I hg) (contactizationShift I hg).contMDiff
      θ.contactization = θ'.contactization := by
  have hΦ := (contactizationShift I hg).contMDiff.mdifferentiable (by simp)
  have hgf : MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ) (g ∘ Prod.fst : W × ℝ → ℝ) :=
    (hg.comp contMDiff_fst).mdifferentiable (by simp)
  have hsub : MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd - g ∘ Prod.fst : W × ℝ → ℝ) :=
    (contMDiff_snd.sub (hg.comp contMDiff_fst)).mdifferentiable (by simp)
  -- The shift changes the coordinate `z` by `-g`, so it pulls `dz` back to `d(z - g)`.
  have hdz : mpullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (contactizationShift I hg)
      (mpullback (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd SmoothForm.realLineCoordForm.val) =
        mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ)) (Prod.snd - g ∘ Prod.fst : W × ℝ → ℝ)) := by
    rw [← mpullback_comp hΦ mdifferentiable_snd]
    exact SmoothForm.mpullback_realLineCoordForm _
  -- The shift fixes the first coordinate, so it fixes forms pulled back from `W`.
  have hθ : mpullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (contactizationShift I hg)
      (mpullback (I.prod 𝓘(ℝ)) I Prod.fst θ.val) =
        mpullback (I.prod 𝓘(ℝ)) I Prod.fst θ.val := by
    rw [← mpullback_comp hΦ mdifferentiable_fst]
    rfl
  -- `dz = d(z - g) + d(g ∘ pr₁)` on `W × ℝ`.
  have hsplit : mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ)) (Prod.snd : W × ℝ → ℝ)) =
      mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ)) (Prod.snd - g ∘ Prod.fst : W × ℝ → ℝ)) +
        mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ)) (g ∘ Prod.fst : W × ℝ → ℝ)) := by
    rw [← mextDeriv_ofFunction_add hsub hgf, sub_add_cancel]
  -- Pulling `dg` back to `W × ℝ` gives `d(g ∘ pr₁)`.
  have hdg : mpullback (I.prod 𝓘(ℝ)) I Prod.fst (mextDeriv (RoughForm.ofFunction I g)) =
      mextDeriv (RoughForm.ofFunction (I.prod 𝓘(ℝ)) (g ∘ Prod.fst : W × ℝ → ℝ)) :=
    mpullback_mextDeriv_ofFunction mdifferentiable_fst (hg.mdifferentiable (by simp))
  apply Subtype.ext
  simp only [SmoothForm.contactization, map_sub, Submodule.coe_sub, SmoothForm.coe_mpullback]
  rw [hdz, hθ, hθ', map_add, hdg, SmoothForm.mpullback_realLineCoordForm, hsplit]
  abel

end Shift

/-! ### Lifts to the contactization -/

section Lifts

open Module

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {E' H' L : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold J ∞ L]
  {ι : L → W} {h : L → ℝ}

namespace SmoothForm

/-- *Legendrian lifts.* The map $`x \mapsto (\iota x, h x)` is horizontal for the kernel of the
contactization form $`dz - \theta` exactly when {lean}`ι` pulls {lean}`θ` back to $`dh`. -/
theorem isHorizontalMap_contactization_iff (θ : SmoothForm I W ℝ 1) (hι : ContMDiff J I ∞ ι)
    (hh : ContMDiff J 𝓘(ℝ) ∞ h) :
    IsHorizontalMap J θ.contactization.kerDistribution (fun x ↦ (ι x, h x)) ↔
      (mpullback ι hι θ).val = mextDeriv (RoughForm.ofFunction J h) := by
  rw [isHorizontalMap_kerDistribution_iff_mpullback_eq_zero _ (hι.prodMk hh), ← Subtype.coe_inj,
    mpullback_prodMk_contactization θ hι hh, ZeroMemClass.coe_zero, sub_eq_zero, eq_comm]

/-- *Projections of horizontal immersed lifts are immersions.* If the lift
$`x \mapsto (\iota x, h x)` is an immersion which is horizontal for the contact structure
$`\ker (dz - \theta)`, then {lean}`ι` is an immersion: a tangent vector killed by $`d\iota` is
killed by $`dh = \theta \circ d\iota` as well. -/
theorem isImmersion_of_isHorizontalMap_contactization [FiniteDimensional ℝ E] [I.Boundaryless]
    [J.Boundaryless] (θ : SmoothForm I W ℝ 1)
    (himm : Manifold.IsImmersion J (I.prod 𝓘(ℝ)) ∞ (fun x ↦ (ι x, h x)))
    (hhor : IsHorizontalMap J θ.contactization.kerDistribution (fun x ↦ (ι x, h x))) :
    Manifold.IsImmersion J I ∞ ι := by
  have hι : ContMDiff J I ∞ ι := contMDiff_fst.comp himm.contMDiff
  have hh : ContMDiff J 𝓘(ℝ) ∞ h := contMDiff_snd.comp himm.contMDiff
  have hpull := (isHorizontalMap_contactization_iff θ hι hh).1 hhor
  rw [coe_mpullback] at hpull
  have hdh (x : L) (u : TangentSpace J x) :
      mfderiv J 𝓘(ℝ) h x u = θ.val (ι x) ![mfderiv J I ι x u] := by
    have := congr($hpull x ![u])
    rw [_root_.TauCeti.mpullback_apply, mextDeriv_ofFunction_apply] at this
    rw [← this]
    congr 1
    ext j
    fin_cases j
    rfl
  refine hι.isImmersion_of_injective_mfderiv (by simp) fun x v w hvw ↦
    himm.mfderiv_injective (by simp) x ?_
  rw [mfderiv_prodMk (hι.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x)]
  exact Prod.ext hvw ((hdh x v).trans (by rw [hvw]; exact (hdh x w).symm))

end SmoothForm

namespace SmoothTwoForm.IsNondegenerate

variable {σ : SmoothTwoForm I W} {hσ : σ.IsNondegenerate} {θ : SmoothForm I W ℝ 1}

/-- The Legendrian lift $`(\iota, h)` of an exact Lagrangian map {lean}`ι` with primitive {lean}`h`
is horizontal for the kernel of the contactization form $`dz - \theta`. -/
theorem IsExactLagrangianMap.isHorizontalMap_contactization (hL : hσ.IsExactLagrangianMap J θ ι h)
    (hι : ContMDiff J I ∞ ι) :
    IsHorizontalMap J θ.contactization.kerDistribution (fun x ↦ (ι x, h x)) := by
  rw [SmoothForm.isHorizontalMap_contactization_iff θ hι hL.contMDiff_primitive,
    SmoothForm.coe_mpullback]
  exact hL.mpullback_eq

/-- *Projections of horizontal lifts are exact Lagrangian.* Let $`\sigma = -d\theta`. A smooth map
$`\iota : L \to W` with injective differentials from a manifold of half the dimension is an exact
Lagrangian map with smooth primitive {lean}`h` exactly when its lift $`x \mapsto (\iota x, h x)` is
horizontal for the kernel of the contactization form $`dz - \theta`. -/
theorem isExactLagrangianMap_iff_isHorizontalMap_contactization [FiniteDimensional ℝ E]
    (hθ : σ = -mextDerivₗ I 1 θ) (hι : ContMDiff J I ∞ ι) (hh : ContMDiff J 𝓘(ℝ) ∞ h)
    (hinj : ∀ x, Function.Injective (mfderiv J I ι x)) (hdim : 2 * finrank ℝ E' = finrank ℝ E) :
    hσ.IsExactLagrangianMap J θ ι h ↔
      IsHorizontalMap J θ.contactization.kerDistribution (fun x ↦ (ι x, h x)) := by
  rw [isExactLagrangianMap_iff_of_finrank hθ hι hinj hdim,
    SmoothForm.isHorizontalMap_contactization_iff θ hι hh, SmoothForm.coe_mpullback,
    and_iff_right hh]

variable [CompleteSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless]

/-- *The Legendrian lift of an exact Lagrangian immersion.* Let $`\sigma = -d\theta`. If
$`\iota : L \to W` is an immersion from a nonempty manifold which is an exact Lagrangian map with
primitive {lean}`h`, then $`x \mapsto (\iota x, h x)` is a Legendrian immersion for the contact
structure $`\ker (dz - \theta)`. -/
theorem IsExactLagrangianMap.isLegendrianImmersion_contactization [Nonempty L]
    (hθ : σ = -mextDerivₗ I 1 θ) (hL : hσ.IsExactLagrangianMap J θ ι h)
    (hι : Manifold.IsImmersion J I ∞ ι) :
    IsLegendrianImmersion J θ.contactization.kerDistribution (fun x ↦ (ι x, h x)) where
  isContactDistribution :=
    -- The kernel of `dz - θ` is a `C¹` contact structure, which needs a `C²` manifold structure.
    have : IsManifold (I.prod 𝓘(ℝ)) (1 + 1) (W × ℝ) := .of_le (n := ∞) (by norm_num)
    (SmoothForm.isContactForm_contactization_iff.2 (hθ ▸ hσ)).isContactDistribution_kerDistribution
  isImmersion := hι.prodMk hL.contMDiff_primitive (by simp)
  isHorizontalMap := hL.isHorizontalMap_contactization hι.contMDiff
  two_mul_finrank_add_one := by
    rw [finrank_prod, finrank_self, hL.isLagrangianMap.two_mul_finrank
      (hι.mfderiv_injective (by simp) (Classical.arbitrary L))]

/-- *The Legendrian lift of an exact Lagrangian embedding.* Let $`\sigma = -d\theta`. If
$`\iota : L \to W` is a smooth embedding of a nonempty manifold which is an exact Lagrangian map
with primitive {lean}`h`, then $`x \mapsto (\iota x, h x)` is a Legendrian embedding for the contact
structure $`\ker (dz - \theta)`. -/
theorem IsExactLagrangianMap.isLegendrianEmbedding_contactization [Nonempty L]
    (hθ : σ = -mextDerivₗ I 1 θ) (hL : hσ.IsExactLagrangianMap J θ ι h)
    (hι : Manifold.IsSmoothEmbedding J I ∞ ι) :
    IsLegendrianEmbedding J θ.contactization.kerDistribution (fun x ↦ (ι x, h x)) where
  toIsLegendrianImmersion := hL.isLegendrianImmersion_contactization hθ hι.isImmersion
  isEmbedding := .of_comp (hι.isImmersion.contMDiff.continuous.prodMk
    hL.contMDiff_primitive.continuous) continuous_fst hι.isEmbedding

/-- *Projections of Legendrian immersions are exact Lagrangian.* Let $`\sigma = -d\theta`. If the
lift $`x \mapsto (\iota x, h x)` is a Legendrian immersion for the contact structure
$`\ker (dz - \theta)`, then {lean}`ι` is an exact Lagrangian map with primitive {lean}`h`. Together
with {name}`IsExactLagrangianMap.isLegendrianImmersion_contactization`, the Legendrian immersions
into the contactization are exactly the lifts of the exact Lagrangian immersions through their
primitives. -/
theorem _root_.TauCeti.IsLegendrianImmersion.isExactLagrangianMap_contactization
    (hθ : σ = -mextDerivₗ I 1 θ)
    (hL : IsLegendrianImmersion J θ.contactization.kerDistribution (fun x ↦ (ι x, h x))) :
    hσ.IsExactLagrangianMap J θ ι h := by
  have hι := SmoothForm.isImmersion_of_isHorizontalMap_contactization θ hL.isImmersion
    hL.isHorizontalMap
  refine (isExactLagrangianMap_iff_isHorizontalMap_contactization hθ hι.contMDiff
    (contMDiff_snd.comp hL.isImmersion.contMDiff) (hι.mfderiv_injective (by simp)) ?_).2
    hL.isHorizontalMap
  have := hL.two_mul_finrank_add_one
  rw [finrank_prod, finrank_self] at this
  omega

end SmoothTwoForm.IsNondegenerate

end Lifts

namespace CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *The one-jet space is a contact manifold.* On $`J^1 M = T^*M \times \mathbb{R}`, the one-form
$`dz - \lambda`, for the Liouville form $`\lambda` of the cotangent bundle, is a contact form. -/
theorem isContactForm_contactization_liouvilleForm :
    (liouvilleForm I M).contactization.IsContactForm :=
  SmoothForm.isContactForm_contactization_iff.2 <| by
    rw [← symplecticForm_eq_neg_mextDerivₗ]
    exact isSymplectic_symplecticForm.isNondegenerate

end CotangentBundle

end TauCeti
