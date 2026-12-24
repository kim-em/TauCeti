/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville collars in the convention $`\omega = -d\theta`

Two sign conventions for exact symplectic forms are in use. In the convention of an exact symplectic
manifold, used for the canonical form $`\omega = -d\lambda` of a cotangent bundle, a primitive
$`\theta` of the form satisfies $`\omega = -d\theta`, and its Liouville field $`Z` is defined by
$`\iota_Z \omega = -\theta`. In the convention of Liouville domains in Floer theory,
$`\omega = d\theta_D` and $`\iota_Z \omega = \theta_D`. The two are related by
$`\theta_D = -\theta`: the equations $`\omega = -d\theta`, $`\iota_Z \omega = -\theta` and
$`\omega = d\theta_D`, $`\iota_Z \omega = \theta_D` are the same equations, and they define the same
Liouville field $`Z`, the same local flow and the same hypersurfaces of contact type. The predicates
{name}`TauCeti.IsContactType`, {name}`TauCeti.IsRestrictedContactType` and
{name (scope := "TauCeti.Geometry.Symplectic.Liouville.Domain")}`TauCeti.IsLiouvilleDomain`, and the
collar theorems of {module}`TauCeti.Geometry.Symplectic.Liouville.Collar.Basic`, are stated in the
second convention. This file states the collar theorem in the first, building on the
first-convention contact-type results of
{module}`TauCeti.Geometry.Symplectic.Liouville.ContactType`. (In Lean, $`\lambda` is a keyword, so
the primitive is called $`\theta`.)

* *Contact type.* If $`d\theta = -\omega`, a hypersurface $`\iota : S \to M` is of restricted
  contact type for $`\omega` with primitive $`-\theta` exactly when some smooth vector field $`Z`
  with $`\iota_Z \omega = -\theta` is transverse along $`\iota`
  ({name}`TauCeti.isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg`).
* *The boundary form and its Reeb field.* For an immersed hypersurface $`\iota` transverse to such a
  $`Z`, with $`\omega` nondegenerate, the boundary form $`\alpha = -\theta|_S = \theta_D|_S` is a
  contact form ({name}`TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`). The restriction
  $`\theta|_S = -\alpha` is a contact form too ({name}`TauCeti.SmoothForm.isContactForm_neg_iff`),
  but its Reeb field is $`-R_{\alpha}`
  ({name (scope := "TauCeti.Geometry.Contact.Reeb")}`TauCeti.SmoothForm.IsContactForm.reebVectorField_neg`).
  So the two conventions have the same boundary contact form $`\alpha`, with the same Reeb field,
  while the boundary form $`+\theta|_S` would run the Reeb flow backwards.
* *The collar.* The local flow map $`\Phi(t, s) = \varphi_t(\iota s)` of $`Z` is a diffeomorphism
  from a collar $`\{(t, s) \mid |t| < \varepsilon(s)\}` of $`\{0\} \times S` onto an open
  neighbourhood of $`\iota(S)`, and it pulls $`-\theta` back to $`e^t \alpha`, $`\theta` back to
  $`e^t \theta|_S`, and $`\omega` back to $`d(e^t \alpha)`
  ({forward}`TauCeti.exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization`). In
  the Floer convention this is the collar identity $`\Phi^* \theta_D = e^t \alpha`.

For the unit codisc bundle $`D\cdot Q` of a compact Riemannian manifold, which is a Liouville domain
for the primitive $`\theta_D = -\lambda`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`)
with boundary $`S\cdot Q`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.frontier_codiscBundle`),
the boundary form is $`\alpha_b = -\lambda|_{S^*Q}`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType")}`TauCeti.CotangentBundle.isContactForm_mpullback_neg_liouvilleForm_cosphereBundle`),
and the Reeb field of $`\lambda|_{S^*Q}` is the opposite one
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic")}`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle`).

The theorems are stated with the letter $`\sigma` for the symplectic form, since $`\omega` is
notation for analytic smoothness in the {name}`ContDiff` scope.

## Main results

* {forward}`TauCeti.exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization`: the
  Liouville collar in the convention $`\sigma = -d\theta`.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.2 (the canonical form $`\omega = -d\alpha` of a cotangent bundle).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2 (Liouville domains, with
  $`\omega = d\theta_D`).
-/

public section

open Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}

variable {Z : (x : M) → TangentSpace I x}
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] [TopologicalSpace.PseudoMetrizableSpace S]

/-- *The Liouville collar in the convention $`\sigma = -d\theta`.* Let {lean}`σ` be a nondegenerate
two-form with $`\sigma = -d\theta`, let {lean}`Z` be a smooth vector field with
$`\iota_Z \sigma = -\theta`, and let $`\iota : S \to M` be a smooth embedding, transverse to
{lean}`Z`, of a boundaryless manifold of one dimension less, so that $`\alpha = \iota^* (-\theta)`
is a contact form ({name}`TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`). Then for some
positive continuous width $`\varepsilon : S \to \mathbb{R}` the local flow map
$`\Phi(t, s) = \varphi_t(\iota s)` of {lean}`Z`, so with $`\Phi(0, s) = \iota s`, is a
diffeomorphism from $`\{(t, s) \mid |t| < \varepsilon(s)\}` onto an open subset of {lean}`M`, which
pulls $`-\theta` back to $`e^t \alpha`, {lean}`θ` back to $`e^t \iota^* \theta`, and {lean}`σ` back
to $`d(e^t \alpha)`.

In the convention $`\sigma = d\theta_D` the first of these is the collar identity
$`\Phi^* \theta_D = e^t \alpha`. -/
theorem exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {θ : SmoothForm I M ℝ 1}
    (hθ : mextDeriv θ.val = -σ.val) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
    (hZθ : RoughForm.interior Z σ.val = -θ.val) (hZι : IsTransverseAlong J Z ι)
    (hι : ContMDiff J I ∞ ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hιe : Topology.IsInducing ι)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε : C(S, ℝ), (∀ s, 0 < ε s) ∧ ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = {p : ℝ × S | |p.1| < ε p.2} ∧
      (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ (-θ.val) p =
        (SmoothForm.mpullback ι hι (-θ)).symplectization.val p) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ θ.val p =
        (SmoothForm.mpullback ι hι θ).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ σ.val p =
        mextDeriv (SmoothForm.mpullback ι hι (-θ)).symplectization.val p := by
  have hα := isContactForm_mpullback_neg_of_mextDeriv_eq_neg hσ hθ hZ hZθ hZι hι hιs hdim
  -- In the convention `σ = dθ_D`, `-θ` is a primitive of `σ` and `Z` is its Liouville field.
  have hdθ : mextDeriv (-θ).val = σ.val := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, hθ, neg_neg]
  have hZα : (mextDeriv (-θ).val).interior Z = (-θ).val := by
    rw [hdθ, NegMemClass.coe_neg, hZθ]
  obtain ⟨ε, hε, Φ, hs, hΦ, hΦα, hΦdα⟩ :=
    exists_continuous_pos_partialDiffeomorph_flowOf_comp hZ hι hdim hZα hα hιe
  have hneg : SmoothForm.mpullback ι hι θ = -SmoothForm.mpullback ι hι (-θ) := by
    rw [map_neg, neg_neg]
  refine ⟨ε, hε, Φ, hs, hΦ, hΦα, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · -- Pullback is linear, and the symplectization form of `-β` is minus that of `β`.
    have h := hΦα p hp
    rw [NegMemClass.coe_neg, map_neg] at h
    rw [hneg, SmoothForm.symplectization_neg, NegMemClass.coe_neg, Pi.neg_apply, ← h,
      Pi.neg_apply, neg_neg]
  · have h := hΦdα p hp
    rwa [hdθ] at h

end TauCeti
