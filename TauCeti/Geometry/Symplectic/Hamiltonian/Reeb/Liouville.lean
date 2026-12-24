/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Basic
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Symplectic.Liouville.ContactType
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of the Reeb field on a hypersurface transverse to a Liouville field

Let $`\sigma` be a nondegenerate two-form on a finite-dimensional manifold $`M`, with a primitive
$`d\alpha = \sigma` and a vector field $`Z` contracting to it, $`\iota_Z \sigma = \alpha`. This is
the convention of {name}`TauCeti.IsContactType` and of the Liouville collar
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Collar.Basic")}`TauCeti.exists_continuous_pos_partialDiffeomorph_flowOf_comp`),
which pulls $`\alpha` back to $`e^t \iota^* \alpha`. In the convention $`\sigma = -d\lambda`,
$`\iota_Z \sigma = -\lambda` of exact symplectic manifolds, such as the cotangent bundle with its
Liouville form $`\lambda = p\, dq`, the primitive is $`\alpha = -\lambda`; in Floer-theoretic
conventions it is written $`\lambda_D` with $`\sigma = d\lambda_D` and
$`\iota_Z \sigma = \lambda_D`. So $`\lambda_D = \alpha = -\lambda`, and the contact form of a
hypersurface $`\iota : S \to M` transverse to $`Z` is $`\iota^* \alpha = -\iota^* \lambda`. On the
unit cosphere bundle this is the form $`\alpha_b = -\lambda|_{S^*M}`.

This file determines the direction of the Reeb field of this contact form relative to the
characteristic flow of the hypersurface. Let the tangent images of $`\iota` be the kernels of
$`\operatorname{dK}` for a function $`K`, so that $`X_K` spans the characteristic line, in the
convention $`\iota_{X_K} \sigma = \operatorname{dK}`. Since
$`\alpha(X_K) = \sigma(Z, X_K) = -\operatorname{dK}(Z)`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_of_interior_eq`), the
rescaling $`\theta(X_K)^{-1} X_K` of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback`, applied to
$`\theta = -\alpha`, is explicit:

$`d\iota(R_{\iota^* \alpha}) = -(\operatorname{dK}(Z))^{-1} \cdot X_K`,
$`d\iota(R_{-\iota^* \alpha}) = (\operatorname{dK}(Z))^{-1} \cdot X_K`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_of_interior_eq`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_neg_of_interior_eq`),
where $`\operatorname{dK}(Z) \ne 0` as soon as $`\iota^* \alpha` is a contact form
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_apply_ne_zero_of_interior_eq`). When $`Z`
points towards increasing $`K`, as the outward Liouville field does at the boundary $`\{K = c\}` of
a sublevel set $`\{K \le c\}`, so that $`\operatorname{dK}(Z) > 0`, the Reeb field of
$`\iota^* \alpha = \lambda_D|_S` is a negative multiple of $`X_K`: its flow runs backwards along the
Hamiltonian flow of the outward defining function, while the Reeb field of the opposite form
$`\iota^* \lambda = -\lambda_D|_S` runs forwards. Replacing the primitive $`\lambda_D` by $`\lambda`
keeps the contact hyperplanes and reverses the coorientation and the Reeb field.

For a hypersurface whose transversality is stated through $`K`, by $`\operatorname{dK}(Z) \ne 0`
along $`\iota`, the restriction $`\iota^* \alpha` is a contact form and the formula holds at every
point
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_of_mvfderiv_ne_zero`).

On the unit cosphere bundle, with $`K` the kinetic energy and $`Z = p\, \partial_p` the radial
field, $`\operatorname{dK}(Z) = 1`. The formulas specialize to $`R_{\alpha_g} = X_K` and
$`R_{\alpha_b} = -X_K`, the cogeodesic field and its reverse
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic")}`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_cosphereBundle`,
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic")}`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle`).
On a level $`r = e^t` of the cylindrical end of a Liouville completion, with $`K = r` and
$`\operatorname{dr}(Z) = r`, the restricted primitive has Reeb field $`-X_r / r`; this is the
rescaled form of
{name (scope := "TauCeti.Geometry.Symplectic.Liouville.Reeb")}`TauCeti.IsLiouvilleCompletion.mfderiv_flowOf_comp_reebVectorField`,
by which the Liouville flow carries the Reeb field of the boundary form to $`-X_r`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_apply_ne_zero_of_interior_eq`: on a
  hypersurface of contact type, $`\operatorname{dK}(Z) \ne 0`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_of_interior_eq`:
  the Reeb field of $`\iota^* \alpha` is carried to $`-(\operatorname{dK}(Z))^{-1} \cdot X_K`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_neg_of_interior_eq`:
  the Reeb field of $`-\iota^* \alpha` is carried to $`(\operatorname{dK}(Z))^{-1} \cdot X_K`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_reebVectorField_mpullback_of_mvfderiv_ne_zero`:
  the same formula for a hypersurface transverse to a Liouville field, with contactness derived.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type and their characteristic line fields).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2 (the primitive $`-\lambda` of the
  canonical form and the boundary of the unit codisc bundle).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {σ : SmoothTwoForm I M}

variable [IsManifold J 2 S]

/-- $`(-\alpha)(X_K) = \operatorname{dK}(z)` where $`\iota_z \sigma = \alpha`. -/
private theorem neg_apply_hamiltonianVectorField_of_interior_eq (hσ : σ.IsNondegenerate)
    {α : SmoothForm I M ℝ 1} {x : M} {z : TangentSpace I x}
    (hzα : ∀ v, σ.val x ![z, v] = α.val x ![v]) (K : M → ℝ) :
    (-α).val x ![σ.hamiltonianVectorField K x] = mvfderiv I K x z := by
  rw [Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply,
    hσ.apply_hamiltonianVectorField_of_interior_eq hzα, neg_neg]

/-- *A Liouville vector is transverse to a hypersurface of contact type.* Let $`\sigma = d\alpha` at
{lean}`ι s` be nondegenerate and let {lean}`z` be a tangent vector with $`\iota_z \sigma = \alpha`
at {lean}`ι s`, such as the value of a Liouville field of {lean}`α`. If the tangent image of
$`\iota : S \to M` at {lean}`s` is the kernel of $`\operatorname{dK}` and the restriction
$`\iota^* \alpha` is a contact form, then $`\operatorname{dK}(z) \ne 0`: the vector {lean}`z` is not
tangent to the hypersurface. -/
theorem IsNondegenerate.mvfderiv_apply_ne_zero_of_interior_eq (hσ : σ.IsNondegenerate)
    {α : SmoothForm I M ℝ 1} {ι : S → M} (hι : ContMDiff J I ∞ ι)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) {K : M → ℝ} {s : S}
    (hdα : mextDeriv α.val (ι s) = σ.val (ι s)) {z : TangentSpace I (ι s)}
    (hzα : ∀ v, σ.val (ι s) ![z, v] = α.val (ι s) ![v])
    (hK : (mfderiv J I ι s).range = (mvfderiv I K (ι s)).ker) :
    mvfderiv I K (ι s) z ≠ 0 := by
  rw [← neg_apply_hamiltonianVectorField_of_interior_eq hσ hzα]
  exact hσ.apply_hamiltonianVectorField_ne_zero hι
    ((SmoothForm.isContactForm_mpullback_neg_iff hι α).2 hα)
    (by rw [Submodule.coe_neg, mextDeriv_neg, Pi.neg_apply, hdα]) hK

/-- *The Reeb field of the opposite boundary form runs along the Hamiltonian flow.* Let
$`\sigma = d\alpha` at {lean}`ι s` be nondegenerate and let {lean}`z` be a tangent vector with
$`\iota_z \sigma = \alpha` at {lean}`ι s`, such as the value of a Liouville field of {lean}`α`. If
the tangent image of $`\iota : S \to M` at {lean}`s` is the kernel of $`\operatorname{dK}` and the
restriction $`\iota^* \alpha` is a contact form, then the differential of {lean}`ι` sends the Reeb
vector field of $`-\iota^* \alpha` to $`(\operatorname{dK}(z))^{-1} \cdot X_K`.

In the convention $`\sigma = -d\lambda`, $`\iota_z \sigma = -\lambda`, this is the Reeb field of
$`\iota^* \lambda`. -/
theorem IsNondegenerate.mfderiv_reebVectorField_mpullback_neg_of_interior_eq
    (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1} {ι : S → M} (hι : ContMDiff J I ∞ ι)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) {K : M → ℝ} {s : S}
    (hdα : mextDeriv α.val (ι s) = σ.val (ι s)) {z : TangentSpace I (ι s)}
    (hzα : ∀ v, σ.val (ι s) ![z, v] = α.val (ι s) ![v])
    (hK : (mfderiv J I ι s).range = (mvfderiv I K (ι s)).ker) :
    mfderiv J I ι s ((SmoothForm.mpullback ι hι (-α)).reebVectorField s) =
      (mvfderiv I K (ι s) z)⁻¹ • σ.hamiltonianVectorField K (ι s) := by
  rw [hσ.mfderiv_reebVectorField_mpullback hι
    ((SmoothForm.isContactForm_mpullback_neg_iff hι α).2 hα)
    (by rw [Submodule.coe_neg, mextDeriv_neg, Pi.neg_apply, hdα]) hK,
    neg_apply_hamiltonianVectorField_of_interior_eq hσ hzα]

/-- *The Reeb field of a hypersurface transverse to a Liouville field runs against the Hamiltonian
flow.* Let $`\sigma = d\alpha` at {lean}`ι s` be nondegenerate and let {lean}`z` be a tangent vector
with $`\iota_z \sigma = \alpha` at {lean}`ι s`, such as the value of a Liouville field of {lean}`α`.
If the tangent image of $`\iota : S \to M` at {lean}`s` is the kernel of $`\operatorname{dK}` and
the restriction $`\iota^* \alpha` is a contact form, then the differential of {lean}`ι` sends the
Reeb vector field of $`\iota^* \alpha` to $`-(\operatorname{dK}(z))^{-1} \cdot X_K`.

So where $`\operatorname{dK}(z) > 0`, as for the outward Liouville field on the boundary of
$`\{K \le c\}`, the Reeb field of $`\iota^* \alpha` is a negative multiple of $`X_K`. In the
convention $`\sigma = -d\lambda`, $`\iota_z \sigma = -\lambda`, this is the Reeb field of
$`-\iota^* \lambda`. -/
theorem IsNondegenerate.mfderiv_reebVectorField_mpullback_of_interior_eq
    (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1} {ι : S → M} (hι : ContMDiff J I ∞ ι)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) {K : M → ℝ} {s : S}
    (hdα : mextDeriv α.val (ι s) = σ.val (ι s)) {z : TangentSpace I (ι s)}
    (hzα : ∀ v, σ.val (ι s) ![z, v] = α.val (ι s) ![v])
    (hK : (mfderiv J I ι s).range = (mvfderiv I K (ι s)).ker) :
    mfderiv J I ι s ((SmoothForm.mpullback ι hι α).reebVectorField s) =
      -(mvfderiv I K (ι s) z)⁻¹ • σ.hamiltonianVectorField K (ι s) := by
  have h := hσ.mfderiv_reebVectorField_mpullback_neg_of_interior_eq hι hα hdα hzα hK
  rw [map_neg, hα.reebVectorField_neg, map_neg] at h
  rw [neg_smul, ← h, neg_neg]

/-- *The Reeb field of a hypersurface transverse to a Liouville field.* Let {lean}`σ` be a
nondegenerate two-form with primitive {lean}`α`, $`d\alpha = \sigma` along {lean}`ι`, and let
{lean}`Z` be a vector field with $`\iota_Z \sigma = \alpha` along {lean}`ι`, such as a Liouville
field of {lean}`α`. Let $`\iota : S \to M` be a smooth map with injective differentials from a
manifold of one dimension less, whose tangent images are the kernels of $`\operatorname{dK}`, and
suppose {lean}`Z` is transverse to it, $`\operatorname{dK}(Z) \ne 0` along {lean}`ι`. Then
$`\iota^* \alpha` is a contact form
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.isContactForm_mpullback_of_interior_eq`), and the
differential of {lean}`ι` sends its Reeb vector field to $`-(\operatorname{dK}(Z))^{-1} \cdot X_K`.
-/
theorem IsNondegenerate.mfderiv_reebVectorField_mpullback_of_mvfderiv_ne_zero
    (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
    {ι : S → M} (hι : ContMDiff J I ∞ ι) (hιs : ∀ s, Function.Injective (mfderiv J I ι s))
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) {K : M → ℝ}
    (hdα : ∀ s, mextDeriv α.val (ι s) = σ.val (ι s))
    (hZα : ∀ s v, σ.val (ι s) ![Z (ι s), v] = α.val (ι s) ![v])
    (hK : ∀ s, (mfderiv J I ι s).range = (mvfderiv I K (ι s)).ker)
    (hKZ : ∀ s, mvfderiv I K (ι s) (Z (ι s)) ≠ 0) (s : S) :
    mfderiv J I ι s ((SmoothForm.mpullback ι hι α).reebVectorField s) =
      -(mvfderiv I K (ι s) (Z (ι s)))⁻¹ • σ.hamiltonianVectorField K (ι s) := by
  refine hσ.mfderiv_reebVectorField_mpullback_of_interior_eq hι
    (hσ.isContactForm_mpullback_of_interior_eq hι hιs hdim hdα (z := fun s ↦ Z (ι s))
      (fun s' hZ ↦ hKZ s' ?_) hZα) (hdα s) (hZα s) (hK s)
  rwa [hK s', LinearMap.mem_ker] at hZ

end SmoothTwoForm

end TauCeti
