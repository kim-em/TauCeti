/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cylindrical end of a completion is a symplectization

Let $`\alpha` be a smooth one-form on a boundaryless manifold $`M` whose Liouville field $`Z`,
$`\iota_Z d\alpha = \alpha`, is smooth and complete, with flow $`\psi`. The *Liouville flow map*
$`\Psi : \mathbb{R} \times M \to M`, $`\Psi(t, x) = \psi_t(x)`, pulls $`\alpha` back to the
symplectization form $`e^t \alpha` of {name}`TauCeti.SmoothForm.symplectization`
({forward}`TauCeti.mpullback_globalFlow_uncurry_eq_symplectization`):

$`\Psi^* \alpha = e^t \alpha`.

Indeed $`d\Psi(s, w) = s Z + d\psi_t(w)` at $`(t, x)`. The primitive vanishes on its Liouville
field, $`\alpha(Z) = d\alpha(Z, Z) = 0`, and the flow rescales the primitive,
$`\psi_t^* \alpha = e^t \alpha` ({name}`TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`).
This is the case of a complete field of the same identity for the maximal flow, wherever it is
defined ({name}`TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`). Taking exterior
derivatives, $`\Psi` also pulls $`d\alpha` back to $`d(e^t \alpha)`
({forward}`TauCeti.mpullback_globalFlow_uncurry_mextDerivₗ`).

The identity is natural: for a smooth map $`\iota : S \to M`, the map
$`(t, s) \mapsto \psi_t(\iota s)` pulls $`\alpha` back to the symplectization form
$`e^t \iota^* \alpha` of the restricted form
({forward}`TauCeti.mpullback_globalFlow_comp_eq_symplectization`). The case of interest is the
inclusion $`\iota` of the boundary $`\partial W` of a Liouville domain $`W \subseteq M`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Domain")}`TauCeti.IsLiouvilleDomain`), a
regular level of a defining function; there $`\iota^* \alpha` is a contact form
({name}`TauCeti.IsContactType.isContactForm_mpullback`), so $`d(e^t \iota^* \alpha)` is symplectic.
When $`M` is a completion of $`W`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Completion")}`TauCeti.IsLiouvilleCompletion`),
the map $`(t, y) \mapsto \psi_t(y)` restricts to a bijection from $`(0, \infty) \times \partial W`
onto the complement of $`W`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Completion")}`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ioi_prod_frontier`),
and from $`[0, \infty) \times \partial W` onto the complement of its interior
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Completion")}`TauCeti.IsLiouvilleCompletion.bijOn_flowOf_Ici_prod_frontier`),
and the radial coordinate of the point $`\psi_t(y)` is $`r = e^t`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity")}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf`).
Together these describe the cylindrical end of the completion in the coordinates
$`(r, y) \in (1, \infty) \times \partial W` of its model $`W \cup (\partial W \times [1, \infty))`:
the primitive there is $`r \alpha|\partial W`, the positive half of the symplectization of the
contact manifold $`(\partial W, \alpha|\partial W)`. That the inverse of this parametrization is
smooth is not treated here.

## Main results

* {forward}`TauCeti.mpullback_globalFlow_uncurry_eq_symplectization`: the Liouville flow map pulls
  the primitive back to the symplectization form, $`\Psi^* \alpha = e^t \alpha`.
* {forward}`TauCeti.mpullback_globalFlow_uncurry_mextDerivₗ`: it pulls $`d\alpha` back to
  $`d(e^t \alpha)`.
* {forward}`TauCeti.mpullback_globalFlow_comp_eq_symplectization`,
  {forward}`TauCeti.mpullback_globalFlow_comp_mextDerivₗ`: the same along a smooth map
  $`\iota : S \to M`, with $`\iota^* \alpha` in place of $`\alpha`.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains and their completions).
* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type and their symplectizations).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {Z : (x : M) → TangentSpace I x}

section Flow

open scoped ContDiff

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  (hc : IsCompleteVectorField Z) (hZ : ContMDiff I I.tangent ∞ (T% Z))
  {α : SmoothForm I M ℝ 1}
include hc hZ

/-- *The Liouville flow map pulls the primitive back to the symplectization form.* Let the smooth
complete vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, with flow $`\psi`. Then the map $`(t, x) \mapsto \psi_t(x)` from
$`\mathbb{R} \times M` to {lean}`M` pulls {lean}`α` back to $`e^t \alpha`. -/
theorem mpullback_globalFlow_uncurry_eq_symplectization
    (hZα : (mextDeriv α.val).interior Z = α.val) :
    SmoothForm.mpullback (fun p : ℝ × M ↦ globalFlow Z (hZ.of_le (by simp)) hc p.1 p.2)
      (contMDiff_globalFlow_uncurry hc le_top hZ) α = α.symplectization :=
  Subtype.ext <| funext fun p ↦ by
    rw [SmoothForm.coe_mpullback, ← flowOf_eq_globalFlow]
    simpa using
      mpullback_flowOf_comp_apply_eq_symplectization hZ contMDiff_id hZα (hc.mem_flowDomain _ _)

/-- *The Liouville flow map pulls $`d\alpha` back to $`d(e^t \alpha)`.* Let the smooth complete
vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, with flow $`\psi`. Then the map $`(t, x) \mapsto \psi_t(x)` from
$`\mathbb{R} \times M` to {lean}`M` pulls $`d\alpha` back to $`d(e^t \alpha)`. -/
theorem mpullback_globalFlow_uncurry_mextDerivₗ (hZα : (mextDeriv α.val).interior Z = α.val) :
    SmoothForm.mpullback (fun p : ℝ × M ↦ globalFlow Z (hZ.of_le (by simp)) hc p.1 p.2)
      (contMDiff_globalFlow_uncurry hc le_top hZ) (mextDerivₗ I 1 α) =
      mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization := by
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_globalFlow_uncurry_eq_symplectization hc hZ hZα]

/-- *The Liouville flow out of a submanifold.* Let the smooth complete vector field {lean}`Z` be the
Liouville field of the one-form {lean}`α`, $`\iota_Z d\alpha = \alpha`, with flow $`\psi`, and let
$`\iota : S \to M` be smooth. Then the map $`(t, s) \mapsto \psi_t(\iota s)` from
$`\mathbb{R} \times S` to {lean}`M` pulls {lean}`α` back to the symplectization form
$`e^t \iota^* \alpha` of the restricted form. For the inclusion of the boundary of a Liouville
domain, this identifies the flow-out of the boundary with the symplectization of the boundary. -/
theorem mpullback_globalFlow_comp_eq_symplectization (hZα : (mextDeriv α.val).interior Z = α.val)
    {ι : S → M} (hι : ContMDiff J I ∞ ι) :
    SmoothForm.mpullback (fun p : ℝ × S ↦ globalFlow Z (hZ.of_le (by simp)) hc p.1 (ι p.2))
      ((contMDiff_globalFlow_uncurry hc le_top hZ).comp
        (contMDiff_fst.prodMk (hι.comp contMDiff_snd))) α =
      (SmoothForm.mpullback ι hι α).symplectization :=
  Subtype.ext <| funext fun p ↦ by
    rw [SmoothForm.coe_mpullback, ← flowOf_eq_globalFlow]
    exact mpullback_flowOf_comp_apply_eq_symplectization hZ hι hZα (hc.mem_flowDomain _ _)

/-- *The Liouville flow out of a submanifold pulls $`d\alpha` back to $`d(e^t \iota^* \alpha)`.* Let
the smooth complete vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, with flow $`\psi`, and let $`\iota : S \to M` be smooth. Then the map
$`(t, s) \mapsto \psi_t(\iota s)` from $`\mathbb{R} \times S` to {lean}`M` pulls $`d\alpha` back to
$`d(e^t \iota^* \alpha)`, which is symplectic exactly when $`\iota^* \alpha` is a contact form
({name}`TauCeti.SmoothForm.isSymplectic_mextDerivₗ_symplectization_iff`). -/
theorem mpullback_globalFlow_comp_mextDerivₗ (hZα : (mextDeriv α.val).interior Z = α.val)
    {ι : S → M} (hι : ContMDiff J I ∞ ι) :
    SmoothForm.mpullback (fun p : ℝ × S ↦ globalFlow Z (hZ.of_le (by simp)) hc p.1 (ι p.2))
      ((contMDiff_globalFlow_uncurry hc le_top hZ).comp
        (contMDiff_fst.prodMk (hι.comp contMDiff_snd))) (mextDerivₗ I 1 α) =
      mextDerivₗ (𝓘(ℝ).prod J) 1 (SmoothForm.mpullback ι hι α).symplectization := by
  rw [← SmoothForm.mextDerivₗ_mpullback,
    mpullback_globalFlow_comp_eq_symplectization hc hZ hZα hι]

end Flow

end TauCeti
