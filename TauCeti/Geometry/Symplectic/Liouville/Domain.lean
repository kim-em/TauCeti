/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.ContactType
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville domains

A *Liouville domain* is a compact exact symplectic manifold with boundary whose Liouville vector
field points outwards along the boundary. Here it is a compact domain $`W` with smooth boundary in
the interior of an ambient manifold $`M`, carrying a nondegenerate two-form $`\omega` and a
primitive $`\alpha`, $`d\alpha = \omega` ({forward}`TauCeti.IsLiouvilleDomain`):

* the smooth vector field $`Z` with $`\iota_Z \omega = \alpha`, the *Liouville field* of $`\alpha`,
  exists;
* $`W = \{f \le c\}` for a continuous function $`f`, smooth at the points of the level $`f^{-1}(c)`,
  with $`\operatorname{df}(Z) > 0` along that level.

The last condition says that $`Z` points strictly outwards along $`f^{-1}(c)`, and makes $`c` a
regular value of $`f`. So $`f^{-1}(c)` is a smooth hypersurface, and it is the boundary of $`W`: on
a manifold without boundary, the frontier of $`W` is exactly the level
({name}`TauCeti.frontier_setOf_le_eq_of_mvfderiv_pos`). The primitive is part of the data, as for
hypersurfaces of contact type, and the ambient form $`\omega` is then symplectic
({forward}`TauCeti.IsLiouvilleDomain.isSymplectic`). Since $`\omega` is smooth and closed, the
Liouville field of $`\alpha` is a Liouville vector field of $`\omega`, $`L_Z \omega = \omega`
({forward}`TauCeti.IsLiouvilleDomain.isLiouvilleVectorField`, from
{name}`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`).

The boundary of a Liouville domain, with the atlas of a regular level, is a hypersurface of
restricted contact type with primitive $`\alpha`
({forward}`TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`). The basic example is the unit
codisc bundle of a compact Riemannian manifold, with the canonical symplectic form and the primitive
$`-\lambda` of the cotangent bundle
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`).

## Main definitions

* {forward}`TauCeti.IsLiouvilleDomain`: a compact domain whose boundary is crossed outwards by the
  Liouville field of an explicit primitive of a nondegenerate form.

## Main results

* {forward}`TauCeti.IsLiouvilleDomain.isSymplectic`: the ambient form is symplectic.
* {forward}`TauCeti.IsLiouvilleDomain.isLiouvilleVectorField`: the Liouville field of $`\alpha` is a
  Liouville vector field of $`\omega`.
* {forward}`TauCeti.IsLiouvilleDomain.exists_sublevel_of_interior_eq`: every vector field $`Z` with
  $`\iota_Z \omega = \alpha` points strictly out of a Liouville domain along its boundary.
* {forward}`TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`: the boundary is a regular
  level of a defining function, and is of restricted contact type.
* {forward}`TauCeti.not_isLiouvilleDomain_neg_of_mextDeriv_eq`: if $`d\alpha = \omega`, then
  $`-\alpha` is not the primitive of any Liouville domain for $`\omega`.

## References

* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains).
* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains and their completions).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

open Bundle Module Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

/-- A subset {lean}`W` of a manifold {lean}`M` is a *Liouville domain* for the smooth two-form
{lean}`ω`, with primitive {lean}`α`, when {lean}`ω` is nondegenerate, $`d\alpha = \omega`, {lean}`W`
is compact and lies in the interior of {lean}`M`, and the Liouville field of {lean}`α` points
strictly outwards along the boundary of {lean}`W`: some smooth vector field $`Z` with
$`\iota_Z \omega = \alpha` and some continuous function $`f` and value $`c` satisfy
$`W = \{f \le c\}`, with $`f` smooth and $`\operatorname{df}(Z) > 0` at every point of the level
$`f^{-1}(c)`. The nondegeneracy of {lean}`ω` makes $`Z` unique, and the condition along $`f^{-1}(c)`
makes $`c` a regular value of $`f`, so that {lean}`W` is a compact domain with smooth boundary
$`f^{-1}(c)`. -/
structure IsLiouvilleDomain (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (W : Set M) :
    Prop where
  /-- The two-form of a Liouville domain is nondegenerate. -/
  isNondegenerate : ω.IsNondegenerate
  /-- The one-form of a Liouville domain is a primitive of its two-form. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- A Liouville domain is compact. -/
  isCompact : IsCompact W
  /-- A Liouville domain lies in the interior of the ambient manifold. -/
  subset_interior : W ⊆ I.interior M
  /-- The Liouville field of the primitive points strictly outwards along the boundary, the level
  $`f^{-1}(c)` of a continuous function $`f` with $`W = \{f \le c\}` that is smooth along the level.
-/
  exists_liouville_outward : ∃ Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧ RoughForm.interior Z ω.val = α.val ∧
      ∃ (f : M → ℝ) (c : ℝ), Continuous f ∧ W = {x | f x ≤ c} ∧
        ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) f x ∧ 0 < mvfderiv I f x (Z x)

namespace IsLiouvilleDomain

/-- *The ambient form of a Liouville domain is symplectic*: it is nondegenerate by definition,
and closed because it is exact. -/
theorem isSymplectic (h : IsLiouvilleDomain ω α W) : ω.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- A Liouville domain is closed, as a sublevel set of a continuous function. -/
theorem isClosed (h : IsLiouvilleDomain ω α W) : IsClosed W := by
  obtain ⟨-, -, -, f, c, hf, rfl, -⟩ := h.exists_liouville_outward
  exact isClosed_le hf continuous_const

/-- *The Liouville field of a Liouville domain is smooth*: the vector field {lean}`Z` with
$`\iota_Z \omega = \alpha`, unique since {lean}`ω` is nondegenerate, is a smooth section of the
tangent bundle. -/
theorem contMDiff_of_interior_eq (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) := by
  obtain ⟨Z', hZ's, hZ', -⟩ := h.exists_liouville_outward
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- *The Liouville field of a Liouville domain is a Liouville vector field* of the ambient form,
$`L_Z \omega = \omega`: the form is exact, $`\omega = d\alpha`, and $`\iota_Z d\alpha = \alpha`. -/
theorem isLiouvilleVectorField (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : IsLiouvilleVectorField ω.val Z := by
  have := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((h.contMDiff_of_interior_eq hZ).mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
  rwa [h.mextDeriv_eq] at this

/-- *The Liouville field points out of a Liouville domain.* If $`\iota_Z \omega = \alpha`, then
$`W = \{f \le c\}` for a continuous function $`f`, smooth along the level $`f^{-1}(c)`, with
$`\operatorname{df}(Z) > 0` there. -/
theorem exists_sublevel_of_interior_eq (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ∃ (f : M → ℝ) (c : ℝ), Continuous f ∧ W = {x | f x ≤ c} ∧
      ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) f x ∧ 0 < mvfderiv I f x (Z x) := by
  obtain ⟨Z', -, hZ', hout⟩ := h.exists_liouville_outward
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- *The boundary of a Liouville domain is of restricted contact type.* On a finite-dimensional
manifold without boundary, a Liouville domain {lean}`W` is the sublevel set $`\{f \le c\}` of a
function $`f`, $`C^1` along the level $`f^{-1}(c)`, of which $`c` is a regular value; the frontier
of {lean}`W` is exactly the level; and the level, with its atlas
{name}`TauCeti.regularLevelChartedSpace`, is a hypersurface of restricted contact type for the
primitive {lean}`α`. -/
theorem exists_isRestrictedContactType [I.Boundaryless] [FiniteDimensional ℝ E]
    (h : IsLiouvilleDomain ω α W) :
    ∃ (f : M → ℝ) (c : ℝ) (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
      (hreg : IsRegularValue I 𝓘(ℝ) f c), W = {x | f x ≤ c} ∧ frontier W = {x | f x = c} ∧
        letI := regularLevelChartedSpace (n := finrank ℝ E - 1) hf hreg (by rw [finrank_self])
        IsRestrictedContactType 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ω.val α.val
          (Subtype.val : {x : M // f x = c} → M) := by
  obtain ⟨Z, hZ, hZα, f, c, hfc, rfl, hf⟩ := h.exists_liouville_outward
  have hf1 : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x := fun x hx ↦ (hf x hx).1.of_le (by simp)
  -- The positive number `df(Z)` is a nonzero value of the differential of `f`.
  have hreg : IsRegularValue I 𝓘(ℝ) f c := isRegularValue_iff.2 fun x hx ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ (hf x hx).2.ne' (by simp [h0])
  refine ⟨f, c, hf1, hreg, rfl, frontier_setOf_le_eq_of_mvfderiv_pos hfc
    (fun x hx ↦ (hf x hx).2), ?_⟩
  let := regularLevelChartedSpace (n := finrank ℝ E - 1) hf1 hreg (by rw [finrank_self])
  -- `mvfderiv` is `mfderiv` read in `ℝ`, so `df(Z) > 0` is transversality to the level.
  exact isRestrictedContactType_iff.2 ⟨h.mextDeriv_eq, Z, hZ, hZα,
    (isTransverseAlong_coe_scalarRegularLevel_iff hf1 hreg).2 fun x hx ↦ by
      rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
        NormedSpace.fromTangentSpace_symm_apply]
      exact (hf x hx).2.ne'⟩

end IsLiouvilleDomain

/-- *The sign of the primitive matters.* If $`d\alpha = \omega` for a two-form {lean}`ω` on a
nonempty manifold of positive dimension, then no set is a Liouville domain for {lean}`ω` with the
primitive $`-\alpha`: its differential is $`-\omega`, which is not {lean}`ω` since the two-form of a
Liouville domain is nondegenerate. -/
theorem not_isLiouvilleDomain_neg_of_mextDeriv_eq [Nonempty M] [Nontrivial E]
    (hα : mextDeriv α.val = ω.val) (W : Set M) :
    ¬ IsLiouvilleDomain ω (-α) W := by
  intro h
  have hneg := h.mextDeriv_eq
  rw [NegMemClass.coe_neg, mextDeriv_neg, hα] at hneg
  -- Some tangent vector `v ≠ 0` pairs nontrivially with some `w`, which contradicts `-ω = ω`.
  set x := Classical.arbitrary M
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, v ≠ 0 := exists_ne (0 : E)
  obtain ⟨w, hw⟩ : ∃ w, SmoothBundleForm.eval₂ ω x v w ≠ 0 := by
    by_contra! h0
    exact hv (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h.isNondegenerate x v h0)
  have hvw := congrArg (fun φ ↦ φ x ![v, w]) hneg
  simp only [Pi.neg_apply, _root_.neg_apply] at hvw
  rw [SmoothBundleForm.eval₂_apply] at hw
  exact hw (by linarith)

end TauCeti
