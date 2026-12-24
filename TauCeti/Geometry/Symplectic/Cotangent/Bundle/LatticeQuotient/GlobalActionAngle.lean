/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.DevelopingMap
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PeriodLattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
import scripts.DocRoles

set_option doc.verso true

/-!
# No global action–angle coordinates on $`T\cdot B/\Lambda` over a non-injective developing map

Let $`\alpha` be a global frame of closed one-forms on a connected boundaryless base $`B`, with
$`\alpha_i = p' \cdot d a_i` for a map $`a : B \to \mathbb{R}^{\iota}`, the developing map of the
torus bundle $`T^*B/\Lambda`, that is {name}`TauCeti.CotangentBundle.LatticeQuotient` applied to
$`\alpha` and $`h\alpha`. If $`a` is not injective, then $`T\cdot B/\Lambda` has no global
action–angle coordinates, for any period $`p > 0` of the angles
({forward}`TauCeti.CotangentBundle.LatticeQuotient.not_exists_injective_actionAngle_of_not_injective`).

The actions $`J` of such coordinates would be injective
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.injective_of_actionAngle)}`IsLagrangianFibration.injective_of_actionAngle`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), and the covectors $`p \cdot dJ_i`
would span the period lattice
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_eq_closure_of_actionAngle)}`IsLagrangianTorusFibration.periodLattice_eq_closure_of_actionAngle`),
which is $`\Lambda` ({name}`TauCeti.CotangentBundle.LatticeQuotient.periodLattice_eq_closure`).
After rescaling $`J` by $`p / p'`, this contradicts
{name}`TauCeti.CotangentBundle.LatticeQuotient.not_injective_of_mem_span`.

The statement combines Duistermaat's criterion for general fibrations, which is downstream of
{name}`TauCeti.CotangentBundle.LatticeQuotient.not_injective_of_mem_span`, with the period lattice
of $`T\cdot B/\Lambda`, so it lives in its own file. An explicit example is the polar rectangle
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.PolarRectangle")}`TauCeti.not_exists_injective_actionAngle_polarRectangle`).

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706.
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (Duistermaat's criterion).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle.LatticeQuotient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type*}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [PreconnectedSpace B]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → SmoothForm I B ℝ 1}
  (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)
  (hclosed : ∀ i, (α i).IsClosed)

/-- *A non-injective developing map rules out global action–angle coordinates.* Let {lean}`α` be a
global frame of closed one-forms with $`\alpha_i = p' \cdot d a_i`, for $`p' \ne 0` and a $`C^1` map
{lean}`a` which is not injective, on a preconnected base. Then for every period $`p > 0` no
injective local diffeomorphism $`\Phi` from the torus bundle $`T\cdot B/\Lambda` into
$`T^*(\mathbb{R}/p\mathbb{Z})^{\iota}` pulls the canonical symplectic form back to the symplectic
form of $`T\cdot B/\Lambda` and has actions $`J \circ \pi` for some $`J : B \to \mathbb{R}^{\iota}`.
-/
theorem not_exists_injective_actionAngle_of_not_injective {p' : ℝ} (hp' : p' ≠ 0)
    {a : B → ι → ℝ} (ha : ContMDiff I 𝓘(ℝ, ι → ℝ) 1 a)
    (hαa : ∀ i x v, SmoothForm.degreeOneEquiv (α i) x v = p' * mfderiv I 𝓘(ℝ, ι → ℝ) a x v i)
    (hna : ¬ Injective a) (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ (J : B → ι → ℝ)
      (Φ : LatticeQuotient α hα →
        CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff (CotangentBundle.symplecticForm
            (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
          symplecticForm hα hclosed ∧
        ∀ y, torusActions p (Φ y) = J (proj hα y) := by
  rintro ⟨J, Φ, hΦ, hΦi, hΦσ, hΦJ⟩
  have h := isLagrangianTorusFibration_proj hα hclosed
  have hσc := (isSymplectic_symplecticForm hα hclosed).isClosed
  have hJ := h.isSubmersion.contMDiff_of_actionAngle p hΦJ h.surjective hΦ.contMDiff
  have hc : p / p' ≠ 0 := div_ne_zero (Fact.out : 0 < p).ne' hp'
  have hJ' : ContMDiff I 𝓘(ℝ, ι → ℝ) 1 (fun x ↦ (p / p') • J x) :=
    (contDiff_const_smul (p / p')).contMDiff.comp (hJ.of_le (by simp))
  -- The rescaled actions `J' = (p / p') • J` are injective, since `J` is.
  refine not_injective_of_mem_span hα hp' ha hαa hJ' (fun x i ↦ ?_)
    hna ((smul_right_injective _ hc).comp
      (h.injective_of_actionAngle p hΦ hΦJ h.surjective h.isCompact_preimage_singleton hΦi))
  -- `p' • dJ'_i = p • dJ_i` is a period, and the period lattice is `Λ`.
  have hdJ : mfderiv I 𝓘(ℝ, ι → ℝ) (fun x ↦ (p / p') • J x) x =
      (p / p') • mfderiv I 𝓘(ℝ, ι → ℝ) J x :=
    (((hJ x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul _).mfderiv
  have hper : p • (ContinuousLinearMap.proj i).comp
      (mfderiv I 𝓘(ℝ, ι → ℝ) J x) ∈ h.periodLattice hσc x := by
    rw [h.periodLattice_eq_closure_of_actionAngle p hσc hΦ hΦσ hΦJ x hΦi.injOn]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  rw [periodLattice_eq_closure hα hclosed x] at hper
  have hscale (L : E →L[ℝ] ι → ℝ) : p' • (ContinuousLinearMap.proj i).comp
      ((p / p') • L) = p • (ContinuousLinearMap.proj i).comp L := by
    rw [ContinuousLinearMap.comp_smul, smul_smul, mul_div_cancel₀ _ hp']
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure, hdJ]
  exact (hscale (mfderiv I 𝓘(ℝ, ι → ℝ) J x)).symm ▸ hper

end TauCeti.CotangentBundle.LatticeQuotient
