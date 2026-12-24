/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.DarbouxChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Darboux.Momenta
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Darboux charts in which commuting functions are the momenta

Let $`\sigma` be a symplectic form on a manifold $`M` of dimension $`2n`, with the conventions
$`\iota_{X_f} \sigma = df` and $`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`, and let
$`F = (F_1, \ldots, F_n) : M \to \mathbb{R}^n` be smooth, with pairwise Poisson-commuting components
near a point $`x` and independent differentials at $`x`. This file proves the case $`k = n` of the
*Carathéodory–Jacobi–Lie theorem*: near $`x` there are Darboux coordinates $`(q, p)` with momenta
$`p = F`. Precisely, there is a smooth partial diffeomorphism $`\operatorname{chart}` from $`M` to
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` with $`\operatorname{chart}(x) = (0, F(x))`,
second component $`F`, and pulling $`\sum_i dq_i \wedge dp_i` back to $`\sigma`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_eq`). No compactness of the
levels of $`F` and no completeness of the Hamiltonian vector fields is needed, in contrast with the
local action-angle coordinates near a compact regular level.

The general theorem allows any number $`k \le n` of functions: $`k` smooth functions
$`F_1, \ldots, F_k` which Poisson-commute near $`x` and have independent differentials at $`x` are
the first $`k` momenta $`p_1, \ldots, p_k` of Darboux coordinates near $`x`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_castLE_eq`). On a boundaryless
Hausdorff manifold the family extends to $`n` such functions
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_isRegularPoint_castLE`), to which the case
$`k = n` applies. The conjugate coordinates $`q_i` are canonical: in any Darboux chart the
Hamiltonian vector field of the momentum $`p_j` is the coordinate field $`\partial/\partial q_j`
({forward}`PartialDiffeomorph.mvfderiv_hamiltonianVectorField_eq_of_eval₂_eq`): the differential of
the chart sends $`X_{F_i}` to the constant vector $`(e_i, 0)`.

The proof has two steps.

* *A flow box.* The Hamiltonian vector fields $`X_{F_i}` commute near $`x`, since
  $`[X_{F_i}, X_{F_j}] = -X_{\{F_i, F_j\}}`, and they are independent at $`x`. A chart $`\varphi`
  straightening them to constant vectors $`u_i`, followed by a linear form $`T` with $`T u_i = e_i`,
  gives the map $`y \mapsto (T(\varphi y), F y)`. Its differential sends $`X_{F_i}` to $`(e_i, 0)`,
  because $`dF_j(X_{F_i}) = \{F_j, F_i\} = 0`, and it is injective at $`x` because $`\ker dF_x` is
  spanned by the $`X_{F_i}(x)`. By the inverse function theorem it is a partial diffeomorphism
  ({name}`TauCeti.SmoothTwoForm.IsSymplectic`.
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_mvfderiv_hamiltonianVectorField_eq_of_isInteriorPoint)}`exists_partialDiffeomorph_mvfderiv_hamiltonianVectorField_eq_of_isInteriorPoint`).
* *A shear.* In this flow box, $`\sigma` becomes a closed two-form $`\mu` on
  $`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` with $`\mu(\partial_{t_i}, \cdot) = dc_i`,
  which is $`\sum_i d(t_i + a_i(c)) \wedge dc_i` near the image of $`x`
  ({name}`TauCeti.exists_apply_eq_sum_of_apply_inl_single_eq_snd`). Composing with the shear
  $`(t, c) \mapsto (t - t_0 + a(c), c)` gives the Darboux chart.

## References

* P. Libermann and C.-M. Marle, _Symplectic Geometry and Analytical Mechanics_, Reidel, 1987,
  Chapter III (the Carathéodory–Jacobi–Lie theorem).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (Liouville's theorem on integrable systems).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Theorem 9.46 (the
  canonical form for commuting vector fields).
-/

public section

noncomputable section

open Set Filter Function Module VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {ι : Type*} [Fintype ι] {F : M → ι → ℝ} {x : M}

omit [Fintype ι] in
/-- The derivative of the shear $`(t, c) \mapsto (t - t_0 + a(c), c)` of
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})`. -/
private theorem fderiv_shear_apply [Finite ι] {a : (ι → ℝ) → ι → ℝ} {t₀ : ι → ℝ}
    {q : (ι → ℝ) × (ι → ℝ)} (ha : DifferentiableAt ℝ a q.2) (u : (ι → ℝ) × (ι → ℝ)) :
    fderiv ℝ (fun q : (ι → ℝ) × (ι → ℝ) ↦ (q.1 - t₀ + a q.2, q.2)) q u =
      (u.1 + fderiv ℝ a q.2 u.2, u.2) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun q : (ι → ℝ) × (ι → ℝ) ↦ (q.1 - t₀ + a q.2, q.2))
      (((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)) +
        (fderiv ℝ a q.2).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).prod
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))) q :=
    ((hasFDerivAt_fst.sub_const _).add (ha.hasFDerivAt.comp q hasFDerivAt_snd)).prodMk
      hasFDerivAt_snd
  rw [h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

variable (hσ : σ.IsSymplectic) (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j, ∀ᶠ y in 𝓝 x, σ.poissonBracket (F · i) (F · j) y = 0)

include hσ in
/-- At a regular point {lean}`x` of $`n` functions Poisson-commuting at {lean}`x` on a
$`2n`-dimensional symplectic manifold, the map {lean}`fun y ↦ (T (g y), F y)` has injective
differential as soon as $`T \circ dg_x` sends each Hamiltonian vector $`X_{F_i}(x)` to $`e_i`:
$`\ker dF_x` is spanned by these vectors. -/
private theorem injective_mvfderiv_prodMk [DecidableEq ι]
    (hreg : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x)
    (hcommx : ∀ i j, σ.poissonBracket (F · i) (F · j) x = 0)
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {g : M → E} {T : E →L[ℝ] ι → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g x)
    (hT : ∀ i, T (mfderiv I 𝓘(ℝ, E) g x (σ.hamiltonianVectorField (F · i) x)) = Pi.single i 1) :
    Injective (mvfderiv I (fun z ↦ ((T ∘ g) z, F z)) x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [(T.mdifferentiableAt.comp x hg).mvfderiv_prodMk_apply hreg.mdifferentiableAt,
    T.mvfderiv_comp_apply hg, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    Prod.mk_eq_zero] at hv
  have hker : v ∈ (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    exact hv.2
  rw [hσ.isNondegenerate.ker_mfderiv_eq_span_hamiltonianVectorField hreg hcommx hdim,
    Submodule.mem_span_range_iff_exists_fun] at hker
  obtain ⟨c, rfl⟩ := hker
  -- Read `T ∘ dg_x` as one linear map on `T_x M`, where the sum lives.
  have h : (T.comp (mfderiv I 𝓘(ℝ, E) g x)) (∑ i, c i • σ.hamiltonianVectorField (F · i) x) = 0 :=
    hv.1
  have hT' (i : ι) : (T.comp (mfderiv I 𝓘(ℝ, E) g x)) (σ.hamiltonianVectorField (F · i) x) =
      Pi.single i 1 := hT i
  simp only [map_sum, map_smul, hT'] at h
  have hc : c = 0 := by
    funext j
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun h j
  simp [hc]

include hσ hF hcomm in
/-- *A flow box for commuting Hamiltonians.* Let {lean}`σ` be symplectic on a manifold of dimension
$`2n` and let $`F : M \to (\iota \to \mathbb{R})`, with $`n` components, be smooth, with components
Poisson-commuting near an interior point {lean}`x` and with independent differentials at {lean}`x`.
Then there is a smooth partial diffeomorphism $`\Phi` from {lean}`M` to
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` defined near {lean}`x`, with second
component {lean}`F`, sending each Hamiltonian vector field $`X_{F_i}` to the constant vector field
$`(e_i, 0)`. -/
theorem exists_partialDiffeomorph_mvfderiv_hamiltonianVectorField_eq_of_isInteriorPoint
    [DecidableEq ι] (hx : I.IsInteriorPoint x) (hreg : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x)
    (hdim : 2 * Fintype.card ι = finrank ℝ E) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞,
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, (Φ y).2 = F y ∧
        ∀ i, mvfderiv I Φ y (σ.hamiltonianVectorField (F · i) y) = (Pi.single i 1, 0) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- Straighten the commuting, independent Hamiltonian vector fields to constants `uᵢ`.
  obtain ⟨e, u, he, hxe, hu, heu⟩ :=
    exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero (m := ⊤) (n := ∞) le_top
      (by simp) hx (V := fun i ↦ σ.hamiltonianVectorField (F · i)) (U := univ)
      (fun i ↦ (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl
        (by simpa using contMDiff_pi_module_iff.1 hF i)).contMDiffOn) univ_mem
      (hσ.isNondegenerate.linearIndependent_hamiltonianVectorField hreg)
      fun i j _ ↦ (eventually_eventually_nhds.2 (hcomm i j)).mono fun _ ↦
        hσ.isNondegenerate.mlieBracket_hamiltonianVectorField_eq_zero hσ.isClosed
          (by simpa using (contMDiff_pi_module_iff.1 hF i).of_le (by simp))
          (by simpa using (contMDiff_pi_module_iff.1 hF j).of_le (by simp))
  -- A linear form `T` with `T uᵢ = eᵢ`.
  obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] ι → ℝ, ∀ i, T (u i) = Pi.single i 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lcoeFun : (ι →₀ ℝ) →ₗ[ℝ] ι → ℝ) ∘ₗ hu.repr)
    refine ⟨LinearMap.toContinuousLinearMap g, fun i ↦ ?_⟩
    have h := congrArg (fun f ↦ f ⟨u i, Submodule.subset_span (mem_range_self i)⟩) hg
    simp only [LinearMap.coe_comp, Submodule.coe_subtype, comp_apply] at h
    rw [LinearMap.coe_toContinuousLinearMap', h, hu.repr_eq_single i _ rfl]
    simp [Finsupp.coe_single]
  -- By the inverse function theorem, `y ↦ (T(I(e y)), F y)` is a local diffeomorphism at `x`.
  have hes : ContMDiffOn I 𝓘(ℝ, E) ∞ (I ∘ e) e.source := by
    simpa only [OpenPartialHomeomorph.extend_coe] using e.contMDiffOn_extend he
  have hed {y : M} (hy : y ∈ e.source) : MDifferentiableAt I 𝓘(ℝ, E) (I ∘ e) y :=
    (hes.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hFd (y : M) : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) F y := hF.mdifferentiableAt (by simp)
  have hloc := isLocalDiffeomorphAt_of_injective_mfderiv
    ((T.contMDiff.comp_contMDiffOn hes).prodMk_space hF.contMDiffOn) e.open_source hxe hx
    (by simp) (injective_mvfderiv_iff.1 (injective_mvfderiv_prodMk hσ hreg
      (fun i j ↦ (hcomm i j).self_of_nhds) hdim (hed hxe) fun i ↦ by rw [heu x hxe, hT]))
    (by simp [finrank_prod, ← hdim, two_mul])
  -- Restrict to an open set inside the straightening chart on which the `Fᵢ` Poisson-commute.
  set U : Set M := e.source ∩ interior {y | ∀ i j, σ.poissonBracket (F · i) (F · j) y = 0}
  have hxU : x ∈ U := ⟨hxe, mem_interior_iff_mem_nhds.2 <|
    eventually_all.2 fun i ↦ eventually_all.2 (hcomm i)⟩
  obtain ⟨Φ, hxΦ, hΦU, hΦκ⟩ := hloc.exists_partialDiffeomorph_eqOn
    ((e.open_source.inter isOpen_interior).mem_nhds hxU)
  refine ⟨Φ, hxΦ, fun y hy ↦ ⟨(hΦκ hy).symm ▸ rfl, fun i ↦ ?_⟩⟩
  have hyU := hΦU hy
  rw [(eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) fun z hz ↦ (hΦκ hz).symm).mvfderiv_eq,
    (T.mdifferentiableAt.comp y (hed hyU.1)).mvfderiv_prodMk_apply (hFd y),
    T.mvfderiv_comp_apply (hed hyU.1), mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, heu y hyU.1, hT]
  congr 1
  funext k
  rw [mvfderiv_apply_apply (hFd y), ← σ.poissonBracket_eq_mvfderiv]
  exact interior_subset hyU.2 k i

include hσ in
/-- *Composing a flow box with a shear.* If a partial diffeomorphism {lean}`Φ` defined near
{lean}`x` has second component {lean}`F` and pulls $`\sum_i d(t_i + a_i(c)) \wedge dc_i` back to
{lean}`σ` near {lean}`x`, with {lean}`a` vanishing at {lean}`(Φ x).2`, then the shear
{lean}`fun (t, c) ↦ (t - (Φ x).1 + a c, c)` after {lean}`Φ` is a Darboux chart near {lean}`x` with
momenta {lean}`F`, sending {lean}`x` to {lean}`(0, F x)`. -/
private theorem exists_darbouxChart_of_shear (hx : I.IsInteriorPoint x)
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞)
    (hxΦ : x ∈ Φ.source) (hΦF : ∀ y ∈ Φ.source, (Φ y).2 = F y) {r : ℝ} (hr : 0 < r)
    {a : (ι → ℝ) → ι → ℝ} (ha0 : a (Φ x).2 = 0) (ha : ContDiffOn ℝ ∞ a (Metric.ball (Φ x).2 r))
    (hform : ∀ y ∈ Φ.source, Φ y ∈ Metric.ball (Φ x) r → ∀ v w : TangentSpace I y,
      SmoothBundleForm.eval₂ σ y v w = ∑ i,
        (((mvfderiv I Φ y v).1 i + fderiv ℝ a (Φ y).2 (mvfderiv I Φ y v).2 i) *
          (mvfderiv I Φ y w).2 i - ((mvfderiv I Φ y w).1 i +
            fderiv ℝ a (Φ y).2 (mvfderiv I Φ y w).2 i) * (mvfderiv I Φ y v).2 i)) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞,
      x ∈ chart.source ∧ chart x = (0, F x) ∧ (∀ y ∈ chart.source, (chart y).2 = F y) ∧
        σ.IsDarbouxChart chart := by
  set χ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun q ↦ (q.1 - (Φ x).1 + a q.2, q.2) with hχ
  have hball {q : (ι → ℝ) × (ι → ℝ)} (hq : q ∈ Metric.ball (Φ x) r) :
      q.2 ∈ Metric.ball (Φ x).2 r :=
    (ball_prod_same (Φ x).1 (Φ x).2 r ▸ hq).2
  have hχs : ContDiffOn ℝ ∞ χ (Metric.ball (Φ x) r) :=
    ((contDiff_fst.contDiffOn.sub contDiffOn_const).add
      (ha.comp contDiff_snd.contDiffOn fun _ hq ↦ hball hq)).prodMk contDiff_snd.contDiffOn
  set S : Set M := Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r
  have hSo : IsOpen S :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
  have hxS : x ∈ S := ⟨hxΦ, Metric.mem_ball_self hr⟩
  -- The pullback of the standard form along `χ ∘ Φ` is `σ` on `S`.
  have hform' {y : M} (hy : y ∈ S) (v w : TangentSpace I y) : SmoothBundleForm.eval₂ σ y v w =
      ∑ i, ((mvfderiv I (χ ∘ Φ) y v).1 i * (mvfderiv I (χ ∘ Φ) y w).2 i -
        (mvfderiv I (χ ∘ Φ) y w).1 i * (mvfderiv I (χ ∘ Φ) y v).2 i) := by
    have had := (ha.differentiableOn (by simp) _ (hball hy.2)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball hy.2))
    have hχd := (hχs.differentiableOn (by simp) _ hy.2).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy.2)
    rw [mvfderiv_comp_apply_of_differentiableAt hχd (Φ.mdifferentiableAt (by simp) hy.1),
      mvfderiv_comp_apply_of_differentiableAt hχd (Φ.mdifferentiableAt (by simp) hy.1),
      fderiv_shear_apply had, fderiv_shear_apply had]
    exact hform y hy.1 hy.2 v w
  -- By the inverse function theorem, `χ ∘ Φ` is a local diffeomorphism at `x`.
  have hinj : Injective (mvfderiv I (χ ∘ Φ) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine (isNondegenerate_iff_separatingLeft.1 hσ.isNondegenerate) x v fun w ↦ ?_
    rw [hform' hxS, hv]
    simp
  have hloc := isLocalDiffeomorphAt_of_injective_mfderiv
    (hχs.contMDiffOn.comp (Φ.contMDiffOn_toFun.mono inter_subset_left) fun _ hy ↦ hy.2) hSo hxS
    hx (by simp) (injective_mvfderiv_iff.1 hinj) (by simp [finrank_prod, ← hdim, two_mul])
  obtain ⟨chart, hxc, hcS, hcκ⟩ := hloc.exists_partialDiffeomorph_eqOn (hSo.mem_nhds hxS)
  refine ⟨chart, hxc, ?_, fun y hy ↦ ?_, ⟨fun y hy v w ↦ ?_⟩⟩
  · have ha0' : a (F x) = 0 := hΦF x hxΦ ▸ ha0
    rw [← hcκ hxc]
    simp [hχ, ha0', hΦF x hxΦ]
  · rw [← hcκ hy]
    exact hΦF y (hcS hy).1
  · rw [(eventuallyEq_of_mem (chart.open_source.mem_nhds hy) fun z hz ↦ (hcκ hz).symm).mvfderiv_eq]
    exact hform' (hcS hy) v w

include hσ hF hcomm in
/-- *The Carathéodory–Jacobi–Lie theorem for $`n` functions, at an interior point.* Let {lean}`σ` be
a symplectic form on a manifold of dimension $`2n` and let $`F : M \to (\iota \to \mathbb{R})`, with
$`n` components, be smooth, with components Poisson-commuting near an interior point {lean}`x` and
with independent differentials at {lean}`x`. Then there are Darboux coordinates near {lean}`x` whose
momenta are the $`F_i`: a smooth partial diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` with $`\operatorname{chart}(x) = (0, F(x))`
and second component {lean}`F`, pulling the standard form $`\sum_i dq_i \wedge dp_i` back to
{lean}`σ`. -/
theorem exists_darbouxChart_snd_eq_of_isInteriorPoint (hx : I.IsInteriorPoint x)
    (hreg : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) (hdim : 2 * Fintype.card ι = finrank ℝ E) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞,
      x ∈ chart.source ∧ chart x = (0, F x) ∧ (∀ y ∈ chart.source, (chart y).2 = F y) ∧
        σ.IsDarbouxChart chart := by
  classical
  obtain ⟨Φ, hxΦ, hΦ⟩ :=
    exists_partialDiffeomorph_mvfderiv_hamiltonianVectorField_eq_of_isInteriorPoint hσ hF hcomm
      hx hreg hdim
  -- The second component of the differential of `Φ` is `dF`.
  have hsnd {y : M} (hy : y ∈ Φ.source) (v : TangentSpace I y) :
      (mvfderiv I Φ y v).2 = mvfderiv I F y v := by
    have heq : (fun z ↦ (Φ z).2) =ᶠ[𝓝 y] F :=
      eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) fun z hz ↦ (hΦ z hz).1
    rw [← (Φ.mdifferentiableAt (by simp) hy).mvfderiv_snd_apply, heq.mvfderiv_eq]
  -- In the flow box, `σ` is a closed two-form `μ` with `μ(∂_{tᵢ}, ·) = dcᵢ`.
  obtain ⟨μ, hμdef⟩ : ∃ μ : (ι → ℝ) × (ι → ℝ) → ((ι → ℝ) × (ι → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ,
      μ = mpullbackWithin 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I Φ.symm Φ.target σ.val := ⟨_, rfl⟩
  have hμs : ContDiffOn ℝ ∞ μ Φ.target := by
    subst hμdef
    exact Φ.contDiffOn_mpullbackWithin_symm σ
  have hμc : ∀ p ∈ Φ.target, extDeriv μ p = 0 := by
    subst hμdef
    exact fun p hp ↦ Φ.extDeriv_mpullbackWithin_symm_eq_zero hσ.isClosed hp
  have hpull {y : M} (hy : y ∈ Φ.source) (v w : TangentSpace I y) :
      μ (Φ y) ![mvfderiv I Φ y v, mvfderiv I Φ y w] = SmoothBundleForm.eval₂ σ y v w := by
    rw [hμdef, SmoothBundleForm.eval₂_apply,
      ← Φ.mpullbackWithin_symm_apply_mvfderiv (by simp) σ.val hy ![v, w]]
    congr 1
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have hμh : ∀ p ∈ Φ.target, ∀ i v, μ p ![(Pi.single i 1, 0), v] = v.2 i := by
    intro p hp i v
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Φ.source, Φ y = p := ⟨_, Φ.map_target hp, Φ.right_inv hp⟩
    obtain ⟨w, rfl⟩ := (Φ.bijective_mvfderiv (by simp) hy).2 v
    rw [← (hΦ y hy).2 i, hpull hy,
      hσ.isNondegenerate.eval₂_hamiltonianVectorField (F · i) y w, hsnd hy,
      mvfderiv_apply_apply (hF.mdifferentiableAt (by simp))]
  -- There, `σ` is `∑ᵢ d(tᵢ + aᵢ(c)) ∧ dcᵢ`; a shear gives the Darboux chart.
  obtain ⟨r, hr, -, a, ha0, ha, hμa⟩ :=
    exists_apply_eq_sum_of_apply_inl_single_eq_snd Φ.open_target (Φ.map_source hxΦ) hμs hμc hμh
  exact exists_darbouxChart_of_shear hσ hx hdim Φ hxΦ (fun y hy ↦ (hΦ y hy).1) hr ha0 ha
    fun y hy hyr v w ↦ by rw [← hpull hy, hμa _ hyr]

include hσ hF hcomm in
/-- *The Carathéodory–Jacobi–Lie theorem for $`n` functions.* On a boundaryless symplectic manifold
of dimension $`2n`, let $`F : M \to (\iota \to \mathbb{R})`, with $`n` components, be smooth, with
components Poisson-commuting near {lean}`x` and with independent differentials at {lean}`x`. Then
there are Darboux coordinates near {lean}`x` whose momenta are the $`F_i`: a smooth partial
diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` with $`\operatorname{chart}(x) = (0, F(x))`
and second component {lean}`F`, pulling the standard form $`\sum_i dq_i \wedge dp_i` back to
{lean}`σ`. -/
theorem exists_darbouxChart_snd_eq [BoundarylessManifold I M]
    (hreg : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) (hdim : 2 * Fintype.card ι = finrank ℝ E) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞,
      x ∈ chart.source ∧ chart x = (0, F x) ∧ (∀ y ∈ chart.source, (chart y).2 = F y) ∧
        σ.IsDarbouxChart chart :=
  exists_darbouxChart_snd_eq_of_isInteriorPoint hσ hF hcomm BoundarylessManifold.isInteriorPoint
    hreg hdim

omit [FiniteDimensional ℝ E] in
/-- *In a Darboux chart, the Hamiltonian vector field of a momentum is the conjugate coordinate
field.* Let {lean}`chart` be a smooth partial diffeomorphism from {lean}`M` to
$`(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})` pulling the standard form
$`\sum_i dq_i \wedge dp_i` back to {lean}`σ` at a point {lean}`y` of its source. If a function
{lean}`f` agrees near {lean}`y` with the momentum $`p_j`, then the Hamiltonian vector field of
{lean}`f` at {lean}`y` is sent to $`(e_j, 0)`: in the chart, $`X_f = \partial/\partial q_j`. -/
theorem _root_.PartialDiffeomorph.mvfderiv_hamiltonianVectorField_eq_of_eval₂_eq
    [DecidableEq ι]
    (chart : PartialDiffeomorph I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) M ((ι → ℝ) × (ι → ℝ)) ∞) {y : M}
    (hy : y ∈ chart.source)
    (hform : ∀ v w : TangentSpace I y, SmoothBundleForm.eval₂ σ y v w =
      ∑ i, ((mvfderiv I chart y v).1 i * (mvfderiv I chart y w).2 i -
        (mvfderiv I chart y w).1 i * (mvfderiv I chart y v).2 i))
    {f : M → ℝ} {j : ι} (hf : f =ᶠ[𝓝 y] fun z ↦ (chart z).2 j) :
    mvfderiv I chart y (σ.hamiltonianVectorField f y) = (Pi.single j 1, 0) := by
  have hbij := chart.bijective_mvfderiv (by simp) hy
  -- The differential of the chart identifies `E` with the finite-dimensional model space.
  have : FiniteDimensional ℝ E :=
    (LinearEquiv.ofBijective (mvfderiv I chart y).toLinearMap hbij).symm.finiteDimensional
  -- `σ` is nondegenerate at `y`, since the standard form is and `d chart` is bijective.
  have hinv : (σ.flat y).IsInvertible := by
    refine isInvertible_flat_iff.2 <| (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (SmoothForm.isAlt_bilinFormAt σ y).isRefl).2 fun v hv ↦
        hbij.1 (eq_of_forall_sum_mul_sub_mul_eq fun b ↦ ?_)
    obtain ⟨w, rfl⟩ := hbij.2 b
    have h0 : SmoothBundleForm.eval₂ σ y v w = 0 := by
      simpa only [SmoothForm.bilinFormAt_apply] using hv w
    rw [← hform, h0, map_zero]
    simp
  -- Pairing `X_f` with `w` gives `df(w)`, the `p_j`-component of `d chart w`.
  refine eq_of_forall_sum_mul_sub_mul_eq fun b ↦ ?_
  obtain ⟨w, rfl⟩ := hbij.2 b
  rw [← hform, ← flat_apply, hamiltonianVectorField_def, hinv.self_apply_inverse, hf.mvfderiv_eq]
  have hp : mvfderiv I (fun z ↦ (chart z).2 j) y w = (mvfderiv I chart y w).2 j :=
    -- The momentum `fun z ↦ (chart z).2 j` is `proj j ∘ snd ∘ chart` by definition.
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).mvfderiv_comp_apply
      (chart.mdifferentiableAt (by simp) hy) w
  simp [hp, Pi.single_apply]

include hσ in
/-- *The Carathéodory–Jacobi–Lie theorem.* On a boundaryless Hausdorff symplectic manifold of
dimension $`2n`, let $`F_1, \ldots, F_k` be smooth functions, $`k \le n`, which pairwise
Poisson-commute near {lean}`x` and have independent differentials at {lean}`x`. Then they are the
first {lean}`k` momenta of Darboux coordinates near {lean}`x`: there is a smooth partial
diffeomorphism $`\operatorname{chart}` from {lean}`M` to {lean}`(Fin n → ℝ) × (Fin n → ℝ)`, with
{lean}`x` in its source and $`(\operatorname{chart}(x))_1 = 0`, whose momentum coordinates $`p_i`
for $`i < k` are the $`F_i`, and which pulls the standard form $`\sum_i dq_i \wedge dp_i` back to
{lean}`σ`. The conjugate coordinates $`q_i` are canonical: in the chart, the Hamiltonian vector
field of each $`F_i` is the coordinate field $`\partial/\partial q_i`. -/
theorem exists_darbouxChart_castLE_eq [BoundarylessManifold I M] [T2Space M] {n k : ℕ}
    (hdim : 2 * n = finrank ℝ E) (hkn : k ≤ n) {F : M → Fin k → ℝ}
    (hF : ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ F)
    (hcomm : ∀ i j, σ.poissonBracket (F · i) (F · j) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hreg : IsRegularPoint I 𝓘(ℝ, Fin k → ℝ) F x) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) M
        ((Fin n → ℝ) × (Fin n → ℝ)) ∞,
      x ∈ chart.source ∧ (chart x).1 = 0 ∧
        (∀ y ∈ chart.source, ∀ i, (chart y).2 (Fin.castLE hkn i) = F y i) ∧
        σ.IsDarbouxChart chart ∧
        ∀ y ∈ chart.source, ∀ i, mvfderiv I chart y (σ.hamiltonianVectorField (F · i) y) =
          (Pi.single (Fin.castLE hkn i) 1, 0) := by
  -- Extend the `F_i` to `n` functions with the same properties, and take Darboux coordinates
  -- whose momenta are these `n` functions.
  obtain ⟨G, hG, hGc, hGr, hGF⟩ := hσ.exists_isRegularPoint_castLE hdim.le hkn hF hcomm hreg
  obtain ⟨chart, hx, hcx, hcG, hform⟩ :=
    hσ.exists_darbouxChart_snd_eq hG hGc hGr (by rw [Fintype.card_fin, hdim])
  have hcF {y : M} (hy : y ∈ chart.source) (i : Fin k) :
      (chart y).2 (Fin.castLE hkn i) = F y i := by
    rw [hcG y hy, ← congrFun (hGF i) y]
  refine ⟨chart, hx, by rw [hcx], fun y hy ↦ hcF hy, hform, fun y hy i ↦ ?_⟩
  exact chart.mvfderiv_hamiltonianVectorField_eq_of_eval₂_eq hy (hform.eval₂_eq y hy)
    (eventuallyEq_of_mem (chart.open_source.mem_nhds hy) fun z hz ↦ (hcF hz i).symm)

end IsSymplectic

end SmoothTwoForm

end TauCeti
