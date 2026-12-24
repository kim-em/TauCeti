/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Count
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax
import scripts.DocRoles

set_option doc.verso true

/-!
# The low-lying eigenvalues of the Witten Laplacian on a closed manifold

Let $`f` be a smooth function on a compact oriented Riemannian manifold $`M` without boundary,
modelled on $`\mathbb{R}^n`, and let $`\Delta_t` be the self-adjoint Witten Laplacian on the space
$`L^2\Omega^k(M)` of square-integrable $`k`-forms ({name}`TauCeti.L2Form.wittenLaplacian`). Witten's
analytic proof of the Morse inequalities shows that for large $`t` the operator $`\Delta_t` has,
counted with multiplicity, exactly as many eigenvalues in $`[0, \varepsilon]` as $`f` has critical
points of Morse index $`k`, and no eigenvalue in $`(\varepsilon, t]`. This file proves this for the
operator $`\Delta_t`, when the metric is Euclidean near the critical points: the point-spectral
subspace of $`\Delta_t` selected by $`(-\infty, \varepsilon]`, spanned by the eigenforms with
eigenvalue at most $`\varepsilon`, has dimension the number of critical points of index $`k`, and
the point-spectral subspace selected by $`(\varepsilon, t]` is zero. The former is the space of the
_small complex_ in degree $`k`, which the Witten differential preserves
({module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.SpectralSubcomplex`).

The count for the quadratic form of $`\Delta_t` on smooth forms is
{name}`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`: there
is an $`N`-dimensional space of smooth $`k`-forms on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \varepsilon \int_M |\alpha|^2 \operatorname{vol}`,
and every space on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le t \int_M |\alpha|^2 \operatorname{vol}`
has dimension at most $`N`. The min-max principle of
{module}`TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax` turns it into the spectral
statement, through a Hilbert basis of smooth eigenforms of $`\Delta_t` with finitely many
eigenvalues below every bound ({name}`TauCeti.L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul`),
on whose smooth members the quadratic form of $`\Delta_t` is
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}`
({name}`TauCeti.L2Form.integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form`):

* a space of smooth forms on which
  $`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \varepsilon \int_M |\alpha|^2 \operatorname{vol}`
  gives as many eigenvalues at most $`\varepsilon`
  ({forward}`TauCeti.L2Form.finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic`);
* conversely there is a space of smooth forms, of the same dimension as the span of the eigenforms
  with eigenvalue at most $`\Lambda`, on which
  $`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \Lambda \int_M |\alpha|^2 \operatorname{vol}`
  ({forward}`TauCeti.L2Form.exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic`);
* so the two halves of the count for the quadratic form give exactly $`N` eigenvalues at most
  $`\varepsilon` and none in $`(\varepsilon, \Lambda]`
  ({forward}`TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`).

*Quasimodes and the low-lying eigenforms.* The same gap locates the low-lying eigenforms. The
eigenforms with eigenvalue at most $`\varepsilon` span a finite-dimensional space $`E`
({name}`TauCeti.L2Form.finiteDimensional_pointSpectralSubspace_wittenLaplacian_Iic`); let $`\Pi` be
the orthogonal projection onto it. If $`\Delta_t` has no eigenvalue in $`(\varepsilon, \Lambda]`,
then $`\Lambda \|u - \Pi u\|^2 \le \langle\langle\Delta_t u, u\rangle\rangle` on the domain of
$`\Delta_t` ({forward}`TauCeti.L2Form.mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian`), so
a smooth form $`\alpha` with
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \eta \int_M |\alpha|^2 \operatorname{vol}`
has $`\Lambda \|\alpha - \Pi \alpha\|^2 \le \eta \|\alpha\|^2`
({forward}`TauCeti.L2Form.mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian`). For
$`\eta < \Lambda` the projection is therefore injective on a space of such forms, and when that
space has the dimension of $`E` it maps onto $`E`
({forward}`TauCeti.L2Form.bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian`). With
$`\Lambda = t` and the space of test forms of the count, this gives for large $`t` a space of smooth
forms, of dimension the number of critical points of index $`k`, which $`\Pi` maps onto the small
complex in degree $`k`, each form $`\alpha` lying at $`L^2` distance at most
$`(\varepsilon / t)^{1 / 2} \|\alpha\|` from $`\Pi \alpha`
({forward}`TauCeti.L2Form.eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian`).

## Main results

* {forward}`TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`: the
  spectral count from the count for the quadratic form, for a fixed $`t`.
* {forward}`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`
  for large $`t`, $`\Delta_t` has as many eigenvalues at most $`\varepsilon` as $`f` has critical
  points of Morse index $`k`, and none in $`(\varepsilon, t]`.
* {forward}`TauCeti.L2Form.mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian`,
  {forward}`TauCeti.L2Form.mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian`: below a
  spectral gap $`(\varepsilon, \Lambda]` with $`\Lambda > 0`, a form is within
  $`(\langle\langle\Delta_t u, u\rangle\rangle / \Lambda)^{1 / 2}` of the low-lying eigenforms.
* {forward}`TauCeti.L2Form.bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian`: projecting
  a space of quasimodes of the right dimension onto the low-lying eigenforms is bijective.
* {forward}`TauCeti.L2Form.eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian`:
  for large $`t`, the low-lying eigenforms are the projections of a space of smooth forms of
  dimension the number of critical points of index $`k`, each $`\alpha` within
  $`(\varepsilon / t)^{1 / 2} \|\alpha\|` of its projection.
* {forward (full := TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot_of_normalized)}`eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot_of_normalized`:
  the same count when the metric is Euclidean in the normalized coordinates
  $`f = f(x) - |v^-|^2 + |v^+|^2` of Morse charts, with no eigenvalue in $`(\varepsilon, 2 t]`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenCount :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

section Transfer

variable {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- On a closed manifold, the quadratic form
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}` of the Witten Laplacian at a
smooth form {lean}`α` is the quadratic form of the Witten Laplacian on $`L^2` forms at the class of
{lean}`α`. -/
private theorem integralTopForm_inner_wittenLaplacian_eq [CompactSpace M] (hkl : k + l = m)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
        ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) =
      ⟪wittenLaplacian o f t hkl
          ⟨toL2Form _ M k (ofCompactSpace _ M k α),
            toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩,
        toL2Form _ M k (ofCompactSpace _ M k α)⟫_ℝ := by
  have h :=
    integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form o f t hkl (ofCompactSpace _ M k α)
  simp only [coe_ofCompactSpace] at h
  exact h

/-- On a closed manifold, the $`L^2` class of a smooth form, as a linear map. -/
private abbrev smoothFormToL2Form [CompactSpace M] :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k →ₗ[ℝ] L2Form 𝓘(ℝ, CoordinateSpace n) M k :=
  toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ (ofCompactSpace _ M k).toLinearMap

omit [T2Space M] in
private theorem smoothFormToL2Form_apply [CompactSpace M]
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    smoothFormToL2Form α = toL2Form _ M k (ofCompactSpace _ M k α) :=
  rfl

/-- *Test forms give low eigenvalues.* Let $`\Delta_t` be the Witten Laplacian on $`L^2\Omega^k(M)`
of a compact oriented Riemannian manifold without boundary. If {lean}`W` is a space of smooth
{lean}`k`-forms on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \varepsilon \int_M |\alpha|^2 \operatorname{vol}`,
then the eigenforms of $`\Delta_t` with eigenvalue at most {lean}`ε` span a space of dimension at
least that of {lean}`W`. -/
theorem finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic [CompactSpace M]
    (hkl : k + l = m) {ε : ℝ} {W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)}
    (hW : ∀ α ∈ W, integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      ε * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x)) :
    finrank ℝ W ≤ finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) := by
  set A := wittenLaplacian o f t hkl
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hA : A.IsFormalAdjoint A := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
  -- Map `W` injectively into the domain of `Δ_t` by taking `L²` classes.
  have hWA : W.map smoothFormToL2Form ≤ A.domain := Submodule.map_le_iff_le_comap.2 fun α _ ↦
    toL2Form_mem_domain_wittenLaplacian o f t hkl _
  rw [hA.finrank_pointSpectralSubspace_of_hilbertBasis b hb]
  refine finrank_le_of_rank_le ?_
  rw [← rank_map_eq toL2Form_comp_ofCompactSpace_injective W]
  refine hA.rank_le_ncard_of_hilbertBasis b hb (hfin ε) hWA ?_
  rintro _ ⟨α, hα, rfl⟩
  have h := hW α hα
  rw [integralTopForm_inner_wittenLaplacian_eq,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq] at h
  exact h

/-- *Low eigenforms are test forms.* Let $`\Delta_t` be the Witten Laplacian on $`L^2\Omega^k(M)` of
a compact oriented Riemannian manifold without boundary. There is a space $`W` of smooth
{lean}`k`-forms, of the same dimension as the span of the eigenforms of $`\Delta_t` with eigenvalue
at most {lean}`Λ`, on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \Lambda \int_M |\alpha|^2 \operatorname{vol}`.
-/
theorem exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic [CompactSpace M]
    (hkl : k + l = m) (Λ : ℝ) :
    ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      finrank ℝ W = finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic Λ)) ∧
      ∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        Λ * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) := by
  set A := wittenLaplacian o f t hkl
  obtain ⟨s, b, lam, -, hb, -, -, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hA : A.IsFormalAdjoint A := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
  -- Every eigenform is the class of a smooth form.
  have hle : A.pointSpectralSubspace (Iic Λ) ≤ LinearMap.range smoothFormToL2Form :=
    (pointSpectralSubspace_wittenLaplacian_eq_map o f t hkl (Iic Λ)).le.trans
      LinearMap.map_le_range
  refine ⟨(A.pointSpectralSubspace (Iic Λ)).comap smoothFormToL2Form, ?_, fun α hα ↦ ?_⟩
  · rw [LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ toL2Form_comp_ofCompactSpace_injective _),
      Submodule.map_comap_eq_of_le hle]
  rw [integralTopForm_inner_wittenLaplacian_eq,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq]
  exact hA.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis b hb ⟨_, _⟩ hα

/-- *The spectral count from the count for the quadratic form.* Let $`\Delta_t` be the Witten
Laplacian on $`L^2\Omega^k(M)` of a compact oriented Riemannian manifold without boundary, and let
$`\varepsilon \le \Lambda`. Suppose that there is a space of smooth {lean}`k`-forms of dimension
{lean}`N` on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \varepsilon \int_M |\alpha|^2 \operatorname{vol}`,
and that every space of smooth {lean}`k`-forms on which
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \Lambda \int_M |\alpha|^2 \operatorname{vol}`
has dimension at most {lean}`N`. Then the eigenforms of $`\Delta_t` with eigenvalue at most
{lean}`ε` span a space of dimension {lean}`N`, and $`\Delta_t` has no eigenvalue in
$`(\varepsilon, \Lambda]`. -/
theorem finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot [CompactSpace M]
    (hkl : k + l = m) {N : ℕ} {ε Λ : ℝ} (hεΛ : ε ≤ Λ)
    (hlow : ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k), finrank ℝ W = N ∧
      ∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x))
    (hup : ∀ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      (∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        Λ * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x)) →
      Module.rank ℝ W ≤ N) :
    finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) = N ∧
      (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥ := by
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  obtain ⟨W, rfl, hW⟩ := hlow
  obtain ⟨V, hV, hVΛ⟩ := exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t
    hkl Λ
  exact (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.finrank_pointSpectralSubspace_Iic_eq_and_Ioc_eq_bot_of_hilbertBasis b
      hb hεΛ (hfin Λ)
      (finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t hkl hW)
      (hV ▸ finrank_le_of_rank_le (hup V hVΛ))

/-- *Distance to the low-lying eigenforms.* Let $`\Delta_t` be the Witten Laplacian on
$`L^2\Omega^k(M)` of a compact oriented Riemannian manifold without boundary, and suppose that it
has no eigenvalue in $`(\varepsilon, \Lambda]`. Let $`\Pi` be the orthogonal projection onto the
span of the eigenforms with eigenvalue at most {lean}`ε`. Then every {lean}`u` in the domain of
$`\Delta_t` satisfies $`\Lambda \|u - \Pi u\|^2 \le \langle\langle\Delta_t u, u\rangle\rangle`. -/
theorem mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    {ε Λ : ℝ} (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    (u : (wittenLaplacian o f t hkl).domain) :
    Λ * ‖(u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) -
        ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection u‖ ^ 2 ≤
      ⟪wittenLaplacian o f t hkl u, (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)⟫_ℝ := by
  obtain ⟨s, b, lam, -, hb, hlam, -, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  exact (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.mul_norm_sub_starProjection_sq_le_re_inner_of_hilbertBasis b hb hlam hgap u

/-- *Quasimodes are close to the low-lying eigenforms.* Let $`\Delta_t` be the Witten Laplacian on
$`L^2\Omega^k(M)` of a compact oriented Riemannian manifold without boundary, with no eigenvalue in
$`(\varepsilon, \Lambda]`, and let $`\Pi` be the orthogonal projection onto the span of the
eigenforms with eigenvalue at most {lean}`ε`. If a smooth {lean}`k`-form {lean}`α` has
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \eta \int_M |\alpha|^2 \operatorname{vol}`,
then its $`L^2` class satisfies $`\Lambda \|\alpha - \Pi \alpha\|^2 \le \eta \|\alpha\|^2`. -/
theorem mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian [CompactSpace M]
    (hkl : k + l = m) {ε Λ η : ℝ}
    (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      η * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x)) :
    Λ * ‖toL2Form _ M k (ofCompactSpace _ M k α) -
        ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection
          (toL2Form _ M k (ofCompactSpace _ M k α))‖ ^ 2 ≤
      η * ‖toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)‖ ^ 2 := by
  rw [integralTopForm_inner_wittenLaplacian_eq,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq] at hα
  exact (mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian o f t hkl hgap
    ⟨_, toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩).trans hα

/-- *The low-lying eigenforms from quasimodes.* Let $`\Delta_t` be the Witten Laplacian on
$`L^2\Omega^k(M)` of a compact oriented Riemannian manifold without boundary, with no eigenvalue in
$`(\varepsilon, \Lambda]`, and let $`E` be the span of the eigenforms with eigenvalue at most
{lean}`ε`. Let {lean}`W` be a space of smooth {lean}`k`-forms with
$`\int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol} \le \eta \int_M |\alpha|^2 \operatorname{vol}`
on {lean}`W` for some $`\eta < \Lambda`, of the same dimension as $`E`. Then the orthogonal
projection onto $`E` maps the $`L^2` classes of the forms of {lean}`W` bijectively onto $`E`. -/
theorem bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian [CompactSpace M]
    (hkl : k + l = m) {ε Λ η : ℝ} (hηΛ : η < Λ)
    (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    {W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)}
    (hW : ∀ α ∈ W, integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      η * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x))
    (hdim : finrank ℝ W = finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε))) :
    Function.Bijective fun α : W ↦
      ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).orthogonalProjectionOnto
        (toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)) := by
  set E := (wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)
  -- Work with the `L²` classes `W'` of the forms of `W`, a subspace of `L²Ωᵏ(M)`.
  set W' := W.map smoothFormToL2Form
  let e : W ≃ₗ[ℝ] W' := Submodule.equivMapOfInjective _ toL2Form_comp_ofCompactSpace_injective W
  let φ : W' →ₗ[ℝ] E := E.orthogonalProjectionOnto.toLinearMap ∘ₗ W'.subtype
  -- A class in `W'` with zero projection has `Λ ‖β‖² ≤ η ‖β‖²`, so it vanishes as `η < Λ`.
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun β hβ ↦ ?_
    obtain ⟨α, hα, hαβ⟩ := Submodule.mem_map.1 β.property
    have h := mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian o f t hkl hgap (hW α hα)
    have hβ' : E.orthogonalProjectionOnto (β : L2Form 𝓘(ℝ, CoordinateSpace n) M k) = 0 := by
      simpa [φ] using hβ
    rw [smoothFormToL2Form_apply] at hαβ
    rw [hαβ, E.starProjection_apply, hβ', Submodule.coe_zero, sub_zero] at h
    have h0 : ‖(β : L2Form 𝓘(ℝ, CoordinateSpace n) M k)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(β : L2Form 𝓘(ℝ, CoordinateSpace n) M k)‖]
    exact Subtype.ext (by simpa using h0)
  have hdim' : finrank ℝ W' = finrank ℝ E := e.finrank_eq.symm.trans hdim
  have : FiniteDimensional ℝ W' := Module.Finite.of_injective φ hφ
  have hbij : Function.Bijective φ :=
    ⟨hφ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').1 hφ⟩
  -- The map of the statement is `φ ∘ e` by definition.
  exact hbij.comp e.bijective

end Transfer

/-- *Witten's count of the low-lying eigenvalues of the Witten Laplacian.* Let {lean}`f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
{lean}`M` of positive dimension {lean}`n`, modelled on $`\mathbb{R}^n`. Suppose that the metric is
Euclidean near the critical points: each critical point $`x` has a Morse chart $`\varphi_x`
({name}`TauCeti.MorseChart`), in which $`f = f(x) + \sum_i w_i y_i^2 / 2` with $`w_i = \pm1`, whose
Euclidean chart ({name}`TauCeti.MorseBottChart.euclideanChart`) in the coordinates
{name}`TauCeti.MorseBottChart.euclideanCoord` is a local Riemannian isometry, and the images of
these charts are pairwise disjoint. Let $`N` be the number of critical points of {lean}`f` of Morse
index {lean}`k` ({name}`TauCeti.manifoldMorseIndex`). Then for every $`\varepsilon > 0` and all
large $`t`, the Witten Laplacian $`\Delta_t` on $`L^2\Omega^k(M)` has exactly $`N` eigenvalues at
most {lean}`ε`, counted with multiplicity, and no eigenvalue in $`(\varepsilon, t]`: the eigenforms
with eigenvalue at most {lean}`ε` span a space of dimension $`N`, and none has eigenvalue in
$`(\varepsilon, t]`. -/
theorem eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε t) = ⊥ := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f
    hkl hfin φ hφ hdisj hε, eventually_ge_atTop ε] with t ⟨hlow, hup⟩ hεt
  exact finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f t hkl hεt hlow hup

/-- *Witten's low-lying eigenforms are spanned by projected quasimodes.* Let {lean}`f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
{lean}`M` of positive dimension {lean}`n`, modelled on $`\mathbb{R}^n`, with a metric that is
Euclidean near the critical points, as in
{name}`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`.
Let $`N` be the number of critical points of {lean}`f` of Morse index {lean}`k`, and let $`\Pi` be
the orthogonal projection onto the span $`E` of the eigenforms of $`\Delta_t` on $`L^2\Omega^k(M)`
with eigenvalue at most {lean}`ε`. Then for every $`\varepsilon > 0` and all large $`t` there is an
$`N`-dimensional space $`W` of smooth {lean}`k`-forms such that every $`\alpha \in W` satisfies
$`t \|\alpha - \Pi \alpha\|^2 \le \varepsilon \|\alpha\|^2` in $`L^2`, and $`\Pi` maps the $`L^2`
classes of the forms of $`W` bijectively onto $`E`. -/
theorem eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      finrank ℝ W =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (∀ α ∈ W, t * ‖toL2Form _ M k (ofCompactSpace _ M k α) -
            ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection
              (toL2Form _ M k (ofCompactSpace _ M k α))‖ ^ 2 ≤
          ε * ‖toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)‖ ^ 2) ∧
        Function.Bijective fun α : W ↦
          ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).orthogonalProjectionOnto
            (toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)) := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f
    hkl hfin φ hφ hdisj hε,
    eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f hkl hfin φ
      hφ hdisj hε, eventually_gt_atTop ε] with t hlow hspec hεt
  obtain ⟨⟨W, hWdim, hW⟩, -⟩ := hlow
  obtain ⟨hE, hgap⟩ := hspec
  -- The quasimode space of the count has the dimension of the low-lying eigenspace.
  exact ⟨W, hWdim, fun α hα ↦
    mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian o f t hkl hgap (hW α hα),
    bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian o f t hkl hεt hgap hW
      (hWdim.trans hE.symm)⟩

/-- *Witten's count of the low-lying eigenvalues for metrics Euclidean in normalized Morse
coordinates.* Let {lean}`f` be a smooth function with finitely many critical points on a compact,
oriented, Hausdorff Riemannian manifold {lean}`M` of positive dimension {lean}`n`, modelled on
$`\mathbb{R}^n`. Suppose that the metric is Euclidean in the normalized coordinates near the
critical points: each critical point $`x` has a Morse chart $`\varphi_x`
({name}`TauCeti.MorseChart`) in whose normalized coordinates $`f = f(x) - |v^-|^2 + |v^+|^2` and the
metric is Euclidean ({name}`TauCeti.MorseChart.IsNormalizedEuclidean`), and the sources of these
charts are pairwise disjoint. Let $`N` be the number of critical points of {lean}`f` of Morse index
{lean}`k` ({name}`TauCeti.manifoldMorseIndex`). Then for every $`\varepsilon > 0` and all large
$`t`, the Witten Laplacian $`\Delta_t` on $`L^2\Omega^k(M)` has exactly $`N` eigenvalues at most
{lean}`ε`, counted with multiplicity, and no eigenvalue in $`(\varepsilon, 2 t]`. The gap $`2 t`
reflects the Hessian eigenvalues $`\pm2` of {lean}`f` in the normalized coordinates. -/
theorem eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot_of_normalized
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, (φ x).IsNormalizedEuclidean)
    (hdisj : Pairwise fun x y ↦ Disjoint (φ x).toChart.source (φ y).toChart.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε (2 * t)) = ⊥ := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [
    eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian_of_normalized o f
      hkl hfin φ hφ hdisj hε, eventually_ge_atTop ε] with t ⟨hlow, hup⟩ hεt
  exact finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f t hkl
    (by linarith) hlow hup

end L2Form

end TauCeti
