/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Coercivity
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth inverse of a Schrödinger operator with a nonnegative potential

Let $`M` be a closed connected smooth Riemannian manifold and $`V \ge 0` a smooth potential that
does not vanish identically. The Schrödinger operator $`-\Delta + V`
({forward}`TauCeti.Manifold.smoothSchrodinger`), where
$`\Delta = \operatorname{div} \operatorname{grad}` is the Laplace–Beltrami operator, is then a
linear automorphism of the smooth functions ({forward}`TauCeti.Manifold.smoothSchrodingerEquiv`):
for every smooth $`f` the equation

$`-\Delta u + V u = f`

has exactly one smooth solution $`u`.

* *Uniqueness.* A smooth solution of $`\Delta u = V u` vanishes, by Green's identity and the
  coercivity of the quadratic form of $`-\Delta + V`
  ({name}`TauCeti.Manifold.eq_zero_of_laplaceBeltrami_eq_mul`). This is where $`V \ne 0` enters: for
  $`V = 0` the constants solve the homogeneous equation.
* *Existence.* The weak equation has a solution $`w \in H^1(M)` by the Lax–Milgram theorem
  ({name}`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq`), which needs
  $`\int V \, dV > 0`; for a continuous $`V \ge 0` that is not identically zero this holds because
  the Riemannian volume charges every nonempty open set. Elliptic regularity
  ({name (full := TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq)}`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq`)
  makes $`w` smooth and turns the weak equation into the pointwise one.

The main example is the gauge-fixing Laplacian $`4\Delta^+ + |\psi|^2` of the Seiberg–Witten
equations at a configuration with nonzero spinor, which is $`4` times $`-\Delta + |\psi|^2 / 4`; its
inverse is the input of the local slice theorem.

## Main definitions

* {forward}`TauCeti.Manifold.smoothSchrodinger`: the operator $`u \mapsto -\Delta u + V u` on smooth
  functions.
* {forward}`TauCeti.Manifold.smoothSchrodingerEquiv`: for $`V \ge 0` not identically zero on a
  closed connected manifold, the same operator as a linear automorphism of the smooth functions.

## Main results

* {forward}`TauCeti.Manifold.smoothSchrodinger_injective`,
  {forward}`TauCeti.Manifold.smoothSchrodinger_surjective`: $`-\Delta + V` is injective and
  surjective on smooth functions.
* {forward}`TauCeti.Manifold.existsUnique_smoothSchrodinger_eq`: $`-\Delta u + V u = f` has exactly
  one smooth solution for every smooth $`f`.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer (2001), Theorem 5.8 and Chapter 8.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996) (the gauge-fixing
  Laplacian).
-/

public section

noncomputable section

open Bundle Function MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The *Schrödinger operator* $`u \mapsto -\Delta u + V u` of a smooth potential {lean}`V` on
smooth functions, where $`\Delta = \operatorname{div} \operatorname{grad}` is the Laplace–Beltrami
operator ({name}`TauCeti.Manifold.laplaceBeltrami`). -/
def smoothSchrodinger (V : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  -smoothLaplaceBeltrami I M + LinearMap.mulLeft ℝ V

omit [T2Space M] in
@[simp]
theorem smoothSchrodinger_apply (V u : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothSchrodinger I M V u x = -laplaceBeltrami I u x + V x * u x := by
  simp [smoothSchrodinger]

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- *Uniqueness for the Schrödinger equation.* On a closed connected manifold, if $`V \ge 0` does
not vanish identically, then $`-\Delta + V` is injective on smooth functions. -/
theorem smoothSchrodinger_injective [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) : Injective (smoothSchrodinger I M V) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hV
  -- `-Δu + V u = 0` says `Δu = V u`, whose only `C²` solution is zero.
  have h := eq_zero_of_laplaceBeltrami_eq_mul (I := I) (map_continuous V) hV₀
    (fun h ↦ hx₀ (congrFun h x₀)) (u.contMDiff.of_le (by simp)) fun x ↦ by
      have hx := DFunLike.congr_fun hu x
      rw [smoothSchrodinger_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx
      linarith
  exact ContMDiffMap.ext fun x ↦ congrFun h x

/-- *Existence for the Schrödinger equation.* On a closed connected manifold, if $`V \ge 0` does not
vanish identically, then $`-\Delta + V` is onto the smooth functions. -/
theorem smoothSchrodinger_surjective [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) : Surjective (smoothSchrodinger I M V) := by
  intro f
  set ν := riemannianVolume I M
  have hmem := (map_continuous V).memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace V) ν
  set pV := hmem.toLp V
  have hrep : pV =ᵐ[ν] V := hmem.coeFn_toLp
  have hpV₀ : ∀ᵐ x ∂ν, 0 ≤ pV x := hrep.mono fun x hx ↦ hx ▸ hV₀ x
  -- A continuous potential `V ≥ 0` that is not identically zero has positive integral.
  have hint : 0 < ∫ x, pV x ∂ν := by
    rw [integral_congr_ae hrep]
    obtain ⟨x₀, hx₀⟩ := hV
    exact (map_continuous V).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hV₀ hx₀
  obtain ⟨w, hw, -⟩ := existsUnique_dirichletForm_add_potentialForm_eq hpV₀ hint (toLp (ofSmooth f))
  -- Tested against smooth functions, the weak equation reads with `V` and `f` themselves.
  have hw' (φ : C^∞⟮I, M; ℝ⟯) : dirichletForm w (ofSmooth φ) + ∫ x, V x * toLp w x * φ x ∂ν =
      ∫ x, f x * φ x ∂ν := by
    have hpot : ∫ x, pV x * toLp w x * φ x ∂ν = ∫ x, V x * toLp w x * φ x ∂ν :=
      integral_congr_ae (hrep.mono fun x hx ↦ by simp only [hx])
    have hrhs : ∫ x, toLp (ofSmooth f) x * toLp (ofSmooth φ) x ∂ν = ∫ x, f x * φ x ∂ν :=
      integral_congr_ae ((toLp_ofSmooth_ae_eq f).mp ((toLp_ofSmooth_ae_eq φ).mono
        fun x hφ hf ↦ by simp only [hf, hφ]))
    have h := hw (ofSmooth φ)
    rwa [potentialForm_ofSmooth_right, hpot, hrhs] at h
  obtain ⟨u, -, hu⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq V.contMDiff
      f.contMDiff hw'
  exact ⟨u, ContMDiffMap.ext fun x ↦ by rw [smoothSchrodinger_apply, hu]⟩

/-- *The Schrödinger equation is uniquely solvable.* On a closed connected manifold, if $`V \ge 0`
does not vanish identically, then for every smooth {lean}`f` there is exactly one smooth $`u` with
$`-\Delta u + V u = f`. -/
theorem existsUnique_smoothSchrodinger_eq [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    ∃! u : C^∞⟮I, M; ℝ⟯, ∀ x, -laplaceBeltrami I u x + V x * u x = f x := by
  obtain ⟨u, hu⟩ := smoothSchrodinger_surjective hV₀ hV f
  refine ⟨u, fun x ↦ by rw [← hu, smoothSchrodinger_apply], fun v hv ↦ ?_⟩
  exact smoothSchrodinger_injective hV₀ hV
    ((ContMDiffMap.ext fun x ↦ by rw [smoothSchrodinger_apply, hv]).trans hu.symm)

variable (I M) in
/-- The Schrödinger operator $`-\Delta + V` as a linear automorphism of the smooth functions, for a
smooth potential $`V \ge 0` that does not vanish identically on a closed connected manifold. -/
def smoothSchrodingerEquiv [PreconnectedSpace M] (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x)
    (hV : ∃ x, V x ≠ 0) : C^∞⟮I, M; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  .ofBijective (smoothSchrodinger I M V)
    ⟨smoothSchrodinger_injective hV₀ hV, smoothSchrodinger_surjective hV₀ hV⟩

@[simp]
theorem coe_smoothSchrodingerEquiv [PreconnectedSpace M] (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x)
    (hV : ∃ x, V x ≠ 0) :
    ⇑(smoothSchrodingerEquiv I M V hV₀ hV) = smoothSchrodinger I M V :=
  (rfl)

/-- The inverse of $`-\Delta + V` is a right inverse of the Schrödinger operator. -/
@[simp]
theorem smoothSchrodinger_smoothSchrodingerEquiv_symm_apply [PreconnectedSpace M]
    (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    smoothSchrodinger I M V ((smoothSchrodingerEquiv I M V hV₀ hV).symm f) = f :=
  (smoothSchrodingerEquiv I M V hV₀ hV).apply_symm_apply f

/-- The inverse of $`-\Delta + V` solves the Schrödinger equation: $`u = (-\Delta + V)^{-1} f`
satisfies $`-\Delta u + V u = f`. -/
theorem neg_laplaceBeltrami_add_mul_smoothSchrodingerEquiv_symm [PreconnectedSpace M]
    (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    -laplaceBeltrami I ((smoothSchrodingerEquiv I M V hV₀ hV).symm f) x +
        V x * (smoothSchrodingerEquiv I M V hV₀ hV).symm f x = f x := by
  rw [← smoothSchrodinger_apply, smoothSchrodinger_smoothSchrodingerEquiv_symm_apply]

end TauCeti.Manifold
