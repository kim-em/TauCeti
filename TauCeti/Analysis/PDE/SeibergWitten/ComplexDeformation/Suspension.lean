/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.SymplecticOrientation
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.TimeForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle and time forms of a symplectic suspension in the kernel of $`\delta_{\omega}`

Let $`\varphi` be a symplectomorphism of a symplectic surface $`(M, \sigma)`, let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its smooth mapping
torus and let $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the symplectic
form $`\Omega = ds \land dt + \sigma_v` ({name}`TauCeti.SmoothMappingTorus.suspensionForm`) and a
block almost complex structure $`J`
({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). Give $`X_{\varphi}` the
metric $`g(u, w) = \Omega(u, J w)` of the compatible pair $`(\Omega, J)`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric")}`TauCeti.SmoothTwoForm.Compatible.metric`).

The circle form $`ds` and the time form $`dt` are closed, and $`J_1 ds = dt`, $`J_1 dt = -ds` for
the dual structure $`J_1 a = -a \circ J` on one-forms. Since the Kähler form of $`J` for the metric
$`g` is $`\Omega`, which is closed, the Kähler identity
$`d\cdot a = -\langle\omega, d(J_1(a))\rangle` makes both forms coclosed, so they lie in the kernel
of Taubes's complex-linear deformation operator $`\delta_{\omega}`
({name}`TauCeti.SeibergWitten.complexDeformationOperator`). With the orientation of $`X_{\varphi}`
given by the circle followed by the orientation of $`Y_{\varphi}` ($`dt`, then the symplectic
orientation of $`\sigma`), which is the symplectic orientation of $`\Omega`, the structure $`J` is
compatible with the metric and the orientation, as $`\delta_{\omega}` requires
({name}`TauCeti.SmoothMappingTorus.isCompatibleOrientation_suspensionAlmostComplexStructure`). Both
vanishing statements come from the general criterion
{name}`TauCeti.SeibergWitten.complexDeformationOperator_eq_zero_of_inner_eq_eval₂`.

Taubes's canonical homology orientation is the complex orientation of $`\det \delta_{\omega}`, and
it is read off through complex frames of $`\ker \delta_{\omega}` and of a complement of its range
(TauCeti.SeibergWitten.
{name (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`).
When $`\ker \delta_{\omega}` is two-dimensional, as when $`b_1(Y_{\varphi}) = 1`, the frame
$`(ds, dt)` of $`\ker \delta_{\omega}`, with $`ds` first, is complex positive. This is the $`H^1`
half of the comparison of the canonical homology orientation of $`S^1 \times Y_{\varphi}` with its
product orientation; the $`H^0 \oplus H^+` half is the frame $`(1, \omega_u)`
({name}`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`).

## Main results

* TauCeti.SmoothMappingTorus.
  {forward (full := TauCeti.SmoothMappingTorus.complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm_eq_zero)}`complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm_eq_zero`
  and TauCeti.SmoothMappingTorus.
  {forward (full := TauCeti.SmoothMappingTorus.complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm_eq_zero)}`complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm_eq_zero`:
  $`\delta_{\omega} ds = 0` and $`\delta_{\omega} dt = 0`.
* TauCeti.SmoothMappingTorus.
  {forward (full := TauCeti.SmoothMappingTorus.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul_timeForm)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul_timeForm`:
  when $`\ker \delta_{\omega}` has dimension two, the frame $`(ds, dt)` of $`\ker \delta_{\omega}`
  is complex positive.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158: the symplectic suspension $`S^1 \times Y_{\varphi}` and its block almost complex
  structures.
* D. Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005, §3.1 (the
  Kähler identities).
-/

public section

open Bundle LinearMap Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}
  [RiemannianBundle
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]
  {o : Manifold.Orientation (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)
    (Fin (2 + 2))}

/-- *The circle form lies in the kernel of $`\delta_{\omega}`.* For the metric
$`g(u, w) = \Omega(u, J w)` of a block structure $`J` on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, the circle form $`ds` satisfies
$`\delta_{\omega} ds = 0`. -/
theorem complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm_eq_zero
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o) :
    SeibergWitten.complexDeformationOperator o _ hJo
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 0 := by
  -- `X_φ` is four-dimensional, so `M` is a surface and the two-form `σ` is closed.
  have hE : finrank ℝ E ≤ 2 := by
    have h := o.card_eq
    simp only [Fintype.card_fin, finrank_prod, finrank_self] at h
    omega
  refine SeibergWitten.complexDeformationOperator_eq_zero_of_inner_eq_eval₂ hJo
    (isClosed_suspensionForm_iff.2 (SmoothForm.isClosed_of_finrank_le hE σ)) hg
    ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
      ((AddCircle.isClosed_timeForm 1).mpullback _ _)) ?_
  rw [covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm]
  exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 ((isClosed_timeForm φ).mpullback _ _)

/-- *The time form lies in the kernel of $`\delta_{\omega}`.* For the metric
$`g(u, w) = \Omega(u, J w)` of a block structure $`J` on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, the time form $`dt` satisfies
$`\delta_{\omega} dt = 0`. -/
theorem complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm_eq_zero
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o) :
    SeibergWitten.complexDeformationOperator o _ hJo
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 0 := by
  rw [← covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm φ hK hs ht]
  exact (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
    ).apply_apply_eq_zero_of_apply_eq_zero
      (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm_eq_zero
        hg hJo)

open SeibergWitten in
/-- *The frame {lean}`(ds, dt)` of $`\ker \delta_{\omega}` is complex positive.* Let the metric of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` be $`g(u, w) = \Omega(u, J w)` for a
block structure $`J`, and suppose that $`\ker \delta_{\omega}` has dimension two. Let {lean}`C` be a
$`J'`-stable complement of the range of $`\delta_{\omega}` containing $`(f, 0)`, framed by
$`(f, 0), (0, \eta), u_0, J' u_0, \ldots` with $`\eta = (\sqrt{2} / 2) f \Omega`, and let {lean}`ψ`
be positive on that frame. Then the circle and time forms {lean}`(ds, dt)`, as elements of
$`\ker \delta_{\omega}` with {lean}`ds` first, together with {lean}`ψ` give a complex-positive
orientation of the determinant line of $`\delta_{\omega}`. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul_timeForm
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o)
    [FiniteDimensional ℝ (ker (SeibergWitten.complexDeformationOperator o _ hJo))]
    {ds dt : ker (SeibergWitten.complexDeformationOperator o _ hJo)}
    (hds : (ds : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
    (hdt : (dt : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))
    {C : Submodule ℝ (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)
      ℝ 0 × SmoothForm.selfDualForms (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) o)}
    (hC : IsCompl (range (SeibergWitten.complexDeformationOperator o _ hJo)) C)
    (hCJ : ∀ y ∈ C, SeibergWitten.deformationTargetComplexStructure o _ hJo y ∈ C) {c : ℕ}
    (hker : finrank ℝ (ker (SeibergWitten.complexDeformationOperator o _ hJo)) = 2)
    (hCc : finrank ℝ C = 2 * c + 2)
    {f : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 0}
    (hfC : (f, 0) ∈ C) {η : SmoothForm.selfDualForms (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) o}
    (hη : (η : SmoothForm _ _ ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (suspensionForm φ σ hσ) f)
    {u : Fin c → C} {ψ : Dual ℝ (detLine ℝ C)}
    (hψ : 0 < ψ (ιMulti ℝ _ ((Fin.cons ⟨(f, 0), hfC⟩ (Fin.cons
      ⟨(0, η), SeibergWitten.zero_mk_mem_of_mk_zero_mem o _ hJo hCJ hfC
        (by rwa [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg])⟩
        (((deformationTargetComplexStructure o _ hJo).restrict C hCJ).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc))) :
    (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl hC).symm
        (ιMulti ℝ _ (![ds, dt] ∘ Fin.cast hker) ⊗ₜ ψ)) := by
  obtain ⟨ds, hds'⟩ := ds
  obtain ⟨dt, hdt'⟩ := dt
  obtain rfl : ds = _ := hds
  obtain rfl : dt = _ := hdt
  -- `M` is nonempty, since otherwise all forms on `X_φ` vanish and `ker δ_ω` is zero.
  have : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    have : Subsingleton (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ) ℝ 1) :=
      ⟨fun a b ↦ Subtype.ext (funext fun q ↦
        (hM.false (uncurry_mk_surjective φ q.2).choose.2).elim)⟩
    rw [finrank_zero_of_subsingleton] at hker
    exact absurd hker (by norm_num)
  set ds : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1 :=
    SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)
  -- The complex frame of `ds` in `ker δ_ω` is `(ds, dt)`.
  have hframe : ((suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure.restrict
      _ fun _ hx ↦ (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
        ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame ![⟨ds, hds'⟩] =
      ![⟨ds, hds'⟩, ⟨SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ), hdt'⟩] := by
    funext k
    refine Subtype.ext ?_
    refine (AlmostComplexStructure.coe_complexRealFrame_restrict _ _ _ _ k).trans ?_
    have h : (fun i ↦ ((![⟨ds, hds'⟩] : Fin 1 → ker _) i : SmoothForm _ _ ℝ 1)) = ![ds] := by
      funext i
      fin_cases i
      rfl
    rw [h, complexRealFrame_covectorComplexStructure_suspensionAlmostComplexStructure]
    fin_cases k <;> rfl
  have hind : LinearIndependent ℝ
      (((suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure.restrict
        _ fun _ hx ↦ (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
          ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame ![⟨ds, hds'⟩]) := by
    rw [hframe]
    refine LinearIndependent.of_comp (ker _).subtype ?_
    convert linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm φ using 1
    funext k
    fin_cases k <;> rfl
  have h := isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul
      o _ hJo hC hCJ (n := 1) hker hCc hind hfC
      (by rwa [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg]) hψ
  rw [hframe] at h
  exact h

end SmoothMappingTorus

end TauCeti
