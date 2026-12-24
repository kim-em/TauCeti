/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Manifold.MFDeriv.Translation
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations and time rotations of Floer cylinders

Let $`\omega` be a two-form on a manifold $`M`. A Floer cylinder is a map
$`u : \mathbb{R} \times \mathbb{R} \to M` solving
$`\partial_s u - X_{K_s} + J (\partial_t u - X_{K_t}) = 0` for a Hamiltonian one-form
$`K = K_s ds + K_t dt` and almost complex structures $`J`. Translating the domain by $`c`,
$`w \mapsto u (w + c)`, translates the perturbed derivative
({name}`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`). So where the data $`K` and $`J` are
invariant under $`c`, the translate of a solution is again a solution. This is stated pointwise as
{forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`. For autonomous
data, a Hamiltonian $`H` on $`M` with $`K = H \, dt` and almost complex structures depending only on
the target point, this holds for every $`c`. So the translations $`u \mapsto u(\cdot + a, \cdot)`
and the time rotations $`u \mapsto u(\cdot, \cdot + \theta)`, the translation flows
{name}`TauCeti.translationFlow` along $`(1, 0)` and $`(0, 1)`, preserve the differentiable solutions
({forward}`TauCeti.SmoothTwoForm.isInvariant_translationFlow_setOf_autonomous`).

The maps fixed by all time rotations are those with $`\partial_t u = 0`
({name}`MDifferentiable.forall_periodic_smul_iff`). On them the autonomous Floer equation reduces to
the ordinary differential equation $`\partial_s u = J X_H(u)`
({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_autonomous_iff`). Away from
them, for cylinders with a constant end, the stabilizer of the translation and rotation action is
finite ({name}`Function.Periodic.exists_periodic_iff_of_tendsto_atBot`). Infinitesimally, a constant
combination $`a \partial_s u + b \partial_t u` is the derivative of $`u` in the direction $`(a, b)`;
if it vanishes identically, $`u` is invariant under all translations along $`(a, b)`, so for such a
cylinder $`(a, b) = 0`: $`\partial_s u` and $`\partial_t u` are linearly independent as global
sections ({forward}`MDifferentiable.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot`).
These are the inputs, on classical solutions, to the dimension count for autonomous Floer cylinders
which are not time-independent.

These are statements about classical solutions; no Sobolev completion, regularity or
transversality is asserted.

## Main results

* {forward}`MDifferentiable.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot`: for a
  cylinder with a constant end which is not invariant under every time rotation, a direction in
  which the derivative vanishes everywhere is zero.
* {forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`: translates of
  solutions are solutions where the data are invariant.
* {forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right`:
  translates in $`s` of solutions for cylindrical data are solutions, with the same energy over the
  translated sets.
* {forward}`TauCeti.SmoothTwoForm.isInvariant_translationFlow_setOf_autonomous`: the translation
  flows preserve the differentiable solutions of the autonomous Floer equation.
* {forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_autonomous_iff`: on a map with
  $`\partial_t u = 0` the autonomous Floer equation is $`\partial_s u = J X_H(u)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the translation action on connecting trajectories and on
  time-independent solutions for autonomous Hamiltonians.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace MDifferentiable

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- *Independence of $`\partial_s u` and $`\partial_t u` for a cylinder with a constant end.* Let
{lean}`u` be a differentiable map on the cylinder $`\mathbb{R} \times \mathbb{R}` tending to
{lean}`x` as $`s \to -\infty` uniformly in $`t`, and not invariant under every time rotation
$`(s, t) \mapsto (s, t + \theta)`. If the derivative of {lean}`u` in the direction $`w = (a, b)`,
that is $`a \partial_s u + b \partial_t u`, vanishes everywhere, then $`w = 0`. -/
theorem eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot [T2Space M] {u : ℝ × ℝ → M}
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) {x : M} (hx : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (hθ : ∃ θ : ℝ, ¬Periodic u (0, θ)) {w : ℝ × ℝ}
    (hw : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w = 0) : w = 0 := by
  have hper := hu.forall_periodic_smul_iff.2 hw
  have hw₁ : w.1 = 0 := by simpa using (hper 1).fst_eq_zero_of_tendsto_atBot hx hθ
  -- Then the multiples of `w` are time rotations, and all of them would be periods.
  have hw₂ : w.2 = 0 := by
    by_contra hw₂
    obtain ⟨θ, hθ⟩ := hθ
    refine hθ ?_
    convert hper (θ / w.2) using 1
    ext <;> simp [hw₁, div_mul_cancel₀ θ hw₂]
  exact Prod.ext hw₁ hw₂

end MDifferentiable

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M)

/-- *Translations preserve Floer solutions.* If {lean}`u` solves the Floer equation at $`z + c`, and
the Hamiltonian one-form $`K = K_s \, ds + K_t \, dt` takes the same value at $`z + c` as at
{lean}`z`, then the translate $`w \mapsto u (w + c)` solves the Floer equation at {lean}`z`, for the
same almost complex structure on the tangent space at {lean}`u (z + c)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_add_right {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {z c : ℝ × ℝ} (hKs : Ks (z + c) = Ks z) (hKt : Kt (z + c) = Kt z)
    {J : AlmostComplexStructure (TangentSpace I (u (z + c)))}
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u (z + c)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt (fun w ↦ u (w + c)) z).toLinearMap := by
  -- At `z` the perturbed derivative only sees the values of the data at `z`.
  have hK : ω.perturbedMFDeriv (fun w ↦ Ks (w + c)) (fun w ↦ Kt (w + c)) (fun w ↦ u (w + c)) z =
      ω.perturbedMFDeriv Ks Kt (fun w ↦ u (w + c)) z := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, hKs, hKt]
  rwa [← ω.perturbedMFDeriv_comp_add_right Ks Kt u c z, hK] at hF

/-- *Translates of cylindrical Floer solutions.* Let {lean}`u` solve the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0` of the cylindrical datum $`H_t dt` at the
points of {lean}`U`, with energy density integrable over {lean}`S` and energy at most {lean}`E₀`
there. Then for every {lean}`c` the translate $`w \mapsto u(w + (c, 0))` solves the same equation at
the points of {lean}`(· + (c, 0)) ⁻¹' U`, and its energy density is integrable over
{lean}`(· + (c, 0)) ⁻¹' S`, with energy at most {lean}`E₀` there: the data are invariant under
translations in $`s`, and so is Lebesgue measure. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
    {U S : Set (ℝ × ℝ)} {c E₀ : ℝ}
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) S)
    (hE : ∫ z in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ E₀) :
    (∀ z ∈ (· + ((c, 0) : ℝ × ℝ)) ⁻¹' U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u (z + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (c, 0)))
        ((· + ((c, 0) : ℝ × ℝ)) ⁻¹' S) ∧
      ∫ z in (· + ((c, 0) : ℝ × ℝ)) ⁻¹' S,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z ≤ E₀ := by
  -- The translation by `(c, 0)` preserves Lebesgue measure and the cylindrical data.
  have hmp : MeasurePreserving (· + ((c, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume c).prod (measurePreserving_add_right volume 0)
  have hρ : (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (c, 0))) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u ∘ (· + ((c, 0) : ℝ × ℝ)) :=
    funext (ω.floerEnergyDensity_cylindrical_comp_add_right H u c)
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · -- The data take the same value at `z` and at `z + (c, 0)`.
    have ht : (z + ((c, 0) : ℝ × ℝ)).2 = z.2 := by simp only [Prod.snd_add, add_zero]
    have h := hfl (z + (c, 0)) hz
    rw [ht] at h
    exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) h
  · rw [hρ]
    exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight _)).2 hint
  · rw [hρ]
    exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _).trans_le hE

/-- *The translation flows preserve autonomous Floer cylinders.* For a Hamiltonian {lean}`H` on
{lean}`M` and almost complex structures {lean}`J` depending only on the target point, the continuous
maps $`u : \mathbb{R} \times \mathbb{R} \to M` which are differentiable and solve
$`\partial_s u + J (\partial_t u - X_H(u)) = 0` form an invariant set of the translation flow along
every vector {lean}`v`; for $`v = (1, 0)` and $`v = (0, 1)` these are the translations and the time
rotations of the cylinder. -/
theorem isInvariant_translationFlow_setOf_autonomous (H : M → ℝ)
    (J : (x : M) → AlmostComplexStructure (TangentSpace I x)) (v : ℝ × ℝ) :
    IsInvariant (translationFlow v)
      {u : C(ℝ × ℝ, M) | MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u ∧
        ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ H) u z).toLinearMap} := by
  intro t u ⟨hu, hF⟩
  have he : ⇑(translationFlow v t u) = fun w ↦ u (w + t • v) :=
    funext fun w ↦ translationFlow_apply v t u w
  rw [Set.mem_ofPred_eq, he]
  refine ⟨fun z ↦ (hu (z + t • v)).comp z
    (differentiableAt_id.add_const (t • v)).mdifferentiableAt, fun z ↦ ?_⟩
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl rfl (hF (z + t • v))

/-- *Time-independent autonomous Floer cylinders.* At a point where $`\partial_t u = 0`, for
instance on a map fixed by all time rotations, the autonomous Floer equation
$`\partial_s u + J (\partial_t u - X_H(u)) = 0` says $`\partial_s u = J X_H(u)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_autonomous_iff (H : M → ℝ) {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (J : AlmostComplexStructure (TangentSpace I (u z)))
    (hz : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ H) u z).toLinearMap ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = J (ω.hamiltonianVectorField H (u z)) := by
  rw [isComplexLinearMap_perturbedMFDeriv_iff, stdComplexLineImag_eq, stdComplexLineReal_eq, hz]
  simp [hamiltonianVectorField_const, add_neg_eq_zero]

end TauCeti.SmoothTwoForm
