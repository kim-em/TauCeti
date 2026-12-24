/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Analysis.Calculus.Morse.NormalForm
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Local frames in which a field of bilinear forms has constant coefficients

Let $`V \to B` be a $`C^n` real vector bundle with finite-dimensional model fibre $`F`, and let
$`\Omega` be a $`C^n` field of bilinear forms on its fibres, all with the same symmetry
$`\Omega(x, u, v) = \varepsilon \cdot \Omega(x, v, u)`, and nondegenerate at a point $`x_0`. The two
cases of interest are $`\varepsilon = -1`, a symplectic vector bundle near $`x_0` such as the
symplectic normal bundle of a symplectic submanifold
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle")}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`),
and $`\varepsilon = 1`, a nondegenerate fibre metric of any signature. This file shows that $`V` has
a $`C^n` local frame near $`x_0` in which $`\Omega` has constant coefficients.

Read in a trivialization $`e` of the atlas of $`V` whose base set contains $`x_0`, the fibre forms
become the $`C^n` family $`\beta(y) = \Omega(y, e_y^{-1}(\cdot), e_y^{-1}(\cdot))` of bilinear forms
on $`F` ({name}`Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ`). The theorem
{forward}`Bundle.Trivialization.exists_contMDiffOn_bilinear_symm_apply_eq` produces a $`C^n` family
$`P(y)` of invertible operators on $`F`, equal to the identity at $`x_0` and with $`C^n` inverses,
such that

$`\Omega(y, e_y^{-1}(P(y, u)), e_y^{-1}(P(y, v))) = \Omega(x_0, e_{x_0}^{-1}(u), e_{x_0}^{-1}(v))`

for every $`y` near $`x_0`. So in the local frame $`u \mapsto e_y^{-1}(P(y, u))` the fibre form is
the constant form $`\beta x_0` of the model fibre. For $`\varepsilon = -1`, composing with a
symplectic basis of $`(F, \beta x_0)` turns the frame into a Darboux frame of $`V`: symplectic
vector bundles are locally trivial as symplectic vector bundles.

The operator $`P(y)` is the canonical congruence
$`\operatorname{morseCongruence}(\beta(y), \beta(x_0))`, the square root near the identity of
$`(\beta y)^{-1} \circ \beta x_0`, which is a congruence for any two nearby forms with a common
symmetry ({name}`TauCeti.eventually_morseCongruence_apply_of_eq_mul`). It depends smoothly on the
pair of forms, so $`P` is as regular as $`\Omega`.

In such a frame of a symplectic vector bundle, the product rule for a connection preserving
$`\Omega` makes its connection one-forms take values in the symplectic Lie algebra of the constant
form, which is the hypothesis under which the minimal coupling form
{name (scope := "TauCeti.Geometry.Symplectic.MinimalCoupling")}`TauCeti.minimalCouplingForm` of a
single trivialization is computed.

## Main results

* {forward}`Bundle.Trivialization.exists_contMDiffOn_bilinear_symm_apply_eq`: a $`C^n` field of
  bilinear forms with a common symmetry on a $`C^n` vector bundle with finite-dimensional fibres,
  nondegenerate at $`x_0`, has constant coefficients near $`x_0` in a $`C^n` local frame obtained
  from any trivialization at $`x_0` by a $`C^n` family of invertible operators equal to the identity
  at $`x_0`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 2.6 (symplectic vector bundles are locally trivial as
  symplectic bundles).
* R. S. Palais, _Morse theory on Hilbert manifolds_, Topology *2* (1963), 299--340, Section 2
  (the operator square root).
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V IB]

/-- *Local frames with constant coefficients.* Let {lean}`Ω` be a $`C^n` field of bilinear forms on
the fibres of a $`C^n` vector bundle {lean}`V` with finite-dimensional model fibre {lean}`F`, over
the base set of a trivialization {lean}`e` of its atlas, all with the same symmetry
$`\Omega(x, u, v) = \varepsilon \cdot \Omega(x, v, u)` (symmetric for $`\varepsilon = 1`,
skew-symmetric for $`\varepsilon = -1`), and let {lean}`Ω` be nondegenerate at a point {lean}`x₀` of
that base set. Then there are an open neighbourhood $`U` of {lean}`x₀` in the base set and a family
$`P` of operators on {lean}`F`, equal to the identity at {lean}`x₀`, $`C^n` on $`U` together with
its inverses, invertible on $`U`, in which {lean}`Ω` has constant coefficients:
$`\Omega(y, e_y^{-1}(P(y, u)), e_y^{-1}(P(y, v))) = \Omega(x_0, e_{x_0}^{-1}(u), e_{x_0}^{-1}(v))`
for $`y \in U`. -/
theorem exists_contMDiffOn_bilinear_symm_apply_eq {Ω : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ}
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hΩ : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n (fun x ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x))
      e.baseSet)
    (ε : ℝ) (hsymm : ∀ x ∈ e.baseSet, ∀ u v, Ω x u v = ε * Ω x v u) {x₀ : B}
    (hx₀ : x₀ ∈ e.baseSet) (hnd : Function.Injective (Ω x₀)) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.baseSet ∧ ∃ P : B → F →L[ℝ] F, P x₀ = 1 ∧
      ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n P U ∧
      ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (fun y ↦ (P y).inverse) U ∧
      (∀ y ∈ U, (P y).IsInvertible) ∧
      ∀ y ∈ U, ∀ u v, Ω y (e.symm y (P y u)) (e.symm y (P y v)) =
        Ω x₀ (e.symm x₀ u) (e.symm x₀ v) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- The fibre forms read in `e`: a `C^n` family of bilinear forms on `F` with the symmetry `ε`.
  set β : B → F →L[ℝ] F →L[ℝ] ℝ := fun y ↦
    ((Ω y).toLinearMap₁₂.compl₁₂ (e.symmₗ ℝ y) (e.symmₗ ℝ y)).toContinuousBilinearMap
  have hβ : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n β e.baseSet :=
    e.contMDiffOn_compl₁₂_symmₗ hΩ
  have hβ_apply {y : B} (hy : y ∈ e.baseSet) (u v : F) :
      β y u v = Ω y (e.symm y u) (e.symm y v) := by
    simp [β, e.symmₗ_apply hy]
  have hβsymm {y : B} (hy : y ∈ e.baseSet) (u v : F) : β y u v = ε * β y v u := by
    rw [hβ_apply hy, hβ_apply hy, hsymm y hy]
  -- At `x₀` the form read in `e` is nondegenerate, hence invertible.
  have hβ₀ : (β x₀).IsInvertible := by
    refine ContinuousLinearMap.isInvertible_of_injective fun u u' huu' ↦ ?_
    have h : e.symm x₀ u = e.symm x₀ u' := hnd (ContinuousLinearMap.ext fun w ↦ by
      rw [← e.symm_apply_apply_mk hx₀ w, ← hβ_apply hx₀, ← hβ_apply hx₀, huu'])
    simpa [e.apply_mk_symm hx₀] using congrArg (fun w ↦ (e ⟨x₀, w⟩).2) h
  -- The canonical congruences of `β y` with `β x₀` are a congruence, smooth in `y` and invertible
  -- for `y` near `x₀`.
  have hT : Tendsto (fun y ↦ (β y, β x₀)) (𝓝 x₀) (𝓝 (β x₀, β x₀)) :=
    ((hβ.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx₀)).tendsto).prodMk_nhds
      tendsto_const_nhds
  have h1 : (1 : F →L[ℝ] F).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  let P : B → F →L[ℝ] F := fun y ↦ morseCongruence (β y) (β x₀)
  have hS : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet ∧
      ContDiffAt ℝ n (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (F →L[ℝ] F →L[ℝ] ℝ) ↦
        morseCongruence p.1 p.2) (β y, β x₀) ∧ (P y).IsInvertible ∧
      ∀ u v, β y (P y u) (P y v) = β x₀ u v := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀,
      hT.eventually (eventually_contDiffAt_morseCongruence hβ₀ (n := n)),
      ((tendsto_morseCongruence hβ₀).comp hT).eventually h1.eventually_nhds,
      hT.eventually (eventually_morseCongruence_apply_of_eq_mul hβ₀ ε)] with y hy hyd hyi hyc
    exact ⟨hy, hyd, hyi, hyc (hβsymm hy) (hβsymm hx₀)⟩
  obtain ⟨U, hUS, hUo, hx₀U⟩ := eventually_nhds_iff.mp hS
  -- On `U`, `P` is `C^n` as the composite of the smooth congruence with the `C^n` forms.
  have hP {y : B} (hy : y ∈ U) : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) n P y := by
    obtain ⟨hyb, hyd, -, -⟩ := hUS y hy
    exact ContDiffAt.comp_contMDiffAt (f := fun y ↦ (β y, β x₀)) (x := y) hyd
      (((hβ y hyb).contMDiffAt (e.open_baseSet.mem_nhds hyb)).prodMk_space contMDiffAt_const)
  refine ⟨U, hUo, hx₀U, fun y hy ↦ (hUS y hy).1, P, morseCongruence_self hβ₀,
    fun y hy ↦ (hP hy).contMDiffWithinAt, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy u v ↦ ?_⟩
  · obtain ⟨-, -, hyi, -⟩ := hUS y hy
    exact (ContDiffAt.comp_contMDiffAt hyi.contDiffAt_map_inverse (hP hy)).contMDiffWithinAt
  · obtain ⟨-, -, hyi, -⟩ := hUS y hy
    exact hyi
  · obtain ⟨hyb, -, -, hyc⟩ := hUS y hy
    rw [← hβ_apply hyb, ← hβ_apply hx₀]
    exact hyc u v

end Bundle.Trivialization
