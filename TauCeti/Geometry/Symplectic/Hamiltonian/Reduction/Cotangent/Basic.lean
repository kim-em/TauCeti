/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Relation
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent reduction at zero

Let a Lie group $`G` act smoothly, freely and properly on a manifold $`Q`, so that the orbit
projection $`Q \to Q / G` is a smooth submersion whose vertical tangent vectors are the orbit
directions $`\mathfrak{g} \cdot q` ({name}`ProperSMul.isSubmersion_quotientMk`,
{name}`ProperSMul.ker_mfderiv_quotientMk`). The cotangent-lifted action of $`G` on $`T\cdot Q` has
the moment map $`\langle\mu(q, p), \xi\rangle = p(\xi_Q(q))`
({name}`TauCeti.CotangentBundle.momentMap`). This file proves the ingredients of the model case
$`T^*Q /\!\!/_0 G \cong T^*(Q / G)` of cotangent bundle reduction: a reduction map $`\Psi` from the
zero level $`\mu^{-1}(0)` onto $`T\cdot(Q / G)` whose fibres are exactly the $`G`-orbits, and which
pulls the canonical symplectic form of $`T\cdot(Q / G)` back to that of $`T\cdot Q` along smooth
families in $`\mu^{-1}(0)`. The map descended to the reduced space $`\mu^{-1}(0) / G`, and the
symplectomorphism with $`T\cdot(Q / G)`, are in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace`.

Most statements are made for a map $`\rho : Q \to B` with the properties of the orbit projection
that they use, and the final section applies them to the orbit projection itself. Write $`\Psi` for
the reduction map below.

* *Horizontal covectors.* A covector $`p` at $`q` lies in $`\mu^{-1}(0)` exactly when it vanishes on
  the orbit directions, that is on $`\ker d\rho_q`
  ({forward}`TauCeti.CotangentBundle.momentMap_eq_zero_iff_of_ker_eq`). Such a covector is the
  pullback $`p = p' \circ d\rho_q` of a covector $`p'` at $`\rho q`
  ({forward}`TauCeti.CotangentBundle.momentMap_eq_zero_iff_exists_cotangentRel`), and of only one
  ({forward}`TauCeti.CotangentBundle.eq_reductionMap_of_cotangentRel`); in terms of the cotangent
  relation of $`\rho`, $`(q, p)` is related to $`(\rho q, p')`. If $`\rho = e \circ \pi` for a
  diffeomorphism $`e`, the cotangent lift of $`e` carries reduced covectors along $`\pi` to those
  along $`\rho` ({forward}`Diffeomorph.cotangent_reductionMap`).
* *The reduction map.* The map $`(q, p) \mapsto (\rho q, p \circ R)`, for a right inverse $`R` of
  $`d\rho_q` ({forward}`TauCeti.CotangentBundle.reductionMap`), sends a horizontal covector to that
  $`p'` ({forward}`TauCeti.CotangentBundle.cotangentRel_reductionMap`); off the horizontal covectors
  its value depends on the choice of $`R` and carries no meaning. On $`\mu^{-1}(0)` it is invariant
  under $`G` ({forward}`TauCeti.CotangentBundle.reductionMap_smul`), its fibres are exactly the
  $`G`-orbits ({forward}`TauCeti.CotangentBundle.reductionMap_eq_reductionMap_iff`), and it is onto
  $`T\cdot B` ({forward}`TauCeti.CotangentBundle.exists_momentMap_eq_zero_and_reductionMap_eq`).
* *Smoothness.* If $`\rho` is a smooth submersion with boundaryless source, the reduction map is
  smooth along every smooth family of horizontal covectors
  ({forward}`TauCeti.CotangentBundle.contMDiffAt_reductionMap_comp`): near any point it agrees with
  the pullback of covectors along a smooth family of local sections of $`\rho`.
* *Descent of the tautological forms.* Along such a family $`f`, the reduction map pulls the
  Liouville form $`\lambda` of $`T\cdot B` back to that of $`T\cdot Q`,
  $`(\Psi \circ f)^* \lambda_B = f^* \lambda_Q`
  ({forward}`TauCeti.CotangentBundle.mpullback_reductionMap_comp_liouvilleForm`), and likewise the
  canonical symplectic forms $`\omega = -d\lambda`
  ({forward}`TauCeti.CotangentBundle.mpullback_reductionMap_comp_symplecticForm`). Applied to smooth
  parametrizations of pieces of $`\mu^{-1}(0)`, this says that the restriction of $`\omega_Q` to the
  zero level, the form that the reduced symplectic form of $`\mu^{-1}(0) / G` descends, is the
  pullback of $`\omega_{Q / G}` along $`\Psi`.
* *Residual symmetries.* If a group $`R` acts on $`B` and
  $`\rho (g \cdot q) = \varphi g \cdot \rho q` for a homomorphism $`\varphi : G \to R`, for instance
  the projection to $`G / N` when $`\rho` is the orbit projection of a normal subgroup $`N`, the
  reduction map intertwines the cotangent-lifted actions,
  $`\Psi (g \cdot z) = \varphi g \cdot \Psi z` on horizontal covectors
  ({forward}`TauCeti.CotangentBundle.reductionMap_smul_of_apply_smul`), and it intertwines the
  cotangent moment maps: $`\mu_R(\Psi(z)) \circ d\varphi = \mu_G(z)`
  ({forward}`TauCeti.CotangentBundle.momentMap_reductionMap_comp_groupLieAlgebraMap`). These are the
  residual data of cotangent reduction in stages.

For the orbit projection of a free proper action, all these hypotheses hold
({forward}`ProperSMul.reductionMap_eq_reductionMap_iff_quotientMk`,
{forward}`ProperSMul.exists_momentMap_eq_zero_and_reductionMap_eq_quotientMk`,
{forward}`ProperSMul.mpullback_reductionMap_comp_symplecticForm_quotientMk`). The model space of
$`T\cdot(Q / G)` has dimension $`2(\dim Q - \dim G)`, and so does the model space of the
Marsden–Weinstein–Meyer reduced space of $`T\cdot Q` at any value $`\nu` fixed by $`\mathfrak{g}`,
in particular at zero ({forward}`TauCeti.CotangentBundle.finrank_quotientModelSpace_level`).

## References

* Jerrold Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2
  (cotangent bundle reduction, in particular at zero).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  Springer, 1999, Section 12.1 (momentum maps of cotangent lifts).
-/

public section

noncomputable section

open Bundle Function Filter Manifold Module
open scoped ContDiff Manifold Topology

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {ρ : Q → B}

/-! ### Descending covectors along a map -/

section Descent

open Classical in
variable (I IB ρ) in
/-- The *reduction map* $`(q, p) \mapsto (\rho q, p \circ R)` from $`T\cdot Q` to $`T\cdot B`, where
$`R` is a chosen continuous right inverse of $`d\rho_q` (and the covector is zero if there is none).
On a covector $`p` vanishing on $`\ker d\rho_q` it does not depend on $`R`: it is the unique
covector $`p'` at $`\rho q` with $`p = p' \circ d\rho_q`
({forward}`TauCeti.CotangentBundle.cotangentRel_reductionMap`). Elsewhere its value carries no
meaning. -/
def reductionMap (z : CotangentBundle I Q) : CotangentBundle IB B :=
  TotalSpace.mk' (EB →L[ℝ] ℝ) (ρ z.proj)
    (if h : (mfderiv I IB ρ z.proj).HasRightInverse then z.snd ∘L h.rightInverse else 0)

/-- The reduction map lies over {lean}`ρ`. -/
@[simp]
theorem proj_reductionMap (z : CotangentBundle I Q) : (reductionMap I IB ρ z).proj = ρ z.proj :=
  (rfl)

/-- Where $`d\rho_q` has a continuous right inverse, the reduction map composes the covector with
the chosen one. -/
theorem reductionMap_snd {z : CotangentBundle I Q} (hρ : (mfderiv I IB ρ z.proj).HasRightInverse) :
    (reductionMap I IB ρ z).snd = z.snd ∘L hρ.rightInverse :=
  dite_eq_left hρ

/-- Where $`d\rho_q` has a continuous right inverse $`R`, the reduction map evaluates as
$`p \circ R`.
-/
theorem reductionMap_snd_apply {z : CotangentBundle I Q}
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse) (w : TangentSpace IB (ρ z.proj)) :
    (reductionMap I IB ρ z).snd w = z.snd (hρ.rightInverse w) := by
  rw [reductionMap_snd hρ]
  rfl

/-- On a covector $`p` at $`q` vanishing on $`\ker d\rho_q`, the reduced covector $`p'` satisfies
$`p'(d\rho_q(v)) = p(v)`. -/
theorem reductionMap_snd_apply_mfderiv {z : CotangentBundle I Q}
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) (v : TangentSpace I z.proj) :
    (reductionMap I IB ρ z).snd (mfderiv I IB ρ z.proj v) = z.snd v := by
  rw [reductionMap_snd_apply hρ, ← sub_eq_zero, ← map_sub]
  refine hz _ ?_
  rw [map_sub, hρ.rightInverse_rightInverse, sub_self]

/-- *The reduced covector is related to the original one.* A covector $`p` at $`q` vanishing on
$`\ker d\rho_q` is the pullback of its reduced covector: $`p = p' \circ d\rho_q`. -/
theorem cotangentRel_reductionMap {z : CotangentBundle I Q}
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) :
    cotangentRel I IB ρ z (reductionMap I IB ρ z) :=
  (cotangentRel_iff I IB ρ _ _).2
    ⟨rfl, ContinuousLinearMap.ext fun v ↦ (reductionMap_snd_apply_mfderiv hρ hz v).symm⟩

/-- *Uniqueness of the reduced covector.* If $`d\rho_q` has a continuous right inverse, every
covector at $`\rho q` whose pullback is $`p` is the reduced covector. -/
theorem eq_reductionMap_of_cotangentRel {z : CotangentBundle I Q} {w : CotangentBundle IB B}
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse) (h : cotangentRel I IB ρ z w) :
    w = reductionMap I IB ρ z := by
  obtain ⟨y, p⟩ := w
  obtain rfl : ρ z.proj = y := cotangentRel_proj h
  refine ext rfl fun v ↦ ?_
  rw [reductionMap_snd_apply hρ, cotangentRel_snd_apply h, hρ.rightInverse_rightInverse]

/-- If $`d\rho_q` has a continuous right inverse, a covector $`p` at $`q` is related to a covector
at $`\rho q` exactly when $`p` vanishes on $`\ker d\rho_q`, and that covector is then the reduced
covector.
-/
theorem cotangentRel_iff_eq_reductionMap {z : CotangentBundle I Q} {w : CotangentBundle IB B}
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse) :
    cotangentRel I IB ρ z w ↔
      (∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) ∧ w = reductionMap I IB ρ z := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, eq_reductionMap_of_cotangentRel hρ h⟩, ?_⟩
  · obtain ⟨y, p⟩ := w
    obtain rfl : ρ z.proj = y := cotangentRel_proj h
    rw [cotangentRel_snd_apply h, hv]
    exact map_zero p
  · rintro ⟨hz, rfl⟩
    exact cotangentRel_reductionMap hρ hz

/-- *The reduced covector through a local section.* Let {lean}`σ` be a map through $`q` that is a
right inverse of {lean}`ρ` near $`\rho q`. For a covector $`p` at $`q` vanishing on $`\ker d\rho_q`,
the reduced covector is the pullback $`p \circ d\sigma_{\rho(q)}`. -/
theorem reductionMap_eq_mk_comp_mfderiv {z : CotangentBundle I Q} {σ : B → Q}
    (hσ : σ (ρ z.proj) = z.proj) (hσd : MDifferentiableAt IB I σ (ρ z.proj))
    (hρd : MDifferentiableAt I IB ρ z.proj) (hρσ : ρ ∘ σ =ᶠ[𝓝 (ρ z.proj)] id)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) :
    reductionMap I IB ρ z =
      TotalSpace.mk' (EB →L[ℝ] ℝ) (ρ z.proj) (z.snd ∘L mfderiv IB I σ (ρ z.proj)) := by
  -- The differential of `σ` is a right inverse of `dρ_q`, by the chain rule for `ρ ∘ σ = id`.
  have hR : ∀ w, mfderiv I IB ρ z.proj (mfderiv IB I σ (ρ z.proj) w) = w := fun w ↦ by
    rw [← mfderiv_comp_apply_of_eq (ρ z.proj) hρd hσd hσ,
      ((hasMFDerivAt_id (ρ z.proj)).congr_of_eventuallyEq hρσ).mfderiv]
    rfl
  refine (eq_reductionMap_of_cotangentRel ⟨_, hR⟩
    ((cotangentRel_iff I IB ρ _ _).2 ⟨rfl, ContinuousLinearMap.ext fun v ↦ ?_⟩)).symm
  let u : TangentSpace I z.proj := mfderiv IB I σ (ρ z.proj) (mfderiv I IB ρ z.proj v)
  have h0 : z.snd (v - u) = 0 := hz _ (by rw [map_sub, hR, sub_self])
  rw [map_sub, sub_eq_zero] at h0
  -- The right-hand side is `z.2 (dσ (dρ v))`, the second component of `TotalSpace.mk'` applied.
  exact h0

/-- *Reduced covectors and diffeomorphisms of the base.* If $`\rho = e \circ \psi` for a
diffeomorphism $`e : B' \simeq B`, the cotangent lift of {lean}`e` sends the reduced covector along
{lean}`ψ` of a covector vanishing on $`\ker d\psi_q` to its reduced covector along {lean}`ρ`. -/
theorem _root_.Diffeomorph.cotangent_reductionMap {EB' HB' : Type*} [NormedAddCommGroup EB']
    [NormedSpace ℝ EB'] [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} {B' : Type*}
    [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' 2 B'] [IsManifold IB 2 B]
    {ψ : Q → B'} (e : B' ≃ₘ⟮IB', IB⟯ B) (he : ⇑e ∘ ψ = ρ) {z : CotangentBundle I Q}
    (hψd : MDifferentiableAt I IB' ψ z.proj) (hψ : (mfderiv I IB' ψ z.proj).HasRightInverse)
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hz : ∀ v, mfderiv I IB' ψ z.proj v = 0 → z.snd v = 0) :
    e.cotangent (reductionMap I IB' ψ z) = reductionMap I IB ρ z := by
  subst he
  -- `z` is related to its reduced covector along `ψ`, which `e` relates to its cotangent lift.
  exact eq_reductionMap_of_cotangentRel hρ ((cotangentRel_comp_iff I IB' IB z _ hψd
    (e.mdifferentiable (by simp) _)).2
      ⟨_, cotangentRel_reductionMap hψ hz, (cotangentRel_diffeomorph_iff IB' IB e _ _).2 rfl⟩)

end Descent

/-! ### Smoothness of the reduction map along a submersion -/

section Smooth

variable [IsManifold I ∞ Q] [IsManifold IB ∞ B] [I.Boundaryless]

/-- Near every covector, the reduction map agrees on horizontal covectors with a smooth map: the
pullback of covectors along a smooth family of local sections of {lean}`ρ`. -/
private theorem exists_contMDiffAt_eventuallyEq_reductionMap (hρ : IsSubmersion I IB ∞ ρ)
    (z₀ : CotangentBundle I Q) :
    ∃ Ψ : CotangentBundle I Q → CotangentBundle IB B,
      ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞ Ψ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) →
        Ψ z = reductionMap I IB ρ z := by
  classical
  obtain ⟨W, hW, hW₀, s, hs, hρs, hs₀⟩ :=
    (hρ.isSubmersionAt z₀.proj).exists_contMDiffOn_uncurry_section
  have hproj : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (fun z : CotangentBundle I Q ↦ z.proj) :=
    contMDiff_proj _
  -- The sections `s q`, replaced by a constant map wherever they miss the base point.
  set S : CotangentBundle I Q → B → Q := fun z ↦
    if s z.proj (ρ z.proj) = z.proj then s z.proj else fun _ ↦ z.proj with hS_def
  have hS : ∀ z, z.proj = S z (ρ z.proj) := fun z ↦ by
    by_cases h : s z.proj (ρ z.proj) = z.proj <;> simp [hS_def, h]
  have hSs : ∀ᶠ z in 𝓝 z₀, S z = s z.proj :=
    (hproj.continuous.continuousAt.eventually hs₀).mono fun z h ↦ by simp [hS_def, h]
  -- The covectors whose base point `q` has `(q, ρ q) ∈ W`.
  have hgraph : Continuous fun z : CotangentBundle I Q ↦ (z.proj, ρ z.proj) :=
    hproj.continuous.prodMk (hρ.contMDiff.continuous.comp hproj.continuous)
  have hW' : ∀ᶠ z in 𝓝 z₀, (z.proj, ρ z.proj) ∈ W :=
    hgraph.continuousAt.preimage_mem_nhds (hW.mem_nhds hW₀)
  refine ⟨fun z ↦ TotalSpace.mk' (EB →L[ℝ] ℝ) (ρ z.proj) (z.snd ∘L mfderiv IB I (S z) (ρ z.proj)),
    ?_, ?_⟩
  · -- Pull covectors back along the jointly smooth family `S`.
    refine contMDiffAt_mk_comp_mfderiv_uncurry (m := ∞) (n := ∞) (Ψ := id)
      (g := fun z ↦ ρ z.proj) hS contMDiffAt_id (hρ.contMDiff.comp hproj).contMDiffAt ?_ (by simp)
    have hsmooth : ContMDiffAt ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod IB) I ∞
        (fun p : CotangentBundle I Q × B ↦ uncurry s (p.1.proj, p.2)) (z₀, ρ z₀.proj) :=
      (hs.contMDiffAt (hW.mem_nhds hW₀)).comp (z₀, ρ z₀.proj)
        ((hproj.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hSs] with p hp
    simp only [uncurry_apply_pair]
    exact congrFun hp p.2
  · filter_upwards [hSs, hW'] with z hz hzW hker
    rw [hz]
    refine (reductionMap_eq_mk_comp_mfderiv ?_ ?_ (hρ.contMDiff.mdifferentiableAt (by simp))
      ?_ hker).symm
    · rw [← hz]
      exact (hS z).symm
    · exact ((hs.contMDiffAt (hW.mem_nhds hzW)).comp (ρ z.proj)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    · -- `ρ (s q w) = w` for `(q, w) ∈ W`, an open neighbourhood of `(q, ρ q)`.
      filter_upwards [(Continuous.prodMk_right z.proj).continuousAt.preimage_mem_nhds
        (hW.mem_nhds hzW)] with w hw
      exact hρs (z.proj, w) hw

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {m : WithTop ℕ∞}

/-- *The reduction map is smooth along smooth families of horizontal covectors.* If {lean}`ρ` is a
smooth submersion with boundaryless source, and a $`C^m` family {lean}`f` of covectors on {lean}`Q`
near {lean}`x₀` vanishes on the vertical tangent vectors of {lean}`ρ`, then the family of reduced
covectors of $`f(x)` is $`C^m` at {lean}`x₀`. -/
theorem contMDiffAt_reductionMap_comp (hρ : IsSubmersion I IB ∞ ρ) {f : X → CotangentBundle I Q}
    {x₀ : X} (hf : ContMDiffAt IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m f x₀)
    (hz : ∀ᶠ x in 𝓝 x₀, ∀ v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v = 0) (hm : m ≤ ∞) :
    ContMDiffAt IX (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) m (reductionMap I IB ρ ∘ f) x₀ := by
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_contMDiffAt_eventuallyEq_reductionMap hρ (f x₀)
  refine ((hΨ.of_le hm).comp x₀ hf).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hΨeq, hz] with x hx hzx
  exact (hx hzx).symm

/-- *The reduction map is smooth along smooth families of horizontal covectors.* The global
version of {name}`TauCeti.CotangentBundle.contMDiffAt_reductionMap_comp`. -/
theorem contMDiff_reductionMap_comp (hρ : IsSubmersion I IB ∞ ρ) {f : X → CotangentBundle I Q}
    (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v = 0) (hm : m ≤ ∞) :
    ContMDiff IX (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) m (reductionMap I IB ρ ∘ f) :=
  fun x ↦ contMDiffAt_reductionMap_comp hρ (hf x) (Eventually.of_forall (hz ·)) hm

/-- *Descent of the Liouville form.* For a smooth submersion {lean}`ρ` with boundaryless source and
a smooth family {lean}`f` of covectors on {lean}`Q` vanishing on the vertical tangent vectors of
{lean}`ρ`, the reduction map pulls the Liouville form of $`T\cdot B` back along {lean}`f` to the
Liouville form of $`T\cdot Q`: $`(\Psi \circ f)^* \lambda_B = f^* \lambda_Q`. -/
theorem mpullback_reductionMap_comp_liouvilleForm [IsManifold IX ∞ X] (hρ : IsSubmersion I IB ∞ ρ)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v = 0) :
    SmoothForm.mpullback (reductionMap I IB ρ ∘ f) (contMDiff_reductionMap_comp hρ hf hz le_rfl)
        (liouvilleForm IB B) =
      SmoothForm.mpullback f hf (liouvilleForm I Q) := by
  apply Subtype.ext
  funext x
  ext v
  have hq : ContMDiff IX I ∞ fun x ↦ (f x).proj := (contMDiff_proj _).comp hf
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    mpullback_liouvilleForm_apply_of_proj_comp_eq (g := ρ ∘ fun x ↦ (f x).proj) (fun _ ↦ rfl)
      ((contMDiff_reductionMap_comp hρ hf hz le_rfl x).mdifferentiableAt (by simp)),
    mpullback_liouvilleForm_apply_of_proj_comp_eq (g := fun x ↦ (f x).proj) (fun _ ↦ rfl)
      ((hf x).mdifferentiableAt (by simp)),
    mfderiv_comp_apply x (hρ.contMDiff.mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp))]
  exact reductionMap_snd_apply_mfderiv (hρ.hasRightInverse_mfderiv (by simp) _) (hz x) _

/-- *Descent of the canonical symplectic form.* For a smooth submersion {lean}`ρ` with boundaryless
source and a smooth family {lean}`f` of covectors on {lean}`Q` vanishing on the vertical tangent
vectors of {lean}`ρ`, the reduction map pulls the canonical symplectic form
$`\omega_B = -d\lambda_B` back along {lean}`f` to $`\omega_Q`:
$`(\Psi \circ f)^* \omega_B = f^* \omega_Q`. -/
theorem mpullback_reductionMap_comp_symplecticForm [IsManifold IX ∞ X] (hρ : IsSubmersion I IB ∞ ρ)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v = 0) :
    SmoothForm.mpullback (reductionMap I IB ρ ∘ f) (contMDiff_reductionMap_comp hρ hf hz le_rfl)
        (symplecticForm IB B) =
      SmoothForm.mpullback f hf (symplecticForm I Q) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, symplecticForm_eq_neg_mextDerivₗ, map_neg, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_reductionMap_comp_liouvilleForm hρ hf hz]

end Smooth

/-! ### The zero level of the cotangent moment map -/

section MomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [CompleteSpace E] [IsManifold I ∞ Q]
  [MulAction G Q] [ContMDiffSMul IG I ∞ G Q]

/-- *Horizontal covectors.* If the vertical tangent vectors of {lean}`ρ` at $`q` are the orbit
directions $`\mathfrak{g} \cdot q`, a covector at $`q` lies in the zero level of the cotangent
moment map exactly when it vanishes on the vertical tangent vectors. -/
theorem momentMap_eq_zero_iff_of_ker_eq {z : CotangentBundle I Q}
    (hker : (mfderiv I IB ρ z.proj).ker =
      (InfinitesimalAction.fundamental IG G I Q).orbitTangent z.proj) :
    momentMap IG G z = 0 ↔ ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0 := by
  simp only [momentMap_eq_zero_iff, ← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- *The zero level consists of pullbacks.* If $`d\rho_q` has a continuous right inverse and the
vertical tangent vectors of {lean}`ρ` at $`q` are the orbit directions, a covector at $`q` lies in
$`\mu^{-1}(0)` exactly when it is the pullback of a covector at $`\rho q`. -/
theorem momentMap_eq_zero_iff_exists_cotangentRel {z : CotangentBundle I Q}
    (hker : (mfderiv I IB ρ z.proj).ker =
      (InfinitesimalAction.fundamental IG G I Q).orbitTangent z.proj)
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse) :
    momentMap IG G z = 0 ↔ ∃ w, cotangentRel I IB ρ z w := by
  rw [momentMap_eq_zero_iff_of_ker_eq hker]
  exact ⟨fun hz ↦ ⟨_, cotangentRel_reductionMap hρ hz⟩,
    fun ⟨_, h⟩ ↦ ((cotangentRel_iff_eq_reductionMap hρ).1 h).1⟩

/-- *The reduction map is onto.* If {lean}`ρ` is surjective and its differentials have continuous
right inverses, every covector on {lean}`B` is the reduced covector of a covector in $`\mu^{-1}(0)`,
namely of its pullback. -/
theorem exists_momentMap_eq_zero_and_reductionMap_eq
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hsurj : Surjective ρ) (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse)
    (w : CotangentBundle IB B) :
    ∃ z : CotangentBundle I Q, momentMap IG G z = 0 ∧ reductionMap I IB ρ z = w := by
  obtain ⟨y, p⟩ := w
  obtain ⟨q, rfl⟩ := hsurj y
  set z : CotangentBundle I Q := TotalSpace.mk' (E →L[ℝ] ℝ) q (p ∘L mfderiv I IB ρ q)
  have h : cotangentRel I IB ρ z (TotalSpace.mk' (EB →L[ℝ] ℝ) (ρ q) p) :=
    (cotangentRel_mk_iff I IB ρ q _ p).2 rfl
  exact ⟨z, (momentMap_eq_zero_iff_exists_cotangentRel (hker q) (hρ q)).2 ⟨_, h⟩,
    (eq_reductionMap_of_cotangentRel (hρ q) h).symm⟩

variable [ContMDiffConstSMul I ∞ G Q]

/-- *The reduction map is invariant on the zero level.* For a {lean}`G`-invariant map {lean}`ρ`
whose differentials have continuous right inverses and whose vertical tangent vectors are the orbit
directions, the reduced covector of $`g \cdot (q, p)` is that of $`(q, p)` whenever
$`\mu(q, p) = 0`. -/
theorem reductionMap_smul
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hinv : ∀ (g : G) q, ρ (g • q) = ρ q) (hρd : ∀ q, MDifferentiableAt I IB ρ q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse) {z : CotangentBundle I Q}
    (hz : momentMap IG G z = 0) (g : G) :
    reductionMap I IB ρ (g • z) = reductionMap I IB ρ z :=
  (eq_reductionMap_of_cotangentRel (hρ _) ((cotangentRel_smul_iff g (hinv g) z (hρd _) _).2
    (cotangentRel_reductionMap (hρ _) ((momentMap_eq_zero_iff_of_ker_eq (hker z.proj)).1 hz)))).symm

/-- *The fibres of the reduction map on the zero level are the orbits.* Let the differentials of
{lean}`ρ` have continuous right inverses, its vertical tangent vectors be the orbit directions, and
its fibres be the {lean}`G`-orbits. Two covectors in $`\mu^{-1}(0)` have the same reduced covector
exactly when they lie in one {lean}`G`-orbit. -/
theorem reductionMap_eq_reductionMap_iff
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hfib : ∀ q q', ρ q = ρ q' ↔ ∃ g : G, g • q = q') (hρd : ∀ q, MDifferentiableAt I IB ρ q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse) {z z' : CotangentBundle I Q}
    (hz : momentMap IG G z = 0) (hz' : momentMap IG G z' = 0) :
    reductionMap I IB ρ z = reductionMap I IB ρ z' ↔ ∃ g : G, g • z = z' := by
  have hinv : ∀ (g : G) q, ρ (g • q) = ρ q := fun g q ↦ ((hfib _ _).2 ⟨g, rfl⟩).symm
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ (reductionMap_smul hker hinv hρd hρ hz g).symm⟩
  obtain ⟨g, hg⟩ := (hfib z.proj z'.proj).1 (congrArg TotalSpace.proj h)
  refine ⟨g, ?_⟩
  -- Both `g • z` and `z'` are pullbacks of the same covector at `ρ q'`, with base point `q'`.
  have h₁ : cotangentRel I IB ρ (g • z) (reductionMap I IB ρ z') :=
    (cotangentRel_smul_iff g (hinv g) z (hρd _) _).2
      (h ▸ cotangentRel_reductionMap (hρ _) ((momentMap_eq_zero_iff_of_ker_eq (hker z.proj)).1 hz))
  have h₂ : cotangentRel I IB ρ z' (reductionMap I IB ρ z') :=
    cotangentRel_reductionMap (hρ _) ((momentMap_eq_zero_iff_of_ker_eq (hker z'.proj)).1 hz')
  exact eq_of_cotangentRel_of_proj_eq h₁ h₂ ((proj_smul g z).trans hg)

end MomentMap

/-! ### Residual symmetries -/

section Residual

variable {R : Type*} [Group R] [MulAction R B]

/-- *The reduction map is equivariant.* Let {lean}`R` act on {lean}`B`, and let
$`\rho (g \cdot q) = r \cdot \rho q` for every $`q`. If {lean}`ρ` is differentiable at $`q` and
$`d\rho_q` has a continuous right inverse, then for a covector $`p` at $`q` vanishing on
$`\ker d\rho_q` the reduced covector of $`g \cdot (q, p)` is {lean}`r` applied to the reduced
covector of $`(q, p)`. -/
theorem reductionMap_smul_of_apply_smul {G : Type*} [Group G] [MulAction G Q]
    [ContMDiffConstSMul I ∞ G Q] [IsManifold I 2 Q] [ContMDiffConstSMul IB ∞ R B]
    [IsManifold IB 2 B] (g : G) (r : R) (hρg : ∀ q, ρ (g • q) = r • ρ q)
    {z : CotangentBundle I Q} (hρd : MDifferentiableAt I IB ρ z.proj)
    (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) :
    reductionMap I IB ρ (g • z) = r • reductionMap I IB ρ z := by
  have hgd : MDifferentiableAt I I (fun x : Q ↦ g • x) z.proj :=
    (contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt IB IB (fun y : B ↦ r • y) (ρ z.proj) :=
    (contMDiff_const_smul (I := IB) (n := ∞) r).mdifferentiableAt (by simp)
  have hρgd : MDifferentiableAt I IB ρ (g • z.proj) :=
    hρd.smul_point_of_apply_smul (n := ∞) (by simp) hρg
  -- The chain rule for `ρ ∘ (g • ·) = (r • ·) ∘ ρ`, with `d(r • ·)` invertible, gives a right
  -- inverse of `dρ` at `g • q`.
  have hchain : (mfderiv I IB ρ (g • z.proj)).comp (mfderiv I I (fun x : Q ↦ g • x) z.proj) =
      (mfderiv IB IB (fun y : B ↦ r • y) (ρ z.proj)).comp (mfderiv I IB ρ z.proj) := by
    rw [← mfderiv_comp z.proj hρgd hgd, ← mfderiv_comp z.proj hrd hρd,
      show ρ ∘ (fun x : Q ↦ g • x) = (fun y : B ↦ r • y) ∘ ρ from funext hρg]
  have hr : (mfderiv IB IB (fun y : B ↦ r • y) (ρ z.proj)).IsInvertible := by
    have h := (Diffeomorph.constSmul IB ∞ r).isLocalDiffeomorph (ρ z.proj)
    rw [Diffeomorph.coe_constSmul] at h
    exact h.isInvertible_mfderiv (by simp)
  have hρgz : (mfderiv I IB ρ (g • z).proj).HasRightInverse := by
    rw [proj_smul]
    exact (hchain ▸ (ContinuousLinearMap.HasRightInverse.of_isInvertible hr).comp hρ).of_comp
  -- `g • z` is the pullback of `r` applied to the reduced covector of `z`.
  exact (eq_reductionMap_of_cotangentRel hρgz
    ((cotangentRel_smul_smul_iff g r hρg z hρd _).2 (cotangentRel_reductionMap hρ hz))).symm

/-- *The reduction map intertwines the cotangent moment maps.* Let a group {lean}`R` act smoothly on
{lean}`B`, let {lean}`φ : G →* R` be a homomorphism differentiable at the identity, and let
$`\rho (g \cdot q) = \varphi g \cdot \rho q` for every $`g` and $`q`. For a covector $`p` at $`q`
vanishing on $`\ker d\rho_q`, where {lean}`ρ` is differentiable with a continuous right inverse of
its differential, the cotangent moment map of {lean}`R` at the reduced covector, composed with
$`d\varphi : \mathfrak{g} \to \mathfrak{r}`, is the cotangent moment map of {lean}`G` at $`p`:
$`\mu_R(\Psi(q, p)) \circ d\varphi = \mu_G(q, p)`.
-/
theorem momentMap_reductionMap_comp_groupLieAlgebraMap {EG HG : Type*} [NormedAddCommGroup EG]
    [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*}
    [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G Q] [ContMDiffSMul IG I 1 G Q]
    {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
    {IR : ModelWithCorners ℝ ER HR} [TopologicalSpace R] [ChartedSpace HR R]
    [ContMDiffSMul IR IB 1 R B] (φ : G →* R) (hφ : MDifferentiableAt IG IR φ 1)
    (hρφ : ∀ (g : G) q, ρ (g • q) = φ g • ρ q) {z : CotangentBundle I Q}
    (hρd : MDifferentiableAt I IB ρ z.proj) (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v = 0) :
    (momentMap IR R (reductionMap I IB ρ z)).comp (φ.groupLieAlgebraMap IG IR).toLinearMap =
      momentMap IG G z := by
  ext ξ
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, momentMap_apply, momentMap_apply,
    proj_reductionMap, ← mfderiv_fundamentalVectorField_of_map_smul_monoidHom φ hρd
      ((ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := I) (n := 1) z.proj).mdifferentiableAt
        one_ne_zero)
      ((ContMDiffSMul.contMDiff_smul_const (I := IR) (I' := IB) (n := 1)
        (ρ z.proj)).mdifferentiableAt one_ne_zero) hφ (fun g ↦ hρφ g z.proj) ξ]
  exact reductionMap_snd_apply_mfderiv hρ hz _

end Residual

end TauCeti.CotangentBundle

/-! ### Cotangent reduction at zero for a free proper action -/

namespace ProperSMul

open TauCeti TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]

omit [FiniteDimensional ℝ EG] [FiniteDimensional ℝ E] in
/-- The model space $`\mathbb{R}^{\dim Q - \dim G} \times (\mathbb{R}^{\dim Q - \dim G})^*` of the
cotangent bundle of the orbit space $`Q / G` has dimension $`2(\dim Q - \dim G)`. -/
theorem finrank_quotientModelSpace_prod_dual :
    finrank ℝ (QuotientModelSpace EG E × (QuotientModelSpace EG E →L[ℝ] ℝ)) =
      2 * (finrank ℝ E - finrank ℝ EG) := by
  rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, finrank_quotientModelSpace, two_mul]

/-- *Cotangent reduction at zero: the fibres.* For a free proper action, two covectors in the zero
level of the cotangent moment map have the same reduced covector on $`Q / G` exactly when they lie
in one {lean}`G`-orbit. -/
theorem reductionMap_eq_reductionMap_iff_quotientMk {z z' : CotangentBundle I Q}
    (hz : momentMap IG G z = 0) (hz' : momentMap IG G z' = 0) :
    letI := orbitRelQuotientChartedSpace IG G I Q
    reductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q)) z =
        reductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q)) z' ↔
      ∃ g : G, g • z = z' := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  exact CotangentBundle.reductionMap_eq_reductionMap_iff ker_mfderiv_quotientMk
    (fun _ _ ↦ MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq)
    (fun q ↦ (contMDiff_quotientMk q).mdifferentiableAt (by simp))
    (isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp)) hz hz'

omit [ContMDiffConstSMul I ∞ G Q] in
/-- *Cotangent reduction at zero: surjectivity.* For a free proper action, every covector on the
orbit space $`Q / G` is the reduced covector of a covector in the zero level of the cotangent moment
map. -/
theorem exists_momentMap_eq_zero_and_reductionMap_eq_quotientMk :
    letI := orbitRelQuotientChartedSpace IG G I Q
    ∀ w : CotangentBundle 𝓘(ℝ, QuotientModelSpace EG E) (MulAction.orbitRel.Quotient G Q),
      ∃ z : CotangentBundle I Q, momentMap IG G z = 0 ∧
        reductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q)) z =
          w := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  exact CotangentBundle.exists_momentMap_eq_zero_and_reductionMap_eq ker_mfderiv_quotientMk
    Quotient.mk_surjective (isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp))

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]

omit [ContMDiffConstSMul I ∞ G Q] in
/-- *Cotangent reduction at zero: descent of the symplectic form.* For a free proper action and a
smooth family {lean}`f` of covectors in the zero level of the cotangent moment map, the reduction
map to $`T\cdot(Q / G)` is smooth along {lean}`f` and pulls the canonical symplectic form of
$`T\cdot(Q / G)` back to that of $`T\cdot Q`. -/
theorem mpullback_reductionMap_comp_symplecticForm_quotientMk {f : X → CotangentBundle I Q}
    (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f) (hz : ∀ x, momentMap IG G (f x) = 0) :
    letI := orbitRelQuotientChartedSpace IG G I Q
    SmoothForm.mpullback
        (reductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q)) ∘ f)
        (contMDiff_reductionMap_comp isSubmersion_quotientMk hf
          (fun x ↦ (momentMap_eq_zero_iff_of_ker_eq (ker_mfderiv_quotientMk _)).1 (hz x)) le_rfl)
        (symplecticForm 𝓘(ℝ, QuotientModelSpace EG E) (MulAction.orbitRel.Quotient G Q)) =
      SmoothForm.mpullback f hf (symplecticForm I Q) := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  exact CotangentBundle.mpullback_reductionMap_comp_symplecticForm isSubmersion_quotientMk hf
    fun x ↦ (momentMap_eq_zero_iff_of_ker_eq (ker_mfderiv_quotientMk _)).1 (hz x)

end ProperSMul

/-! ### The dimension of the reduced space at a coadjoint-fixed value -/

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {ν : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-- *The dimension of the reduced space at an infinitesimally coadjoint-fixed value.* If every
element of $`\mathfrak{g}` annihilates {lean}`ν`, $`\nu([\xi, \cdot]) = 0`, as for a coadjoint-fixed
{lean}`ν` such as $`0`, the model space $`\mathbb{R}^{n - \dim G_{\nu}}` of the reduced space
$`\mu^{-1}(\nu) / G_{\nu}` of $`T\cdot Q`, where $`n = 2 \dim Q - \dim G` is the dimension of the
level $`\mu^{-1}(\nu)` and $`G_{\nu}` carries the Lie group structure {lean}`d`, has dimension
$`2(\dim Q - \dim G)`, that of $`T\cdot(Q / G)`: the coadjoint stabilizer of {lean}`ν` has the
dimension of {lean}`G`.
-/
theorem finrank_quotientModelSpace_level
    (hν : lieAnnihilator ℝ (GroupLieAlgebra IG G) ν = ⊤)
    (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
    (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν) F) :
    finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) = 2 * (finrank ℝ E - finrank ℝ EG) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hF : finrank ℝ F = finrank ℝ EG := by
    rw [d.finrank_eq_finrank_lieSubalgebraOfSubgroup,
      Lie.finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
        BoundarylessManifold.isInteriorPoint, hν]
    exact LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq
  -- The Lie algebra `GroupLieAlgebra IG G` is by definition the tangent space `EG` at `1`.
  have hG : finrank ℝ (GroupLieAlgebra IG G) = finrank ℝ EG := rfl
  rw [ProperSMul.finrank_quotientModelSpace, Module.finrank_fin_fun, hF, ← hn, finrank_prod,
    ContinuousLinearMap.dual_finrank_eq, hG]
  omega

end TauCeti.CotangentBundle
