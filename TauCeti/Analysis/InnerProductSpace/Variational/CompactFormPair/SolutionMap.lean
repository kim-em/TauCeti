/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import Mathlib.Analysis.Normed.Operator.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Solution maps of a compact form pair on closed subspaces

Let $`P` be a real compact form pair: an inclusion $`j : V \to H` and a bounded symmetric form $`a`
on $`V`. For a subspace $`L` of $`V`, a continuous linear map $`S : H \to V` is a *solution map of
$`P` on $`L`* ({forward}`TauCeti.CompactFormPair.IsSolutionMap`) when $`S f \in L` and
$`a(S(f), v) = \langle f, j(v) \rangle` for every $`v \in L`: it solves the variational problem with
right-hand side $`f`, posed on $`L`. With $`L = V` this is the continuous solution map, with $`L` a
finite element space $`V_h` the discrete (Galerkin) one, and $`j \circ S` is the solution operator
$`T`, respectively $`T_h`, on $`H`.

When $`a` is coercive on a closed subspace $`L` of the Hilbert space $`V`, the solution map on $`L`
exists and is unique ({forward}`TauCeti.CompactFormPair.existsUnique_isSolutionMap`). If solution
maps $`S_0` on $`V` and $`S` on $`L` are given, they satisfy *Galerkin orthogonality*
$`a(S_0 f - S f, v) = 0` for $`v \in L`
({forward}`TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`): the error $`S_0 f - S f` is
$`a`-orthogonal to $`L`.

Over $`\mathbb{R}` the conjugation {lean}`starRingEnd ℝ` is definitionally {lean}`RingHom.id ℝ`, so
the form {name}`TauCeti.CompactFormPair.form` of $`P`, of type
$`V \to_{L\star[\mathbb{R}]} V \to_{L[\mathbb{R}]} \mathbb{R}`, is also a real
bilinear form (a continuous $`\mathbb{R}`-linear map from $`V` to the continuous
$`\mathbb{R}`-linear maps from $`V` to $`\mathbb{R}`); this is how it is passed to
{name}`IsCoercive` and {name}`IsCoercive.formSolutionMap` below.

## Main definitions

* {forward}`TauCeti.CompactFormPair.IsSolutionMap` of $`P`, $`L`, $`S`: $`S` is the solution map of
  $`P` on $`L`, with constructor {forward}`TauCeti.CompactFormPair.IsSolutionMap.intro` and
  elimination lemmas {forward}`TauCeti.CompactFormPair.IsSolutionMap.apply_mem` and
  {forward}`TauCeti.CompactFormPair.IsSolutionMap.form_apply`.

## Main results

* {forward}`TauCeti.CompactFormPair.existsUnique_isSolutionMap`: on a closed subspace of a Hilbert
  space $`V` on which the energy is coercive, the solution map exists and is unique.
* {forward}`TauCeti.CompactFormPair.IsSolutionMap.unique`: coercivity on $`L` gives uniqueness of
  solution maps without completeness or closedness assumptions.
* {forward}`TauCeti.CompactFormPair.isSolutionMap_top_formSolutionMap`: for complete $`V` and
  coercive {name}`TauCeti.CompactFormPair.form` of $`P`, the Lax–Milgram map
  {name}`IsCoercive.formSolutionMap` along {name}`TauCeti.CompactFormPair.inclusion` of $`P`
  satisfies {forward}`TauCeti.CompactFormPair.IsSolutionMap` of $`P` on $`L = \top`.
* {forward}`TauCeti.CompactFormPair.isSolutionMap_bot_iff`: on $`L = \bot` the solution map is $`0`.
* {forward}`TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`: Galerkin orthogonality.
* {forward}`TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply` and
  {forward}`TauCeti.CompactFormPair.IsSolutionMap.form_sub_apply_sub_apply`:
  $`\langle f, j(S(g)) \rangle = a(S(f), S(g))` and
  $`a(S_0(f) - S(f), S_0(g) - S(g)) = \langle f, j(S_0(g) - S(g)) \rangle`.
* {forward}`TauCeti.CompactFormPair.energy_solutionMap_sub_eq_inner`: the energy of the error
  $`S_0 f - S f` is $`\langle f, j(S_0(f) - S(f)) \rangle`.
* {forward}`InnerProductSpace.isCompactOperator_formSolutionMap`: the Lax--Milgram solution map
  $`(B^\sharp)^{-1} \circ j^\dagger` along a compact operator $`j` between Hilbert spaces is
  compact.
* {forward}`TauCeti.CompactFormPair.IsSolutionMap.eq_formSolutionMap`: when the form is invertible,
  the solution map on $`V` is the Lax--Milgram map {name}`InnerProductSpace.formSolutionMap`; hence
  it is compact ({forward}`TauCeti.CompactFormPair.IsSolutionMap.isCompactOperator`) and has dense
  range ({forward}`TauCeti.CompactFormPair.IsSolutionMap.denseRange`) when $`H` is complete.

## References

* D. Boffi, _Finite element approximation of eigenvalue problems_, Acta Numerica 19 (2010),
  1–120, (7.1)–(7.4), pp. 46–47, and p. 50.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Lax--Milgram solution map $`h \mapsto u`, $`B(u, v) = \langle h, j(v) \rangle` for all $`v`,
along a compact operator {lean}`j` between Hilbert spaces is compact, since it factors as
$`(B^\sharp)^{-1} \circ j^\dagger`. -/
theorem isCompactOperator_formSolutionMap (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {j : V →L[𝕜] H} (hj : IsCompactOperator j) :
    IsCompactOperator (formSolutionMap B hB j) := by
  rw [formSolutionMap_eq_comp_adjoint, ContinuousLinearMap.coe_comp]
  exact hj.adjoint.clm_comp _

end InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- {lean}`S` is the *solution map* of the pair {lean}`P` on the subspace {lean}`L`: $`S f \in L`
and $`a(S(f), v) = \langle f, j(v) \rangle` for every $`v \in L`. With $`L = \top` this is the
continuous solution map; with $`L = V_h` the discrete one, and $`j \circ S` is the solution operator
$`T` or $`T_h` on {lean}`H`. -/
def IsSolutionMap (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) : Prop :=
  ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ

/-- Unfolding {name}`TauCeti.CompactFormPair.IsSolutionMap`. -/
theorem isSolutionMap_def (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) :
    P.IsSolutionMap L S ↔ ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  Iff.rfl

/-- A map with values in {lean}`L` satisfying the variational equation on {lean}`L` is a solution
map. -/
theorem IsSolutionMap.intro {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (hmem : ∀ f, S f ∈ L)
    (hform : ∀ f, ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ) :
    P.IsSolutionMap L S :=
  fun f ↦ ⟨hmem f, hform f⟩

/-- A solution map on {lean}`L` takes values in {lean}`L`. -/
theorem IsSolutionMap.apply_mem {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) : S f ∈ L :=
  (h f).1

grind_pattern IsSolutionMap.apply_mem => P.IsSolutionMap L S, S f

/-- A solution map on {lean}`L` solves the variational equation
$`a(S(f), v) = \langle f, j(v) \rangle` for $`v \in L`. -/
theorem IsSolutionMap.form_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) {v : V} (hv : v ∈ L) :
    P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  (h f).2 v hv

grind_pattern IsSolutionMap.form_apply => P.IsSolutionMap L S, P.form (S f) v

/-- Coercivity on {lean}`L` makes two solution maps on {lean}`L` equal, without requiring
completeness of {lean}`V` or closedness of {lean}`L`. -/
theorem IsSolutionMap.unique {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S₁ S₂ : H →L[ℝ] V} (h₁ : P.IsSolutionMap L S₁) (h₂ : P.IsSolutionMap L S₂)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u) : S₁ = S₂ := by
  ext f
  apply ContinuousLinearMap.eq_of_forall_apply_eq_of_coercive (a := P.form)
    (ℓ := (innerSL ℝ f).comp P.inclusion) hα
    (by simpa only [energy_def] using hcoer)
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₂.form_apply f hv
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₁.form_apply f hv
  · exact L.sub_mem (h₁.apply_mem f) (h₂.apply_mem f)

/-- On the zero subspace, the only solution map is $`0`. -/
@[simp]
theorem isSolutionMap_bot_iff (P : CompactFormPair ℝ V H) (S : H →L[ℝ] V) :
    P.IsSolutionMap ⊥ S ↔ S = 0 := by
  simp [isSolutionMap_def, ContinuousLinearMap.ext_iff]

/-- *Galerkin orthogonality*: if {lean}`S₀` is the solution map on {lean}`V` and {lean}`S` the
solution map on {lean}`L`, then $`a(S_0 f - S f, v) = 0` for every $`v \in L`: the error
{lean}`S₀ f - S f` is $`a`-orthogonal to {lean}`L`. -/
theorem form_solutionMap_sub_eq_zero (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) {v : V}
    (hv : v ∈ L) : P.form (S₀ f - S f) v = 0 := by
  simp [map_sub, sub_apply, h₀.form_apply f Submodule.mem_top, h.form_apply f hv]

/-- For a solution map {lean}`S` on any subspace, $`\langle f, j(S(g)) \rangle = a(S(f), S(g))`. -/
theorem IsSolutionMap.inner_inclusion_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f g : H) :
    ⟪f, P.inclusion (S g)⟫_ℝ = P.form (S f) (S g) :=
  (h.form_apply f (h.apply_mem g)).symm

/-- For the solution maps {lean}`S₀` on {lean}`V` and {lean}`S` on a subspace, the form of the
errors is the inner product
$`a(S_0(f) - S(f), S_0(g) - S(g)) = \langle f, j(S_0(g) - S(g)) \rangle`. -/
theorem IsSolutionMap.form_sub_apply_sub_apply {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (h : P.IsSolutionMap L S) (f g : H) :
    P.form ((S₀ - S) f) ((S₀ - S) g) = ⟪f, P.inclusion ((S₀ - S) g)⟫_ℝ := by
  -- Galerkin orthogonality, with the arguments of the symmetric form swapped.
  have horth : P.form (S f) (S₀ g - S g) = 0 := by
    rw [P.hermitian, P.form_solutionMap_sub_eq_zero h₀ h g (h.apply_mem f), star_zero]
  simp only [sub_apply, map_sub P.form, horth, sub_zero]
  exact h₀.form_apply f Submodule.mem_top

/-- *The energy of the Galerkin error*: if {lean}`S₀` is the solution map on {lean}`V` and {lean}`S`
the solution map on {lean}`L`, then
$`a(S_0(f) - S(f), S_0(f) - S(f)) = \langle f, j(S_0(f) - S(f)) \rangle`. In terms of the solution
operators $`T = j \circ S_0` and $`T_L = j \circ S` this is
$`q(S_0(f) - S(f)) = \langle f, (T - T_L)(f) \rangle`. -/
theorem energy_solutionMap_sub_eq_inner (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) :
    P.energy (S₀ f - S f) = ⟪f, P.inclusion (S₀ f - S f)⟫_ℝ := by
  simpa [energy_def, sub_apply] using h₀.form_sub_apply_sub_apply h f f

variable [CompleteSpace V]

/-- For complete {lean}`V` and coercive {lean}`P.form`, the Lax–Milgram map
{name}`IsCoercive.formSolutionMap` along {lean}`P.inclusion` is a solution map on $`L = \top`. Over
$`\mathbb{R}`, {lean}`P.form` is a real bilinear form ({lean}`starRingEnd ℝ` is definitionally
{lean}`RingHom.id ℝ`), so it is a valid argument of {name}`IsCoercive`. -/
@[simp]
theorem isSolutionMap_top_formSolutionMap (P : CompactFormPair ℝ V H) (hB : IsCoercive P.form) :
    P.IsSolutionMap ⊤ (hB.formSolutionMap P.inclusion) := fun f ↦
  ⟨Submodule.mem_top, fun v _ ↦ hB.apply_formSolutionMap P.inclusion f v⟩

/-- *Solution maps exist and are unique* (Boffi, (7.1)–(7.4)). If the energy of the pair is coercive
on a closed subspace {lean}`L` of a Hilbert space {lean}`V`, $`\alpha \|u\|^2 \le a(u, u)` for
$`u \in L` with $`\alpha > 0`, then there is exactly one continuous linear $`S : H \to V` with
$`S f \in L` and $`a(S(f), v) = \langle f, j(v) \rangle` for all $`v \in L`. -/
theorem existsUnique_isSolutionMap (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    {L : Submodule ℝ V} (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u)
    (hL : IsClosed (L : Set V)) : ∃! S : H →L[ℝ] V, P.IsSolutionMap L S := by
  have : CompleteSpace L := hL.completeSpace_coe
  -- Over `ℝ`, `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so the conjugate-linear
  -- `P.form` is a real bilinear form.
  let B : V →L[ℝ] V →L[ℝ] ℝ := P.form
  have hB : IsCoercive (B.bilinearComp L.subtypeL L.subtypeL) := ⟨α, hα, fun u ↦ by
    simpa [B, pow_two, mul_assoc, energy_def] using hcoer u u.property⟩
  let J := P.inclusion.comp L.subtypeL
  have hsol : P.IsSolutionMap L (L.subtypeL.comp (hB.formSolutionMap J)) := by
    apply IsSolutionMap.intro
    · intro f
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
        (hB.formSolutionMap J f).property
    · intro f v hv
      simpa [B, J] using hB.apply_formSolutionMap J f ⟨v, hv⟩
  exact ⟨_, hsol, fun S hS ↦ hS.unique hsol hα hcoer⟩

/-- When the Fréchet--Riesz operator of the form is invertible, a solution map on {lean}`V` is the
Lax--Milgram solution map {name}`InnerProductSpace.formSolutionMap` of the form along the inclusion.
-/
theorem IsSolutionMap.eq_formSolutionMap {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    S₀ = InnerProductSpace.formSolutionMap P.form hB P.inclusion :=
  ContinuousLinearMap.ext fun f ↦ InnerProductSpace.eq_formSolutionMap P.form hB P.inclusion
    fun _ ↦ h₀.form_apply f Submodule.mem_top

variable [CompleteSpace H]

/-- When the Fréchet--Riesz operator of the form is invertible, for instance when the form is
coercive, the solution map on {lean}`V` is a compact operator $`H \to V`: it factors as
$`(B^\sharp)^{-1} \circ j^\dagger` with $`j^\dagger : H \to V` compact. -/
theorem IsSolutionMap.isCompactOperator {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    IsCompactOperator S₀ := by
  rw [h₀.eq_formSolutionMap hB]
  exact InnerProductSpace.isCompactOperator_formSolutionMap P.form hB P.isCompactOperator

/-- When the Fréchet--Riesz operator of the form is invertible, for instance when the form is
coercive, the solution map on {lean}`V` has dense range in {lean}`V`. -/
theorem IsSolutionMap.denseRange {P : CompactFormPair ℝ V H} {S₀ : H →L[ℝ] V}
    (h₀ : P.IsSolutionMap ⊤ S₀)
    (hB : IsUnit (InnerProductSpace.continuousLinearMapOfBilin P.form)) :
    DenseRange S₀ := by
  rw [h₀.eq_formSolutionMap hB]
  exact InnerProductSpace.denseRange_formSolutionMap P.form hB P.injective

end CompactFormPair

end TauCeti
