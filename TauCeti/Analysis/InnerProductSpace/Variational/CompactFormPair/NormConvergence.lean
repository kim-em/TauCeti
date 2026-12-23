/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.InnerProductSpace.Positive.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise convergence of discrete solution operators implies norm convergence

Let $`P` be a real compact form pair with inclusion $`j : V \to H` and form $`a`, and let $`S_0` be
its solution map on $`V` and $`S` a solution map on a subspace $`L`. The solution operators
$`j \circ S` and $`j \circ S_0 - j \circ S` on $`H` are symmetric, with quadratic forms

* $`\langle f, j(S(f)) \rangle = a(S(f), S(f))`
  ({name}`TauCeti.CompactFormPair.IsSolutionMap.inner_inclusion_apply`), and
* $`\langle f, j(S_0(f) - S(f)) \rangle = a(S_0(f) - S(f), S_0(f) - S(f))`
  ({name}`TauCeti.CompactFormPair.IsSolutionMap.form_sub_apply_sub_apply`, by Galerkin
  orthogonality),

so they are positive operators when the energy of $`P` is nonnegative
({forward}`TauCeti.CompactFormPair.isPositive_inclusion_comp_of_inner_eq_form`,
{forward}`TauCeti.CompactFormPair.IsSolutionMap.isPositive_inclusion_comp`,
{forward}`TauCeti.CompactFormPair.IsSolutionMap.isPositive_inclusion_comp_sub`). Hence the errors
$`T - T_n = j \circ S_0 - j \circ S n` of a family of discrete solution operators lie between $`0`
and the compact operator $`T = j \circ S_0` in the Loewner order, and pointwise convergence
$`T_n f \to T f` for every $`f` implies $`\|T - T_n\| \to 0`
({forward}`TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`). The subspaces need not be closed
or finite-dimensional, and neither $`V` nor $`H` need be complete.

## Main results

* {forward}`TauCeti.CompactFormPair.tendsto_norm_of_tendsto_apply`: if the energy is nonnegative and
  $`j(S(n, f)) \to j(S_0(f))` for every $`f`, then $`\|j \circ S_0 - j \circ S n\| \to 0`.

## References

* D. Boffi, _Finite element approximation of eigenvalue problems_, Acta Numerica 19 (2010),
  1–120, Proposition 7.6, pp. 50–51.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- An operator $`R : H \to V` with $`\langle f, j(R(g)) \rangle = a(R(f), R(g))` for all $`f`,
$`g`, whose values have nonnegative energy, gives a positive operator $`j \circ R` on {lean}`H`. -/
theorem isPositive_inclusion_comp_of_inner_eq_form {P : CompactFormPair ℝ V H} {R : H →L[ℝ] V}
    (hR : ∀ f g, ⟪f, P.inclusion (R g)⟫_ℝ = P.form (R f) (R g))
    (hpos : ∀ f, 0 ≤ P.energy (R f)) : (P.inclusion ∘L R).IsPositive := by
  refine ContinuousLinearMap.isPositive_def.mpr ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
  · -- `⟪j (R f), g⟫ = a(R g, R f)` and `⟪f, j (R g)⟫ = a(R f, R g)`; the form is symmetric.
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [real_inner_comm, hR, hR]
    simpa using P.hermitian (R g) (R f)
  · simpa [ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm, hR, energy_def] using
      hpos f

/-- If the energy is nonnegative on {lean}`L`, the solution operator $`j \circ S` of a solution map
{lean}`S` on {lean}`L` is a positive operator on {lean}`H`. -/
theorem IsSolutionMap.isPositive_inclusion_comp {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S : H →L[ℝ] V} (h : P.IsSolutionMap L S)
    (hpos : ∀ u ∈ L, 0 ≤ P.energy u) : (P.inclusion ∘L S).IsPositive :=
  isPositive_inclusion_comp_of_inner_eq_form h.inner_inclusion_apply
    fun f ↦ hpos _ (h.apply_mem f)

/-- If the energy is nonnegative, the error operator $`j \circ (S_0 - S)` of the solution maps
{lean}`S₀` on {lean}`V` and {lean}`S` on a subspace is a positive operator on {lean}`H`. -/
theorem IsSolutionMap.isPositive_inclusion_comp_sub {P : CompactFormPair ℝ V H}
    {L : Submodule ℝ V} {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀)
    (h : P.IsSolutionMap L S) (hpos : ∀ u, 0 ≤ P.energy u) :
    (P.inclusion ∘L (S₀ - S)).IsPositive :=
  isPositive_inclusion_comp_of_inner_eq_form
    (fun f g ↦ (h₀.form_sub_apply_sub_apply h f g).symm) fun _ ↦ hpos _

/-- *Pointwise convergence of the discrete solution operators implies norm convergence* (Boffi,
Proposition 7.6). Let {lean}`P` be a real compact form pair with nonnegative energy, {lean}`S₀` its
solution map on {lean}`V`, and $`S(i)` solution maps on arbitrary subspaces $`\operatorname{Vn}(i)`.
If $`j(S(i, f)) \to j(S_0(f))` along {lean}`l` for every $`f`, then
$`\|j \circ S_0 - j \circ S i\| \to 0`.
-/
theorem tendsto_norm_of_tendsto_apply {ι : Type*} {l : Filter ι} (P : CompactFormPair ℝ V H)
    (hpos : ∀ u, 0 ≤ P.energy u) (Vn : ι → Submodule ℝ V) {S₀ : H →L[ℝ] V}
    (hS₀ : P.IsSolutionMap ⊤ S₀) {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (Vn i) (S i))
    (hpt : ∀ f, Tendsto (fun i ↦ P.inclusion (S i f)) l (𝓝 (P.inclusion (S₀ f)))) :
    Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) := by
  refine ContinuousLinearMap.tendsto_norm_of_nonneg_of_le (C := P.inclusion ∘L S₀)
    (P.isCompactOperator.comp_clm S₀) (fun i ↦ ?_) (fun i ↦ ?_) fun f ↦ ?_
  · rw [← ContinuousLinearMap.comp_sub, ContinuousLinearMap.nonneg_iff_isPositive]
    exact hS₀.isPositive_inclusion_comp_sub (hS i) hpos
  · rw [ContinuousLinearMap.le_def, sub_sub_cancel]
    exact (hS i).isPositive_inclusion_comp fun u _ ↦ hpos u
  · have hlim : Tendsto (fun i ↦ (P.inclusion ∘L S₀ - P.inclusion ∘L S i) f) l (𝓝 0) := by
      simpa only [sub_apply, ContinuousLinearMap.comp_apply, sub_self] using
        (tendsto_const_nhds (x := P.inclusion (S₀ f))).sub (hpt f)
    simpa only [RCLike.re_to_real, inner_zero_left] using hlim.inner tendsto_const_nhds

end CompactFormPair

end TauCeti
