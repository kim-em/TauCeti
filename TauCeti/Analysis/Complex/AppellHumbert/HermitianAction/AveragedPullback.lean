/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Averaged pull-backs along multiplications on a Hermitian torus

For a commutative Hermitian action $`h`, a {name}`TauCeti.IsHermitianAction` for $`L`, $`F`, $`B`
and $`\beta`, on $`V`, write $`D` for {name}`TauCeti.IsHermitianAction.appellHumbertData` of $`h`
and $`N_x := \operatorname{normalizedTranslate}_D(F(\beta), x)`. Given $`c \in R` and a continuous
linear equivalence $`e` of $`V` onto itself over $`\mathbb{C}` representing
$`F(\operatorname{star}(c))`, the *averaged pull-back*
{forward}`TauCeti.IsHermitianAction.averagedPullback` sends
$`t \mapsto \sum_{z \in (\operatorname{star}(c))^{-1} L / L} N_{F(\operatorname{star}(c), \operatorname{out}(z))}(t \circ F(c) \circ e^{-1})`.
It preserves {name}`TauCeti.AppellHumbertData.thetaSpace` of $`D`
({forward (full := TauCeti.IsHermitianAction.averagedPullback_mem_thetaSpace)}`averagedPullback_mem_thetaSpace`)
and, when $`F(c)` and $`F(\operatorname{star}(c))` act trivially on $`L^\perp / L`, commutes with
$`N_a` for $`a \in L^\perp`
({forward (full := TauCeti.IsHermitianAction.averagedPullback_normalizedTranslate_of_mem_dualSubmodule)}`averagedPullback_normalizedTranslate_of_mem_dualSubmodule`),
so Schur's lemma
({name (full := TauCeti.AppellHumbertData.IsPositive.exists_eq_smul_one_of_commute)}`IsPositive.exists_eq_smul_one_of_commute`)
forces it to act as a scalar on {name}`TauCeti.AppellHumbertData.thetaSpace` of $`D`
({forward (full := TauCeti.IsHermitianAction.exists_averagedPullback_eq_smul)}`exists_averagedPullback_eq_smul`).
Translates by $`F(\operatorname{star}(c), w)` of an averaged pull-back are computed term by term
({forward (full := TauCeti.IsHermitianAction.normalizedTranslate_averagedPullback)}`normalizedTranslate_averagedPullback`),
and a scalar averaged pull-back satisfies the difference identity
{forward (full := TauCeti.IsHermitianAction.mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum)}`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum`.

## Provenance

Adapted from the source's averaged pull-back definition (in New.ThetaTori.IsHermitianAction),
{forward (full := TauCeti.IsHermitianAction.averagedPullback_mem_thetaSpace)}`averagedPullback_mem_thetaSpace`,
the source's lemma that the averaged pull-back commutes with normShift by elements of the dual
lattice, and
{forward (full := TauCeti.IsHermitianAction.exists_averagedPullback_eq_smul)}`exists_averagedPullback_eq_smul`
in [grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean][MultiplicativeNorm] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), parameterized by an explicit equivalence $`e` of $`V` onto itself over
$`\mathbb{C}` for $`F(\operatorname{star}(c))`.
{forward (full := TauCeti.IsHermitianAction.mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum)}`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum`
is adapted from
[New.ThetaTori.IsHermitianAction.mul_normShift_eq_mul_normShift_sub_sum][MultiplicativeNorm-467]
in the same file.

[MultiplicativeNorm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MultiplicativeNorm-467]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean#L467
-/

public section

noncomputable section

open Complex Function Submodule TauCeti.AppellHumbertData
open scoped Real

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

local notation "N" => h.appellHumbertData.normalizedTranslate (F β)

/-- The *averaged pull-back* along {lean}`c` and {lean}`e` (representing {lean}`F (star c)`): the
linear operator sending $`t : V \to \mathbb{C}` to
$`\sum_{z \in (\operatorname{star}(c))^{-1} L / L} N_{F(\operatorname{star}(c), \operatorname{out}(z))}(t \circ F(c) \circ e^{-1})`.
-/
def averagedPullback (c : R) (e : V ≃L[ℂ] V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
    N (F (star c) z.out)) ∘ₗ LinearMap.funLeft ℂ ℂ (F c ∘ e.symm)

/-- Entry formula for {name}`averagedPullback` when $`(\operatorname{star}(c))^{-1} L / L` is
finite. -/
theorem averagedPullback_apply (c : R) (e : V ≃L[ℂ] V)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))] (t : V → ℂ) :
    h.averagedPullback c e t =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        N (F (star c) z.out) (t ∘ F c ∘ e.symm) := by
  have hfun : LinearMap.funLeft ℂ ℂ (F c ∘ e.symm) t = t ∘ F c ∘ e.symm :=
    funext fun x ↦ LinearMap.funLeft_apply ℂ ℂ (F c ∘ e.symm) t x
  simp only [averagedPullback, LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    hfun]

private theorem averagedPullback_eq_zero_of_infinite (c : R) (e : V ≃L[ℂ] V)
    (hinf : Infinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))) :
    h.averagedPullback c e = 0 := by
  have hne (z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) :
      N (F (star c) z.out) ≠ 0 := by
    intro h0
    have := congrFun (congrArg (fun f : (V → ℂ) →ₗ[ℂ] V → ℂ ↦ f (fun _ ↦ 1)) h0) 0
    simp [normalizedTranslate_apply, Complex.exp_ne_zero] at this
  have hsupp : (Function.support fun z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) ↦
        N (F (star c) z.out)).Infinite := by
    rw [Set.eq_univ_of_forall fun z ↦ Function.mem_support.mpr (hne z)]
    exact Set.infinite_univ
  rw [averagedPullback, finsum_of_infinite_support hsupp, LinearMap.zero_comp]

/-- The averaged pull-back preserves {lean}`h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_mem_thetaSpace {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e t ∈ h.appellHumbertData.thetaSpace := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  rcases finite_or_infinite (M ⧸ L.submoduleOf M) with _ | hinf
  · let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
    have hpull_fixed (l : V) (hl : l ∈ L) :
        N (F (star c) l) (t ∘ F c ∘ e.symm) = t ∘ F c ∘ e.symm := by
      rw [h.normalizedTranslate_map_star_comp_symm he l t,
        (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
    have hdiff : Differentiable ℂ (h.averagedPullback c e t) := by
      rw [averagedPullback_apply]
      exact Differentiable.sum fun z _ ↦
        h.appellHumbertData.differentiable_normalizedTranslate (F β) _
          ((differentiable_of_mem_thetaSpace ht).comp
            ((F c).differentiable.comp e.symm.differentiable))
    have hinv (l : L) : N l (h.averagedPullback c e t) = h.averagedPullback c e t := by
      have hl : F (star c) (e.symm l) = l := by rw [← he, e.apply_symm_apply]
      have hfs := h.normalizedTranslate_sum_normalizedTranslate_eq hpull_fixed (hl ▸ l.property)
      rwa [hl, ← averagedPullback_apply] at hfs
    exact (h.mem_thetaSpace_appellHumbertData_iff).mpr ⟨hdiff, hinv⟩
  · rw [h.averagedPullback_eq_zero_of_infinite c e hinf, LinearMap.zero_apply]
    exact zero_mem _

/-- When {lean}`F c` and {lean}`F (star c)` fix the class of $`a \in L^\perp` in $`L^\perp / L`, the
averaged pull-back commutes with the normalised translation by {lean}`a` on
{lean}`h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_normalizedTranslate_of_mem_dualSubmodule
    {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    {a : V} (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L)
    (hc_a : F c a - a ∈ L) (hstar_a : F (star c) a - a ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e (N a t) = N a (h.averagedPullback c e t) := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  rcases finite_or_infinite (M ⧸ L.submoduleOf M) with _ | hinf
  · let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
    have hcomm_term (z : M ⧸ L.submoduleOf M) (s : V → ℂ) :
        N (F (star c) z.out) (N (F (star c) a) s) =
          N (F (star c) a) (N (F (star c) z.out) s) := by
      refine h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) ?_ s
      rw [h.riemannForm_apply_map, star_star]
      exact h.appellHumbertData.exp_riemannForm_eq_one_of_mem_dualSubmodule ha
        (h.map_mem c z.out.property)
    calc h.averagedPullback c e (N a t)
        = h.averagedPullback c e (N (F c a) t) := by
            rw [h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha hc_a ht]
      _ = N (F (star c) a) (h.averagedPullback c e t) := by
            rw [averagedPullback_apply, averagedPullback_apply, map_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by
              rw [← h.normalizedTranslate_map_star_comp_symm he a t, hcomm_term]
      _ = N a (h.averagedPullback c e t) :=
            h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha hstar_a
              (h.averagedPullback_mem_thetaSpace he ht)
  · simp [h.averagedPullback_eq_zero_of_infinite c e hinf]

/-- *Schur's lemma for the averaged pull-back*: on a finite-dimensional Hermitian torus $`V / L`,
when {lean}`F c` and {lean}`F (star c)` act trivially on $`L^\perp / L`, the averaged pull-back acts
on {lean}`h.appellHumbertData.thetaSpace` as a scalar $`\mu : \mathbb{C}`. -/
theorem exists_averagedPullback_eq_smul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t := by
  let Q : Module.End ℂ h.appellHumbertData.thetaSpace :=
    (h.averagedPullback c e).restrict fun _ ht ↦ h.averagedPullback_mem_thetaSpace he ht
  have hQ_comm (a : h.appellHumbertData.riemannForm.dualSubmodule L) :
      Commute (h.appellHumbertData.twistedTranslateEnd a) Q := by
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    have htw := h.appellHumbertData.twistedTranslate_comm_of_normalizedTranslate_comm (F β) a
      (h.averagedPullback_normalizedTranslate_of_mem_dualSubmodule he a.property
        (hc_dual a a.property) (hstar_dual a a.property) t.property)
    simp only [mul_apply_eq_comp, Q, LinearMap.restrict_apply, coe_twistedTranslateEnd_apply]
    exact htw
  obtain ⟨μ, hμ⟩ := h.isPositive.exists_eq_smul_one_of_commute hQ_comm
  exact ⟨μ, fun t ht ↦ by
    have hval := congrArg Subtype.val (LinearMap.congr_fun hμ ⟨t, ht⟩)
    simp only [Q, LinearMap.restrict_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_smul_of_tower] at hval
    exact hval⟩

/-- A normalised translation by {lean}`F (star c) w` of an averaged pull-back, term by term: with
{lean}`e` representing {lean}`F (star c)`, it is
$`\sum_z N_{F(c, w)}(N_{F(c, \operatorname{out}(z))}(s)) \circ F(c) \circ e^{-1}`. -/
theorem normalizedTranslate_averagedPullback {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))] (w : V) (s : V → ℂ) :
    N (F (star c) w) (h.averagedPullback c e s) =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        N (F c w) (N (F c z.out) s) ∘ F c ∘ e.symm := by
  rw [averagedPullback_apply, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [h.normalizedTranslate_map_star_comp_symm he, h.normalizedTranslate_map_star_comp_symm he]

/-- *Difference formula for a scalar averaged pull-back*: given
{lean}`h.averagedPullback c e f = μ • f` on {lean}`f ∈ h.appellHumbertData.thetaSpace` (with
{lean}`e` representing {lean}`F (star c)`), for any {lean}`g` with {lean}`F c g ∈ L` and any
$`q : V`, $`\mu \cdot N_{F(\operatorname{star}(c), q)}(f, 0)` differs from
$`\mu \cdot N_{F(\operatorname{star}(c), q)}(N_{F(\operatorname{star}(c), g)}(f), 0)` by the sum
over $`z \in (\operatorname{star}(c))^{-1} L / L` of
$`(\exp(2\pi i E(F(c, \operatorname{out}(z)), F(c, g))) - 1) \cdot N_{F(c, q)}(N_{F(c, \operatorname{out}(z))}(f), 0)`.
-/
theorem mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))]
    {μ : ℂ} {f : V → ℂ} (hf : f ∈ h.appellHumbertData.thetaSpace)
    (hid : h.averagedPullback c e f = μ • f) {g : V} (hg : F c g ∈ L) (q : V) :
    μ * N (F (star c) q) f 0 =
      μ * N (F (star c) q) (N (F (star c) g) f) 0 -
        ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
          ((Circle.exp (2 * π *
              h.appellHumbertData.riemannForm (F c z.out) (F c g)) : ℂ) - 1) *
            N (F c q) (N (F c z.out) f) 0 := by
  -- Translate `hid` by `F (star c) q`, and by `F (star c) q` after `F (star c) g`; evaluate at `0`.
  have hplain := congrFun (congrArg (N (F (star c) q)) hid) 0
  have hmoved := congrFun (congrArg (fun s ↦ N (F (star c) q) (N (F (star c) g) s)) hid) 0
  simp only [h.normalizedTranslate_averagedPullback he,
    h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace hf hg, map_sum, map_smul,
    h.normalizedTranslate_map_star_comp_symm he, Finset.sum_apply, comp_apply, map_zero,
    Pi.smul_apply, smul_eq_mul] at hplain hmoved
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination hmoved - hplain

end TauCeti.IsHermitianAction
