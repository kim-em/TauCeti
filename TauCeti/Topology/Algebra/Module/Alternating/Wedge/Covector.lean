/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.LinearIndependent.Cons
import TauCeti.Topology.Algebra.Module.Alternating.ExteriorPowerDual
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedges with a covector

Let $`a` be a real covector on a space $`E` of dimension $`l + 1`, let $`N` be its kernel, and let
$`a(r) = 1`. For a real $`l`-form $`\psi`, inserting $`r` into $`a \land \psi` and restricting to
$`N` gives

$`\iota_r (a \land \psi) = a(r) \psi = \psi` on $`N`,

because $`a` vanishes on $`N`. A top-degree form is determined by this restriction
({name}`AlternatingMap.curryLeft_compLinearMap_subtype_eq_zero_iff`), so $`a \land \psi` vanishes
exactly when $`\psi` vanishes on $`N`
({forward}`ContinuousAlternatingMap.pairedWedge_eq_zero_iff_compContinuousLinearMap_subtypeL_eq_zero`).
The direction $`\psi = 0` on $`N` implies $`a \land \psi = 0` holds in every dimension
({forward}`ContinuousAlternatingMap.pairedWedge_eq_zero_of_compContinuousLinearMap_subtypeL_eq_zero`):
on linearly independent vectors the wedge is computed on their span, of dimension $`l + 1`.
Consequently $`a \land \psi` depends only on the restriction of $`\psi` to $`N`
({forward}`ContinuousAlternatingMap.pairedWedge_congr_right_of_compContinuousLinearMap_subtypeL_eq`).

This is the step from the contact volume form $`\alpha \wedge (d\alpha)^n` to the top power of
$`d\alpha` on the hyperplane $`\ker \alpha`.

In every degree, wedging with a nonzero covector is exact. The homotopy formula
$`\iota_r (a \land \psi) + a \land \iota_r \psi = a(r) \psi`
({forward}`ContinuousAlternatingMap.curryLeftTopological_pairedWedge_add_pairedWedge_curryLeftTopological`)
shows that if $`a \land \psi = 0` and $`a(r) = 1`, then $`\psi = a \land \iota_r \psi`
({forward}`ContinuousAlternatingMap.pairedWedge_curryLeftTopological_of_pairedWedge_eq_zero`); on
$`0`-forms the wedge with a nonzero covector is injective
({forward}`ContinuousAlternatingMap.pairedWedge_zeroForm_eq_zero_iff_of_ne_zero`). This is the
exactness of the symbol sequence of the de Rham complex at nonzero covectors.

In positive degree up to the dimension the wedge with a nonzero covector $`a` is never injective:
for $`l < \dim E` it kills a nonzero $`(l + 1)`-form
({forward}`ContinuousAlternatingMap.exists_ne_zero_pairedWedge_eq_zero`). Writing $`\varphi` for the
covector $`a` as a linear functional and completing it to linearly independent functionals
$`\varphi, \varphi_1, \ldots, \varphi_l`, the form
$`\psi = \varphi \land \varphi_1 \land \cdots \land \varphi_l`, $`\psi(v) = \det (\varphi_j (v_i))`,
is nonzero and vanishes on the kernel of $`a`. So exterior multiplication by $`a` is injective on
$`l`-forms only for $`l = 0` and above the dimension, where all forms vanish.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008, Section 1.1.
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Lemma 14.13 (the
  interior product is an antiderivation).
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {l : ℕ}

/-- *A wedge with a covector vanishes exactly on its kernel.* On a real vector space of dimension
$`l + 1`, let {lean}`N` be the kernel of a covector {lean}`a` and let $`a(r) = 1`. An {lean}`l`-form
{lean}`ψ` satisfies $`a \land \psi = 0` exactly when {lean}`ψ` vanishes on {lean}`N`. -/
theorem pairedWedge_eq_zero_iff_compContinuousLinearMap_subtypeL_eq_zero
    (hn : finrank ℝ E = l + 1) (a : E [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    {N : Submodule ℝ E} (hN : ∀ u, u ∈ N ↔ a ![u] = 0) {r : E} (hr : a ![r] = 1) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ = 0 ↔
      ψ.compContinuousLinearMap N.subtypeL = 0 := by
  -- The covector `a` as a linear functional `f`, whose kernel is `N`.
  set f : Dual ℝ E := ((ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm a).toLinearMap
  have hf (u : E) : f u = a ![u] := by
    simp [f, Matrix.vec_single_eq_const]
  obtain rfl : N = LinearMap.ker f := by
    ext u
    rw [hN, LinearMap.mem_ker, hf]
  -- The interior product of `a ∧ ψ` with `r`, restricted to `N`, is `a(r) ψ = ψ` on `N`.
  have hι : (((pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      a ψ).toAlternatingMap.domDomCongr (finCongr (Nat.add_comm 1 l))).curryLeft r
      ).compLinearMap (LinearMap.ker f).subtype =
        (ψ.compContinuousLinearMap (LinearMap.ker f).subtypeL).toAlternatingMap := by
    ext w
    have hw (i : Fin l) : a ![(w i : E)] = 0 := (hN _).1 (w i).property
    have hcast : (Matrix.vecCons r fun i ↦ (w i : E)) ∘ ⇑(finCongr (Nat.add_comm 1 l)) =
        Matrix.vecCons r (fun i ↦ (w i : E)) ∘ Fin.cast (Nat.add_comm 1 l) := by
      ext
      simp
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
      AlternatingMap.domDomCongr_apply, coe_toAlternatingMap, Submodule.coe_subtype,
      compContinuousLinearMap_apply, Submodule.coe_subtypeL]
    rw [hcast, pairedWedge_apply_vecCons_of_forall _ _ _ _ r _ hw, hr,
      ContinuousLinearMap.mul_apply', one_mul, Function.comp_def]
  -- A top-degree form vanishes exactly when this restricted interior product does.
  rw [← toAlternatingMap_injective.eq_iff, toAlternatingMap_zero,
    ← AlternatingMap.domDomCongr_eq_zero_iff (finCongr (Nat.add_comm 1 l)),
    ← AlternatingMap.curryLeft_compLinearMap_subtype_eq_zero_iff hn _ ((hf r).trans hr), hι,
    ← toAlternatingMap_zero, toAlternatingMap_injective.eq_iff]

/-- *A wedge with a covector kills the forms vanishing on its kernel.* Let {lean}`N` be the kernel
of a real covector {lean}`a`. If an {lean}`l`-form {lean}`ψ` vanishes on {lean}`N`, then
$`a \land \psi = 0`. Unlike
{name}`ContinuousAlternatingMap.pairedWedge_eq_zero_iff_compContinuousLinearMap_subtypeL_eq_zero`,
this direction holds in every dimension: on linearly independent vectors $`v` the wedge is computed
on their span, which has dimension $`l + 1`. -/
theorem pairedWedge_eq_zero_of_compContinuousLinearMap_subtypeL_eq_zero
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) {ψ : E [⋀^Fin l]→L[ℝ] ℝ} {N : Submodule ℝ E}
    (hN : ∀ u, u ∈ N ↔ a ![u] = 0) (h : ψ.compContinuousLinearMap N.subtypeL = 0) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ =
      0 := by
  ext v
  rw [FunLike.coe_zero, Pi.zero_apply]
  by_cases hli : LinearIndependent ℝ v
  swap
  · exact AlternatingMap.map_linearDependent (pairedWedge _ _ a ψ).toAlternatingMap v hli
  by_cases hv : ∀ i, a ![v i] = 0
  · exact pairedWedge_apply_eq_zero_of_forall _ _ a ψ v hv
  obtain ⟨j, hj⟩ := not_forall.1 hv
  -- Restrict to the span `W` of the vectors `v i`, of dimension `l + 1`, where `a` is nonzero.
  set W := Submodule.span ℝ (Set.range v)
  have hW : finrank ℝ W = l + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, Nat.add_comm]
  let w : Fin (1 + l) → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  -- The vector `a(v j)⁻¹ v j` of `W`, computed through the linear functional of `a`.
  have hf := ofSubsingleton_symm_apply_apply ℝ E ℝ (0 : Fin 1) a
  have hr : a.compContinuousLinearMap W.subtypeL ![(a ![v j])⁻¹ • w j] = 1 := by
    simp only [Matrix.vec_single_eq_const, ← hf] at hj
    simp only [compContinuousLinearMap_apply, Function.comp_def, Matrix.vec_single_eq_const,
      Submodule.coe_subtypeL, Submodule.coe_subtype, SetLike.val_smul, ← hf, map_smul,
      smul_eq_mul]
    exact inv_mul_cancel₀ hj
  have key := (pairedWedge_eq_zero_iff_compContinuousLinearMap_subtypeL_eq_zero hW
    (a.compContinuousLinearMap W.subtypeL) (ψ.compContinuousLinearMap W.subtypeL)
    (N := N.comap W.subtype) (fun u ↦ by simp [hN, Function.comp_def, Matrix.vec_single_eq_const])
    hr).2 (by
    ext u
    simpa [Function.comp_def] using
      congrArg (fun φ : N [⋀^Fin l]→L[ℝ] ℝ ↦ φ fun i ↦ ⟨u i, (u i).property⟩) h)
  have hw := congrArg (fun φ : W [⋀^Fin (1 + l)]→L[ℝ] ℝ ↦ φ w) key
  rw [← pairedWedge_compContinuousLinearMap, compContinuousLinearMap_apply] at hw
  exact hw

/-- *A wedge with a covector only sees its kernel.* Let {lean}`N` be the kernel of a real covector
{lean}`a`. Two {lean}`l`-forms {lean}`ψ` and {lean}`ψ'` which agree on {lean}`N` have the same wedge
with {lean}`a`: $`a \land \psi = a \land \psi'`. -/
theorem pairedWedge_congr_right_of_compContinuousLinearMap_subtypeL_eq
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) {ψ ψ' : E [⋀^Fin l]→L[ℝ] ℝ}
    {N : Submodule ℝ E} (hN : ∀ u, u ∈ N ↔ a ![u] = 0)
    (h : ψ.compContinuousLinearMap N.subtypeL = ψ'.compContinuousLinearMap N.subtypeL) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ' := by
  -- The difference `ψ' - ψ` vanishes on `N`, hence so does its wedge with `a`.
  have hdiff := pairedWedge_eq_zero_of_compContinuousLinearMap_subtypeL_eq_zero a (ψ := ψ' - ψ) hN
    (by
      ext w
      simpa only [compContinuousLinearMap_apply, sub_apply, FunLike.coe_zero, Pi.zero_apply,
        sub_eq_zero] using (congrArg (fun φ : N [⋀^Fin l]→L[ℝ] ℝ ↦ φ w) h).symm)
  rw [← add_sub_cancel ψ ψ', pairedWedge_add_right, hdiff, add_zero]

/-! ### Exactness of the wedge with a covector -/

/-- *The homotopy formula for a covector.* For a real covector {lean}`a`, a vector {lean}`r` and an
$`(l + 1)`-form {lean}`ψ`, the interior products $`\iota_r`
({name}`ContinuousAlternatingMap.curryLeftTopological`) satisfy
$`\iota_r (a \land \psi) + a \land \iota_r \psi = a(r) \psi`, where the degree $`l + 1` of {lean}`ψ`
is identified with $`1 + l`. -/
theorem curryLeftTopological_pairedWedge_add_pairedWedge_curryLeftTopological
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E [⋀^Fin (l + 1)]→L[ℝ] ℝ) (r : E) (w : Fin (1 + l) → E) :
    curryLeftTopological (n := 1 + l)
        (pairedWedge (k := 1) (l := l + 1) (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ) r w +
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (curryLeftTopological ψ r) w =
      a ![r] * ψ (w ∘ Fin.cast (Nat.add_comm l 1)) := by
  have h := curryLeftTopological_pairedWedge (k := 0) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ r w
  rw [h, pairedWedge_apply_zero_left, curryLeftTopological_apply_apply, Matrix.zero_empty]
  simp [Function.comp_def]

/-- *The wedge with a covector is exact.* If the wedge $`a \land \psi` of a real covector {lean}`a`
with an $`(l + 1)`-form {lean}`ψ` vanishes and $`a(r) = 1`, then $`\psi = a \land \iota_r \psi` is a
wedge with {lean}`a`, where the degree $`1 + l` of the wedge is identified with $`l + 1`. -/
theorem pairedWedge_curryLeftTopological_of_pairedWedge_eq_zero
    {a : E [⋀^Fin 1]→L[ℝ] ℝ} {ψ : E [⋀^Fin (l + 1)]→L[ℝ] ℝ}
    (h : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ =
      0) {r : E} (hr : a ![r] = 1) (w : Fin (1 + l) → E) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (curryLeftTopological ψ r) w =
      ψ (w ∘ Fin.cast (Nat.add_comm l 1)) := by
  have hc := curryLeftTopological_pairedWedge_add_pairedWedge_curryLeftTopological a ψ r w
  rwa [h, curryLeftTopological_apply_apply, FunLike.coe_zero, Pi.zero_apply, zero_add, hr,
      one_mul] at hc

/-- *The wedge with a nonzero covector is injective on functions.* The wedge $`a \land c` of a
nonzero real covector {lean}`a` with a $`0`-form {lean}`c` vanishes only for $`c = 0`. -/
theorem pairedWedge_zeroForm_eq_zero_iff_of_ne_zero {a : E [⋀^Fin 1]→L[ℝ] ℝ} (ha : a ≠ 0)
    {c : E [⋀^Fin 0]→L[ℝ] ℝ} :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a c = 0 ↔
      c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pairedWedge_zero_right]⟩
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! hv
    exact ha (ext hv)
  have hc := congrArg (fun φ : E [⋀^Fin (1 + 0)]→L[ℝ] ℝ ↦ φ v) h
  simp only [pairedWedge_apply_zero_right, ContinuousLinearMap.mul_apply', FunLike.coe_zero,
    Pi.zero_apply, mul_eq_zero, hv, false_or] at hc
  ext w
  rw [Subsingleton.elim w 0, hc, FunLike.coe_zero, Pi.zero_apply]

/-- *The wedge with a nonzero covector is not injective in degrees from $`1` to the dimension.* If
$`a \ne 0` and $`l < \dim E`, some nonzero $`(l + 1)`-form $`\psi` satisfies $`a \land \psi = 0`.
For instance $`\psi = \varphi \land \varphi_1 \land \cdots \land \varphi_l`, where $`\varphi` is
{lean}`a` read as a linear functional and $`\varphi, \varphi_1, \ldots, \varphi_l` are linearly
independent: it vanishes on the kernel of {lean}`a`. -/
theorem exists_ne_zero_pairedWedge_eq_zero [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] {a : E [⋀^Fin 1]→L[ℝ] ℝ} (ha : a ≠ 0)
    (hl : l < finrank ℝ E) :
    ∃ ψ : E [⋀^Fin (l + 1)]→L[ℝ] ℝ, ψ ≠ 0 ∧
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a ψ =
        0 := by
  -- The covector `a` as a continuous linear functional `φ`, nonzero since `a` is.
  obtain ⟨φ, rfl⟩ := (ofSubsingleton ℝ E ℝ (0 : Fin 1)).surjective a
  have hφ₀ : φ ≠ 0 := mt (ofSubsingleton_eq_zero_iff _).2 ha
  -- Complete `φ` to linearly independent functionals `φ, φ₁, …, φₗ`.
  obtain ⟨v, hv⟩ := TauCeti.exists_linearIndependent_cons_of_ne_zero_of_lt_finrank hφ₀
    (ContinuousLinearMap.dual_finrank_eq (𝕜 := ℝ) (E := E) ▸ hl)
  refine ⟨exteriorPower.continuousPairingDualEquiv ℝ E (Equiv.refl _)
    (exteriorPower.ιMulti ℝ (l + 1) (Fin.cons φ v)), ?_, ?_⟩
  · rw [ne_eq, LinearEquiv.map_eq_zero_iff]
    exact (exteriorPower.ιMulti_ne_zero_iff _).2 hv
  · -- The form `det (φⱼ (vᵢ))` vanishes on the kernel of `φ`, where its first column is zero.
    refine pairedWedge_eq_zero_of_compContinuousLinearMap_subtypeL_eq_zero _
      (N := LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) (fun u ↦ by simp) ?_
    ext w
    simp only [compContinuousLinearMap_apply, exteriorPower.continuousPairingDualEquiv_ιMulti_apply,
      Equiv.refl_apply, FunLike.coe_zero, Pi.zero_apply]
    exact Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by simp

end ContinuousAlternatingMap
