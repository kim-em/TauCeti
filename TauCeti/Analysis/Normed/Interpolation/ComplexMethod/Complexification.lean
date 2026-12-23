/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Complexification
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of real Banach couples

Calderón's complex method needs complex scalars. For a compatible couple $`(X_0, X_1)` of _real_
normed spaces, take a compatible couple $`(Y_0, Y_1)` of complex normed spaces with real-linear maps
$`J_0 : X_0 \to Y_0`, $`J_1 : X_1 \to Y_1` that agree on the intersection. For any such data,
{forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosure` is the closure of the image
of $`X_0 \cap X_1` in $`[Y_0, Y_1]_{\theta}`, a real subspace with the inherited norm, complete when
$`Y_0` and $`Y_1` are. The image of $`X_0 \cap X_1` is dense in it, through the bundled inclusion
{forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.interToRealInterClosure`.

When $`J_0`, $`J_1` are complexification inclusions, that is, $`Y_0`, $`Y_1` are complexifications
of $`X_0`, $`X_1` with $`J_0`, $`J_1` the inclusions as real parts, this closure is the complex
interpolation space of the real couple. This file shows that the construction is functorial for real
operators and does not depend on the choice of complexification beyond equivalence of norms:

* complex maps $`S_0`, $`S_1` of the complexified endpoints that restrict on $`X_0 \cap X_1` to real
  maps $`T_0`, $`T_1` ($`S_0 \circ J_0 = J_0' \circ T_0` there) induce a real map of the real
  interpolation spaces ({forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosureMap`),
  of norm at most $`\|S_0\|^{1 - \theta} \|S_1\|^{\theta}`;
* two complexifications related by endpoint isomorphisms $`e_0`, $`e_1` give isomorphic real
  interpolation spaces
  ({forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosureEquiv`), with the norm of
  the isomorphism at most $`\|e_0\|^{1 - \theta} \|e_1\|^{\theta}` and that of its inverse at most
  $`\|e_0^{-1}\|^{1 - \theta} \|e_1^{-1}\|^{\theta}`. Here $`e_0 \circ J_0 = J_0'` on
  $`X_0 \cap X_1`, and $`e_0`, $`e_1` carry the intersection $`Y_0 \cap Y_1` into $`Y_0' \cap Y_1'`
  while $`e_0^{-1}`, $`e_1^{-1}` carry $`Y_0' \cap Y_1'` back into $`Y_0 \cap Y_1`. Changing the
  endpoint norms of a fixed complexified couple to equivalent ones supplies such maps by the
  identity, so equivalent endpoint norms give equivalent interpolation norms.

A canonical choice is the complexification $`X_{\mathbb{C}} = X \oplus i X` with its Taylor norm
$`\|x + i y\| = \sup_{\varphi} \|\cos \varphi \cdot x - \sin \varphi \cdot y\|`, inside the
complexification of the real sum space $`X_0 + X_1` ({name}`TauCeti.CompatibleCouple.complexify`,
with real interpolation space {forward}`TauCeti.CompatibleCouple.realComplexMethod`). Complexifying
a real operator preserves its norm for the Taylor norms, so real operators interpolate on these
spaces with the exact constant $`\|T_0\|^{1 - \theta} \|T_1\|^{\theta}`
({forward}`TauCeti.CompatibleCouple.norm_realComplexMethodMap_le`), and the interpolation inequality
$`\|x\|_{\theta} \le \|x\|_{X_0}^{1 - \theta} \|x\|_{X_1}^{\theta}` holds on real elements of the
intersection ({forward}`TauCeti.CompatibleCouple.norm_interToRealComplexMethod_le_rpow_mul_rpow`).

## References

* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, Appendix C.2 (complex interpolation of real Banach couples).
* G. A. Muñoz, Y. Sarantopoulos, A. Tonge, *Complexifications of real Banach spaces,
  polynomials and multilinear maps*, Studia Math. 134 (1999), 1–33.
-/

public noncomputable section

open Set

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {C : CompatibleCouple ℝ X₀ X₁ V}
  {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {D : CompatibleCouple ℂ Y₀ Y₁ W}

namespace ComplexMethodSpace

variable [ContinuousAdd W] [T1Space W]

/-! ### The real interpolation space -/

section RealInterClosure

variable (θ : ℝ) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁)
  (hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x)))

/-- The closure in $`[Y_0, Y_1]_{\theta}` of the image of the real intersection $`X_0 \cap X_1`
under {lean}`J₀`, {lean}`J₁`, a real subspace with the inherited norm. When {lean}`J₀`, {lean}`J₁`
are complexification inclusions, this is the complex interpolation space of the real couple
$`(X_0, X_1)`. -/
def realInterClosure : Submodule ℝ (D.ComplexMethodSpace θ) :=
  (LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀ J₁ hJ) :
    C.inter →ₗ[ℝ] D.ComplexMethodSpace θ)).topologicalClosure

theorem coe_realInterClosure :
    (realInterClosure θ J₀ J₁ hJ : Set (D.ComplexMethodSpace θ)) =
      closure (range fun x : C.inter ↦ ofInter θ (interOfReal J₀ J₁ hJ x)) := by
  rw [realInterClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', Function.comp_def]

theorem ofInter_interOfReal_mem_realInterClosure (x : C.inter) :
    ofInter θ (interOfReal J₀ J₁ hJ x) ∈ realInterClosure θ J₀ J₁ hJ := by
  rw [← SetLike.mem_coe, coe_realInterClosure]
  exact subset_closure (mem_range_self x)

theorem isClosed_realInterClosure :
    IsClosed (realInterClosure θ J₀ J₁ hJ : Set (D.ComplexMethodSpace θ)) :=
  Submodule.isClosed_topologicalClosure _

instance [CompleteSpace Y₀] [CompleteSpace Y₁] : CompleteSpace (realInterClosure θ J₀ J₁ hJ) :=
  (isClosed_realInterClosure θ J₀ J₁ hJ).completeSpace_coe

/-- The real interpolation space is the smallest closed real subspace containing the image of
$`X_0 \cap X_1`. -/
theorem realInterClosure_le_iff {S : Submodule ℝ (D.ComplexMethodSpace θ)}
    (hS : IsClosed (S : Set (D.ComplexMethodSpace θ))) :
    realInterClosure θ J₀ J₁ hJ ≤ S ↔ ∀ x : C.inter, ofInter θ (interOfReal J₀ J₁ hJ x) ∈ S := by
  refine ⟨fun h x ↦ h (ofInter_interOfReal_mem_realInterClosure θ J₀ J₁ hJ x), fun h ↦ ?_⟩
  refine Submodule.topologicalClosure_minimal _ ?_ hS
  rintro _ ⟨x, rfl⟩
  exact h x

/-- The inclusion of the real intersection $`X_0 \cap X_1` into the real interpolation space. -/
def interToRealInterClosure : C.inter →L[ℝ] realInterClosure θ J₀ J₁ hJ :=
  (((ofInter θ).restrictScalars ℝ) ∘L interOfReal J₀ J₁ hJ).codRestrict _ fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    exact ofInter_interOfReal_mem_realInterClosure θ J₀ J₁ hJ x

@[simp]
theorem coe_interToRealInterClosure (x : C.inter) :
    (interToRealInterClosure θ J₀ J₁ hJ x : D.ComplexMethodSpace θ) =
      ofInter θ (interOfReal J₀ J₁ hJ x) := by
  rw [interToRealInterClosure, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']

/-- The image of $`X_0 \cap X_1` is dense in the real interpolation space. -/
theorem denseRange_interToRealInterClosure : DenseRange (interToRealInterClosure θ J₀ J₁ hJ) := by
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun u ↦ ?_
  simp only [← range_comp, Function.comp_def, coe_interToRealInterClosure]
  exact (coe_realInterClosure θ J₀ J₁ hJ).subset u.property

variable {θ J₀ J₁}

/-- *The interpolation inequality* on the real intersection:
$`\|x\|_{\theta} \le \|J_0(x)\|_{Y_0}^{1 - \theta} \|J_1(x)\|_{Y_1}^{\theta}` for
$`x \in X_0 \cap X_1` and $`0 \le \theta \le 1`.
-/
theorem norm_interToRealInterClosure_le_rpow_mul_rpow (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    ‖interToRealInterClosure θ J₀ J₁ hJ x‖ ≤
      ‖J₀ (C.interFst x)‖ ^ (1 - θ) * ‖J₁ (C.interSnd x)‖ ^ θ := by
  rw [← Submodule.norm_coe, coe_interToRealInterClosure, ← interFst_interOfReal J₀ J₁ hJ,
    ← interSnd_interOfReal J₀ J₁ hJ]
  exact norm_ofInter_le_rpow_mul_rpow hθ _

end RealInterClosure

/-! ### Functoriality -/

section Map

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  {C' : CompatibleCouple ℝ X₀' X₁' V'}
  {Y₀' Y₁' W' : Type*} [NormedAddCommGroup Y₀'] [NormedSpace ℂ Y₀'] [NormedAddCommGroup Y₁']
  [NormedSpace ℂ Y₁'] [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W'] [ContinuousAdd W']
  [T1Space W'] {D' : CompatibleCouple ℂ Y₀' Y₁' W'} {θ : ℝ}
  {J₀ : X₀ →L[ℝ] Y₀} {J₁ : X₁ →L[ℝ] Y₁}
  {hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x))}
  {J₀' : X₀' →L[ℝ] Y₀'} {J₁' : X₁' →L[ℝ] Y₁'}
  {hJ' : ∀ x : C'.inter, D'.embed₀ (J₀' (C'.interFst x)) = D'.embed₁ (J₁' (C'.interSnd x))}
  (S₀ : Y₀ →L[ℂ] Y₀') (S₁ : Y₁ →L[ℂ] Y₁')
  (hS : ∀ y : D.inter, D'.fstToSum (S₀ (D.interFst y)) = D'.sndToSum (S₁ (D.interSnd y)))
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))
  (hST₀ : ∀ x : C.inter, S₀ (J₀ (C.interFst x)) = J₀' (T₀ (C.interFst x)))

include hT hST₀ in
/-- *Functoriality for real operators.* Let $`S_0 : Y_0 \to Y_0'`, $`S_1 : Y_1 \to Y_1'` be complex
maps of the complexified endpoints that agree on the intersection, and let $`T_0 : X_0 \to X_0'`,
$`T_1 : X_1 \to X_1'` be real maps that agree on the intersection, with
$`S_0 \circ J_0 = J_0' \circ T_0` on $`X_0 \cap X_1`. The induced map
$`[Y_0, Y_1]_{\theta} \to [Y_0', Y_1']_{\theta}` sends the real interpolation space into the real
interpolation space. (On $`X_0 \cap X_1` the identity $`S_1 \circ J_1 = J_1' \circ T_1` then holds
automatically, since an element of an intersection is determined by its first coordinate.) -/
theorem map_mem_realInterClosure {u : D.ComplexMethodSpace θ}
    (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    map θ S₀ S₁ hS u ∈ realInterClosure θ J₀' J₁' hJ' := by
  by_cases hθ : θ ∉ Icc 0 1
  · rw [eq_zero_of_notMem hθ (map θ S₀ S₁ hS u)]
    exact zero_mem _
  rw [not_not] at hθ
  let f : D.ComplexMethodSpace θ →L[ℝ] D'.ComplexMethodSpace θ :=
    (map θ S₀ S₁ hS).restrictScalars ℝ
  -- `f` maps the generating range into the target generating range, hence closures to closures
  have hgen : (LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀ J₁ hJ) :
      C.inter →ₗ[ℝ] D.ComplexMethodSpace θ)).map (f : _ →ₗ[ℝ] _) ≤
      LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀' J₁' hJ') :
        C'.inter →ₗ[ℝ] D'.ComplexMethodSpace θ) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    let x' : C'.inter := ⟨(T₀ (C.interFst x), T₁ (C.interSnd x)), C'.mem_inter_iff.2 (hT x)⟩
    refine ⟨x', ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', f]
    refine (map_ofInter S₀ S₁ hS hθ ?_).symm
    rw [interFst_interOfReal, interFst_interOfReal, hST₀, interFst_apply]
  exact ((Submodule.topologicalClosure_map f _).trans
    (Submodule.topologicalClosure_mono hgen)) (Submodule.mem_map_of_mem hu)

variable (θ hJ hJ') in
/-- The real map of real interpolation spaces induced by complex endpoint maps {lean}`S₀`,
{lean}`S₁` that restrict on $`X_0 \cap X_1` to real maps {lean}`T₀`, {lean}`T₁`: the restriction of
{name}`TauCeti.CompatibleCouple.ComplexMethodSpace.map`. Its norm is at most
$`\|S_0\|^{1 - \theta} \|S_1\|^{\theta}` ({forward}`norm_realInterClosureMap_le`). -/
def realInterClosureMap :
    realInterClosure θ J₀ J₁ hJ →L[ℝ] realInterClosure θ J₀' J₁' hJ' :=
  ((map θ S₀ S₁ hS).restrictScalars ℝ).restrict fun _ hu ↦ by
    rw [ContinuousLinearMap.coe_restrictScalars']
    exact map_mem_realInterClosure S₀ S₁ hS T₀ T₁ hT hST₀ hu

@[simp]
theorem coe_realInterClosureMap (u : realInterClosure θ J₀ J₁ hJ) :
    (realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ u : D'.ComplexMethodSpace θ) =
      map θ S₀ S₁ hS u := by
  rw [realInterClosureMap, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.coe_restrictScalars']

/-- On the real intersection, {name}`realInterClosureMap` sends {lean}`x` to any {lean}`x'` with
first coordinate $`T_0 x`. -/
theorem realInterClosureMap_interToRealInterClosure (hθ : θ ∈ Icc 0 1) {x : C.inter}
    {x' : C'.inter} (hx : C'.interFst x' = T₀ (C.interFst x)) :
    realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ (interToRealInterClosure θ J₀ J₁ hJ x) =
      interToRealInterClosure θ J₀' J₁' hJ' x' := by
  refine Subtype.ext ?_
  rw [coe_realInterClosureMap, coe_interToRealInterClosure, coe_interToRealInterClosure]
  refine map_ofInter S₀ S₁ hS hθ ?_
  rw [interFst_interOfReal, interFst_interOfReal, hx, hST₀]

/-- The map of real interpolation spaces induced by {lean}`S₀`, {lean}`S₁` has norm at most
$`\|S_0\|^{1 - \theta} \|S_1\|^{\theta}`. -/
theorem norm_realInterClosureMap_le (hθ : θ ∈ Icc 0 1) (u : realInterClosure θ J₀ J₁ hJ) :
    ‖realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ u‖ ≤ ‖S₀‖ ^ (1 - θ) * ‖S₁‖ ^ θ * ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_realInterClosureMap]
  exact (map θ S₀ S₁ hS).le_of_opNorm_le (opNorm_map_le_opNorm S₀ S₁ hS hθ) u.val

/-- The operator norm form of {name}`norm_realInterClosureMap_le`. -/
theorem opNorm_realInterClosureMap_le (hθ : θ ∈ Icc 0 1) :
    ‖realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀‖ ≤ ‖S₀‖ ^ (1 - θ) * ‖S₁‖ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_realInterClosureMap_le S₀ S₁ hS T₀ T₁ hT hST₀ hθ)

end Map

/-! ### Independence of the complexification -/

section Equiv

variable {Y₀' Y₁' W' : Type*} [NormedAddCommGroup Y₀'] [NormedSpace ℂ Y₀'] [NormedAddCommGroup Y₁']
  [NormedSpace ℂ Y₁'] [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W'] [ContinuousAdd W']
  [T1Space W'] {D' : CompatibleCouple ℂ Y₀' Y₁' W'} {θ : ℝ}
  {J₀ : X₀ →L[ℝ] Y₀} {J₁ : X₁ →L[ℝ] Y₁}
  {hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x))}
  {J₀' : X₀ →L[ℝ] Y₀'} {J₁' : X₁ →L[ℝ] Y₁'}
  {hJ' : ∀ x : C.inter, D'.embed₀ (J₀' (C.interFst x)) = D'.embed₁ (J₁' (C.interSnd x))}
  {e₀ : Y₀ ≃L[ℂ] Y₀'} {e₁ : Y₁ ≃L[ℂ] Y₁'}
  {h : ∀ x : D.inter, D'.fstToSum (e₀ (D.interFst x)) = D'.sndToSum (e₁ (D.interSnd x))}
  {hsymm : ∀ y : D'.inter,
    D.fstToSum (e₀.symm (D'.interFst y)) = D.sndToSum (e₁.symm (D'.interSnd y))}

/-- The endpoint isomorphisms {lean}`e₀`, {lean}`e₁` carry the real interpolation space for
{lean}`J₀`, {lean}`J₁` into the one for {lean}`J₀'`, {lean}`J₁'`, when $`e_0 \circ J_0 = J_0'` on
$`X_0 \cap X_1`. -/
theorem mapEquiv_mem_realInterClosure
    (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x))
    {u : D.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    mapEquiv θ e₀ e₁ h hsymm u ∈ realInterClosure θ J₀' J₁' hJ' := by
  rw [mapEquiv_apply]
  exact map_mem_realInterClosure (e₀ : Y₀ →L[ℂ] Y₀') (e₁ : Y₁ →L[ℂ] Y₁') h
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst he₀ hu

/-- The inverse of the isomorphism induced by {lean}`e₀`, {lean}`e₁` carries the real interpolation
space for {lean}`J₀'`, {lean}`J₁'` into the one for {lean}`J₀`, {lean}`J₁`, when
$`e_0 \circ J_0 = J_0'` on $`X_0 \cap X_1`. -/
theorem mapEquiv_symm_mem_realInterClosure
    (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x))
    {u : D'.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀' J₁' hJ') :
    (mapEquiv θ e₀ e₁ h hsymm).symm u ∈ realInterClosure θ J₀ J₁ hJ := by
  rw [mapEquiv_symm_apply]
  exact map_mem_realInterClosure (e₀.symm : Y₀' →L[ℂ] Y₀) (e₁.symm : Y₁' →L[ℂ] Y₁) hsymm
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst
    (fun x ↦ by rw [← he₀, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply]) hu

variable (θ hJ hJ' e₀ e₁ h hsymm) in
/-- *Independence of the complexification.* Let $`(Y_0, Y_1)` and $`(Y_0', Y_1')` be two complex
couples with real maps {lean}`J₀`, {lean}`J₁` and {lean}`J₀'`, {lean}`J₁'` from the same real
couple, related by endpoint isomorphisms {lean}`e₀`, {lean}`e₁` such that $`e_0 \circ J_0 = J_0'` on
$`X_0 \cap X_1`, {lean}`e₀`, {lean}`e₁` carry $`Y_0 \cap Y_1` into $`Y_0' \cap Y_1'` ({lean}`h`),
and $`e_0^{-1}`, $`e_1^{-1}` carry $`Y_0' \cap Y_1'` into $`Y_0 \cap Y_1` ({lean}`hsymm`). Then the
real interpolation spaces are isomorphic, by the restriction of {name}`ComplexMethodSpace.mapEquiv`.
Its norm is bounded by {forward}`norm_realInterClosureEquiv_le`, and that of its inverse by
{forward}`norm_realInterClosureEquiv_symm_le`. -/
def realInterClosureEquiv (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x)) :
    realInterClosure θ J₀ J₁ hJ ≃L[ℝ] realInterClosure θ J₀' J₁' hJ' :=
  ContinuousLinearEquiv.ofSubmodules (.ofContinuousLinearMap
      ((mapEquiv θ e₀ e₁ h hsymm :
        D.ComplexMethodSpace θ →L[ℂ] D'.ComplexMethodSpace θ).restrictScalars ℝ)
      (((mapEquiv θ e₀ e₁ h hsymm).symm :
        D'.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ).restrictScalars ℝ)
      (ContinuousLinearMap.ext fun u ↦ (mapEquiv θ e₀ e₁ h hsymm).apply_symm_apply u)
      (ContinuousLinearMap.ext fun u ↦ (mapEquiv θ e₀ e₁ h hsymm).symm_apply_apply u))
    (realInterClosure θ J₀ J₁ hJ) (realInterClosure θ J₀' J₁' hJ') <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ hu ↦ mapEquiv_mem_realInterClosure he₀ hu)
      fun u hu ↦ ⟨_, mapEquiv_symm_mem_realInterClosure he₀ hu,
        (mapEquiv θ e₀ e₁ h hsymm).apply_symm_apply u⟩

variable {he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x)}

@[simp]
theorem coe_realInterClosureEquiv (u : realInterClosure θ J₀ J₁ hJ) :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u : D'.ComplexMethodSpace θ) =
      mapEquiv θ e₀ e₁ h hsymm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.ofSubmodules_apply,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe]

@[simp]
theorem coe_realInterClosureEquiv_symm (u : realInterClosure θ J₀' J₁' hJ') :
    ((realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u : D.ComplexMethodSpace θ) =
      (mapEquiv θ e₀ e₁ h hsymm).symm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.ofSubmodules_symm_apply,
    ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe]

/-- The isomorphism of real interpolation spaces is the map induced by {lean}`e₀`, {lean}`e₁`. -/
theorem realInterClosureEquiv_apply (u : realInterClosure θ J₀ J₁ hJ) :
    realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u =
      realInterClosureMap θ hJ hJ' (e₀ : Y₀ →L[ℂ] Y₀') (e₁ : Y₁ →L[ℂ] Y₁') h
        (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst he₀ u :=
  Subtype.ext <| by
    rw [coe_realInterClosureEquiv, mapEquiv_apply]
    exact (coe_realInterClosureMap _ _ _ _ _ _ _ _).symm

/-- The inverse of the isomorphism of real interpolation spaces is the map induced by $`e_0^{-1}`,
$`e_1^{-1}`. -/
theorem realInterClosureEquiv_symm_apply (u : realInterClosure θ J₀' J₁' hJ') :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u =
      realInterClosureMap θ hJ' hJ (e₀.symm : Y₀' →L[ℂ] Y₀) (e₁.symm : Y₁' →L[ℂ] Y₁) hsymm
        (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst
        (fun x ↦ by rw [← he₀, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]) u :=
  Subtype.ext <| by
    rw [coe_realInterClosureEquiv_symm, mapEquiv_symm_apply]
    exact (coe_realInterClosureMap _ _ _ _ _ _ _ _).symm

/-- On the real intersection, the isomorphism of real interpolation spaces is the identity of
$`X_0 \cap X_1`. -/
theorem realInterClosureEquiv_interToRealInterClosure (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ (interToRealInterClosure θ J₀ J₁ hJ x) =
      interToRealInterClosure θ J₀' J₁' hJ' x := by
  rw [realInterClosureEquiv_apply]
  exact realInterClosureMap_interToRealInterClosure _ _ _ _ _ _ _ hθ rfl

/-- On the real intersection, the inverse isomorphism of real interpolation spaces is the identity
of $`X_0 \cap X_1`. -/
theorem realInterClosureEquiv_symm_interToRealInterClosure (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm
        (interToRealInterClosure θ J₀' J₁' hJ' x) =
      interToRealInterClosure θ J₀ J₁ hJ x := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    realInterClosureEquiv_interToRealInterClosure hθ]

/-- The isomorphism of real interpolation spaces induced by endpoint isomorphisms {lean}`e₀`,
{lean}`e₁` has norm at most $`\|e_0\|^{1 - \theta} \|e_1\|^{\theta}`. -/
theorem norm_realInterClosureEquiv_le (hθ : θ ∈ Icc 0 1) (u : realInterClosure θ J₀ J₁ hJ) :
    ‖realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u‖ ≤
      ‖(e₀ : Y₀ →L[ℂ] Y₀')‖ ^ (1 - θ) * ‖(e₁ : Y₁ →L[ℂ] Y₁')‖ ^ θ * ‖u‖ := by
  rw [realInterClosureEquiv_apply]
  exact norm_realInterClosureMap_le _ _ _ _ _ _ _ hθ u

/-- The inverse of the isomorphism of real interpolation spaces induced by {lean}`e₀`, {lean}`e₁`
has norm at most $`\|e_0^{-1}\|^{1 - \theta} \|e_1^{-1}\|^{\theta}`. -/
theorem norm_realInterClosureEquiv_symm_le (hθ : θ ∈ Icc 0 1)
    (u : realInterClosure θ J₀' J₁' hJ') :
    ‖(realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u‖ ≤
      ‖(e₀.symm : Y₀' →L[ℂ] Y₀)‖ ^ (1 - θ) * ‖(e₁.symm : Y₁' →L[ℂ] Y₁)‖ ^ θ * ‖u‖ := by
  rw [realInterClosureEquiv_symm_apply]
  exact norm_realInterClosureMap_le _ _ _ _ _ _ _ hθ u

end Equiv

end ComplexMethodSpace

/-! ### The Taylor complexification -/

section Complexify

open ComplexMethodSpace

variable [ContinuousAdd V] [T1Space V] (C)

/-- The complex interpolation space $`[X_0, X_1]_{\theta}` of a real couple: the closure of
$`X_0 \cap X_1` in $`[{X_0}_{\mathbb{C}}, {X_1}_{\mathbb{C}}]_{\theta}` for the Taylor
complexification {name}`TauCeti.CompatibleCouple.complexify`, a real Banach space when {lean}`X₀`
and {lean}`X₁` are. By {name}`ComplexMethodSpace.realInterClosureEquiv`, every other
complexification related to this one by endpoint isomorphisms that fix $`X_0 \cap X_1` and match the
complex intersections gives the same space up to equivalence of norms. -/
abbrev realComplexMethod (θ : ℝ) : Submodule ℝ (C.complexify.ComplexMethodSpace θ) :=
  realInterClosure θ (Complexification.ofRealLI X₀).toContinuousLinearMap
    (Complexification.ofRealLI X₁).toContinuousLinearMap C.complexify_embed₀_ofRealLI_interFst

/-- The inclusion of $`X_0 \cap X_1` into the complex interpolation space of the real couple, with
dense range by {name}`ComplexMethodSpace.denseRange_interToRealInterClosure`. -/
abbrev interToRealComplexMethod (θ : ℝ) : C.inter →L[ℝ] C.realComplexMethod θ :=
  interToRealInterClosure θ _ _ C.complexify_embed₀_ofRealLI_interFst

variable {C}

/-- *The interpolation inequality* on the real intersection:
$`\|x\|_{\theta} \le \|x\|_{X_0}^{1 - \theta} \|x\|_{X_1}^{\theta}` for $`x \in X_0 \cap X_1` and
$`0 \le \theta \le 1`. -/
theorem norm_interToRealComplexMethod_le_rpow_mul_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (x : C.inter) :
    ‖C.interToRealComplexMethod θ x‖ ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by
  simpa using norm_interToRealInterClosure_le_rpow_mul_rpow
    C.complexify_embed₀_ofRealLI_interFst hθ x

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [ContinuousAdd V'] [T1Space V'] {C' : CompatibleCouple ℝ X₀' X₁' V'}
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))

/-- Real maps $`T_0 : X_0 \to X_0'`, $`T_1 : X_1 \to X_1'` of real couples that agree on the
intersection induce a real map of the complex interpolation spaces:
{name}`ComplexMethodSpace.realInterClosureMap` for their complexifications. -/
abbrev realComplexMethodMap (θ : ℝ) : C.realComplexMethod θ →L[ℝ] C'.realComplexMethod θ :=
  realInterClosureMap θ C.complexify_embed₀_ofRealLI_interFst
    C'.complexify_embed₀_ofRealLI_interFst T₀.complexify T₁.complexify
    (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT fun x ↦ by simp

/-- *Exact interpolation for real couples.* The map of complex interpolation spaces induced by real
maps {lean}`T₀`, {lean}`T₁` has norm at most $`\|T_0\|^{1 - \theta} \|T_1\|^{\theta}`, with no loss
in the passage to complex scalars. -/
theorem norm_realComplexMethodMap_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (u : C.realComplexMethod θ) :
    ‖realComplexMethodMap T₀ T₁ hT θ u‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖u‖ := by
  simpa only [ContinuousLinearMap.norm_complexify] using
    norm_realInterClosureMap_le T₀.complexify T₁.complexify
      (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT _ hθ u

/-- The operator norm form of {name}`norm_realComplexMethodMap_le`. -/
theorem opNorm_realComplexMethodMap_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    ‖realComplexMethodMap T₀ T₁ hT θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  simpa only [ContinuousLinearMap.norm_complexify] using
    opNorm_realInterClosureMap_le T₀.complexify T₁.complexify
      (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT _ hθ

end Complexify

end TauCeti.CompatibleCouple
