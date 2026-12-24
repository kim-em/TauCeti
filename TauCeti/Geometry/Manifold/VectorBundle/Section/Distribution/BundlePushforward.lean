/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Pullback
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushforward of bundle-valued distribution densities along smooth maps

Let $`f : X \to Y` be a smooth map of manifolds modelled on finite-dimensional spaces and $`V \to Y`
a smooth real vector bundle. A test $`s` of $`V`, a compactly supported smooth section, pulls back
to the smooth section $`x \mapsto s(f(x))` of the pullback bundle $`f\cdot V` over $`X`, whose fibre
over $`x` is $`V(f(x))` ({name}`ContMDiffSection.pullback`). It is not compactly supported in
general; cut off by a smooth compactly supported function $`\chi` it is the test $`\chi f^*s` of
$`f\cdot V`, and this is a continuous linear map of the test spaces
({forward}`TauCeti.BundleTest.Pullback.cutoffCompCLM`). Its transpose is the pushforward of
functionals on the tests of $`f\cdot V`, cut off by $`\chi`, $`T \mapsto (s \mapsto T(\chi f^*s))`
({forward}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`).

When $`V = B^*` is the dual of a vector bundle $`B \to Y`, with no density factor, the continuous
linear functionals on the tests of $`V` are the distribution densities on $`Y` with values in $`B`,
just as in the scalar case the distribution densities are the functionals on plain test functions.
Since $`f\cdot V = (f\cdot B)^*` fibrewise, $`(f\cdot B^*)_x = B^*_{f(x)}`, the functionals on the
tests of $`f\cdot V` over $`X` are the distribution densities with values in $`f\cdot B`, and the
pushforward sends these to distribution densities on $`Y` with values in $`B`. This generalizes the
scalar pushforward of
{module}`TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward`, which treats the
trivial bundles $`X \times G` and $`Y \times G`. (For $`V = B^* \otimes |\Lambda|` the functionals
on the tests of $`V` are instead the distributional sections of $`B`,
{name}`TauCeti.BundleDistribution`; these are not what this file pushes forward, since the tests of
$`f\cdot V` then carry the density factor $`f\cdot|\Lambda_Y|` rather than $`|\Lambda_X|`.)

As in the scalar case, the pushforward cut off by $`\chi` does not depend on $`\chi` near the
support of $`T` ({forward}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM_congr`), is supported in
$`f(\operatorname{supp}(\chi) \cap \operatorname{supp}(T))`
({forward}`TauCeti.BundleTest.Pullback.dsupport_cutoffPushforwardCLM_subset`), obeys the projection
formula ({forward}`TauCeti.BundleTest.Pullback.smulLeftDualCLM_cutoffPushforwardCLM`) and sends
$`\delta_x \mathcal{l}`, for a functional $`\mathcal{l}` on $`V(f(x))`, to
$`\chi(x) \delta_{f x} \mathcal{l}`. When $`f` is proper on the support of $`T`
({name}`TauCeti.BundleTest.IsProperOnSupport`), $`T` has a *pushforward* $`f_* T`
({forward}`TauCeti.BundleTest.Pullback.pushforward`), the functional $`s \mapsto T(\chi f^*s)` with
$`\chi` equal to one near $`\operatorname{supp}(T) \cap f^{-1}(\operatorname{supp}(s))`; it does not
depend on the cutoffs, is linear in $`T`, is supported in $`f(\operatorname{supp}(T))` and sends
$`\delta_x \mathcal{l}` to $`\delta_{f x} \mathcal{l}`. The cutoff pullbacks form a family of cutoff
pullbacks along $`f` ({forward}`TauCeti.BundleTest.Pullback.isCutoffPullback_cutoffCompCLM`), so the
pushforward, its cutoff independence, support bounds and linearity specialize the generic results
for {name}`TauCeti.BundleTest.IsCutoffPullback`, shared with the scalar pushforward.

The pushforward is functorial. The fibres of the pullback $`\operatorname{id}\cdot V` along the
identity are those of $`V`, and the fibres of the iterated pullback $`f\cdot(g\cdot V)` are those of
the pullback $`(g \circ f)\cdot V` along a composite, so their tests are identified
({name}`TauCeti.BundleTest.Pullback.idTestCLE`, {name}`TauCeti.BundleTest.Pullback.compTestCLE`).
Through these identifications, the pushforward along the identity is the identity
({forward}`TauCeti.BundleTest.Pullback.pushforward_id`), and pushing forward along $`f` and then
along $`g` is pushing forward along $`g \circ f`
({forward}`TauCeti.BundleTest.Pullback.pushforward_pushforward`).

## Main declarations

* {forward}`TauCeti.BundleTest.Pullback.cutoffCompCLM`: the cutoff pullback $`s \mapsto \chi f^*s`
  of tests.
* {forward}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`: its transpose, the pushforward of
  functionals cut off by $`\chi`.
* {forward}`TauCeti.BundleTest.Pullback.pushforward`: the pushforward $`f_* T` along a map proper on
  the support of $`T`, with
  {forward}`TauCeti.BundleTest.Pullback.pushforward_apply_of_eventuallyEq`,
  {forward}`TauCeti.BundleTest.Pullback.pushforward_apply_eq_cutoffCompCLM` and
  {forward}`TauCeti.BundleTest.Pullback.pushforward_eq_cutoffPushforwardCLM`.
* {forward}`TauCeti.BundleTest.Pullback.dsupport_pushforward_subset`:
  $`\operatorname{supp}(f_* T) \subseteq f(\operatorname{supp}(T))`.
* {forward}`TauCeti.BundleTest.Pullback.pushforward_id`,
  {forward}`TauCeti.BundleTest.Pullback.pushforward_pushforward`: functoriality of the pushforward.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3
  (pushforward along maps proper on the support).
-/

public noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [ContMDiffVectorBundle ∞ F V J]

/-! ### Pulling tests back along a smooth map -/

section CutoffComp

/-- The linear map underlying {forward}`TauCeti.BundleTest.Pullback.cutoffCompCLM`. -/
private def cutoffCompLinearMap (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J,
        Y⟯) : BundleTest J F V →ₗ[ℝ] BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) where
  toFun s := ofCompactlySupported I F _
    ⟨χ • ((ofCompactlySupported J F V).symm s).val.pullback f,
      smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩
  map_add' s t := by
    ext x
    simp only [map_add, Submodule.coe_add, pullback_add,
      LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply, coe_add, Pi.add_apply,
      AddMemClass.mk_add_mk]
    -- The fibre of `f*V` at `x` is `V (f x)`.
    exact smul_add (χ x) ((((ofCompactlySupported J F V).symm s).val.pullback f) x)
      ((((ofCompactlySupported J F V).symm t).val.pullback f) x)
  map_smul' a s := by
    ext x
    simp only [map_smul, SetLike.val_smul, pullback_smul,
      LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply, coe_smul, Pi.smul_apply,
      RingHom.id_apply, SetLike.mk_smul_mk]
    -- The fibre of `f*V` at `x` is `V (f x)`.
    exact smul_comm (χ x) a ((((ofCompactlySupported J F V).symm s).val.pullback f) x)

/-- The *pullback of tests along a smooth map $`f : X \to Y`, cut off by {lean}`χ`*: a test $`s` of
a vector bundle {lean}`V` over {lean}`Y` is sent to the test $`x \mapsto \chi(x) \cdot s(f(x))` of
the pullback bundle $`f\cdot V` over {lean}`X`, for a smooth compactly supported function {lean}`χ`
on {lean}`X`. It is a continuous linear map for the test topologies. Its transpose is the
pushforward of a functional cut off by {lean}`χ`
({forward}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`). -/
def cutoffCompCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest J F V →L[ℝ] BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) where
  toLinearMap := cutoffCompLinearMap χ hχ f
  -- On sections, the map is the pullback along `f` followed by multiplication by `χ`, and it
  -- sends every test into the tests supported in `tsupport χ`.
  cont := by
    -- The fibre maps are multiplication by `χ`, in the fibres `(f*V) x = V (f x)`.
    let ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x → ((ContinuousMap.ofClass f) *ᵖ V) x :=
      fun x v ↦ χ x • v
    have hT (s : BundleTest J F V) (x : X) : cutoffCompLinearMap χ hχ f s x = ϕ x (s (f x)) := by
      simp only [ϕ, cutoffCompLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply]
      -- The fibre of `f*V` at `x` is `V (f x)`.
      erw [pullback_apply]
    refine continuous_of_apply_eq_pullback f ϕ
      ((χ.contMDiff.comp (contMDiff_proj _)).smul_totalSpace contMDiff_id) _ hT
      fun _ ↦ ⟨⟨tsupport χ, hχ.isCompact⟩, fun s _ ↦ ?_⟩
    rw [Compacts.coe_mk]
    refine closure_minimal (fun x hx ↦ subset_tsupport χ ?_) (isClosed_tsupport χ)
    rw [Set.mem_ofPred_eq, hT] at hx
    exact left_ne_zero_of_smul hx

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
theorem cutoffCompCLM_apply (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest J F V) (x : X) :
    cutoffCompCLM χ hχ f s x = χ x • s (f x) := by
  simp only [cutoffCompCLM, cutoffCompLinearMap,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply,
    ContMDiffSection.smul_apply]
  -- The fibre of `f*V` at `x` is `V (f x)`.
  erw [pullback_apply]
  rfl

/-- The cutoff pullback of a test {lean}`s` agrees with $`s \circ f` near every point of a set
{lean}`S`, when the cutoff is one near the points of {lean}`S` mapped into the support of {lean}`s`.
-/
theorem cutoffCompCLM_eventuallyEq {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) {S : Set X}
    (hχ : ∀ᶠ x in 𝓝ˢ (S ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) {x : X} (hx : x ∈ S) :
    ∀ᶠ z in 𝓝 x, cutoffCompCLM χ hχc f s z = s (f z) := by
  by_cases hfx : f x ∈ closure {y | s y ≠ 0}
  · filter_upwards [hχ.filter_mono (nhds_le_nhdsSet
      (show x ∈ S ∩ f ⁻¹' closure {y | s y ≠ 0} from ⟨hx, hfx⟩))] with z hz
    exact (cutoffCompCLM_apply χ hχc f s z).trans (by rw [hz, one_smul])
  · -- Near `x`, `f` takes values off the support of `s`, where `s` vanishes.
    filter_upwards [BundleTest.eventually_apply_comp_eq_zero f.contMDiff.continuous s hfx] with z hz
    exact (cutoffCompCLM_apply χ hχc f s z).trans (by rw [hz, smul_zero])

/-- The cutoff pullback of {lean}`s` is supported in the part of the support of {lean}`χ` that
{lean}`f` maps into the support of {lean}`s`. -/
theorem closure_cutoffCompCLM_ne_zero_subset (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    closure {x | cutoffCompCLM χ hχ f s x ≠ 0} ⊆
      _root_.tsupport χ ∩ f ⁻¹' closure {y | s y ≠ 0} :=
  closure_minimal (fun x hx ↦ by
      -- The fibre of `f*V` at `x` is `V (f x)`.
      have hx' : χ x • s (f x) ≠ 0 := by
        simp only [mem_ofPred_eq, cutoffCompCLM_apply] at hx
        exact hx
      rw [smul_ne_zero_iff] at hx'
      exact ⟨subset_tsupport _ hx'.1, subset_closure hx'.2⟩)
    ((_root_.isClosed_tsupport _).inter (isClosed_closure.preimage f.contMDiff.continuous))

/-- Cutoff pullbacks with two cutoffs differ by a test supported where the cutoffs differ. -/
theorem closure_cutoffCompCLM_sub_ne_zero_subset {χ χ' : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (hχ' : HasCompactSupport χ') (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest J F V) :
    closure {x | (cutoffCompCLM χ hχ f s - cutoffCompCLM χ' hχ' f s) x ≠ 0} ⊆
      closure {x | χ x ≠ χ' x} :=
  closure_mono fun x hx ↦ by
    -- The fibre of `f*V` at `x` is `V (f x)`.
    have hx' : χ x • s (f x) - χ' x • s (f x) ≠ 0 := by
      simp only [mem_ofPred_eq, sub_apply, cutoffCompCLM_apply] at hx
      exact hx
    rw [← sub_smul, smul_ne_zero_iff] at hx'
    exact sub_ne_zero.1 hx'.1

variable (f) in
/-- The cutoff pullbacks $`s \mapsto \chi f^*s` form a family of cutoff pullbacks along {lean}`f`,
so the generic pushforward theory of {name}`TauCeti.BundleTest.IsCutoffPullback` applies to them. -/
theorem isCutoffPullback_cutoffCompCLM (f : C^∞⟮I, X; J, Y⟯) :
    IsCutoffPullback (I := I) (J := J) (F := F) (V := V) (F' := F)
      (V' := (ContinuousMap.ofClass f) *ᵖ V) f fun χ hχ ↦ cutoffCompCLM χ hχ f where
  closure_ne_zero_subset χ hχ := closure_cutoffCompCLM_ne_zero_subset χ hχ f
  closure_sub_ne_zero_subset hχ hχ' := closure_cutoffCompCLM_sub_ne_zero_subset hχ hχ' f

/-- Multiplying a cutoff pullback by a smooth function {lean}`ψ` on {lean}`X` multiplies the cutoff
by {lean}`ψ`. -/
theorem smulLeftCLM_cutoffCompCLM (ψ : C^∞⟮I, X; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    smulLeftCLM ψ (cutoffCompCLM χ hχ f s) = cutoffCompCLM (ψ * χ) hχ.mul_left f s := by
  ext x
  simp only [smulLeftCLM_apply, cutoffCompCLM_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  exact smul_smul (ψ x) (χ x) (s (f x))

/-- The cutoff pullback of {lean}`smulLeftCLM g s`, for a smooth function {lean}`g` on {lean}`Y`, is
the cutoff pullback of {lean}`s` with the cutoff $`\chi \cdot (g \circ f)`. -/
theorem cutoffCompCLM_smulLeftCLM (g : C^∞⟮J, Y; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    cutoffCompCLM χ hχ f (smulLeftCLM g s) = cutoffCompCLM (χ * g.comp f) hχ.mul_right f s := by
  ext x
  simp only [cutoffCompCLM_apply, smulLeftCLM_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply,
    ContMDiffMap.comp_apply, mul_smul]
  -- The fibre of `f*V` at `x` is `V (f x)`.
  rfl

end CutoffComp

/-! ### Pushforward of functionals with a cutoff -/

section Dual

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- The *pushforward of a functional cut off by {lean}`χ`*: the transpose
$`T \mapsto T \circ (\chi f^*)` of the cutoff pullback of tests
({name}`TauCeti.BundleTest.Pullback.cutoffCompCLM`), from the functionals on the tests of the
pullback bundle $`f\cdot V` over {lean}`X` to the functionals on the tests of {lean}`V` over
{lean}`Y`. It is a continuous linear map for the topologies of uniform convergence on compact sets
of tests. For $`T` compactly supported and {lean}`χ` equal to one near its support, it is the
pushforward $`f_* T` ({forward}`TauCeti.BundleTest.Pullback.pushforward_eq_cutoffPushforwardCLM`).
-/
def cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    (BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) →L[ℝ] BundleTest J F V →L_c[ℝ] W :=
  (cutoffCompCLM χ hχ f).precompCompactConvergenceCLM W

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
theorem cutoffPushforwardCLM_apply (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W)
    (s : BundleTest J F V) :
    cutoffPushforwardCLM χ hχ f T s = T (cutoffCompCLM χ hχ f s) :=
  (rfl)

/-- *Independence of the cutoff.* If {lean}`T` vanishes on the tests supported in a set {lean}`O`,
then cutoffs {lean}`χ` and {lean}`χ'` that agree off a closed subset of {lean}`O` give the same
pushforward of {lean}`T`. In particular all cutoffs equal to $`1` near the support of {lean}`T` give
the same pushforward. -/
theorem cutoffPushforwardCLM_congr {χ χ' : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ)
    (hχ' : HasCompactSupport χ') (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W} {O : Set X}
    (hT : ∀ s : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V),
        closure {x | s x ≠ 0} ⊆ O → T s = 0)
    (hχχ' : closure {x | χ x ≠ χ' x} ⊆ O) :
    cutoffPushforwardCLM χ hχ f T = cutoffPushforwardCLM χ' hχ' f T := by
  ext s
  exact (isCutoffPullback_cutoffCompCLM f).map_congr hχ hχ' hT hχχ' s

/-- *The support of a pushforward.* If {lean}`T` vanishes on the tests supported in {lean}`O`, then
$`f_*(\chi T)` vanishes on the tests whose support avoids the image under {lean}`f` of the part of
the support of {lean}`χ` outside {lean}`O`. With {lean}`O` the complement of the support of
{lean}`T`, this says that the support of $`f_*(\chi T)` lies in
$`f(\operatorname{supp}(\chi) \cap \operatorname{supp}(T))`. -/
theorem cutoffPushforwardCLM_apply_eq_zero_of_disjoint {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W} {O : Set X}
    (hT : ∀ s : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V),
        closure {x | s x ≠ 0} ⊆ O → T s = 0)
    {s : BundleTest J F V}
    (hs : Disjoint (closure {y | s y ≠ 0}) (f '' (_root_.tsupport χ \ O))) :
    cutoffPushforwardCLM χ hχ f T s = 0 :=
  (isCutoffPullback_cutoffCompCLM f).map_eq_zero_of_disjoint hχ hT hs

/-- Multiplying {lean}`T` by a smooth function {lean}`ψ` before pushing it forward with the cutoff
{lean}`χ` is pushing {lean}`T` forward with the cutoff $`\psi \chi`. -/
theorem cutoffPushforwardCLM_smulLeftDualCLM (ψ : C^∞⟮I, X; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    cutoffPushforwardCLM χ hχ f (smulLeftDualCLM ψ T) =
      cutoffPushforwardCLM (ψ * χ) hχ.mul_left f T := by
  ext s
  rw [cutoffPushforwardCLM_apply, cutoffPushforwardCLM_apply, smulLeftDualCLM_apply,
    smulLeftCLM_cutoffCompCLM]

/-- *The projection formula*: multiplying the pushforward $`f_*(\chi T)` by a smooth function
{lean}`g` on {lean}`Y` is pushing {lean}`T` forward with the cutoff $`\chi \cdot (g \circ f)`. -/
theorem smulLeftDualCLM_cutoffPushforwardCLM (g : C^∞⟮J, Y; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    smulLeftDualCLM g (cutoffPushforwardCLM χ hχ f T) =
      cutoffPushforwardCLM (χ * g.comp f) hχ.mul_right f T := by
  ext s
  rw [smulLeftDualCLM_apply, cutoffPushforwardCLM_apply, cutoffPushforwardCLM_apply,
    cutoffCompCLM_smulLeftCLM]

/-- The pushforward of a point mass is a point mass at the image point:
$`f_*(\chi \delta_x \ell) = \chi(x) \delta_{f(x)} \ell`, for a continuous linear map {lean}`ℓ` on
the fibre $`(f\cdot V)_x = V(f(x))`. -/
@[simp]
theorem cutoffPushforwardCLM_delta (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (x : X) (ℓ : V (f x) →L[ℝ] W) :
    dsimp% only [ContinuousMap.coe_ofClass]
      (cutoffPushforwardCLM χ hχ f (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x
          ℓ) =
        χ x • delta (I := J) (F := F) (V := V) (f x) ℓ) := by
  -- Work with the statement before `ContinuousMap.coe_mk` normalizes the pullback-bundle type.
  change cutoffPushforwardCLM χ hχ f (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V)
      x ℓ) =
    χ x • delta (I := J) (F := F) (V := V) (f x) ℓ
  ext s
  rw [cutoffPushforwardCLM_apply]
  -- The fibre of `f*V` at `x` is `V (f x)`, on which `ℓ` acts.
  refine (delta_apply (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ _).trans ?_
  refine ((congrArg ℓ (cutoffCompCLM_apply χ hχ f s x)).trans (ℓ.map_smul (χ x) (s (f x)))).trans ?_
  rw [_root_.smul_apply, delta_apply]

end Dual

/-! ### Cutoff pullbacks along the identity and along composites -/

section PullbackTests

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

/-- Along the identity, the cutoff pullback of a test is its product with the cutoff, read in
$`\operatorname{id}\cdot V`. -/
theorem cutoffCompCLM_id (χ : C^∞⟮J, Y; ℝ⟯) (hχ : HasCompactSupport χ) (s : BundleTest J F V) :
    cutoffCompCLM χ hχ ContMDiffMap.id s = idTestCLE (smulLeftCLM χ s) := by
  ext y
  rw [cutoffCompCLM_apply, idTestCLE_apply, smulLeftCLM_apply]
  -- The two sides are `χ y • s y`, in the fibres `(id*V) y` and `V y`, equal by definition.
  rfl

/-- *Cutoff pullbacks compose*: pulling a test back along {lean}`g` with the cutoff {lean}`χ'` and
then along {lean}`f` with the cutoff {lean}`χ` is pulling it back along $`g \circ f` with the cutoff
$`\chi \cdot (\chi' \circ f)`, read in the iterated pullback $`f\cdot(g\cdot V')`. -/
theorem cutoffCompCLM_cutoffCompCLM (χ' : C^∞⟮J, Y; ℝ⟯) (hχ' : HasCompactSupport χ')
    (g : C^∞⟮J, Y; K, Z⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest K F V') :
    cutoffCompCLM χ hχ f (cutoffCompCLM χ' hχ' g s) =
      compTestCLE g f (cutoffCompCLM (χ * χ'.comp f) hχ.mul_right (g.comp f) s) := by
  ext x
  have hχx : (χ * χ'.comp f) x = χ x * χ' (f x) := by
    rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply]
  rw [cutoffCompCLM_apply, cutoffCompCLM_apply, compTestCLE_apply, cutoffCompCLM_apply]
  -- Both sides live in `V' (g (f x))`, the fibre of `f*(g*V')` and of `(g ∘ f)*V'` at `x` by
  -- definition, so the goal is not type-correct at the transparency `rw` uses; the equations are
  -- composed as terms instead, and the remaining `(g.comp f) x = g (f x)` holds by definition.
  exact (smul_smul (χ x) (χ' (f x)) (s (g (f x)))).trans
    (congrArg (· • s (g (f x))) hχx.symm)

end PullbackTests

variable [FiniteDimensional ℝ E]

/-! ### The pushforward -/

section Pushforward

variable [T2Space X] {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
  {f : C^∞⟮I, X; J, Y⟯} {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}

variable (T) in
/-- The *pushforward* $`f_* T` of a continuous linear functional {lean}`T` on the tests of the
pullback bundle $`f\cdot V` over {lean}`X`, along a smooth map $`f : X \to Y` proper on the support
of {lean}`T`: the functional on the tests of {lean}`V` over {lean}`Y` pairing a test $`s` with
{lean}`T` through $`T(\chi f^*s)`, where $`\chi` is a smooth compactly supported function on
{lean}`X` equal to one near $`\operatorname{supp}(T) \cap f^{-1}(\operatorname{supp}(s))`. Its value
does not depend on $`\chi`
({forward}`TauCeti.BundleTest.Pullback.pushforward_apply_of_eventuallyEq`). It is the pushforward
through the family of cutoff pullbacks {name}`TauCeti.BundleTest.Pullback.cutoffCompCLM`
({name}`TauCeti.BundleTest.IsCutoffPullback.pushforward`). For $`V = B^*` the dual of a vector
bundle $`B \to Y`, the functionals on the tests of $`f\cdot V` are the distribution densities with
values in $`f\cdot B`, and $`f_* T` is their pushforward, a distribution density with values in
$`B`.
-/
def pushforward (hT : IsProperOnSupport ⇑T f) : BundleTest J F V →L_c[ℝ] W :=
  (isCutoffPullback_cutoffCompCLM f).pushforward T hT

/-- *Values of the pushforward with a cutoff.* $`(f_* T)(s) = T(\chi f^*s)` for every smooth
compactly supported {lean}`χ` equal to one near
$`\operatorname{supp}(T) \cap f^{-1}(\operatorname{supp}(s))`.
-/
theorem pushforward_apply_eq_cutoffCompCLM (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    pushforward T hT s = T (cutoffCompCLM χ hχc f s) :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_apply_eq hT s hχc hχ

/-- *Values of the pushforward.* $`(f_* T)(s) = T(t)` for every test {lean}`t` of $`f\cdot V` which
agrees with $`f^*s` near each point of the support of {lean}`T`. -/
theorem pushforward_apply_of_eventuallyEq (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {t : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V)}
    (ht : ∀ x ∈ dsupport ⇑T, ∀ᶠ z in 𝓝 x, t z = s (f z)) : pushforward T hT s = T t :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_apply_of_eventuallyEq hT s fun _ hχc hχ x hx ↦
    ((cutoffCompCLM_eventuallyEq hχc f s hχ hx).and (ht x hx)).mono fun _ h ↦ h.1.trans h.2.symm

/-- *The pushforward of a compactly supported functional* is its pushforward cut off by any
smooth compactly supported function equal to one near its support. -/
theorem pushforward_eq_cutoffPushforwardCLM (hT : IsProperOnSupport ⇑T f) {χ : C^∞⟮I, X; ℝ⟯}
    (hχc : HasCompactSupport χ) (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T), χ x = 1) :
    pushforward T hT = cutoffPushforwardCLM χ hχc f T := by
  ext s
  exact pushforward_apply_eq_cutoffCompCLM hT s hχc (hχ.filter_mono (nhdsSet_mono
    inter_subset_left))

/-! ### The support of the pushforward -/

omit [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] in
/-- *The support of a pushforward with a cutoff* lies in the image of the part of the support of
{lean}`T` in the support of the cutoff:
$`\operatorname{supp}(f_*(\chi T)) \subseteq f(\operatorname{supp}(\chi) \cap \operatorname{supp}(T))`.
-/
theorem dsupport_cutoffPushforwardCLM_subset [T2Space Y] [ContinuousConstSMul ℝ W]
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) :
    dsupport ⇑(cutoffPushforwardCLM χ hχ f T) ⊆ f '' (_root_.tsupport χ ∩ dsupport ⇑T) :=
  (isCutoffPullback_cutoffCompCLM f).dsupport_comp_subset f.contMDiff.continuous hχ

/-- *The support of the pushforward* lies in the image of the support:
$`\operatorname{supp}(f_* T) \subseteq f(\operatorname{supp}(T))`. -/
theorem dsupport_pushforward_subset [T2Space Y] (hT : IsProperOnSupport ⇑T f) :
    dsupport ⇑(pushforward T hT) ⊆ f '' dsupport ⇑T :=
  (isCutoffPullback_cutoffCompCLM f).dsupport_pushforward_subset f.contMDiff.continuous hT

/-- If {lean}`f` is proper on the support of {lean}`T` and $`g \circ f` is too, then {lean}`g` is
proper on the support of the pushforward $`f_* T`. -/
theorem isProperOnSupport_pushforward [T2Space Y] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g ∘ f)) :
    IsProperOnSupport ⇑(pushforward T hT) g :=
  (isCutoffPullback_cutoffCompCLM f).isProperOnSupport_pushforward f.contMDiff.continuous hT hgfT

/-! ### Linearity -/

/-- The pushforward of the zero functional is zero. -/
@[simp]
theorem pushforward_zero
    (h0 : IsProperOnSupport ⇑(0 : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) f) :
    pushforward 0 h0 = 0 :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_zero h0

/-- The pushforward is additive. -/
theorem pushforward_add {S : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T f)
    (hST : IsProperOnSupport ⇑(S + T) f := hS.add hT) :
    pushforward (S + T) hST = pushforward S hS + pushforward T hT :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_add hS hT hST

/-- The pushforward commutes with scalar multiplication. -/
theorem pushforward_smul {R : Type*} [Monoid R] [DistribMulAction R W] [SMulCommClass ℝ R W]
    [ContinuousConstSMul R W] (hT : IsProperOnSupport ⇑T f) (c : R)
    (hcT : IsProperOnSupport ⇑(c • T) f := hT.smul c) :
    pushforward (c • T) hcT = c • pushforward T hT :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_smul hT c hcT

/-! ### Point masses -/

/-- *The pushforward of a point mass* is the point mass at the image point:
$`f_* \delta_x \ell = \delta_{f(x)} \ell`, for a continuous linear map {lean}`ℓ` on the fibre
$`(f\cdot V)_x = V(f(x))`. -/
@[simp]
theorem pushforward_delta (x : X) (ℓ : V (f x) →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ) f) :
    pushforward (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ) h =
      delta (I := J) (F := F) (V := V) (f x) ℓ := by
  obtain ⟨χ, hχc, hχ⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [pushforward_eq_cutoffPushforwardCLM h hχc (hχ.filter_mono (nhdsSet_mono
    (dsupport_delta_subset (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ)))]
  refine (cutoffPushforwardCLM_delta χ hχc f x ℓ).trans ?_
  rw [hχ.self_of_nhdsSet x (mem_singleton x), one_smul]

end Pushforward

/-! ### Functoriality -/

section Functoriality

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

variable [T2Space X] {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

/-! #### The pushforward along the identity and along composites -/

omit [FiniteDimensional ℝ E] [T2Space X] [LocallyConvexSpace ℝ W] [LocallyCompactSpace E']
  [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
/-- The identification {name}`TauCeti.BundleTest.Pullback.compTestCLE` of the tests of
$`(g \circ f)\cdot V'` and of $`f\cdot(g\cdot V')` keeps supports, so reading a functional on the
tests of $`f\cdot(g\cdot V')` on those of $`(g \circ f)\cdot V'` does not enlarge its support. -/
theorem dsupport_precompCompactConvergenceCLM_compTestCLE_subset (g : C^∞⟮J, Y; K, Z⟯)
    (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) →L_c[ℝ]
      W) :
    dsupport ⇑((compTestCLE g f).toContinuousLinearMap.precompCompactConvergenceCLM W T) ⊆
      dsupport ⇑T := by
  have h : ⇑((compTestCLE g f).toContinuousLinearMap.precompCompactConvergenceCLM W T) =
      ⇑T ∘ ⇑(compTestCLE g f) :=
    funext fun s ↦ ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ T s
  rw [h]
  exact dsupport_comp_subset_dsupport ⇑T fun s ↦ (congrArg closure (support_compTestCLE g f s)).le


omit [FiniteDimensional ℝ E] [T2Space X] in
/-- *The pushforward along the identity.* Pushing a functional {lean}`T` on the tests of
$`\operatorname{id}\cdot V` forward along the identity of {lean}`Y` gives {lean}`T` itself, read on
the tests of {lean}`V` through the identification {name}`TauCeti.BundleTest.Pullback.idTestCLE` of
the fibres $`(\operatorname{id}\cdot V)(y) = V(y)`. -/
theorem pushforward_id [FiniteDimensional ℝ E'] [T2Space Y]
    {T : BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) →L_c[ℝ]
      W}
    (hT : IsProperOnSupport ⇑T (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) :
    pushforward T hT = idTestCLE.toContinuousLinearMap.precompCompactConvergenceCLM W T := by
  ext s
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  -- `idTestCLE_apply s z : idTestCLE s z = s z` is the required `idTestCLE s z = s (id z)`:
  -- `ContMDiffMap.id z` is `z` and the fibre `(id*V) z` is `V z`, both by definition.
  exact pushforward_apply_of_eventuallyEq hT s fun _ _ ↦
    Eventually.of_forall fun z ↦ idTestCLE_apply s z

/-- *Functoriality of the pushforward.* For smooth maps $`f : X \to Y` and $`g : Y \to Z` and a
functional {lean}`T` on the tests of the iterated pullback $`f\cdot(g\cdot V')`, with {lean}`f` and
$`g \circ f` proper on the support of {lean}`T`, pushing {lean}`T` forward along {lean}`f` and then
along {lean}`g` is pushing it forward along $`g \circ f`, {lean}`T` being read on the tests of
$`(g \circ f)\cdot V'` through the identification {name}`TauCeti.BundleTest.Pullback.compTestCLE` of
the fibres $`(f\cdot(g\cdot V'))(x) = ((g \circ f)\cdot V')(x)`. -/
theorem pushforward_pushforward [FiniteDimensional ℝ E'] [T2Space Y] {g : C^∞⟮J, Y; K, Z⟯}
    {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g.comp f))
    (hgT : IsProperOnSupport ⇑(pushforward T hT) g := isProperOnSupport_pushforward hT hgfT)
    (hgfT' : IsProperOnSupport
      ⇑((compTestCLE g f).toContinuousLinearMap.precompCompactConvergenceCLM W T) (g.comp f) :=
      hgfT.mono (dsupport_precompCompactConvergenceCLM_compTestCLE_subset g f T)) :
    pushforward (pushforward T hT) hgT =
      pushforward ((compTestCLE g f).toContinuousLinearMap.precompCompactConvergenceCLM W T)
        hgfT' := by
  ext s
  -- The part `L` of the support of `T` over `supp s` is compact, and so is its image in `Y`.
  set L := dsupport ⇑T ∩ (g.comp f) ⁻¹' closure {z | s z ≠ 0}
  have hL : IsCompact L := hgfT.isCompact s.isCompact_tsupport
  obtain ⟨χ, hχc, hχ⟩ := hL.exists_contMDiffMap_one_nhds_hasCompactSupport I
  obtain ⟨χ', hχc', hχ'⟩ :=
    (hL.image f.contMDiff.continuous).exists_contMDiffMap_one_nhds_hasCompactSupport J
  -- `f (supp T) ∩ g⁻¹(supp s)` is the image of `L`.
  have hfL : f '' dsupport ⇑T ∩ g ⁻¹' closure {z | s z ≠ 0} = f '' L := by
    rw [← image_inter_preimage, preimage_preimage]
    simp_rw [L, ← ContMDiffMap.comp_apply g f]
  -- Pull `s` back to `Y` with the cutoff `χ'`, which is one near the image of `L`.
  have h₁ : pushforward (pushforward T hT) hgT s = pushforward T hT (cutoffCompCLM χ' hχc' g s) :=
    pushforward_apply_of_eventuallyEq hgT s fun _ hy ↦ cutoffCompCLM_eventuallyEq hχc' g s
      (by rwa [hfL]) (dsupport_pushforward_subset hT hy)
  -- Pull `s` back to `X` with the cutoff `χ`, which is one near `L`.
  have h₂ := pushforward_apply_eq_cutoffCompCLM hgfT' s hχc (hχ.filter_mono (nhdsSet_mono
    (inter_subset_inter_left _ (dsupport_precompCompactConvergenceCLM_compTestCLE_subset g f T))))
  rw [h₁, h₂, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  refine pushforward_apply_of_eventuallyEq hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompCLM_eventuallyEq hχc (g.comp f) s hχ hx,
    (f.contMDiff.continuous.tendsto x).eventually (cutoffCompCLM_eventuallyEq hχc' g s
      (S := f '' dsupport ⇑T) (by rwa [hfL]) ⟨x, hx, rfl⟩)] with z h h'
  -- Both sides are `s (g (f z))` near `x`. The equations live in `((g ∘ f)*V') z`,
  -- `V' ((g.comp f) z)` and `V' (g (f z))`: these fibres agree by definition, and
  -- `(g.comp f) z = g (f z)` holds by `rfl`, so the equations are composed as terms.
  exact ((compTestCLE_apply g f _ z).trans h).trans h'.symm

end Functoriality

end TauCeti.BundleTest.Pullback
