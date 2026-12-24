/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of the projection onto projective space

The projection $`w \mapsto [w]` from the nonzero vectors of $`\mathbb{k}^{n+1}` onto projective
space $`\mathbb{P}^n = \mathbb{P}(\mathbb{k}, \operatorname{Fin}(n + 1) \to \mathbb{k})`, with its
manifold structure of standard affine charts, has at every $`v \ne 0` a derivative
$`\operatorname{mfderivMk}(v) : \mathbb{k}^{n+1} \to T_{[v]} \mathbb{P}^n`. It is onto
({forward}`Projectivization.surjective_mfderivMk`), and its kernel is the line $`\mathbb{k} v`
({forward}`Projectivization.ker_mfderivMk`), the direction in which $`[w]` does not move. So it
identifies the tangent space of $`\mathbb{P}^n` at $`[v]` with the quotient
$`\mathbb{k}^{n+1} / \mathbb{k} v`: this is the Euler sequence
$`0 \to \mathbb{k} v \to \mathbb{k}^{n+1} \to T_v \mathbb{P}^n \to 0` at the point $`[v]`. Since
$`[c \cdot w] = [w]`, the derivative is homogeneous of degree zero: at $`c \cdot v` along
$`c \cdot w` it is the derivative at $`v` along $`w`
({forward}`Projectivization.mfderivMk_smul_smul`), so the image of a subspace under it depends only
on the point $`[v]` ({forward}`Projectivization.map_mfderivMk_smul`).

A map $`f` to projective space that near a point $`x` sends $`y` to $`[F(y)]`, for homogeneous
coordinates $`F` differentiable at $`x`, therefore has the derivative
$`\operatorname{mfderivMk}(F(x)) \circ dF` at $`x`
({forward}`Projectivization.hasMFDerivAt_of_eventually_eq_mk`,
{forward}`Projectivization.mfderiv_eq_mfderivMk_comp`). Its kernel consists of the tangent vectors
that $`dF` sends into the line $`\mathbb{k} \, F(x)`
({forward}`Projectivization.ker_mfderiv_of_eventually_eq_mk`), and it is onto exactly when the range
of $`dF` and the line $`\mathbb{k} \, F(x)` together span $`\mathbb{k}^{n+1}`
({forward}`Projectivization.surjective_mfderiv_iff_of_eventually_eq_mk`). This reduces derivatives
of maps to projective space given in homogeneous coordinates, such as the evaluation maps of lines
and the maps induced by linear maps, to linear algebra in $`\mathbb{k}^{n+1}`. In the same way, a
function $`g` on projective space with $`g([w]) = F(w)` near $`v` has derivative at $`[v]` sending
$`\operatorname{mfderivMk}(v)(w)` to the derivative of $`F` at $`v` along $`w`
({forward}`Projectivization.mfderiv_mfderivMk_of_eventually_eq`).

In the standard affine chart at a coordinate $`i` with $`v i \ne 0` the projection reads
$`w \mapsto (w(\operatorname{succAbove}(i, k)) / w(i))_k`, whose derivative at $`v` sends $`h` to
$`\left(h(\operatorname{succAbove}(i, k)) / v(i) - v(\operatorname{succAbove}(i, k)) \, h(i) / v(i)^2\right)_k`;
the kernel and the surjectivity are read off from this formula, the inverse chart having an
invertible derivative.

## Main declarations

* {forward}`Projectivization.mfderivMk`: the derivative of the projection $`w \mapsto [w]` at a
  vector $`v`.
* {forward}`Projectivization.hasMFDerivAt_mk`: it is the derivative of the projection at $`v \ne 0`.
* {forward}`Projectivization.ker_mfderivMk`, {forward}`Projectivization.surjective_mfderivMk`: at
  $`v \ne 0` it is onto with kernel $`\mathbb{k} v`; it always kills $`v`
  ({forward}`Projectivization.mfderivMk_self`).
* {forward}`Projectivization.mfderivMk_smul_smul`, {forward}`Projectivization.map_mfderivMk_smul`:
  it does not depend on the representative of $`[v]`, up to the matching rescaling.
* {forward}`Projectivization.hasMFDerivAt_of_eventually_eq_mk`,
  {forward}`Projectivization.mfderiv_eq_mfderivMk_comp`: the chain rule for maps given in
  homogeneous coordinates.
* {forward}`Projectivization.mfderiv_mfderivMk_of_eventually_eq`: the derivative of a function given
  in homogeneous coordinates $`F`, read through the derivative of the projection, is that of $`F`.
* {forward}`Projectivization.isInvertible_mfderiv_affineChart_symm`: the inverse of each standard
  affine chart has an invertible derivative.
* {forward}`Projectivization.injective_mfderiv_affineChart_comp`: reading a map to projective space
  in a standard affine chart preserves injectivity of its derivative.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0,
  Section 1 (projective space, its affine charts and the tangent spaces of its points) and
  Section 2 (the Euler sequence).
-/

public section

open Set Function Filter Submodule
open scoped Manifold Topology LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

open scoped Classical in
/-- *The derivative of the projection onto projective space* at a vector {lean}`v` of
$`\mathbb{k}^{n+1}`: the derivative at {lean}`v` of the map $`w \mapsto [w]` to $`\mathbb{P}^n`,
with values in the tangent space of $`\mathbb{P}^n` at $`[v]`. The map is given the value $`[e_0]`
at $`w = 0`, where $`[w]` is undefined; this does not affect its derivative at $`v \ne 0`, which is
onto with kernel $`\mathbb{k} v` ({forward}`Projectivization.surjective_mfderivMk`,
{forward}`Projectivization.ker_mfderivMk`). -/
noncomputable def mfderivMk (v : Fin (n + 1) → 𝕜) : (Fin (n + 1) → 𝕜) →L[𝕜] Fin n → 𝕜 :=
  mfderiv 𝓘(𝕜, Fin (n + 1) → 𝕜) 𝓘(𝕜, Fin n → 𝕜)
    (fun w ↦ if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw) v

open scoped Classical in
/-- The projection with the value $`[e_0]` at $`0` is $`[w]` near every nonzero {lean}`v`. -/
private theorem eventually_dite_eq_mk {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    ∀ᶠ w in 𝓝 v, ∃ hw : w ≠ 0,
      (if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw) = mk 𝕜 w hw := by
  filter_upwards [isOpen_ne.mem_nhds hv] with w hw
  exact ⟨hw, by simp [hw]⟩

open scoped Classical in
/-- *The derivative of the projection.* At $`v \ne 0` the projection $`w \mapsto [w]`, given the
value $`[e_0]` at $`0`, has derivative {lean}`Projectivization.mfderivMk v`. -/
theorem hasMFDerivAt_mk {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    HasMFDerivAt 𝓘(𝕜, Fin (n + 1) → 𝕜) 𝓘(𝕜, Fin n → 𝕜)
      (fun w ↦ if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw) v
      (mfderivMk v) :=
  ((contMDiffAt_of_eventually_eq_mk (r := 1) contMDiffAt_id (eventually_dite_eq_mk hv))
    |>.mdifferentiableAt one_ne_zero).hasMFDerivAt

section ChainRule

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {F : M → Fin (n + 1) → 𝕜} {x : M}

open scoped Classical in
/-- *The chain rule for maps given in homogeneous coordinates.* If a map {lean}`f` to projective
space sends $`y` to $`[F(y)]` near {lean}`x`, for homogeneous coordinates {lean}`F` with derivative
{lean}`F'` at {lean}`x`, then {lean}`f` has at {lean}`x` the derivative {lean}`F'` followed by the
derivative of the projection at {lean}`F x`. -/
theorem hasMFDerivAt_of_eventually_eq_mk
    {F' : TangentSpace I x →L[𝕜] Fin (n + 1) → 𝕜}
    (hF : HasMFDerivAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x F')
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    HasMFDerivAt I 𝓘(𝕜, Fin n → 𝕜) f x ((mfderivMk (F x)).comp F') := by
  set g : (Fin (n + 1) → 𝕜) → ℙ 𝕜 (Fin (n + 1) → 𝕜) :=
    fun w ↦ if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw
  obtain ⟨hx, -⟩ := hf.self_of_nhds
  have hfg : f =ᶠ[𝓝 x] g ∘ F := hf.mono fun y ⟨hy, hfy⟩ ↦ by simp [g, hy, hfy]
  exact ((hasMFDerivAt_mk hx).comp x hF).congr_of_eventuallyEq hfg

/-- A map to projective space given near {lean}`x` by homogeneous coordinates differentiable at
{lean}`x` is differentiable at {lean}`x`. -/
theorem mdifferentiableAt_of_eventually_eq_mk
    (hF : MDifferentiableAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    MDifferentiableAt I 𝓘(𝕜, Fin n → 𝕜) f x :=
  (hasMFDerivAt_of_eventually_eq_mk hF.hasMFDerivAt hf).mdifferentiableAt

/-- *The chain rule for maps given in homogeneous coordinates*, for {name}`mfderiv`. If a map
{lean}`f` to projective space sends $`y` to $`[F(y)]` near {lean}`x`, for homogeneous coordinates
{lean}`F` differentiable at {lean}`x`, then its derivative at {lean}`x` is the derivative $`dF`
followed by the derivative of the projection at {lean}`F x`. -/
theorem mfderiv_eq_mfderivMk_comp (hF : MDifferentiableAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    mfderiv I 𝓘(𝕜, Fin n → 𝕜) f x =
      (mfderivMk (F x)).comp (mfderiv I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x) :=
  (hasMFDerivAt_of_eventually_eq_mk hF.hasMFDerivAt hf).mfderiv

end ChainRule

/-! ### The projection in an affine chart -/

/-- The derivative at {lean}`v` of the affine coordinates
$`w \mapsto (w(\operatorname{succAbove}(i, k)) / w(i))_k` of the chart at {lean}`i`: it sends $`h`
to
$`\left(h(\operatorname{succAbove}(i, k)) / v(i) - v(\operatorname{succAbove}(i, k)) \, h(i) / v(i)^2\right)_k`.
-/
private noncomputable def ratioFDeriv (i : Fin (n + 1)) (v : Fin (n + 1) → 𝕜) :
    (Fin (n + 1) → 𝕜) →L[𝕜] Fin n → 𝕜 :=
  ContinuousLinearMap.pi fun k ↦ (v i)⁻¹ • ContinuousLinearMap.proj (i.succAbove k) -
    ((v i ^ 2)⁻¹ * v (i.succAbove k)) • ContinuousLinearMap.proj i

private theorem ratioFDeriv_apply (i : Fin (n + 1)) (v h : Fin (n + 1) → 𝕜) (k : Fin n) :
    ratioFDeriv i v h k = (v i)⁻¹ * h (i.succAbove k) - (v i ^ 2)⁻¹ * v (i.succAbove k) * h i := by
  simp [ratioFDeriv, mul_assoc]

private theorem hasFDerivAt_ratio {i : Fin (n + 1)} {v : Fin (n + 1) → 𝕜} (hvi : v i ≠ 0) :
    HasFDerivAt (fun w : Fin (n + 1) → 𝕜 ↦ fun k ↦ w (i.succAbove k) / w i)
      (ratioFDeriv i v) v := by
  refine hasFDerivAt_pi.2 fun k ↦ ?_
  have h := (hasFDerivAt_apply (𝕜 := 𝕜) (i.succAbove k) v).mul
    ((hasFDerivAt_inv hvi).comp v (hasFDerivAt_apply (𝕜 := 𝕜) i v))
  simp only [div_eq_mul_inv]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp
  ring

/-- At a vector {lean}`v` with {lean}`v i ≠ 0` the kernel of the derivative of the affine
coordinates of the chart at {lean}`i` is the line $`\mathbb{k} v`. -/
private theorem ker_ratioFDeriv {i : Fin (n + 1)} {v : Fin (n + 1) → 𝕜} (hvi : v i ≠ 0) :
    (ratioFDeriv i v).ker = 𝕜 ∙ v := by
  refine le_antisymm (fun h hh ↦ ?_) ((span_singleton_le_iff_mem _ _).2 ?_)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hh
    refine mem_span_singleton.2 ⟨h i / v i, funext fun j ↦ ?_⟩
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [hvi]
    · have hk := congr_fun hh k
      rw [ratioFDeriv_apply, Pi.zero_apply] at hk
      -- `hk` says `h (i.succAbove k) / v i = v (i.succAbove k) h i / (v i)²`.
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hvi]
      field_simp at hk
      linear_combination -hk
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    funext k
    rw [ratioFDeriv_apply, Pi.zero_apply]
    field_simp
    ring

/-- At a vector {lean}`v` with {lean}`v i ≠ 0` the derivative of the affine coordinates of the chart
at {lean}`i` is onto: $`h = v(i) \cdot (0 \text{ at } i,\ z \text{ elsewhere})` is sent to $`z`. -/
private theorem surjective_ratioFDeriv {i : Fin (n + 1)} {v : Fin (n + 1) → 𝕜} (hvi : v i ≠ 0) :
    Surjective (ratioFDeriv i v) := fun z ↦
  ⟨Fin.insertNth (α := fun _ ↦ 𝕜) i 0 (v i • z), funext fun k ↦ by
    rw [ratioFDeriv_apply]
    simp [hvi]⟩

/-- At a vector {lean}`v` with {lean}`v i ≠ 0` the derivative of the projection is the derivative of
the affine coordinates of the chart at {lean}`i` followed by the derivative of the inverse chart. -/
private theorem mfderivMk_eq_comp {i : Fin (n + 1)} {v : Fin (n + 1) → 𝕜} (hvi : v i ≠ 0) :
    mfderivMk v = (mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (affineChart (K := 𝕜) i).symm
      (fun k ↦ v (i.succAbove k) / v i) : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜).comp
        (ratioFDeriv i v) := by
  have hchart := ((contMDiff_affineChart_symm (𝕜 := 𝕜) i 1).mdifferentiableAt one_ne_zero
    (x := fun k ↦ v (i.succAbove k) / v i)).hasMFDerivAt
  refine ((hchart.comp v (hasFDerivAt_ratio hvi).hasMFDerivAt).congr_of_eventuallyEq ?_).mfderiv
  have hv : v ≠ 0 := fun h ↦ hvi (by simp [h])
  filter_upwards [eventually_dite_eq_mk hv,
    (continuous_apply i).continuousAt.eventually_ne hvi] with w ⟨hw, hgw⟩ hwi
  rw [hgw, comp_apply, affineChart_symm_apply, eq_comm, mk_eq_mk_iff']
  exact ⟨(w i)⁻¹, (Fin.insertNth_one_div_eq_inv_smul i w hwi).symm⟩

/-- The inverse of the standard affine chart at {lean}`i` of projective space, which sends
{lean}`z` to the line through {lean}`(Fin.insertNth i 1 z : Fin (n + 1) → 𝕜)`, has an invertible
derivative at every point. -/
theorem isInvertible_mfderiv_affineChart_symm (i : Fin (n + 1)) (z : Fin n → 𝕜) :
    (mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (affineChart (K := 𝕜) i).symm z).IsInvertible := by
  rw [← coe_affineOpenPartialHomeomorph_symm]
  exact TauCeti.isInvertible_mfderiv_chart_symm
    (affineOpenPartialHomeomorph_mem_maximalAtlas (I := 𝓘(𝕜, Fin n → 𝕜)) (r := 1) i) (by simp)

/-- *The kernel of the derivative of the projection.* At $`v \ne 0` the derivative of
$`w \mapsto [w]` vanishes exactly on the line $`\mathbb{k} v`. -/
theorem ker_mfderivMk {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    (mfderivMk v).ker = 𝕜 ∙ v := by
  obtain ⟨i, hvi⟩ := Function.ne_iff.1 hv
  have hJ := isInvertible_mfderiv_affineChart_symm (𝕜 := 𝕜) i fun k ↦ v (i.succAbove k) / v i
  rw [mfderivMk_eq_comp hvi]
  exact (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hJ.injective)).trans
    (ker_ratioFDeriv hvi)

/-- *The derivative of the projection is onto.* At $`v \ne 0` every tangent vector of projective
space at $`[v]` is the derivative of $`w \mapsto [w]` along some vector of $`\mathbb{k}^{n+1}`. -/
theorem surjective_mfderivMk {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) : Surjective (mfderivMk v) := by
  obtain ⟨i, hvi⟩ := Function.ne_iff.1 hv
  have hJ := isInvertible_mfderiv_affineChart_symm (𝕜 := 𝕜) i fun k ↦ v (i.succAbove k) / v i
  rw [mfderivMk_eq_comp hvi]
  exact hJ.surjective.comp (surjective_ratioFDeriv hvi)

/-- The derivative of the projection $`w \mapsto [w]` at {lean}`v` kills {lean}`v` itself: moving
{lean}`v` along the line $`\mathbb{k} v` does not move $`[v]`. -/
@[simp]
theorem mfderivMk_self (v : Fin (n + 1) → 𝕜) : mfderivMk v v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact map_zero _
  · rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ker_mfderivMk hv]
    exact mem_span_singleton_self v

/-- *The derivative of the projection is homogeneous of degree zero.* Rescaling $`v \ne 0` by
$`c \ne 0` does not move $`[v]`, and the derivative of $`w \mapsto [w]` at $`c \cdot v` along
$`c \cdot w` is its derivative at {lean}`v` along {lean}`w`. -/
theorem mfderivMk_smul_smul {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) {c : 𝕜} (hc : c ≠ 0)
    (w : Fin (n + 1) → 𝕜) : mfderivMk (c • v) (c • w) = mfderivMk v w := by
  classical
  have hF₀ : HasFDerivAt (fun y : Fin (n + 1) → 𝕜 ↦ c • y)
      (c • ContinuousLinearMap.id 𝕜 (Fin (n + 1) → 𝕜)) v :=
    (hasFDerivAt_id v).const_smul c
  have hF : HasMFDerivAt 𝓘(𝕜, Fin (n + 1) → 𝕜) 𝓘(𝕜, Fin (n + 1) → 𝕜) (fun y ↦ c • y) v
      (c • ContinuousLinearMap.id 𝕜 (Fin (n + 1) → 𝕜)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hF₀
  -- Near `v` the projection `y ↦ [y]` is also `y ↦ [c • y]`, whose derivative at `v` is
  -- `mfderivMk (c • v)` after multiplication by `c`.
  have h := hasMFDerivAt_of_eventually_eq_mk
    (f := fun y ↦ if hy : y = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 y hy) hF (by
      filter_upwards [isOpen_ne.mem_nhds hv] with y hy
      refine ⟨smul_ne_zero hc hy, ?_⟩
      simp only [hy, ↓reduceDIte]
      rw [mk_eq_mk_iff']
      exact ⟨c⁻¹, inv_smul_smul₀ hc y⟩)
  -- Evaluate both derivatives at `w`. The left side is then `mfderivMk (c • v) (c • w)` by the
  -- definitions of composition, scalar multiples and the identity of continuous linear maps
  -- (`ContinuousLinearMap.comp_apply` and its relatives hold by `rfl`). They cannot be rewritten
  -- with here: the composite goes through the tangent space of `𝕜ⁿ⁺¹` at `v`, whose module
  -- structure is that of `𝕜ⁿ⁺¹` only definitionally.
  exact DFunLike.congr_fun (h.mfderiv.symm.trans (hasMFDerivAt_mk hv).mfderiv) w

/-- Rescaling $`v \ne 0` by $`c \ne 0` does not change the image of a subspace under the derivative
of the projection $`w \mapsto [w]` at {lean}`v`. -/
theorem map_mfderivMk_smul {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) {c : 𝕜} (hc : c ≠ 0)
    (s : Submodule 𝕜 (Fin (n + 1) → 𝕜)) :
    s.map (mfderivMk (c • v)).toLinearMap = s.map (mfderivMk v).toLinearMap := by
  have h : (mfderivMk (c • v)).toLinearMap = c⁻¹ • (mfderivMk v).toLinearMap :=
    LinearMap.ext fun w ↦ by
      rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ← mfderivMk_smul_smul hv hc, ← map_smul, inv_smul_smul₀ hc]
  rw [h, Submodule.map_smul _ s _ (inv_ne_zero hc)]

/-! ### Maps given in homogeneous coordinates -/

section HomogeneousCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {F : M → Fin (n + 1) → 𝕜} {x : M}

/-- *The kernel of the derivative of a map given in homogeneous coordinates.* If {lean}`f` sends
$`y` to $`[F(y)]` near {lean}`x`, for {lean}`F` differentiable at {lean}`x`, a tangent vector at
{lean}`x` is killed by the derivative of {lean}`f` exactly when $`dF` sends it into the line
$`\mathbb{k} \, F(x)`. -/
theorem ker_mfderiv_of_eventually_eq_mk (hF : MDifferentiableAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    (mfderiv I 𝓘(𝕜, Fin n → 𝕜) f x).ker =
      (𝕜 ∙ F x).comap (mfderiv I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x).toLinearMap := by
  rw [mfderiv_eq_mfderivMk_comp hF hf, ← ker_mfderivMk hf.self_of_nhds.1]
  exact LinearMap.ker_comp _ _

/-- *A map given in homogeneous coordinates is a submersion at {lean}`x`* exactly when the range of
the derivative of its homogeneous coordinates {lean}`F` and the line $`\mathbb{k} \, F(x)` together
span $`\mathbb{k}^{n+1}`. -/
theorem surjective_mfderiv_iff_of_eventually_eq_mk
    (hF : MDifferentiableAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    Surjective (mfderiv I 𝓘(𝕜, Fin n → 𝕜) f x) ↔
      (mfderiv I 𝓘(𝕜, Fin (n + 1) → 𝕜) F x).range ⊔ 𝕜 ∙ F x = ⊤ := by
  have hx := hf.self_of_nhds.1
  have hT := surjective_mfderivMk hx
  -- For the surjective `T = mfderivMk (F x)`, `T ∘ dF` is onto exactly when
  -- `map T (range dF) = ⊤`, that is when `range dF ⊔ ker T = ⊤`.
  have key (G : TangentSpace I x →ₗ[𝕜] Fin (n + 1) → 𝕜) :
      Surjective ((mfderivMk (F x)).toLinearMap ∘ₗ G) ↔ LinearMap.range G ⊔ 𝕜 ∙ F x = ⊤ := by
    rw [← ker_mfderivMk hx, ← LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 hT),
      ← LinearMap.range_comp, LinearMap.range_eq_top]
  rw [mfderiv_eq_mfderivMk_comp hF hf]
  exact key _

end HomogeneousCoordinates

section Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : ℙ 𝕜 (Fin (n + 1) → 𝕜) → E} {F : (Fin (n + 1) → 𝕜) → E}

/-- *The derivative of a function given in homogeneous coordinates.* If $`g([w]) = F(w)` for all
$`w \ne 0` near $`v \ne 0`, with {lean}`g` differentiable at $`[v]` and {lean}`F` differentiable at
{lean}`v`, then the derivative of {lean}`g` at $`[v]`, applied to the derivative
{lean}`Projectivization.mfderivMk v w` of the projection along {lean}`w`, is the derivative of
{lean}`F` at {lean}`v` along {lean}`w`. -/
theorem mfderiv_mfderivMk_of_eventually_eq {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0)
    (hgv : MDifferentiableAt 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) g (mk 𝕜 v hv))
    (hFv : DifferentiableAt 𝕜 F v)
    (hg : ∀ᶠ w in 𝓝 v, ∀ hw : w ≠ 0, g (mk 𝕜 w hw) = F w) (w : Fin (n + 1) → 𝕜) :
    mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) g (mk 𝕜 v hv) (mfderivMk v w) = fderiv 𝕜 F v w := by
  classical
  -- The projection `w ↦ [w]`, with some value at `0`, has derivative `mfderivMk v` at `v`.
  obtain ⟨m, hm, hmv, hmy⟩ : ∃ m : (Fin (n + 1) → 𝕜) → ℙ 𝕜 (Fin (n + 1) → 𝕜),
      HasMFDerivAt 𝓘(𝕜, Fin (n + 1) → 𝕜) 𝓘(𝕜, Fin n → 𝕜) m v (mfderivMk v) ∧
        m v = mk 𝕜 v hv ∧ ∀ y (hy : y ≠ 0), m y = mk 𝕜 y hy :=
    ⟨_, hasMFDerivAt_mk hv, by simp [hv], fun y hy ↦ by simp [hy]⟩
  have hg' : HasMFDerivAt 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) g (m v)
      (mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) g (mk 𝕜 v hv)) :=
    hmv ▸ hgv.hasMFDerivAt
  -- Near `v`, the composite of `g` with the projection is `F`.
  have h := (hg'.comp v hm).congr_of_eventuallyEq (f₁ := F) ?_
  · -- Evaluate both derivatives at `w`, as in `ContinuousLinearMap.comp_apply` (which holds by
    -- `rfl`); it cannot be rewritten with, since the composite goes through the tangent space at
    -- `m v`, whose module structure is that of the model space only definitionally.
    exact DFunLike.congr_fun (h.mfderiv.symm.trans
      (hasMFDerivAt_iff_hasFDerivAt.2 hFv.hasFDerivAt).mfderiv) w
  filter_upwards [hg, isOpen_ne.mem_nhds hv] with y hy hy0
  rw [Function.comp_apply, hmy y hy0, hy hy0]

end Functions

/-! ### Maps read in a standard affine chart -/

section AffineChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {x : M} {i : Fin (n + 1)}

/-- *Reading a map in an affine chart preserves injectivity of its derivative.* If a map {lean}`f`
to projective space is differentiable at {lean}`x`, with {lean}`f x` in the standard affine open at
{lean}`i`, and its derivative at {lean}`x` is injective, then so is the derivative of its affine
coordinates {lean}`affineChart i ∘ f` at {lean}`x`. -/
theorem injective_mfderiv_affineChart_comp (hf : MDifferentiableAt I 𝓘(𝕜, Fin n → 𝕜) f x)
    (hx : f x ∈ affineOpen i) (hinj : Injective (mfderiv I 𝓘(𝕜, Fin n → 𝕜) f x)) :
    Injective (mfderiv I 𝓘(𝕜, Fin n → 𝕜) (affineChart i ∘ f) x) := by
  have hc : MDifferentiableAt 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (affineChart i) (f x) :=
    ((contMDiffOn_affineChart i 1).contMDiffAt ((isOpen_affineOpen i).mem_nhds hx))
      |>.mdifferentiableAt one_ne_zero
  -- Near `x`, `f` lands in the affine open, where it is the inverse chart after its coordinates.
  have heq : f =ᶠ[𝓝 x] (affineChart i).symm ∘ (affineChart i ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((isOpen_affineOpen i).mem_nhds hx)]
      with y hy
    exact ((affineChart i).left_inv (by rwa [affineChart_source])).symm
  rw [heq.mfderiv_eq] at hinj
  exact TauCeti.injective_mfderiv_of_injective_mfderiv_comp
    ((contMDiff_affineChart_symm i 1 _).mdifferentiableAt one_ne_zero) (hc.comp x hf) hinj

end AffineChart

end Projectivization
