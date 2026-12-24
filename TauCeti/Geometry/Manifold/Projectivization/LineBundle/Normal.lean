/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Equiv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import TauCeti.LinearAlgebra.FiniteDimensional.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal bundle of a line in projective space is $`\mathcal{O}(1)^m`

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, let
$`\mathcal{l} : \mathbb{P}^1 \to \mathbb{P}^{m+1}` be the coordinate line
$`[v_0 : v_1] \mapsto [v_0 : v_1 : 0 : \cdots : 0]` ({name}`Projectivization.coordLine`), an
analytic embedding ({forward}`Projectivization.coordLineSmoothEmbedding`). This file proves that its
intrinsic normal bundle $`\mathcal{l}^* T\mathbb{P}^{m+1} / T\mathbb{P}^1` is the split bundle
$`\mathcal{O}(1)^m` on $`\mathbb{P}^1`
({forward}`Projectivization.coordLineNormalBundleDiffeomorph`), as analytic vector bundles. In
particular the normal bundle of the line $`\{x_2 = 0\}` of $`\mathbb{P}^2` is $`\mathcal{O}(1)`
({forward}`Projectivization.coordLineOneNormalBundleDiffeomorph`). Every line of $`\mathbb{P}^{m+1}`
is the image of the coordinate line under a projective linear transformation, so its normal bundle
is $`\mathcal{O}(1)^m` as well
({forward}`Projectivization.exists_normalBundleDiffeomorph_twistSumCore_of_map`). For
$`\mathbb{k} = \mathbb{C}` these are biholomorphisms of holomorphic vector bundles.

*The normal coordinates.* The tangent bundle of $`\mathbb{P}^{m+1}` along the line is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` ({name}`Projectivization.coordLineTangentDiffeomorph`): in
the standard affine chart $`a \in \{0, 1\}` of $`\mathbb{P}^{m+1}`, the summand $`\mathcal{O}(2)` is
the coordinate along the line and the summands $`\mathcal{O}(1)` are the coordinates
$`v_{l+2} / v_a` normal to it. These normal coordinates vanish on the line
({name}`Projectivization.affineChart_castLE_coordLine`), so the projection
{forward}`Projectivization.coordLineNormalMap` of $`\mathcal{l}^* T\mathbb{P}^{m+1}` onto the
summands $`\mathcal{O}(1)^m` kills the tangent vectors of the line
({forward}`Projectivization.coordLineNormalMap_mfderiv_coordLine`). It is onto, and a dimension
count shows that its kernel is exactly the tangent space of the line
({forward}`Projectivization.coordLineNormalMap_eq_zero_iff`). Hence it descends to fibrewise
isomorphisms {forward}`Projectivization.coordLineNormalEquiv` from the normal spaces, which form an
isomorphism of analytic vector bundles
({name}`TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfKer`).

In the transverse charts $`a = 0, 1` of $`\mathbb{P}^2`, with normal coordinates $`u_0 = x_2 / x_0`
and $`u_1 = x_2 / x_1`, the normal components transform by $`du_0 = t du_1` along the line, for the
affine coordinate $`t = x_1 / x_0` of the line: the transition of $`\mathcal{O}(1)`.

## Main declarations

* {forward}`Projectivization.coordLineSmoothEmbedding`: the coordinate line as an analytic
  embedding.
* {forward}`Projectivization.coordLineNormalMap`: the projection of
  $`\mathcal{l}^* T\mathbb{P}^{m+1}` onto its summands $`\mathcal{O}(1)^m`.
* {forward}`Projectivization.coordLineNormalMap_eq_zero_iff`: its kernel is the tangent space of the
  line.
* {forward}`Projectivization.coordLineNormalEquiv`: the normal spaces of the line are the fibres of
  $`\mathcal{O}(1)^m`.
* {forward}`Projectivization.coordLineNormalBundleDiffeomorph`: the normal bundle of the coordinate
  line of $`\mathbb{P}^{m+1}` is $`\mathcal{O}(1)^m`.
* {forward}`Projectivization.coordLineOneNormalBundleDiffeomorph`: the normal bundle of the
  coordinate line of $`\mathbb{P}^2` is $`\mathcal{O}(1)`.
* {forward}`Projectivization.exists_normalBundleDiffeomorph_twistSumCore_of_map`: the normal bundle
  of every line of $`\mathbb{P}^{m+1}` is $`\mathcal{O}(1)^m`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 1, §1
  (the normal bundle of a hypersurface and the adjunction formula).
-/

public noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### The coordinate line as an embedding -/

variable (𝕜 m) in
/-- The coordinate line $`[v_0 : v_1] \mapsto [v_0 : v_1 : 0 : \cdots : 0]` of $`\mathbb{P}^{m+1}`,
as a bundled analytic embedding. -/
def coordLineSmoothEmbedding :
    TauCeti.SmoothEmbedding 𝓘(𝕜, Fin 1 → 𝕜) 𝓘(𝕜, Fin (m + 1) → 𝕜) ω (ℙ 𝕜 (Fin 2 → 𝕜))
      (ℙ 𝕜 (Fin (m + 2) → 𝕜)) where
  toContMDiffMap := coordLineContMDiffMap
  isSmoothEmbedding_toFun := by
    rw [coe_coordLineContMDiffMap]
    exact isSmoothEmbedding_coordLine m le_top

/-- The bundled coordinate line is the coordinate line. -/
@[simp]
theorem coe_coordLineSmoothEmbedding : ⇑(coordLineSmoothEmbedding 𝕜 m) = coordLine m :=
  coe_coordLineContMDiffMap

/-! ### The normal coordinates -/

/-- *The normal coordinates along the line.* At $`x \in \mathbb{P}^1`, the projection of a tangent
vector of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` onto the summands $`\mathcal{O}(1)^m` of
$`\mathcal{l}^* T\mathbb{P}^{m+1} \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^m`: its coordinates in
the frame of the preferred chart $`a` of {lean}`x` are the coordinates $`v_{l+2} / v_a`, normal to
the line, of the tangent vector in the chart $`a` of $`\mathbb{P}^{m+1}`. -/
def coordLineNormalMap (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x) →L[𝕜]
      (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber x :=
  -- The tangent space of `ℙᵐ⁺¹` at `ℓ x` is the fibre of `ℓ* Tℙᵐ⁺¹` at `x`, and the fibres of the
  -- split bundles are their model fibres, by definition.
  (ContinuousLinearMap.pi fun l : Fin m ↦
    ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin (m + 1) ↦ 𝕜) l.succ).comp
      (coordLineTangentEquiv x).toContinuousLinearMap

/-- The normal coordinates of a tangent vector are the components $`\mathcal{O}(1)^m` of its image
in $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`. -/
@[simp]
theorem coordLineNormalMap_apply (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) (l : Fin m) :
    coordLineNormalMap x v l = coordLineTangentEquiv x v l.succ :=
  (rfl)

/-- *The normal coordinates in a chart.* At {lean}`x`, with preferred chart $`a`, the normal
coordinate {lean}`l` of a tangent vector {lean}`v` of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` is its
coordinate $`l + 1` in the chart $`a` of $`\mathbb{P}^{m+1}`. -/
theorem coordLineNormalMap_apply_eq_tangentCoordChange (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) (l : Fin m) :
    coordLineNormalMap x v l =
      tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))
        (coordLine m x) v l.succ := by
  have h := congrArg (fun w : Fin (m + 1) → 𝕜 ↦ w l.succ) (coordLineTangentEquiv_apply x v)
  -- The sign of a frame is `1` on the normal coordinates.
  have hsign (a : Fin 2) (w : Fin (m + 1) → 𝕜) :
      (lineFrameSign (𝕜 := 𝕜) (m := m) a * w) l.succ = w l.succ := by
    rw [Pi.mul_apply, lineFrameSign_succ, one_mul]
  exact (coordLineNormalMap_apply x v l).trans (h.trans (hsign _ _))

/-- *The normal coordinates are onto.* -/
theorem coordLineNormalMap_surjective (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    Function.Surjective (coordLineNormalMap (𝕜 := 𝕜) (m := m) x) := by
  intro c
  -- The fibres of `𝒪(1)ᵐ` and `𝒪(2) ⊕ 𝒪(1)ᵐ` are their model fibres, by definition.
  let w : (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber x := Fin.cons (0 : 𝕜) fun l ↦ c l
  refine ⟨(coordLineTangentEquiv x).symm w, funext fun l ↦ ?_⟩
  exact (coordLineNormalMap_apply x _ l).trans ((congrArg (fun z : Fin (m + 1) → 𝕜 ↦ z l.succ)
    ((coordLineTangentEquiv x).apply_symm_apply w)).trans (Fin.cons_succ _ _ _))

/-- *The normal coordinates vanish on the tangent vectors of the line.* The image under the
differential of the coordinate line of a tangent vector of $`\mathbb{P}^1` has vanishing normal
coordinates. -/
theorem coordLineNormalMap_mfderiv_coordLine (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (u : TangentSpace 𝓘(𝕜, Fin 1 → 𝕜) x) :
    coordLineNormalMap x (mfderiv 𝓘(𝕜, Fin 1 → 𝕜) 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m) x u) =
      0 := by
  set a := (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x
  have hsrc := coordLine_mem_chartAt_coordLineCenter_source (m := m)
    (mem_affineOpen_twistSumCore_indexAt (𝕜 := 𝕜) (lineTwist m) x)
  obtain ⟨b, hab⟩ : ∃ b, a ≠ b := (exists_ne a).imp fun _ h ↦ h.symm
  funext l
  -- The normal coordinate `l` of the line in the chart `a` of `ℙᵐ⁺¹` is identically zero.
  have hzero : (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin (m + 1) ↦ 𝕜) l.succ) ∘
      (chartAt (Fin (m + 1) → 𝕜) (coordLineCenter (𝕜 := 𝕜) (m := m) a) ∘ coordLine m) =
        fun _ ↦ 0 := by
    funext y
    simp [chartAt_coordLineCenter, affineChart_castLE_coordLine hab]
  have hd := congrArg (fun f ↦ mfderiv 𝓘(𝕜, Fin 1 → 𝕜) 𝓘(𝕜) f x u) hzero
  simp only [mfderiv_const] at hd
  rw [mfderiv_comp_apply x (ContinuousLinearMap.mdifferentiableAt _)
      ((mdifferentiableAt_atlas (chart_mem_atlas _ _) hsrc).comp x
        ((contMDiff_coordLine m ω).mdifferentiableAt WithTop.top_ne_zero)),
    mfderiv_comp_apply x (mdifferentiableAt_atlas (chart_mem_atlas _ _) hsrc)
      ((contMDiff_coordLine m ω).mdifferentiableAt WithTop.top_ne_zero),
    ContinuousLinearMap.mfderiv_eq, mfderiv_chartAt_eq_tangentCoordChange hsrc] at hd
  simp only [ContinuousLinearMap.proj_apply, zero_apply] at hd
  -- The tangent vector lies in the tangent space at `coordLine m x`, which is the one at
  -- `coordLineSmoothEmbedding 𝕜 m x` only by definition, so the readings are chained by `trans`.
  exact (coordLineNormalMap_apply_eq_tangentCoordChange x _ l).trans hd

/-- The normal spaces of the coordinate line of $`\mathbb{P}^{m+1}` have dimension {lean}`m`, that
of the fibres of $`\mathcal{O}(1)^m`. -/
private theorem finrank_normalSpace_coordLineSmoothEmbedding (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    finrank 𝕜 ((coordLineSmoothEmbedding 𝕜 m).isImmersion.NormalSpace x WithTop.top_ne_zero) =
      finrank 𝕜 ((twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber x) := by
  rw [Manifold.IsImmersion.finrank_normalSpace]
  -- The tangent spaces and the fibres of `𝒪(1)ᵐ` are the model spaces, by definition.
  have h₁ : finrank 𝕜 (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) =
      m + 1 := Module.finrank_fin_fun 𝕜
  have h₂ : finrank 𝕜 (TangentSpace 𝓘(𝕜, Fin 1 → 𝕜) x) = 1 := Module.finrank_fin_fun 𝕜
  have h₃ : finrank 𝕜 ((twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber x) = m :=
    Module.finrank_fin_fun 𝕜
  omega

/-- *The normal coordinates vanish exactly on the tangent space of the line.* A tangent vector of
$`\mathbb{P}^{m+1}` at $`\mathcal{l} x` has vanishing normal coordinates exactly when it is tangent
to the coordinate line. -/
theorem coordLineNormalMap_eq_zero_iff (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) :
    coordLineNormalMap x v = 0 ↔
      v ∈ (coordLineSmoothEmbedding 𝕜 m).isImmersion.tangentRange x WithTop.top_ne_zero := by
  have hf := (coordLineSmoothEmbedding 𝕜 m).isImmersion
  -- The tangent spaces of `ℙᵐ⁺¹` are the model space, by definition.
  have : FiniteDimensional 𝕜
      (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) :=
    inferInstanceAs (FiniteDimensional 𝕜 (Fin (m + 1) → 𝕜))
  set g := (coordLineNormalMap (𝕜 := 𝕜) (m := m) x).toLinearMap
  -- The tangent range lies in the kernel of the normal coordinates.
  have hle : hf.tangentRange x WithTop.top_ne_zero ≤ LinearMap.ker g := by
    rintro _ ⟨u, rfl⟩
    have h := coordLineNormalMap_mfderiv_coordLine (m := m) x u
    rw [← coe_coordLineSmoothEmbedding] at h
    exact h
  -- Both have the dimension of `T_x ℙ¹`: the tangent range is its image, and the normal
  -- coordinates are onto `𝕜ᵐ`, of the dimension of the normal space.
  have hT : finrank 𝕜 (hf.tangentRange x WithTop.top_ne_zero) =
      finrank 𝕜 (TangentSpace 𝓘(𝕜, Fin 1 → 𝕜) x) := by
    rw [Manifold.IsImmersion.tangentRange_def,
      LinearMap.finrank_range_of_inj (hf.mfderiv_injective WithTop.top_ne_zero x)]
  have hN := hf.finrank_normalSpace_add_finrank x WithTop.top_ne_zero
  rw [finrank_normalSpace_coordLineSmoothEmbedding] at hN
  have hK := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 (coordLineNormalMap_surjective x), finrank_top] at hK
  rw [Submodule.eq_of_le_of_finrank_eq hle (by omega)]
  exact LinearMap.mem_ker.symm

/-- *The normal coordinates are analytic.* The map of total spaces from
$`\mathcal{l}^* T\mathbb{P}^{m+1}` to $`\mathcal{O}(1)^m` given by the normal coordinates
{name}`Projectivization.coordLineNormalMap` is analytic. -/
theorem contMDiff_coordLineNormalMap :
    ContMDiff (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜))
      (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin m → 𝕜)) ω
      (fun q : TotalSpace (Fin (m + 1) → 𝕜)
          ((coordLineSmoothEmbedding 𝕜 m : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
            (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))) ↦
        TotalSpace.mk' (Fin m → 𝕜)
          (E := (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber) q.proj
          (coordLineNormalMap q.proj q.snd)) :=
  -- The pullback along the bundled embedding is `ℓ* Tℙᵐ⁺¹`, by definition, and the normal
  -- coordinates keep the summands `𝒪(1)ᵐ` of `𝒪(2) ⊕ 𝒪(1)ᵐ`.
  (contMDiff_twistSumCore_comp (lineTwist m) Fin.succ (funext fun l ↦ lineTwist_succ l)).comp
    contMDiff_coordLineTangentEquiv

/-! ### The normal bundle -/

/-- *The normal spaces of the coordinate line are the fibres of $`\mathcal{O}(1)^m`.* At
$`x \in \mathbb{P}^1`, the normal class of a tangent vector of $`\mathbb{P}^{m+1}` at
$`\mathcal{l} x` corresponds to its normal coordinates
({forward}`Projectivization.coordLineNormalEquiv_normalClass`). -/
def coordLineNormalEquiv (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    (coordLineSmoothEmbedding 𝕜 m).isImmersion.NormalSpace x WithTop.top_ne_zero ≃L[𝕜]
      (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber x :=
  (coordLineSmoothEmbedding 𝕜 m).isImmersion.normalSpaceEquivOfKer x WithTop.top_ne_zero
    (coordLineNormalMap x) (coordLineNormalMap_eq_zero_iff x)
    (finrank_normalSpace_coordLineSmoothEmbedding x)

/-- The normal class of a tangent vector of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` corresponds to
its normal coordinates. -/
@[simp]
theorem coordLineNormalEquiv_normalClass (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) :
    coordLineNormalEquiv x
        ((coordLineSmoothEmbedding 𝕜 m).isImmersion.normalClass x WithTop.top_ne_zero v) =
      coordLineNormalMap x v :=
  Manifold.IsImmersion.normalSpaceEquivOfKer_normalClass ..

/-- The inverse of {name}`Projectivization.coordLineNormalEquiv` takes the normal coordinates of a
tangent vector of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` to its normal class. -/
@[simp]
theorem coordLineNormalEquiv_symm_apply (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineSmoothEmbedding 𝕜 m x)) :
    (coordLineNormalEquiv x).symm (coordLineNormalMap x v) =
      (coordLineSmoothEmbedding 𝕜 m).isImmersion.normalClass x WithTop.top_ne_zero v :=
  Manifold.IsImmersion.normalSpaceEquivOfKer_symm_apply ..

variable (𝕜 m) in
/-- *The normal bundle of the coordinate line of $`\mathbb{P}^{m+1}` is $`\mathcal{O}(1)^m`.* The
fibrewise isomorphisms {name}`Projectivization.coordLineNormalEquiv` form a $`C^r` diffeomorphism,
for every {lean}`r` and hence analytic at $`r = \omega`, from the total space of the intrinsic
normal bundle $`\mathcal{l}^* T\mathbb{P}^{m+1} / T\mathbb{P}^1` of the coordinate line
$`\mathcal{l}`, with its normal-bundle charts, to the total space of the split bundle
$`\mathcal{O}(1)^m`, over the identity of $`\mathbb{P}^1`. For $`\mathbb{k} = \mathbb{C}` it is a
biholomorphism of holomorphic vector bundles. -/
def coordLineNormalBundleDiffeomorph (r : ℕ∞ω) :
    letI := (coordLineSmoothEmbedding 𝕜 m).normalSpaceFiberBundle (P := Fin m → 𝕜)
      WithTop.top_ne_zero (by simp)
    TotalSpace (Fin m → 𝕜) (fun x ↦ (coordLineSmoothEmbedding 𝕜 m).isImmersion.NormalSpace x
        WithTop.top_ne_zero) ≃ₘ^r⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin m → 𝕜),
        𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin m → 𝕜)⟯
      TotalSpace (Fin m → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber :=
  (coordLineSmoothEmbedding 𝕜 m).normalBundleDiffeomorphOfKer WithTop.top_ne_zero le_top (by simp)
    coordLineNormalMap coordLineNormalMap_eq_zero_iff finrank_normalSpace_coordLineSmoothEmbedding
    (contMDiff_coordLineNormalMap.of_le le_top)

/-- The isomorphism of the normal bundle with $`\mathcal{O}(1)^m` applies
{name}`Projectivization.coordLineNormalEquiv` on each fibre. -/
@[simp]
theorem coordLineNormalBundleDiffeomorph_apply (r : ℕ∞ω)
    (p : TotalSpace (Fin m → 𝕜) (fun x ↦ (coordLineSmoothEmbedding 𝕜 m).isImmersion.NormalSpace x
      WithTop.top_ne_zero)) :
    letI := (coordLineSmoothEmbedding 𝕜 m).normalSpaceFiberBundle (P := Fin m → 𝕜)
      WithTop.top_ne_zero (by simp)
    coordLineNormalBundleDiffeomorph 𝕜 m r p = ⟨p.proj, coordLineNormalEquiv p.proj p.snd⟩ :=
  TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfKer_apply ..

/-- The inverse isomorphism of $`\mathcal{O}(1)^m` with the normal bundle applies the inverse of
{name}`Projectivization.coordLineNormalEquiv` on each fibre. -/
@[simp]
theorem coordLineNormalBundleDiffeomorph_symm_apply (r : ℕ∞ω)
    (q : TotalSpace (Fin m → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber) :
    letI := (coordLineSmoothEmbedding 𝕜 m).normalSpaceFiberBundle (P := Fin m → 𝕜)
      WithTop.top_ne_zero (by simp)
    (coordLineNormalBundleDiffeomorph 𝕜 m r).symm q =
      ⟨q.proj, (coordLineNormalEquiv q.proj).symm q.snd⟩ :=
  TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfKer_symm_apply ..

variable (𝕜) in
/-- *The normal bundle of a line in $`\mathbb{P}^2` is $`\mathcal{O}(1)`.* For the coordinate line
$`\mathcal{l} = \{x_2 = 0\}` of $`\mathbb{P}^2`, the normal coordinate gives a $`C^r`
diffeomorphism, for every {lean}`r` and hence analytic at $`r = \omega`, from the total space of the
intrinsic normal bundle $`\mathcal{l}^* T\mathbb{P}^2 / T\mathbb{P}^1` to that of $`\mathcal{O}(1)`,
over the identity of $`\mathbb{P}^1` and linear on each fibre
({forward}`coordLineOneNormalBundleDiffeomorph_apply`). For $`\mathbb{k} = \mathbb{C}` it is a
biholomorphism of holomorphic line bundles. -/
def coordLineOneNormalBundleDiffeomorph (r : ℕ∞ω) :
    letI := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
      WithTop.top_ne_zero (by simp)
    TotalSpace (Fin 1 → 𝕜) (fun x ↦ (coordLineSmoothEmbedding 𝕜 1).isImmersion.NormalSpace x
        WithTop.top_ne_zero) ≃ₘ^r⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin 1 → 𝕜),
        𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) 1).Fiber :=
  letI := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
    WithTop.top_ne_zero (by simp)
  (coordLineNormalBundleDiffeomorph 𝕜 1 r).trans (twistSumCoreUniqueDiffeomorph 𝕜 1 (Fin 1) 1 r)

/-- The isomorphism of the normal bundle of the line of $`\mathbb{P}^2` with $`\mathcal{O}(1)`
applies the only component of {name}`Projectivization.coordLineNormalEquiv` on each fibre. -/
@[simp]
theorem coordLineOneNormalBundleDiffeomorph_apply (r : ℕ∞ω)
    (p : TotalSpace (Fin 1 → 𝕜) (fun x ↦ (coordLineSmoothEmbedding 𝕜 1).isImmersion.NormalSpace x
      WithTop.top_ne_zero)) :
    letI := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
      WithTop.top_ne_zero (by simp)
    coordLineOneNormalBundleDiffeomorph 𝕜 r p = ⟨p.proj, coordLineNormalEquiv p.proj p.snd 0⟩ := by
  let := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
    WithTop.top_ne_zero (by simp)
  rw [coordLineOneNormalBundleDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    coordLineNormalBundleDiffeomorph_apply, twistSumCoreUniqueDiffeomorph_apply,
    Fin.default_eq_zero]

/-- The inverse isomorphism of $`\mathcal{O}(1)` with the normal bundle of the line of
$`\mathbb{P}^2` applies the inverse of {name}`Projectivization.coordLineNormalEquiv` to the constant
family on each fibre. -/
@[simp]
theorem coordLineOneNormalBundleDiffeomorph_symm_apply (r : ℕ∞ω)
    (q : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) 1).Fiber) :
    letI := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
      WithTop.top_ne_zero (by simp)
    (coordLineOneNormalBundleDiffeomorph 𝕜 r).symm q =
      ⟨q.proj, (coordLineNormalEquiv q.proj).symm fun _ ↦ q.snd⟩ := by
  let := (coordLineSmoothEmbedding 𝕜 1).normalSpaceFiberBundle (P := Fin 1 → 𝕜)
    WithTop.top_ne_zero (by simp)
  rw [coordLineOneNormalBundleDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, twistSumCoreUniqueDiffeomorph_symm_apply,
    coordLineNormalBundleDiffeomorph_symm_apply]

/-! ### Every line -/

/-- *The normal bundle of every line of $`\mathbb{P}^{m+1}` is $`\mathcal{O}(1)^m`.* Let {lean}`ℓ'`
be an analytic embedding $`\mathbb{P}^1 \to \mathbb{P}^{m+1}` sending $`[v]` to $`[f(v)]` for an
injective linear map $`f : \mathbb{k}^2 \to \mathbb{k}^{m+2}`, a line of $`\mathbb{P}^{m+1}`. Then
the intrinsic normal bundle $`\mathcal{l}'^* T\mathbb{P}^{m+1} / T\mathbb{P}^1` and
$`\mathcal{O}(1)^m` are isomorphic: there are linear isomorphisms $`e(x)` of their fibres which form
a $`C^r` diffeomorphism of total spaces, for every {lean}`r` and hence analytic at $`r = \omega`.
For $`\mathbb{k} = \mathbb{C}` it is a biholomorphism of holomorphic vector bundles. The line is the
image of the coordinate line under a projective linear transformation
({name}`TauCeti.exists_linearEquiv_comp_eq_of_injective`), whose differential identifies the two
normal bundles ({name}`TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfComp`). -/
theorem exists_normalBundleDiffeomorph_twistSumCore_of_map
    (f : (Fin 2 → 𝕜) →ₗ[𝕜] Fin (m + 2) → 𝕜) (hf : Function.Injective f)
    (ℓ' : TauCeti.SmoothEmbedding 𝓘(𝕜, Fin 1 → 𝕜) 𝓘(𝕜, Fin (m + 1) → 𝕜) ω (ℙ 𝕜 (Fin 2 → 𝕜))
      (ℙ 𝕜 (Fin (m + 2) → 𝕜)))
    (hℓ' : ∀ x, ℓ' x = map f hf x) (r : ℕ∞ω) :
    letI := ℓ'.normalSpaceFiberBundle (P := Fin m → 𝕜) WithTop.top_ne_zero (by simp)
    ∃ (e : ∀ x, ℓ'.isImmersion.NormalSpace x WithTop.top_ne_zero ≃L[𝕜]
        (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber x)
      (Ψ : TotalSpace (Fin m → 𝕜) (fun x ↦ ℓ'.isImmersion.NormalSpace x WithTop.top_ne_zero)
        ≃ₘ^r⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin m → 𝕜), 𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin m → 𝕜)⟯
        TotalSpace (Fin m → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) fun _ : Fin m ↦ (1 : ℤ)).Fiber),
      ∀ p, Ψ p = ⟨p.proj, e p.proj p.snd⟩ := by
  let := ℓ'.normalSpaceFiberBundle (P := Fin m → 𝕜) WithTop.top_ne_zero (by simp)
  let := (coordLineSmoothEmbedding 𝕜 m).normalSpaceFiberBundle (P := Fin m → 𝕜)
    WithTop.top_ne_zero (by simp)
  obtain ⟨A, hA⟩ :=
    TauCeti.exists_linearEquiv_comp_eq_of_injective (coordLineEmbedding_injective m) hf
  let Φ := mapDiffeomorph A ω
  -- The line is the image of the coordinate line under the projective transformation of `A`.
  have hℓA : Φ ∘ coordLineSmoothEmbedding 𝕜 m = ℓ' := funext fun x ↦ by
    induction x using Projectivization.ind with | h v hv => ?_
    rw [Function.comp_apply, hℓ', coe_coordLineSmoothEmbedding, coordLine_mk, coe_mapDiffeomorph,
      map_mk, map_mk]
    simp only [← hA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hΦ (x : ℙ 𝕜 (Fin 2 → 𝕜)) : (mfderiv 𝓘(𝕜, Fin (m + 1) → 𝕜) 𝓘(𝕜, Fin (m + 1) → 𝕜) Φ
      (coordLineSmoothEmbedding 𝕜 m x)).IsInvertible :=
    ⟨(Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv WithTop.top_ne_zero, rfl⟩
  -- The differential of the transformation identifies the normal bundles of the two lines.
  let Θ := (coordLineSmoothEmbedding 𝕜 m).normalBundleDiffeomorphOfComp (r := r)
    (P := Fin m → 𝕜) (P' := Fin m → 𝕜) ℓ' WithTop.top_ne_zero WithTop.top_ne_zero hΦ hℓA le_top
    le_top (by simp) (by simp) (Φ.contMDiff.of_le le_top)
  let e (x : ℙ 𝕜 (Fin 2 → 𝕜)) := (coordLineSmoothEmbedding 𝕜 m).normalSpaceEquivOfComp ℓ'
    WithTop.top_ne_zero WithTop.top_ne_zero hℓA x (hΦ x)
  refine ⟨fun x ↦ (e x).symm.trans (coordLineNormalEquiv x),
    Θ.symm.trans (coordLineNormalBundleDiffeomorph 𝕜 m r), fun p ↦ ?_⟩
  have hΘ : Θ.symm p = ⟨p.proj, (e p.proj).symm p.snd⟩ :=
    TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfComp_symm_apply (P := Fin m → 𝕜)
      (P' := Fin m → 𝕜) (p := p) ..
  rw [Diffeomorph.coe_trans, Function.comp_apply, hΘ, coordLineNormalBundleDiffeomorph_apply,
    ContinuousLinearEquiv.trans_apply]

end Projectivization
