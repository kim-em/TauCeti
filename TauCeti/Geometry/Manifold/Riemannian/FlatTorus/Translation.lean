/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations of the flat torus

The flat torus $`\mathbb{R}^n / \mathbb{Z}^n` ({forward_lean}`TauCeti.FlatTorus n`) is a quotient of
the additive group $`\mathbb{R}^n`, so every vector $`v \in \mathbb{R}^n` acts on it by the
translation $`\tau_v : [x] \mapsto [v + x]` ({forward}`TauCeti.FlatTorus.translate`). This file
shows that the translations are symmetries of the whole structure of the flat torus, and that they
act trivially on its de Rham cohomology.

* *Smoothness.* $`\tau_v` is addition of the class of $`v` in the additive Lie group
  $`\mathbb{R}^n / \mathbb{Z}^n` ({name}`Submodule.instLieAddGroupOrbitRelQuotient`), so it is
  smooth ({forward}`TauCeti.FlatTorus.contMDiff_translate`), and so is
  $`(p, t) \mapsto \tau_{t v} p` on $`\mathbb{R}^n / \mathbb{Z}^n \times [0, 1]`
  ({forward}`TauCeti.FlatTorus.contMDiff_translate_smul`).
* *Isometry.* In the charts of the torus, in which the projection
  $`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n` has derivative the identity, $`\tau_v` is
  read along $`\pi` as the translation $`x \mapsto v + x` of $`\mathbb{R}^n`, so its differential is
  the identity of $`\mathbb{R}^n` at every point ({forward}`TauCeti.FlatTorus.mfderiv_translate`).
  Hence $`\tau_v` preserves the flat metric
  ({forward}`TauCeti.FlatTorus.isLocalRiemannianIsometry_translate`) and the standard orientation
  ({forward}`TauCeti.FlatTorus.isOrientationPreservingAt_translate`).
* *Cohomology.* The translations $`\tau_{t v}`, $`t \in [0, 1]`, form a smooth homotopy from the
  identity to $`\tau_v`, so pullback along $`\tau_v` is the identity of
  $`H^k_{dR}(\mathbb{R}^n / \mathbb{Z}^n)`
  ({forward}`TauCeti.FlatTorus.deRhamCohomology_map_translate`).

These are the inputs of the computation of the harmonic forms of the flat torus, in
{module -checked}`TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus`: the pullback of a harmonic
form along $`\tau_v` is harmonic and has the same de Rham class, so it is the form itself.

## Main definitions

* {forward_lean}`TauCeti.FlatTorus.translate v`: the translation $`[x] \mapsto [v + x]` of the flat
  torus.

## Main results

* {forward}`TauCeti.FlatTorus.translate_mk`: $`\tau_v(\pi(x)) = \pi(v + x)`.
* {forward}`TauCeti.FlatTorus.mfderiv_translate`: the differential of a translation is the identity.
* {forward}`TauCeti.FlatTorus.mpullback_translate_apply`: the pullback of a form along $`\tau_v`
  takes at $`p` the value of the form at $`\tau_v p`.
* {forward}`TauCeti.FlatTorus.isLocalRiemannianIsometry_translate`,
  {forward}`TauCeti.FlatTorus.isOrientationPreservingAt_translate`: translations are
  orientation-preserving isometries.
* {forward}`TauCeti.FlatTorus.deRhamCohomology_map_translate`: translations act trivially on de Rham
  cohomology.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (flat tori and their isometries).
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Springer GTM 82, 1982,
  Corollary 4.1.2 (homotopy invariance of de Rham cohomology).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The flat torus as the orbit space, carrying the additive Lie group structure of `ℝⁿ / ℤⁿ`. -/
local notation "𝕋" n => AddAction.orbitRel.Quotient (FlatTorus.lattice n) (ℝ^n)

/-- The translation $`\tau_v : [x] \mapsto [v + x]` of the flat torus $`\mathbb{R}^n / \mathbb{Z}^n`
by a vector $`v \in \mathbb{R}^n`: the addition of the class of {lean}`v` in the additive group
$`\mathbb{R}^n / \mathbb{Z}^n`. -/
def translate (v : ℝ^n) (p : FlatTorus n) : FlatTorus n :=
  -- `FlatTorus n` is a copy of the orbit space; the addition is that of the orbit space.
  ((· + ·) : (𝕋 n) → (𝕋 n) → 𝕋 n) (mk v) p

/-- The translation $`\tau_v` sends the class of {lean}`x` to the class of $`v + x`. -/
@[simp]
theorem translate_mk (v x : ℝ^n) : translate v (mk x) = mk (v + x) := by
  rw [translate, mk_def, mk_def, mk_def]
  exact ((lattice n).orbitRelQuotient_mk_add v x).symm

/-- Read along the projection $`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n`, the translation
$`\tau_v` of the torus is the translation $`x \mapsto v + x` of $`\mathbb{R}^n`. -/
theorem translate_comp_mk (v : ℝ^n) : translate v ∘ mk = mk ∘ (v + ·) :=
  funext fun x ↦ translate_mk v x

/-- The translation by $`0` is the identity. -/
@[simp]
theorem translate_zero_apply (p : FlatTorus n) : translate 0 p = p := by
  obtain ⟨x, rfl⟩ := mk_surjective p
  rw [translate_mk, zero_add]

/-- The translations $`\tau_{t v}` depend smoothly on the point of the torus and on $`t \in [0, 1]`.
-/
theorem contMDiff_translate_smul (v : ℝ^n) :
    ContMDiff (𝓘(ℝ, ℝ^n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ^n) ∞
      (fun q : FlatTorus n × Icc (0 : ℝ) 1 ↦ translate ((q.2 : ℝ) • v) q.1) := by
  -- `τ_{t v} p` is the sum of `π (t v)` and `p` in the additive Lie group `ℝⁿ / ℤⁿ`, of which
  -- `FlatTorus n` is a copy with the same charts.
  have h₁ : ContMDiff (𝓘(ℝ, ℝ^n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ^n) ∞
      (fun q : FlatTorus n × Icc (0 : ℝ) 1 ↦ (show 𝕋 n from mk ((q.2 : ℝ) • v))) :=
    contMDiff_mk.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul contMDiff_const)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ^n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ^n) ∞
      (fun q : FlatTorus n × Icc (0 : ℝ) 1 ↦ (show 𝕋 n from q.1)) :=
    contMDiff_fst
  exact h₁.add h₂

/-- A translation of the flat torus is smooth. -/
theorem contMDiff_translate (v : ℝ^n) : ContMDiff 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) ∞ (translate v) := by
  -- `τ_v` is addition of `π v` in the additive Lie group `ℝⁿ / ℤⁿ`, of which `FlatTorus n` is a
  -- copy with the same charts.
  have h : ContMDiff 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) ∞ (fun p : 𝕋 n ↦ (show 𝕋 n from mk v) + p) :=
    contMDiff_const.add contMDiff_id
  exact h

/-- *The differential of a translation of the flat torus is the identity of $`\mathbb{R}^n`*, the
tangent spaces of the torus being read in its charts. -/
@[simp]
theorem mfderiv_translate (v : ℝ^n) (p : FlatTorus n) :
    mfderiv 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (translate v) p = ContinuousLinearMap.id ℝ (ℝ^n) := by
  obtain ⟨x, rfl⟩ := mk_surjective p
  have ht : MDifferentiable 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (translate v) :=
    (contMDiff_translate v).mdifferentiable (by simp)
  have hm : MDifferentiable 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (mk : (ℝ^n) → FlatTorus n) :=
    (contMDiff_mk (k := 1)).mdifferentiable one_ne_zero
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (v + · : (ℝ^n) → ℝ^n) x
      (ContinuousLinearMap.id ℝ (ℝ^n)) :=
    ((hasFDerivAt_id x).const_add v).hasMFDerivAt
  -- Differentiate `τ_v ∘ π = π ∘ (v + ·)` at `x`; `π` has derivative the identity.
  have h : mfderiv 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (translate v ∘ mk) x =
      mfderiv 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (mk ∘ (v + ·)) x := by
    rw [translate_comp_mk]
  rw [mfderiv_comp x (ht _) (hm _), mfderiv_comp x (hm _) ha.mdifferentiableAt, ha.mfderiv,
    mfderiv_mk, mfderiv_mk] at h
  ext w : 1
  exact congrArg (fun L : (ℝ^n) →L[ℝ] ℝ^n ↦ L w) h

/-- Since a translation $`\tau_v` of the flat torus has derivative the identity, the pullback of a
form {lean}`φ` along $`\tau_v` takes at {lean}`p` the value of {lean}`φ` at $`\tau_v p`. -/
theorem mpullback_translate_apply (v : ℝ^n) (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k)
    (p : FlatTorus n) (w : Fin k → TangentSpace 𝓘(ℝ, ℝ^n) p) :
    (SmoothForm.mpullback (translate v) (contMDiff_translate v) φ).val p w =
      φ.val (translate v p) w := by
  rw [SmoothForm.mpullback_apply]
  -- `τ_v` has derivative the identity of `ℝⁿ`, the tangent spaces of the torus being `ℝⁿ`.
  exact congrArg (φ.val (translate v p)) (funext fun i ↦ by rw [mfderiv_translate]; rfl)

/-- *The translations of the flat torus are isometries* of the flat metric. -/
theorem isLocalRiemannianIsometry_translate (v : ℝ^n) :
    IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) (translate v) where
  contMDiff := contMDiff_translate v
  isInvertible_mfderiv p := by
    rw [mfderiv_translate, ← ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.isInvertible_equiv
  inner_mfderiv p w w' := by
    obtain ⟨x, rfl⟩ := mk_surjective p
    -- At every point the flat metric is the Euclidean inner product.
    have h := inner_mfderiv_mk (v + x) w w'
    rw [mfderiv_mk, ← translate_mk] at h
    have h' := inner_mfderiv_mk x w w'
    rw [mfderiv_mk] at h'
    rw [mfderiv_translate]
    exact h.trans h'.symm

/-- *The translations of the flat torus preserve its standard orientation.* -/
theorem isOrientationPreservingAt_translate (v : ℝ^n) (p : FlatTorus n) :
    (orientation n).IsOrientationPreservingAt (orientation n) (translate v) p := by
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ p
    (ContinuousLinearEquiv.refl ℝ (ℝ^n)) (mfderiv_translate v p).symm).mpr ?_
  rw [orientationAt_orientation, orientationAt_orientation]
  exact DFunLike.congr_fun (_root_.Orientation.map_refl (Fin n)) _

/-- *The translations of the flat torus act trivially on de Rham cohomology*: $`\tau_v` is smoothly
homotopic to the identity through the translations $`\tau_{t v}`, $`t \in [0, 1]`. -/
@[simp]
theorem deRhamCohomology_map_translate (v : ℝ^n) (k : ℕ) :
    deRhamCohomology.map (translate v) (contMDiff_translate v) k = LinearMap.id := by
  rw [← deRhamCohomology.map_id (I := 𝓘(ℝ, ℝ^n)) (M := FlatTorus n) k]
  exact (deRhamCohomology.map_eq_of_homotopy contMDiff_id (contMDiff_translate v)
    (contMDiff_translate_smul v) (fun p ↦ by simp) (fun p ↦ by simp) k).symm

end FlatTorus

end TauCeti
