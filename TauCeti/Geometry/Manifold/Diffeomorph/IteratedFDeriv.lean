/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating jets by the differential of a diffeomorphism

Let $`\psi : M \to N` be a $`C^n` diffeomorphism with $`n \ne 0`, between manifolds modelled on $`E`
and $`E'`, and let $`A_{q, x}` and $`A'_{q, y}` be families of endomorphisms of the tangent spaces
of $`M` and $`N`, indexed by a normed space $`F`. An intertwining relation
$`d\psi_x \circ B = B' \circ d\psi_x` says that $`B'` is $`B` conjugated by the invertible
differential $`d\psi_x`, a continuous linear equivalence from $`E \to_{L[\Bbbk]} E` to
$`E' \to_{L[\Bbbk]} E'`
({forward}`Diffeomorph.eq_arrowCongr_of_mfderiv`). Since iterated derivatives commute with
translations of the variable and with continuous linear equivalences, if $`\psi` conjugates
$`A_{q', x}` to the translate $`A'_{q' + c, \psi x}` for all $`q'` near $`q`, it conjugates the jets
of every order at $`q` in the same way, without any smoothness of the families
({forward}`Diffeomorph.mfderiv_iteratedFDeriv_apply_of_eventually`).

## Main results

* {forward}`Diffeomorph.arrowCongr_mfderivToContinuousLinearEquiv_apply`: conjugation by $`d\psi_x`,
  evaluated on the image of $`d\psi_x`.
* {forward}`Diffeomorph.eq_arrowCongr_of_mfderiv`: intertwining by $`d\psi_x` is conjugation by
  $`d\psi_x`.
* {forward}`Diffeomorph.mfderiv_iteratedFDeriv_apply_of_eventually`: conjugation of a family by
  $`d\psi_x` near a point passes to its jets of every order.
-/

public section

open Filter
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- Conjugation by $`d\psi_x`, evaluated on the image of $`d\psi_x`. -/
theorem arrowCongr_mfderivToContinuousLinearEquiv_apply (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (T : E →L[𝕜] E) (v : TangentSpace I x) :
    (ψ.mfderivToContinuousLinearEquiv hn x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv hn x) T (mfderiv I J ψ x v) =
      mfderiv I J ψ x (T v) := by
  have hL := ψ.mfderivToContinuousLinearEquiv_apply hn x
  refine (ContinuousLinearEquiv.arrowCongr_apply _ _ _ _).trans ?_
  rw [← hL v, ContinuousLinearEquiv.symm_apply_apply]
  exact hL (T v)

/-- If $`d\psi_x \circ B = B' \circ d\psi_x`, then {lean}`B'` is {lean}`B` conjugated by $`d\psi_x`.
-/
theorem eq_arrowCongr_of_mfderiv (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {x : M} {B : E →L[𝕜] E}
    {B' : E' →L[𝕜] E'}
    (h : ∀ v : TangentSpace I x, mfderiv I J ψ x (B v) = B' (mfderiv I J ψ x v)) :
    B' = (ψ.mfderivToContinuousLinearEquiv hn x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv hn x) B := by
  ext w
  obtain ⟨v, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv hn x).surjective w
  rw [mfderivToContinuousLinearEquiv_apply]
  exact ((arrowCongr_mfderivToContinuousLinearEquiv_apply ψ hn x B v).trans (h v)).symm

/-- *Conjugating jets by a diffeomorphism.* Let $`A_{q, x}` and $`A'_{q, y}` be families of
endomorphisms of the tangent spaces of {lean}`M` and {lean}`N`, indexed by a normed space. If a
$`C^n` diffeomorphism $`\psi : M \to N` with $`n \ne 0` satisfies
$`d\psi_x \circ A_{q', x} = A'_{q' + c, \psi(x)} \circ d\psi_x` for all $`q'` near {lean}`q`, their
jets of every order {lean}`k` satisfy
$`d\psi_x \circ D^k A_{\cdot, x}(q)(m) = D^k A'_{\cdot, \psi(x)}(q + c)(m) \circ d\psi_x`. -/
theorem mfderiv_iteratedFDeriv_apply_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {A : F → M → E →L[𝕜] E}
    {A' : F → N → E' →L[𝕜] E'} {q c : F} {x : M}
    (h : ∀ᶠ q' in 𝓝 q, ∀ v : TangentSpace I x,
      mfderiv I J ψ x (A q' x v) = A' (q' + c) (ψ x) (mfderiv I J ψ x v))
    (k : ℕ) (m : Fin k → F) (v : TangentSpace I x) :
    mfderiv I J ψ x (iteratedFDeriv 𝕜 k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv 𝕜 k (fun q' ↦ A' q' (ψ x)) (q + c) m (mfderiv I J ψ x v) := by
  rw [ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _ (f := fun q' ↦ A q' x)
    (g := fun q' ↦ A' q' (ψ x)) (h.mono fun q' hq' ↦ eq_arrowCongr_of_mfderiv ψ hn hq') k]
  exact (arrowCongr_mfderivToContinuousLinearEquiv_apply ψ hn x _ v).symm

end Diffeomorph
