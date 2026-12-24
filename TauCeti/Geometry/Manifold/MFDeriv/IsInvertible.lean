/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible manifold derivatives of composites

If $`f` has invertible manifold derivative at $`x` and $`g` has invertible manifold derivative at
$`f(x)`, then $`g \circ f` has invertible manifold derivative at $`x`. No differentiability
hypothesis is needed, since an invertible derivative forces differentiability
({name}`mdifferentiableAt_of_isInvertible_mfderiv`), and no finite-dimensionality or smoothness of
the manifolds is assumed. Precomposing with such an $`f` also preserves criticality: for a map $`g`
into a normed space which is differentiable at $`f(x)`, $`d(g \circ f)_x = 0` exactly when
$`dg_{f x} = 0`
({forward (full := TauCeti.mvfderiv_comp_eq_zero_iff_of_isInvertible)}`mvfderiv_comp_eq_zero_iff_of_isInvertible`).

If the target is modelled on a finite-dimensional space over a complete field and the source model
has the same {name}`Module.finrank`, a manifold derivative is invertible exactly when it is
injective
({forward (full := TauCeti.isInvertible_mfderiv_iff_injective)}`isInvertible_mfderiv_iff_injective`).
An infinite-dimensional model has {name}`Module.finrank` zero, so the rank equality alone does not
make the source model finite-dimensional; this follows instead from injectivity, since an injective
derivative embeds the source model into the target model. Conversely to the first statement, if the
middle manifold is modelled on a finite-dimensional space and the target model has the same
{name}`Module.finrank`, and a composite of differentiable maps has invertible manifold derivative,
then so do both factors
({forward (full := TauCeti.isInvertible_mfderiv_of_isInvertible_mfderiv_comp)}`isInvertible_mfderiv_of_isInvertible_mfderiv_comp`);
neither completeness of the field nor finite-dimensionality of the source or target model is assumed
(the target is a quotient of the middle space).

If the source is modelled on a finite-dimensional space over a complete field and the derivative
carries a tangent basis $`b` onto a basis $`b'`, then it is the continuous linear equivalence
mapping $`b` to $`b'`
({forward (full := TauCeti.exists_coe_eq_mfderiv_of_basis)}`exists_coe_eq_mfderiv_of_basis`), so it
is invertible
({forward (full := TauCeti.isInvertible_mfderiv_of_basis)}`isInvertible_mfderiv_of_basis`).

On a manifold without boundary, the inverse of an extended chart has invertible manifold derivative
at every point of the chart target
({forward (full := TauCeti.isInvertible_mfderiv_extChartAt_symm)}`isInvertible_mfderiv_extChartAt_symm`).

A nonzero scalar derivative gives an invertible manifold derivative on the normed field
({forward}`HasDerivAt.isInvertible_mfderiv`).
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace M'']
  [ChartedSpace H'' M'']

/-- A scalar map with nonzero derivative has invertible manifold derivative on a normed field. -/
theorem _root_.HasDerivAt.isInvertible_mfderiv {f : 𝕜 → 𝕜} {d x : 𝕜}
    (hf : HasDerivAt f d x) (hd : d ≠ 0) : (mfderiv 𝓘(𝕜) 𝓘(𝕜) f x).IsInvertible :=
  ⟨_, (hf.hasFDerivAt_equiv hd).hasMFDerivAt.mfderiv.symm⟩

/-- A composite of maps with invertible manifold derivatives at {lean}`x` and {lean}`f x` has
invertible manifold derivative at {lean}`x`. -/
theorem isInvertible_mfderiv_comp {f : M → M'} {g : M' → M''} {x : M}
    (hdg : (mfderiv I' I'' g (f x)).IsInvertible) (hdf : (mfderiv I I' f x).IsInvertible) :
    (mfderiv I I'' (g ∘ f) x).IsInvertible := by
  rw [mfderiv_comp x (mdifferentiableAt_of_isInvertible_mfderiv hdg)
    (mdifferentiableAt_of_isInvertible_mfderiv hdf)]
  exact hdg.comp hdf

/-- If {lean}`f` has invertible manifold derivative at {lean}`x` and {lean}`g` is a map into a
normed space which is differentiable at {lean}`f x`, then the derivative of $`g \circ f` vanishes at
{lean}`x` exactly when the derivative of {lean}`g` vanishes at {lean}`f x`. This is the manifold
version of
{name (scope := "TauCeti.Analysis.Calculus.FDeriv.Comp")}`TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible`.
-/
theorem mvfderiv_comp_eq_zero_iff_of_isInvertible {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : M → M'} {g : M' → F} {x : M}
    (hg : MDifferentiableAt I' 𝓘(𝕜, F) g (f x)) (hf : (mfderiv I I' f x).IsInvertible) :
    mvfderiv I (g ∘ f) x = 0 ↔ mvfderiv I' g (f x) = 0 := by
  rw [mvfderiv_comp x hg (mdifferentiableAt_of_isInvertible_mfderiv hf)]
  obtain ⟨e, he⟩ := hf
  rw [← he]
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ e

/-- If the target is modelled on a finite-dimensional space over a complete field and the source
model has the same {name}`Module.finrank`, a manifold derivative is invertible exactly when it is
injective; this is the manifold form of the operator criterion
{name}`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`. The source model need not be
assumed finite-dimensional: an infinite-dimensional model has {name}`Module.finrank` zero, and
finite-dimensionality of the source follows from injectivity, which embeds the source model into
the target model, not from the rank equality alone. -/
theorem isInvertible_mfderiv_iff_injective [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']
    {f : M → M'} {x : M} (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    (mfderiv I I' f x).IsInvertible ↔ Function.Injective (mfderiv I I' f x) :=
  have : FiniteDimensional 𝕜 (TangentSpace I' (f x)) := inferInstanceAs (FiniteDimensional 𝕜 E')
  ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim

/-- Between manifolds whose middle model is finite-dimensional and whose target model has the same
{name}`Module.finrank`, if a composite of differentiable maps has invertible manifold derivative,
then so do both factors. The source and target models need not be assumed finite-dimensional (the
target is a quotient of the middle space), and the field need not be complete. This specialises
{name}`ContinuousLinearMap.isInvertible_comp_iff_of_injective_left`: the rank equality makes the
surjective derivative of {lean}`g` injective. -/
theorem isInvertible_mfderiv_of_isInvertible_mfderiv_comp
    [FiniteDimensional 𝕜 E']
    {f : M → M'} {g : M' → M''} {x : M}
    (hdim : Module.finrank 𝕜 E' = Module.finrank 𝕜 E'')
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (h : (mfderiv I I'' (g ∘ f) x).IsInvertible) :
    (mfderiv I I' f x).IsInvertible ∧ (mfderiv I' I'' g (f x)).IsInvertible := by
  rw [mfderiv_comp x hg hf] at h
  set g' := mfderiv I' I'' g (f x)
  -- `g'` is surjective since the composite is bijective, hence injective between tangent spaces
  -- of the same finite dimension.
  have hsurj : Function.Surjective g' := .of_comp h.surjective
  have : FiniteDimensional 𝕜 (TangentSpace I'' (g (f x))) :=
    Module.Finite.of_surjective (g' : TangentSpace I' (f x) →ₗ[𝕜] TangentSpace I'' (g (f x))) hsurj
  have hdim' : Module.finrank 𝕜 (TangentSpace I' (f x)) =
      Module.finrank 𝕜 (TangentSpace I'' (g (f x))) := by
    rw [finrank_tangentSpace, finrank_tangentSpace, hdim]
  have hinj : Function.Injective g' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (g' : TangentSpace I' (f x) →ₗ[𝕜] TangentSpace I'' (g (f x)))) hdim').2 hsurj
  exact (ContinuousLinearMap.isInvertible_comp_iff_of_injective_left hinj).1 h

/-- If the source is modelled on a finite-dimensional space over a complete field and the derivative
at {lean}`x` carries a basis {lean}`b` of the tangent space at {lean}`x` to a basis {lean}`b'` of
the tangent space at {lean}`f x`, then the derivative is a continuous linear equivalence mapping
{lean}`b` to {lean}`b'`. -/
theorem exists_coe_eq_mfderiv_of_basis [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] {ι : Type*}
    {f : M → M'} {x : M} (b : Module.Basis ι 𝕜 (TangentSpace I x))
    (b' : Module.Basis ι 𝕜 (TangentSpace I' (f x))) (hbb' : ∀ i, mfderiv I I' f x (b i) = b' i) :
    ∃ e : TangentSpace I x ≃L[𝕜] TangentSpace I' (f x),
      (e : TangentSpace I x →L[𝕜] TangentSpace I' (f x)) = mfderiv I I' f x ∧
        b.map e.toLinearEquiv = b' := by
  refine ⟨(b.equiv b' (Equiv.refl ι)).toContinuousLinearEquiv,
    ContinuousLinearMap.coe_injective <| b.ext fun i ↦ ?_, Module.Basis.eq_of_apply_eq fun i ↦ ?_⟩
  · simp [Module.Basis.equiv_apply, hbb']
  · simp

/-- If the source is modelled on a finite-dimensional space over a complete field and the derivative
at {lean}`x` carries a basis {lean}`b` of the tangent space at {lean}`x` to a basis {lean}`b'` of
the tangent space at {lean}`f x`, then it is invertible. -/
theorem isInvertible_mfderiv_of_basis [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] {ι : Type*}
    {f : M → M'} {x : M} (b : Module.Basis ι 𝕜 (TangentSpace I x))
    (b' : Module.Basis ι 𝕜 (TangentSpace I' (f x))) (hbb' : ∀ i, mfderiv I I' f x (b i) = b' i) :
    (mfderiv I I' f x).IsInvertible :=
  let ⟨e, he, _⟩ := exists_coe_eq_mfderiv_of_basis b b' hbb'
  ⟨e, he⟩

/-- On a manifold without boundary, the inverse of an extended chart has invertible manifold
derivative at every point of the chart target. This is the boundaryless form of Mathlib's
{name}`isInvertible_mfderivWithin_extChartAt_symm`; in particular the inverse chart is
differentiable there ({name}`mdifferentiableAt_of_isInvertible_mfderiv`). -/
theorem isInvertible_mfderiv_extChartAt_symm [I.Boundaryless] [IsManifold I 1 M] {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm y).IsInvertible := by
  simpa only [I.range_eq_univ, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm hy

end TauCeti
