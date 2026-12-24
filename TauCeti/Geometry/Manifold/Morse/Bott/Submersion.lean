/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
public import TauCeti.Geometry.Manifold.Morse.Submersion
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Level
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling a Morse function back along a submersion

Let $`\pi : Z \to B` be a map whose derivative is onto at $`z` and let $`f : B \to \mathbb{R}`. By
the chain rule, $`z` is a critical point of $`f \circ \pi` exactly when $`\pi z` is a critical point
of $`f`, and there the critical Hessian of $`f \circ \pi` is the critical Hessian of $`f` read
through $`d\pi`:

$`\operatorname{Hess}(f \circ \pi)(z)(u, w) = \operatorname{Hess}(f)(\pi(z))(d\pi(u), d\pi(w))`.

Since $`d\pi` is onto, the kernel of the Hessian of $`f \circ \pi` at $`z` is the preimage under
$`d\pi` of the kernel of the Hessian of $`f` at $`\pi z`, and the two Morse indices agree. At a
nondegenerate critical point $`p` of $`f` the kernel of the Hessian of $`f \circ \pi` is therefore
exactly the kernel of $`d\pi`, which is the tangent space of the fibre $`\pi^{-1}(p)`. So the fibres
of a submersion over the nondegenerate critical points of $`f` are Morse–Bott critical submanifolds
of $`f \circ \pi`, of the index of $`f` at the base point; the pointwise statements are in
{module}`TauCeti.Geometry.Manifold.Morse.Submersion`. The derivative $`d\pi` identifies the normal
space of such a fibre with $`T_p B` and carries the normal Hessian to the Hessian of $`f` at $`p`,
so the negative normal spaces of $`f \circ \pi` along the fibre are the preimages of the negative
spaces of the Hessian of $`f` at $`p`.

For a smooth submersion between finite-dimensional boundaryless manifolds whose fibres over the
critical points of a Morse function $`f` are nonempty and connected, these fibres exhibit
$`f \circ \pi` as a Morse–Bott function. Connectedness of the fibres is needed: the pieces of a
Morse–Bott family are the connected components of the critical set.

## Main results

* {forward}`TauCeti.SmoothEmbedding.isCriticalSubmanifold_comp`: a submanifold mapped by $`\pi` to a
  critical point of $`f` is a critical submanifold of $`f \circ \pi`.
* {forward}`TauCeti.SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp`: if moreover the point
  is nondegenerate, $`d\pi` is onto along the submanifold and the kernel of $`d\pi` is tangent to
  it, the submanifold is Morse–Bott for $`f \circ \pi`.
* {forward}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.normalHessian_comp_apply`: along a
  submanifold whose tangent spaces are the kernels of $`d\pi`, the identification
  {name}`TauCeti.SmoothEmbedding.normalSpaceEquivOfSurjective` of the normal space with the tangent
  space of the base carries the normal Hessian of $`f \circ \pi` to the Hessian of $`f`.
* {forward}`TauCeti.isNondegenerateCriticalSubmanifold_comp_regularFiber`: the regular fibre of
  $`\pi` over a nondegenerate critical point of $`f` is a Morse–Bott critical submanifold of
  $`f \circ \pi`.
* {forward}`TauCeti.IsMorse.isMorseBottFamily_comp`: the fibres of a submersion over the critical
  points of a Morse function, when nonempty and connected, exhibit $`f \circ \pi` as a Morse–Bott
  function.
* {forward}`TauCeti.IsMorse.index_isMorseBottFamily_comp`: the fibre over a critical point $`p` has
  the Morse index of $`f` at $`p`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* A. Banyaga and D. E. Hurtubise, _Lectures on Morse Homology_, Kluwer, 2004, Section 3.5.
-/

public section

open Function Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
  {π : Z → B} {f : B → ℝ}

/-! ### Submanifolds of the fibres -/

namespace SmoothEmbedding

variable {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S] {n : ℕ∞ω}
  {i : SmoothEmbedding J I' n S Z} {p : B}

/-- *A submanifold of a critical fibre is a critical submanifold of the pullback.* If {lean}`π` maps
a submanifold {lean}`i` to a critical point {lean}`p` of a function {lean}`f` which is $`C^2` there,
and {lean}`π` is $`C^2` along {lean}`i`, then {lean}`i` is a critical submanifold of $`f \circ \pi`.
No condition on $`d\pi` is needed. -/
theorem isCriticalSubmanifold_comp (hf : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hp : p ∈ criticalPoints I f) (hπ : ∀ s, ContMDiffAt I' I 2 π (i s))
    (hπi : ∀ s, π (i s) = p) : i.IsCriticalSubmanifold (f ∘ π) where
  contMDiffAt s := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (π (i s)) := hπi s ▸ hf
    exact hf'.comp (i s) (hπ s)
  mem_criticalPoints s := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (π (i s)) := hπi s ▸ hf
    have hp' : π (i s) ∈ criticalPoints I f := hπi s ▸ hp
    rw [mem_criticalPoints_iff_mfderiv_eq_zero,
      mfderiv_comp (i s) (hf'.mdifferentiableAt two_ne_zero) ((hπ s).mdifferentiableAt two_ne_zero),
      mem_criticalPoints_iff_mfderiv_eq_zero.1 hp', ContinuousLinearMap.zero_comp]

variable [I.Boundaryless] [I'.Boundaryless]

/-- *The pullback of a Morse function is Morse–Bott along the fibres.* Let {lean}`p` be a
nondegenerate critical point of {lean}`f`, and let {lean}`i` be a submanifold mapped by {lean}`π` to
{lean}`p`, along which {lean}`π` is $`C^2` with onto derivative. If the kernel of $`d\pi` is tangent
to {lean}`i`, as it is for the fibre $`\pi^{-1}(p)` itself, then {lean}`i` is a Morse–Bott critical
submanifold of $`f \circ \pi`: the kernel of the critical Hessian of $`f \circ \pi` is the kernel of
$`d\pi`. -/
theorem isNondegenerateCriticalSubmanifold_comp
    (hp : IsManifoldNondegenerateCriticalPoint I f p) (hπ : ∀ s, ContMDiffAt I' I 2 π (i s))
    (hπi : ∀ s, π (i s) = p) (hreg : ∀ s, IsRegularPoint I' I π (i s))
    (hker : ∀ s, (mfderiv I' I π (i s)).ker ≤ (mfderiv J I' i s).toLinearMap.range) :
    i.IsNondegenerateCriticalSubmanifold (f ∘ π) where
  toIsCriticalSubmanifold :=
    isCriticalSubmanifold_comp hp.contMDiffAt hp.mem_criticalPoints hπ hπi
  ker_criticalHessian_le s v hv := by
    have hp' : IsManifoldNondegenerateCriticalPoint I f (π (i s)) := hπi s ▸ hp
    rw [(hreg s).ker_criticalHessian_comp hp'.contMDiffAt (hπ s) hp'.mem_criticalPoints,
      Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    -- The Hessian of `f` at `p` is injective, so `dπ v = 0` and `v` is tangent to `i`.
    exact hker s (hp'.isInvertible_criticalHessian.injective (hv.trans (map_zero _).symm))

/-- *The normal Hessian of the pullback is the Hessian of the base.* Along a critical submanifold
{lean}`i` of $`f \circ \pi` whose tangent spaces are the kernels of $`d\pi`, at a point where
{lean}`π` is $`C^2` with onto derivative and maps {lean}`i s` to a critical point of {lean}`f` at
which {lean}`f` is $`C^2`, the normal Hessian of $`f \circ \pi` is the critical Hessian of {lean}`f`
at {lean}`π (i s)`, read through the identification
{name}`TauCeti.SmoothEmbedding.normalSpaceEquivOfSurjective` of the normal space with the tangent
space of the base. In particular the negative normal spaces of $`f \circ \pi` along {lean}`i` are
the preimages of the negative spaces of the Hessian of {lean}`f`. -/
theorem IsCriticalSubmanifold.normalHessian_comp_apply [IsManifold I' 2 Z] (hn : n ≠ 0)
    (h : i.IsCriticalSubmanifold (f ∘ π)) (s : S) (hreg : IsRegularPoint I' I π (i s))
    (htan : i.isImmersion.tangentRange s hn = (mfderiv I' I π (i s)).ker)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π (i s))) (hπ : ContMDiffAt I' I 2 π (i s))
    (hcrit : π (i s) ∈ criticalPoints I f) (a b : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s a b =
      criticalHessian I f (π (i s)) (i.normalSpaceEquivOfSurjective s hn hreg htan a)
        (i.normalSpaceEquivOfSurjective s hn hreg htan b) := by
  obtain ⟨v, rfl⟩ := i.isImmersion.normalClass_surjective s hn a
  obtain ⟨w, rfl⟩ := i.isImmersion.normalClass_surjective s hn b
  rw [h.normalHessian_normalClass, normalSpaceEquivOfSurjective_normalClass,
    normalSpaceEquivOfSurjective_normalClass, criticalHessian_comp_apply rfl hf hπ hcrit]

end SmoothEmbedding

/-! ### Regular fibres over critical points -/

section RegularFiber

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  {m : ℕ∞ω} [IsManifold I m B] [IsManifold I' m Z] {p : B}

/-- *The fibre over a nondegenerate critical point is Morse–Bott.* Let $`\pi : Z \to B` be a $`C^m`
map, $`m \ge 2`, between finite-dimensional boundaryless manifolds, and let {lean}`p` be a regular
value of {lean}`π` which is a nondegenerate critical point of {lean}`f`. Then the fibre
$`\pi^{-1}(p)`, with its regular-fibre atlas {name}`TauCeti.regularFiberChartedSpace`, is a
Morse–Bott critical submanifold of $`f \circ \pi`. -/
theorem isNondegenerateCriticalSubmanifold_comp_regularFiber (hm : 2 ≤ m)
    (hπ : ContMDiff I' I m π) (hreg : IsRegularValue I' I π p)
    (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    letI := regularFiberChartedSpace (one_le_two.trans hm) hπ BoundarylessManifold.isInteriorPoint
      hreg
    SmoothEmbedding.IsNondegenerateCriticalSubmanifold
      (SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_coe_regularFiber
        (one_le_two.trans hm) hπ BoundarylessManifold.isInteriorPoint hreg)) (f ∘ π) := by
  let := regularFiberChartedSpace (one_le_two.trans hm) hπ BoundarylessManifold.isInteriorPoint
    hreg
  refine SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp hp (fun z ↦ ?_) (fun z ↦ ?_)
    (fun z ↦ ?_) fun z ↦ ?_ <;> rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
  · exact (hπ z.val).of_le hm
  · exact z.property
  · exact hreg.isRegularPoint z.property
  · rw [SmoothEmbedding.coe_ofIsSmoothEmbedding, range_mfderiv_coe_regularFiber]

end RegularFiber

/-! ### The pullback Morse–Bott function -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [IsManifold I ∞ B] [IsManifold I' ∞ Z]

/-- *The pullback of a Morse function along a submersion is Morse–Bott.* Let $`\pi : Z \to B` be a
smooth submersion between finite-dimensional boundaryless manifolds and {lean}`f` a Morse function
on {lean}`B` such that the fibre of {lean}`π` over every critical point of {lean}`f` is nonempty and
connected. Then the fibres over the critical points of {lean}`f`, with their regular-fibre atlases,
exhibit $`f \circ \pi` as a Morse–Bott function: the critical set of $`f \circ \pi` is the preimage
of that of {lean}`f`, and the Morse index along the fibre over $`p` is the Morse index of {lean}`f`
at $`p` ({name}`TauCeti.IsRegularPoint.manifoldMorseIndex_comp`). -/
theorem IsMorse.isMorseBottFamily_comp (hf : IsMorse I f) (hπ : ContMDiff I' I ∞ π)
    (hreg : ∀ z, IsRegularPoint I' I π z)
    (hconn : ∀ p ∈ criticalPoints I f, IsConnected {z | π z = p}) :
    letI (p : criticalPoints I f) := regularFiberChartedSpace (by simp) hπ
      BoundarylessManifold.isInteriorPoint (isRegularValue_iff.2 fun z _ ↦ hreg z) (c := p.val)
    IsMorseBottFamily (fun p : criticalPoints I f ↦ SmoothEmbedding.ofIsSmoothEmbedding _
      (isSmoothEmbedding_coe_regularFiber (by simp) hπ
        BoundarylessManifold.isInteriorPoint (isRegularValue_iff.2 fun z _ ↦ hreg z) (c := p.val)))
      (f ∘ π) := by
  have hm : (2 : ℕ∞ω) ≤ ∞ := by simp
  have hreg' (p : B) : IsRegularValue I' I π p := isRegularValue_iff.2 fun z _ ↦ hreg z
  let (p : criticalPoints I f) := regularFiberChartedSpace (one_le_two.trans hm) hπ
    BoundarylessManifold.isInteriorPoint (hreg' p.val)
  have (p : criticalPoints I f) : Nonempty {z // π z = p.val} :=
    (hconn p.val p.property).nonempty.to_subtype
  have (p : criticalPoints I f) : PreconnectedSpace {z // π z = p.val} :=
    isPreconnected_iff_preconnectedSpace.1 (hconn p.val p.property).isPreconnected
  refine .of_pairwise_disjoint hm (hf.contMDiff.comp hπ)
    (fun p ↦ isNondegenerateCriticalSubmanifold_comp_regularFiber hm hπ (hreg' p.val)
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)) ?_ ?_
  · -- Fibres over distinct points are disjoint.
    intro p q hpq
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    rw [SmoothEmbedding.coe_ofIsSmoothEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] at hw
    exact hpq (Subtype.ext (z.property.symm.trans (hw ▸ w.property)))
  · -- A critical point of `f ∘ π` lies over a critical point of `f`.
    intro z hz
    have hπz : π z ∈ criticalPoints I f :=
      ((hreg z).mem_criticalPoints_comp_iff ((hπ z).mdifferentiableAt (by simp))
        ((hf.contMDiff (π z)).mdifferentiableAt (by simp))).1 hz
    exact mem_iUnion.2 ⟨⟨π z, hπz⟩, ⟨z, rfl⟩, by rw [SmoothEmbedding.coe_ofIsSmoothEmbedding]⟩

/-- *The index of a fibre is the Morse index of its base point.* In the Morse–Bott family
{name}`TauCeti.IsMorse.isMorseBottFamily_comp` of the pullback $`f \circ \pi`, the fibre over a
critical point {lean}`p` of {lean}`f` has index the Morse index of {lean}`f` at {lean}`p`. -/
theorem IsMorse.index_isMorseBottFamily_comp (hf : IsMorse I f) (hπ : ContMDiff I' I ∞ π)
    (hreg : ∀ z, IsRegularPoint I' I π z)
    (hconn : ∀ p ∈ criticalPoints I f, IsConnected {z | π z = p}) (p : criticalPoints I f) :
    letI (p : criticalPoints I f) := regularFiberChartedSpace (by simp) hπ
      BoundarylessManifold.isInteriorPoint (isRegularValue_iff.2 fun z _ ↦ hreg z) (c := p.val)
    (hf.isMorseBottFamily_comp hπ hreg hconn).index p = manifoldMorseIndex I f p := by
  let (p : criticalPoints I f) := regularFiberChartedSpace (by simp) hπ
    BoundarylessManifold.isInteriorPoint (isRegularValue_iff.2 fun z _ ↦ hreg z) (c := p.val)
  set h := hf.isMorseBottFamily_comp hπ hreg hconn
  have hz : π (h.nonempty p).some = p := (h.nonempty p).some.property
  rw [h.index_def, SmoothEmbedding.ofIsSmoothEmbedding_apply,
    (hreg _).manifoldMorseIndex_comp ((hf.contMDiff _).of_le (by simp)) ((hπ _).of_le (by simp))
      (hz.symm ▸ p.property), hz]

end TauCeti
