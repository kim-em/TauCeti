/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
public import TauCeti.Topology.VectorBundle.Section
public import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative block of a fibrewise linear map and the contraction of its positive component

Let $`i : S \to M` be a nondegenerate critical submanifold of $`f`, with a fibre metric $`g` on its
normal bundle $`\nu`, which splits $`\nu` into the negative normal bundle $`\nu^-`, on which the
normal Hessian $`\operatorname{Hess}_s` is negative definite, and the positive normal bundle
$`\nu^+`; write $`P^-` for the projection onto $`\nu^-` along $`\nu^+`. Let $`L` be a fibrewise
linear map of $`\nu`.

When two Morse–Bott normal forms $`\Theta_0` and $`\Theta_1` of $`f` along $`i` are compared, as
Milnor compares the cells attached by two Morse charts, the map $`\Theta_1` of the negative disc
bundle can first be deformed to $`\Theta_0 \circ L` for a fibrewise linear $`L` preserving
$`\operatorname{Hess}_s`, the linearization of the transition $`\Theta_0^{-1} \circ \Theta_1` along
the zero section. This file carries out the next step: the positive component of $`L` is contracted.
The negative block $`P^- \circ L` restricted to $`\nu^-`
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlock)}`IsNondegenerateCriticalSubmanifold.negativeBlock`)
is the part of $`L` that survives.

* Since $`\nu^-` and $`\nu^+` are orthogonal for $`\operatorname{Hess}_s`, which is nonnegative on
  $`\nu^+`, the vectors $`P^- w + \tau (w - P^- w)` with $`|\tau| \le 1` have
  $`\operatorname{Hess}_s` at most $`\operatorname{Hess}_s(w, w)`; for $`\tau = 0`, projecting onto
  $`\nu^-` only lowers $`\operatorname{Hess}_s`. These bounds
  ({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalHessian_negativeNormalProjection_add_smul_apply_self_le)}`normalHessian_negativeNormalProjection_add_smul_apply_self_le`
  and
  {name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalHessian_negativeNormalProjection_apply_self_le)}`normalHessian_negativeNormalProjection_apply_self_le`)
  are proved with the splitting, in {module}`TauCeti.Geometry.Manifold.Morse.Bott.Splitting`.
* If $`L` keeps $`\operatorname{Hess}_s` negative on the nonzero vectors of $`\nu^-`, its negative
  block is injective, hence a linear automorphism of each fibre of $`\nu^-`
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockEquiv)}`negativeBlockEquiv`);
  if $`L` does not raise $`\operatorname{Hess}_s` on $`\nu^-`, neither does its negative block
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalHessian_negativeBlock_apply_self_le)}`normalHessian_negativeBlock_apply_self_le`).
  So the negative block of a linear map preserving $`\operatorname{Hess}_s` is a linear automorphism
  of each fibre of $`\nu^-` which expands the norm $`\sqrt{-\operatorname{Hess}_s}`. For a family
  $`L`, the negative blocks are continuous linear automorphisms
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv)}`negativeBlockContinuousLinearEquiv`).
  For a smooth fibre metric, $`f` smooth along $`i` and the normal bundle of the expected rank, they
  are continuous on the total space of $`\nu^-` when $`L` is continuous on that of the normal bundle
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.continuous_negativeBlockContinuousLinearEquiv)}`continuous_negativeBlockContinuousLinearEquiv`).
* For a continuous function $`\Theta` in the normal form
  $`f(\Theta(x)) = c + \tfrac{1}{2} \operatorname{Hess}_s(x, x)` on an open neighbourhood $`O` of
  the zero section, and $`L` continuous on the total space, the straight-line homotopy
  $`t \mapsto \Theta (P^- (L v) + (1 - t) (L v - P^- (L v)))` runs from $`\Theta \circ L` to
  $`\Theta \circ P^- \circ L` on an open neighbourhood $`W` of the zero section, and along it $`f`
  never exceeds $`f(\Theta(L(v)))`
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopy_negativeNormalProjection_comp)}`exists_homotopy_negativeNormalProjection_comp`).
  No compactness is needed.
* Over a compact submanifold the small negative disc bundles $`D_{\varepsilon}` lie in $`W`; if $`L`
  does not raise $`\operatorname{Hess}_s` on $`\nu^-`, then on $`D_{\varepsilon}` the homotopy stays
  in $`\{f \le c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)\}`, so it keeps the negative sphere
  bundle $`S_{\varepsilon}` in the sublevel $`\{f \le c - \varepsilon\}`
  ({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopy_negativeDiscBundle_negativeNormalProjection_comp)}`exists_homotopy_negativeDiscBundle_negativeNormalProjection_comp`).
  It is therefore a homotopy of the maps of pairs
  $`(D_{\varepsilon}, S_{\varepsilon}) \to (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
  given by $`\Theta \circ L` and by $`\Theta` composed with the negative block of $`L`.

These are the bundle counterparts of the second stage of the coordinate comparison
{name (scope := "TauCeti.Analysis.Calculus.Morse.NegativeDisc")}`HasFDerivAt.exists_negativeDisc_homotopy`,
where the positive component of the derivative of the transition is contracted.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle Function Set Module Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

section Linear

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  (h : i.IsNondegenerateCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {s : S}

/-- The *negative block* of a linear map {lean}`L` of the normal space at {lean}`s`: the restriction
of $`P^- \circ L` to the negative normal space, as an endomorphism of it, where $`P^-` is the
projection onto the negative normal space along the positive one, relative to the fibre metric
{lean}`g`. -/
def negativeBlock (L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn) :
    h.negativeNormalSpace hn g s →ₗ[ℝ] h.negativeNormalSpace hn g s :=
  (h.negativeNormalProjection hn g s ∘ₗ L ∘ₗ (h.negativeNormalSpace hn g s).subtype).codRestrict _
    fun v ↦ h.negativeNormalProjection_apply_mem hn g (L v)

variable {h g} in
@[simp]
theorem coe_negativeBlock_apply
    (L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
    (v : h.negativeNormalSpace hn g s) :
    (h.negativeBlock hn g L v : i.isImmersion.NormalSpace s hn) =
      h.negativeNormalProjection hn g s (L v) :=
  (rfl)

variable {h g} in
/-- *The negative block of a map keeping the normal Hessian negative is injective.* If
$`\operatorname{Hess}_s(L(v), L(v)) < 0` for every nonzero $`v` of the negative normal space, the
negative block of {lean}`L` is injective: its kernel would be sent by {lean}`L` into the positive
normal space, where the normal Hessian is nonnegative. -/
theorem injective_negativeBlock
    {L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn}
    (hL : ∀ v ∈ h.negativeNormalSpace hn g s, v ≠ 0 → h.normalHessian hn s (L v) (L v) < 0) :
    Injective (h.negativeBlock hn g L) := by
  intro v w hvw
  refine (h.injective_negativeNormalProjection_comp hn g
    (L ∘ₗ (h.negativeNormalSpace hn g s).subtype) fun u hu ↦ hL u u.property ?_) ?_
  · exact_mod_cast hu
  · simpa only [LinearMap.comp_apply, Submodule.coe_subtype, Subtype.ext_iff,
      coe_negativeBlock_apply] using hvw

/-- The negative block of a linear map keeping the normal Hessian negative on the nonzero negative
normal vectors, as a linear automorphism of the negative normal space
({name}`injective_negativeBlock`). -/
def negativeBlockEquiv {L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn}
    (hL : ∀ v ∈ h.negativeNormalSpace hn g s, v ≠ 0 → h.normalHessian hn s (L v) (L v) < 0) :
    h.negativeNormalSpace hn g s ≃ₗ[ℝ] h.negativeNormalSpace hn g s :=
  LinearEquiv.ofInjectiveEndo _ (injective_negativeBlock (h := h) hn hL)

variable {h g} in
@[simp]
theorem coe_negativeBlockEquiv
    {L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn}
    (hL : ∀ v ∈ h.negativeNormalSpace hn g s, v ≠ 0 → h.normalHessian hn s (L v) (L v) < 0) :
    ⇑(h.negativeBlockEquiv hn g hL) = h.negativeBlock hn g L :=
  LinearEquiv.coe_ofInjectiveEndo (h.negativeBlock hn g L) _

variable {h g} in
/-- *The negative block does not raise the normal Hessian when {lean}`L` does not.* If
$`\operatorname{Hess}_s(L(v), L(v)) \le \operatorname{Hess}_s(v, v)` for {lean}`v` in the negative
normal space, the same holds for the negative block of {lean}`L`. -/
theorem normalHessian_negativeBlock_apply_self_le
    {L : i.isImmersion.NormalSpace s hn →ₗ[ℝ] i.isImmersion.NormalSpace s hn}
    {v : h.negativeNormalSpace hn g s}
    (hL : h.normalHessian hn s (L v) (L v) ≤ h.normalHessian hn s v v) :
    h.normalHessian hn s (h.negativeBlock hn g L v) (h.negativeBlock hn g L v) ≤
      h.normalHessian hn s v v := by
  rw [coe_negativeBlock_apply]
  exact (h.normalHessian_negativeNormalProjection_apply_self_le hn g (L v)).trans hL

end Linear

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  (h : i.IsNondegenerateCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
  {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}

/-- The *negative blocks of a family of linear maps* of the normal spaces which keep the normal
Hessian negative on the nonzero negative normal vectors, as a family of continuous linear
automorphisms of the negative normal spaces: at each {lean}`s` it is {name}`negativeBlockEquiv`,
which is continuous since the fibres are finite-dimensional. On the total space of $`\nu^-` it is
continuous when {lean}`L` is continuous, {lean}`f` is smooth along {lean}`i` and {lean}`g` is a
smooth fibre metric ({forward}`continuous_negativeBlockContinuousLinearEquiv`), so it then induces a
map of Thom pairs of $`\nu^-`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv")}`TauCeti.thomPairMapOfFiberwise`).
-/
def negativeBlockContinuousLinearEquiv
    (hL : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s, v ≠ 0 →
      h.normalHessian hn s (L s v) (L s v) < 0) (s : S) :
    h.negativeNormalSpace hn g s ≃L[ℝ] h.negativeNormalSpace hn g s :=
  (h.negativeBlockEquiv hn g (L := (L s : _ →ₗ[ℝ] _)) (hL s)).toContinuousLinearEquiv

variable {h g} in
@[simp]
theorem coe_negativeBlockContinuousLinearEquiv_apply
    (hL : ∀ s, ∀ v ∈ h.negativeNormalSpace hn g s, v ≠ 0 →
      h.normalHessian hn s (L s v) (L s v) < 0) (s : S) (v : h.negativeNormalSpace hn g s) :
    (h.negativeBlockContinuousLinearEquiv hn g hL s v : i.isImmersion.NormalSpace s hn) =
      h.negativeNormalProjection hn g s (L s v) := by
  simp [negativeBlockContinuousLinearEquiv]

end Family

section Homotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' H' S : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The straight-line homotopy from a fibrewise linear map {lean}`L` to $`P^- \circ L`, contracting
the positive component, is continuous on $`[0, 1]` times the total space. -/
private theorem continuous_negativeNormalProjection_add_smul
    (h : i.IsNondegenerateCriticalSubmanifold f) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    Continuous fun p : unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (h.negativeNormalProjection hn g.toRiemannianMetric p.2.proj (L p.2.proj p.2.snd) +
          ((1 : ℝ) - p.1) • (L p.2.proj p.2.snd -
            h.negativeNormalProjection hn g.toRiemannianMetric p.2.proj (L p.2.proj p.2.snd))) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  have hPL : Continuous fun p : unitInterval × TotalSpace P
      (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) p.2.proj
        (h.negativeNormalProjection hn g.toRiemannianMetric p.2.proj (L p.2.proj p.2.snd)) :=
    ((contMDiff_negativeNormalProjection hn h (k := ∞) (by simp)
      (fun s ↦ (hf s).of_le (by simp)) hdim g).continuous.comp hL).comp continuous_snd
  exact hPL.add_totalSpace ℝ <|
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul_totalSpace
      ((hL.comp continuous_snd).sub_totalSpace ℝ hPL)

/-- *The negative blocks of a continuous fibrewise linear map are continuous.* Let {lean}`f` be
smooth along the nondegenerate critical submanifold {lean}`i`, whose normal bundle has rank
$`\dim P = \dim M - \dim S` ({lean}`hdim`), and let {lean}`g` be a smooth fibre metric on it, so
that the projection $`P^-` onto $`\nu^-` is continuous. Let {lean}`L` be a fibrewise linear map of
the normal bundle, continuous on the total space, which keeps the normal Hessian negative on the
nonzero negative normal vectors. Then its negative blocks
({name}`negativeBlockContinuousLinearEquiv`) form a continuous map of the total space of the
negative normal bundle $`\nu^-`, with the topology of a subspace of the normal bundle
({name}`TauCeti.subbundleTopology`), whatever model fibre {lean}`F''` labels it. -/
theorem continuous_negativeBlockContinuousLinearEquiv (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}
    (hLc : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s, v ≠ 0 →
        h.normalHessian hn s (L s v) (L s v) < 0) (F'' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    Continuous fun v : TotalSpace F'' (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
      TotalSpace.mk' F'' (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) v.proj
        (h.negativeBlockContinuousLinearEquiv hn g.toRiemannianMetric hL v.proj v.snd) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
  have hι := isEmbedding_totalSpace_subbundle P F'' (h.negativeNormalSpace hn g.toRiemannianMetric)
  refine hι.continuous_iff.2 ((((contMDiff_negativeNormalProjection hn h (k := ∞) (by simp)
    (fun s ↦ (hf s).of_le (by simp)) hdim g).continuous.comp hLc).comp hι.continuous).congr
      fun v ↦ ?_)
  simp [TotalSpace.mk']

/-- *Contracting the positive component of a fibrewise linear map, read through a normal form.* Let
{lean}`i` be a nondegenerate critical submanifold of {lean}`f`, with {lean}`f` smooth along it, and
let {lean}`g` be a smooth fibre metric on its normal bundle. Let {lean}`Θ` be a map from the total
space of the normal bundle to {lean}`M`, continuous on an open neighbourhood {lean}`O` of the zero
section, with $`f(\Theta(x)) = c + \tfrac{1}{2} \operatorname{Hess}_s(x, x)` on {lean}`O`, and let
{lean}`L` be a fibrewise linear map of the normal bundle, continuous on the total space.

Then on some open neighbourhood $`W` of the zero section, on which {lean}`L` and $`P^- \circ L` take
values in {lean}`O`, there is a homotopy {lean}`H` from $`v \mapsto \Theta(L(v))` to
$`v \mapsto \Theta (P^- (L v))`, where $`P^-` is the projection onto the negative normal bundle
along the positive one, such that $`f(H(t, v)) \le f(\Theta(L(v)))`. -/
theorem exists_homotopy_negativeNormalProjection_comp (h : i.IsNondegenerateCriticalSubmanifold f)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} (hO : IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : ContinuousOn Θ O) {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn), IsOpen W ∧
      (∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W) ∧
      (∀ v ∈ W, TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
          (L v.proj v.snd) ∈ O ∧
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
          (h.negativeNormalProjection hn g.toRiemannianMetric v.proj (L v.proj v.snd)) ∈ O) ∧
      ∃ H : C(unitInterval × W, M),
        (∀ v : W, H (0, v) = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) ∧
        (∀ v : W, H (1, v) = Θ ⟨v.val.proj,
          h.negativeNormalProjection hn g.toRiemannianMetric v.val.proj
            (L v.val.proj v.val.snd)⟩) ∧
        ∀ t v, f (H (t, v)) ≤ f (Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let Pm := h.negativeNormalProjection hn g.toRiemannianMetric
  -- The straight-line homotopy `K` from `L` to `P⁻ ∘ L`, contracting the positive component.
  set K : unitInterval × TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) := fun p ↦
    TotalSpace.mk' P p.2.proj (Pm p.2.proj (L p.2.proj p.2.snd) +
      ((1 : ℝ) - p.1) • (L p.2.proj p.2.snd - Pm p.2.proj (L p.2.proj p.2.snd))) with hK
  have hKc : Continuous K := continuous_negativeNormalProjection_add_smul hn h hf hdim g L hL
  have hK0 (v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)) :
      K (0, v) = ⟨v.proj, L v.proj v.snd⟩ := by
    simp only [hK, Icc.coe_zero, sub_zero, one_smul, add_sub_cancel, TotalSpace.mk']
  have hK1 (v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)) :
      K (1, v) = ⟨v.proj, Pm v.proj (L v.proj v.snd)⟩ := by
    simp only [hK, Icc.coe_one, sub_self, zero_smul, add_zero, TotalSpace.mk']
  -- `W` is the set of vectors whose whole homotopy stays in `O`; it is open since `[0, 1]` is
  -- compact.
  set W : Set (TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)) :=
    {v | ∀ t : unitInterval, K (t, v) ∈ O}
  have hWo : IsOpen W := by
    have hW : W = (Prod.snd '' (K ⁻¹' O)ᶜ)ᶜ := by
      ext v
      simp only [mem_compl_iff, mem_image, mem_preimage, Prod.exists, exists_eq_right,
        not_exists, not_not, W, mem_ofPred_eq]
    rw [hW]
    exact (isClosedMap_snd_of_compactSpace _ (hO.preimage hKc).isClosed_compl).isOpen_compl
  have hzW (s : S) : zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ W := fun t ↦ by
    simpa [hK, zeroSection] using hzO s
  refine ⟨W, hWo, hzW,
    fun v hv ↦ ⟨by simpa only [hK0] using hv 0, by simpa only [hK1] using hv 1⟩,
    ⟨fun p ↦ Θ (K (p.1, p.2)), hΘ.comp_continuous
      (hKc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
      fun p ↦ p.2.property p.1⟩, fun v ↦ ?_, fun v ↦ ?_, fun t v ↦ ?_⟩
  · simp only [ContinuousMap.coe_mk, hK0]
  · simp only [ContinuousMap.coe_mk, hK1, Pm]
  -- Along the homotopy the normal Hessian, hence `f`, does not increase.
  simp only [ContinuousMap.coe_mk]
  have h0 : (⟨v.val.proj, L v.val.proj v.val.snd⟩ :
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ O := by
    simpa only [hK0] using v.property 0
  rw [hΘf _ (v.property t), hΘf _ h0]
  have ht : ((1 : ℝ) - t) ^ 2 ≤ 1 := by
    have := t.property
    rw [mem_Icc] at this
    nlinarith
  have := h.normalHessian_negativeNormalProjection_add_smul_apply_self_le hn g.toRiemannianMetric ht
    (L v.val.proj v.val.snd)
  linarith

variable [T2Space S] [CompactSpace S]

/-- *Contracting the positive component on a small negative disc bundle.* Let {lean}`i` be a compact
nondegenerate critical submanifold of a smooth function {lean}`f` on a boundaryless manifold, with a
smooth fibre metric {lean}`g` on its normal bundle. Let {lean}`Θ` be a map from the total space of
the normal bundle to {lean}`M`, continuous on an open neighbourhood {lean}`O` of the zero section,
with $`f(\Theta(x)) = c + \tfrac{1}{2} \operatorname{Hess}_s(x, x)` on {lean}`O`, and let {lean}`L`
be a fibrewise linear map of the normal bundle, continuous on the total space, with
$`\operatorname{Hess}_s(L(v), L(v)) \le \operatorname{Hess}_s(v, v)` for $`v` in the negative normal
bundle.

Then there is a $`\delta > 0` such that for every $`\varepsilon \le \delta`, on the negative disc
bundle $`D_{\varepsilon}` there is a homotopy {lean}`H` from $`v \mapsto \Theta(L(v))` to
$`v \mapsto \Theta (P^- (L v))` with $`f(H(t, v)) \le c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`.
In particular {lean}`H` keeps the negative sphere bundle $`S_{\varepsilon}`, where
$`-\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon`, in the sublevel
$`\{f \le c - \varepsilon\}`, and $`D_{\varepsilon}` in $`\{f \le c\}`. -/
theorem exists_homotopy_negativeDiscBundle_negativeNormalProjection_comp
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)} (hO : IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : ContinuousOn Θ O) {c : ℝ}
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, ∀ ε ≤ δ,
      ∃ H : C(unitInterval × h.negativeDiscBundle hn P g.toRiemannianMetric ε, M),
        (∀ v, H (0, v) = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) ∧
        (∀ v, H (1, v) = Θ ⟨v.val.proj,
          h.negativeNormalProjection hn g.toRiemannianMetric v.val.proj
            (L v.val.proj v.val.snd)⟩) ∧
        ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨W, hWo, hzW, hWO, H, hH0, hH1, hHf⟩ := exists_homotopy_negativeNormalProjection_comp hn h
    (fun s ↦ hfs (i s)) hdim g hO hzO hΘ hΘf L hL
  obtain ⟨δ, hδ, hδW⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hWo hzW
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hεW : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ W :=
    (h.negativeDiscBundle_mono hn P _ hε).trans hδW
  refine ⟨H.comp (.prodMap (.id unitInterval) ⟨inclusion hεW, continuous_inclusion hεW⟩),
    fun v ↦ hH0 _, fun v ↦ hH1 _, fun t v ↦ (hHf _ _).trans ?_⟩
  -- On the negative disc bundle, `L` does not raise the normal Hessian.
  obtain ⟨hvL, -⟩ := hWO v.val (hεW v.property)
  have hv := IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn v.property
  simp only [ContinuousMap.coe_mk, coe_inclusion]
  rw [hΘf _ hvL]
  dsimp only [TotalSpace.mk']
  linarith [hLQ v.val.proj v.val.snd hv]

end Homotopy

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
