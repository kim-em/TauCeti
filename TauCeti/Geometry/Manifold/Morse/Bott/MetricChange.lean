/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.NegativeNormal
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the fibre metric of the negative and positive normal spaces

Let $`i : S \to M` be a nondegenerate critical submanifold of a function $`f`. A fibre metric $`g`
on its normal spaces splits each normal space into the negative normal space $`\nu^-_g`, on which
the normal Hessian is negative definite, and the positive normal space $`\nu^+_g`, on which it is
positive definite ({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalSpace`). These
subspaces depend on $`g`, but their isomorphism classes do not. For a second fibre metric $`g'`, the
space $`\nu^-_g` is also a complement of $`\nu^+_{g'}`, since a vector in both is $`0` by
definiteness, and likewise $`\nu^+_g` is a complement of $`\nu^-_{g'}`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.isCompl_negativeNormalSpace_positiveNormalSpace)}`isCompl_negativeNormalSpace_positiveNormalSpace`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). So projecting
$`\nu^-_g` onto $`\nu^-_{g'}` along $`\nu^+_{g'}`, and $`\nu^+_g` onto $`\nu^+_{g'}` along
$`\nu^-_{g'}`, defines a linear automorphism of the normal space
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalMetricChange)}`normalMetricChange`,
built from {name}`Submodule.splittingEquiv`), which carries $`\nu^-_g` onto $`\nu^-_{g'}` and
$`\nu^+_g` onto $`\nu^+_{g'}`, and is the identity when $`g' = g`.

This automorphism is as smooth as the metrics and the function allow. In the preferred normal-bundle
trivialization at any point, with fibre model $`P`, write the two fibre metrics as $`C^k` families
$`G` and $`G'` of forms on $`P`, with $`f` of class $`C^{k+2}` along the submanifold. If $`p` and
$`p'` read the projections onto the negative normal spaces for $`g` and for $`g'` along the positive
ones, the automorphism reads $`p' \circ p + (1 - p') \circ (1 - p)` in the trivialization, a $`C^k`
family of invertible operators whose inverses form a $`C^k` family as well
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_contMDiffOn_normalMetricChange)}`exists_contMDiffOn_normalMetricChange`).
The projections $`p` and $`p'` come from
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_contMDiffOn_negativeNormalProjection)}`exists_contMDiffOn_negativeNormalProjection`.
Hence a change of fibre metric is a $`C^k` automorphism of the normal bundle carrying the negative
and positive normal spaces of one metric onto those of the other. No eigenbasis of the normal
Hessian is chosen.

## Main definitions

In the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalMetricChange)}`normalMetricChange`:
  the automorphism of the normal space carrying the negative and positive normal spaces for the
  fibre metric $`g` onto those for $`g'`.

## Main results

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.map_negativeNormalSpace_normalMetricChange)}`map_negativeNormalSpace_normalMetricChange`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.map_positiveNormalSpace_normalMetricChange)}`map_positiveNormalSpace_normalMetricChange`:
  the automorphism carries $`\nu^-_g` onto $`\nu^-_{g'}` and $`\nu^+_g` onto $`\nu^+_{g'}`.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalMetricChange_symm_apply)}`normalMetricChange_symm_apply`:
  the inverse projects $`\nu^-_{g'}` onto $`\nu^-_g` along $`\nu^+_{g'}`, and $`\nu^+_{g'}` onto
  $`\nu^+_g` along $`\nu^-_{g'}`.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.normalMetricChange_self)}`normalMetricChange_self`:
  for $`g' = g` it is the identity.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_contMDiffOn_normalMetricChange)}`exists_contMDiffOn_normalMetricChange`:
  in each normal-bundle trivialization the automorphism and its inverse are $`C^k` families of
  operators.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* A. Banyaga and D. E. Hurtubise, _Lectures on Morse Homology_, Kluwer, 2004, Section 3.5.
-/

public section

open Bundle Function Set InnerProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [FiniteDimensional ℝ E]

section Pointwise

variable [IsManifold I 2 M] (h : i.IsNondegenerateCriticalSubmanifold f)
  (g g' : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)

/-- The *change of fibre metric* on the normal space of a Morse–Bott submanifold at {lean}`s`: the
automorphism which projects the negative normal space for {lean}`g` onto the negative normal space
for {lean}`g'` along the positive normal space for {lean}`g'`, and the positive normal space for
{lean}`g` onto the positive normal space for {lean}`g'` along the negative normal space for
{lean}`g'`. -/
def normalMetricChange
    (s : S) : i.isImmersion.NormalSpace s hn ≃ₗ[ℝ] i.isImmersion.NormalSpace s hn :=
  Submodule.splittingEquiv (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g g s)
    (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g' g' s)
    (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g g' s)
    (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g' g s).symm

/-- On the negative normal space for {lean}`g`, the change of fibre metric is the projection onto
the negative normal space for {lean}`g'` along the positive normal space for {lean}`g'`. -/
theorem normalMetricChange_apply_of_mem_negativeNormalSpace {s : S}
    {v : i.isImmersion.NormalSpace s hn}
    (hv : v ∈ h.negativeNormalSpace hn g s) :
    h.normalMetricChange hn g g' s v = h.negativeNormalProjection hn g' s v := by
  simpa only [normalMetricChange, negativeNormalProjection_def] using
    Submodule.splittingEquiv_apply_of_mem_left _ _ _ _ hv

/-- On the positive normal space for {lean}`g`, the change of fibre metric is the projection onto
the positive normal space for {lean}`g'` along the negative normal space for {lean}`g'`. -/
theorem normalMetricChange_apply_of_mem_positiveNormalSpace {s : S}
    {v : i.isImmersion.NormalSpace s hn}
    (hv : v ∈ h.positiveNormalSpace hn g s) :
    h.normalMetricChange hn g g' s v = v - h.negativeNormalProjection hn g' s v :=
  (Submodule.splittingEquiv_apply_of_mem_right _ _ _ _ hv).trans
    (h.projection_positiveNormalSpace_apply hn g' v)

/-- The change of fibre metric projects the negative part of {lean}`v` for {lean}`g` onto the
negative normal space for {lean}`g'`, and its positive part onto the positive normal space for
{lean}`g'`. -/
theorem normalMetricChange_apply (s : S) (v : i.isImmersion.NormalSpace s hn) :
    h.normalMetricChange hn g g' s v =
      h.negativeNormalProjection hn g' s (h.negativeNormalProjection hn g s v) +
        (v - h.negativeNormalProjection hn g s v -
          h.negativeNormalProjection hn g' s (v - h.negativeNormalProjection hn g s v)) := by
  rw [normalMetricChange, Submodule.splittingEquiv_apply, ← h.negativeNormalProjection_def hn g,
    ← h.negativeNormalProjection_def hn g', h.projection_positiveNormalSpace_apply hn g,
    h.projection_positiveNormalSpace_apply hn g']

/-- On the negative normal space for {lean}`g'`, the inverse change of fibre metric is the
projection onto the negative normal space for {lean}`g` along the positive normal space for
{lean}`g'`. -/
theorem normalMetricChange_symm_apply_of_mem_negativeNormalSpace {s : S}
    {v : i.isImmersion.NormalSpace s hn} (hv : v ∈ h.negativeNormalSpace hn g' s) :
    (h.normalMetricChange hn g g' s).symm v =
      (h.negativeNormalSpace hn g s).projection (h.positiveNormalSpace hn g' s)
        (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g g' s) v :=
  Submodule.splittingEquiv_symm_apply_of_mem_left _ _ _ _ hv

/-- On the positive normal space for {lean}`g'`, the inverse change of fibre metric is the
projection onto the positive normal space for {lean}`g` along the negative normal space for
{lean}`g'`. -/
theorem normalMetricChange_symm_apply_of_mem_positiveNormalSpace {s : S}
    {v : i.isImmersion.NormalSpace s hn} (hv : v ∈ h.positiveNormalSpace hn g' s) :
    (h.normalMetricChange hn g g' s).symm v =
      (h.positiveNormalSpace hn g s).projection (h.negativeNormalSpace hn g' s)
        (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g' g s).symm v :=
  Submodule.splittingEquiv_symm_apply_of_mem_right _ _ _ _ hv

/-- The inverse change of fibre metric projects the negative part of {lean}`v` for {lean}`g'` onto
the negative normal space for {lean}`g` along the positive normal space for {lean}`g'`, and its
positive part onto the positive normal space for {lean}`g` along the negative normal space for
{lean}`g'`. -/
theorem normalMetricChange_symm_apply (s : S) (v : i.isImmersion.NormalSpace s hn) :
    (h.normalMetricChange hn g g' s).symm v =
      (h.negativeNormalSpace hn g s).projection (h.positiveNormalSpace hn g' s)
          (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g g' s)
          (h.negativeNormalProjection hn g' s v) +
        (h.positiveNormalSpace hn g s).projection (h.negativeNormalSpace hn g' s)
          (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g' g s).symm
          (v - h.negativeNormalProjection hn g' s v) := by
  rw [normalMetricChange, Submodule.splittingEquiv_symm_apply,
    ← h.negativeNormalProjection_def hn g', h.projection_positiveNormalSpace_apply hn g']

/-- *A change of fibre metric carries the negative normal space for {lean}`g` onto the negative
normal space for {lean}`g'`.* In particular the two negative normal spaces are isomorphic. -/
theorem map_negativeNormalSpace_normalMetricChange (s : S) :
    (h.negativeNormalSpace hn g s).map (h.normalMetricChange hn g g' s : _ →ₗ[ℝ] _) =
      h.negativeNormalSpace hn g' s :=
  Submodule.map_splittingEquiv_left _ _ _ _

/-- *A change of fibre metric carries the positive normal space for {lean}`g` onto the positive
normal space for {lean}`g'`.* In particular the two positive normal spaces are isomorphic. -/
theorem map_positiveNormalSpace_normalMetricChange (s : S) :
    (h.positiveNormalSpace hn g s).map (h.normalMetricChange hn g g' s : _ →ₗ[ℝ] _) =
      h.positiveNormalSpace hn g' s :=
  Submodule.map_splittingEquiv_right _ _ _ _

/-- Keeping the fibre metric is the identity. -/
@[simp]
theorem normalMetricChange_self (s : S) :
    h.normalMetricChange hn g g s = LinearEquiv.refl ℝ (i.isImmersion.NormalSpace s hn) :=
  Submodule.splittingEquiv_self _

end Pointwise

section Smooth

variable [FiniteDimensional ℝ E'] [IsManifold J 1 S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- *A change of fibre metric is a $`C^k` automorphism of the normal bundle.* Let {lean}`i` be a
nondegenerate critical submanifold of {lean}`f`, with {lean}`f` of class $`C^{k+2}` along it and
$`k \le n`, and let {lean}`g` and {lean}`g'` be fibre metrics on its normal spaces. In the preferred
normal-bundle trivialization $`e` at {lean}`s₀`, with fibre model {lean}`P`, suppose {lean}`g` and
{lean}`g'` are read as $`C^k` families {lean}`G` and {lean}`G'` of bilinear forms on {lean}`P` over
a set {lean}`U`. Then over the intersection of {lean}`U` with the base set of $`e`, the change of
fibre metric {name}`normalMetricChange` from {lean}`g` to {lean}`g'` and its inverse are given by
$`C^k` families $`A` and $`B` of operators on {lean}`P`. The automorphism carries the negative
and positive normal spaces for {lean}`g` onto those for {lean}`g'`
({name}`map_negativeNormalSpace_normalMetricChange`,
{name}`map_positiveNormalSpace_normalMetricChange`). -/
theorem exists_contMDiffOn_normalMetricChange {k : ℕ∞ω} [IsManifold I (k + 2) M]
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (g g' : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    (hk : k ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) (k + 2) f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (s₀ : S)
    {U : Set S} {G G' : S → P →L[ℝ] P →L[ℝ] ℝ}
    (hG : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G U)
    (hG' : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G' U)
    (hGg : haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet, ∀ u v,
      G s u v = g.inner s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
        ((i.normalSpaceTrivialization hn hdim s₀).symm s v))
    (hGg' : haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet, ∀ u v,
      G' s u v = g'.inner s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
        ((i.normalSpaceTrivialization hn hdim s₀).symm s v)) :
    haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
    ∃ A B : S → P →L[ℝ] P,
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k A (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet) ∧
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k B (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet) ∧
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet, ∀ u,
        (i.normalSpaceTrivialization hn hdim s₀).symm s (A s u) =
            h.normalMetricChange hn g g' s ((i.normalSpaceTrivialization hn hdim s₀).symm s u) ∧
          (i.normalSpaceTrivialization hn hdim s₀).symm s (B s u) =
            (h.normalMetricChange hn g g' s).symm
              ((i.normalSpaceTrivialization hn hdim s₀).symm s u) := by
  have : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
  set e := i.normalSpaceTrivialization hn hdim s₀
  set V := U ∩ e.baseSet
  obtain ⟨p, hp, hps⟩ :=
    h.exists_contMDiffOn_negativeNormalProjection hn g hk hf hdim s₀ hG hGg
  obtain ⟨p', hp', hps'⟩ :=
    h.exists_contMDiffOn_negativeNormalProjection hn g' hk hf hdim s₀ hG' hGg'
  -- In the trivialization, the change of metric is `p' ∘ p + (1 - p') ∘ (1 - p)`.
  set A : S → P →L[ℝ] P := fun s ↦ (p' s).comp (p s) + (1 - p' s).comp (1 - p s)
  have hsub {q : S → P →L[ℝ] P} (hq : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k q V) :
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k (fun s ↦ 1 - q s) V :=
    fun s hs ↦ ContDiff.comp_contMDiffWithinAt (f := q) (g := fun T : P →L[ℝ] P ↦ 1 - T)
      (contDiff_const.sub contDiff_id) (hq s hs)
  have hA : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k A V :=
    (hp'.clm_comp hp).add ((hsub hp').clm_comp (hsub hp))
  -- An endomorphism `T` of the normal space at `s`, read in the trivialization.
  let C (s : S) (hs : s ∈ V) (T : Module.End ℝ (i.isImmersion.NormalSpace s hn)) : P →L[ℝ] P :=
    LinearMap.toContinuousLinearMap ((e.linearEquivAt ℝ s hs.2).conj T)
  have hC (s : S) (hs : s ∈ V) (T : Module.End ℝ (i.isImmersion.NormalSpace s hn)) (u : P) :
      e.symm s (C s hs T u) = T (e.symm s u) := by
    simp only [C, LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply,
      ← Trivialization.linearEquivAt_symm_apply (R := ℝ) e s hs.2, LinearEquiv.symm_apply_apply]
  have hAC (s : S) (hs : s ∈ V) : A s = C s hs (h.normalMetricChange hn g g' s) := by
    set L := e.linearEquivAt ℝ s hs.2
    have hL (w : P) : L.symm w = e.symm s w := Trivialization.linearEquivAt_symm_apply ..
    obtain ⟨-, -, -, -, -, hpe⟩ := hps s hs
    obtain ⟨-, -, -, -, -, hpe'⟩ := hps' s hs
    have hpL (w : P) : L.symm (p s w) = h.negativeNormalProjection hn g s (L.symm w) := by
      rw [hL, hL, hpe]
    have hpL' (w : P) : L.symm (p' s w) = h.negativeNormalProjection hn g' s (L.symm w) := by
      rw [hL, hL, hpe']
    ext u
    apply L.symm.injective
    rw [hL (C s hs _ u), hC s hs, ← hL, LinearEquiv.coe_toLinearMap]
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_add,
      map_sub, hpL, hpL', normalMetricChange_apply]
    abel
  -- The change of metric read in the trivialization is a bijection, hence invertible, so its
  -- inverse is `C^k` as well and is the inverse change of metric read in the trivialization.
  have hAu (s : S) (hs : s ∈ V) : IsUnit (A s) := by
    rw [hAC s hs, ContinuousLinearMap.isUnit_iff_bijective]
    convert ((e.linearEquivAt ℝ s hs.2).symm ≪≫ₗ h.normalMetricChange hn g g' s ≪≫ₗ
      e.linearEquivAt ℝ s hs.2).bijective using 1
    ext u
    simp only [C, LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  refine ⟨A, fun s ↦ Ring.inverse (A s), hA, fun s hs ↦ ?_, fun s hs u ↦ ⟨?_, ?_⟩⟩
  · have hinv := contDiffAt_ringInverse ℝ (n := k) (hAu s hs).unit
    rw [IsUnit.unit_spec] at hinv
    exact hinv.comp_contMDiffWithinAt (hA s hs)
  · rw [hAC s hs, hC s hs, LinearEquiv.coe_toLinearMap]
  · beta_reduce
    rw [LinearEquiv.eq_symm_apply, ← LinearEquiv.coe_toLinearMap, ← hC s hs, ← hAC s hs,
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hAu s hs), one_apply_eq_self]

end Smooth

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
