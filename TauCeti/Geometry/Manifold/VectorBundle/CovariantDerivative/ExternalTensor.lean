/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The connection on an external tensor product

Let $`\nabla^1` be a connection on a vector bundle $`V` over $`M` and $`\nabla^2` one on a vector
bundle $`W` over $`N`. The external tensor product $`V \boxtimes W` over $`M \times N`
({name}`TauCeti.ExternalTensor`) is the tensor product of the pullbacks of $`V` and $`W` along the
two projections, so the pullbacks of $`\nabla^1` and $`\nabla^2`
({name}`CovariantDerivative.pullback`) induce a connection on it
({name}`CovariantDerivative.tensorProduct`): the *external tensor product connection*
$`\nabla^1 \boxtimes \nabla^2 = \nabla^1 \otimes 1 + 1 \otimes \nabla^2`
({forward}`CovariantDerivative.externalTensor`). On the section $`(x, y) \mapsto s x \otimes t y` it
is given by the Leibniz rule

$`(\nabla^1 \boxtimes \nabla^2)_{(u, v)} (s \otimes t) = \nabla^1_u s \otimes t + s \otimes \nabla^2_v t`

({forward}`CovariantDerivative.externalTensor_tmul_apply`): the first factor is differentiated only
along $`M` and the second only along $`N`
({forward}`CovariantDerivative.externalTensor_tmul_apply_mk_zero`,
{forward}`CovariantDerivative.externalTensor_tmul_apply_zero_mk`), and this Leibniz rule
characterizes it among the connections on $`V \boxtimes W`
({forward}`CovariantDerivative.eq_externalTensor`), by comparison on the local frame
$`e_i \otimes f_j` induced by local frames of $`V` and $`W`. Smooth connections give a smooth
external tensor product connection
({forward}`CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`), since the pullback
of a smooth connection along a smooth map is smooth
({name}`CovariantDerivative.contMDiffCovariantDerivative_pullback`).

This is the connection on $`V \boxtimes W` used to build the Laplacian of an external product of
elliptic operators, whose rough Laplacian is the sum of the rough Laplacians of the factors.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (induced connections on tensor bundles and the product rule).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul 𝕜 (W y)]
  [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle 1 G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

/-- The *external tensor product* $`\nabla^1 \boxtimes \nabla^2` of a connection $`\nabla^1` on
{lean}`V` over {lean}`M` and a connection $`\nabla^2` on {lean}`W` over {lean}`N`: the connection on
$`V \boxtimes W` over $`M \times N` induced on the tensor product of the pullbacks of {lean}`V` and
{lean}`W` along the projections by the pullbacks of $`\nabla^1` and $`\nabla^2`. It is characterized
by the Leibniz rule {forward}`externalTensor_tmul_apply`. -/
def externalTensor :
    CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) :=
  (cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd)

/-- The external tensor product connection is the tensor product of the pullbacks of the two
connections along the projections. -/
theorem externalTensor_def :
    cov₁.externalTensor cov₂ =
      (cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd) :=
  (rfl)

/-- *The Leibniz rule for the external tensor product connection*: on the section
$`(x, y) \mapsto s x \otimes t y`, with {lean}`s` and {lean}`t` differentiable at {lean}`p.1` and
{lean}`p.2`,
$`(\nabla^1 \boxtimes \nabla^2)_v (s \otimes t) = \nabla^1_{v_1} s \otimes t + s \otimes \nabla^2_{v_2} t`.
-/
theorem externalTensor_tmul_apply {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace (I.prod J) p) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
      (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
        (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p) := by
  -- The factors `q ↦ s q.1` and `q ↦ t q.2` are the pullbacks of `s` and `t` along the
  -- projections, which the pullback connections differentiate along `v.1` and `v.2`. The tangent
  -- space `TangentSpace (I.prod J) p` is the product of those of the factors only after
  -- unfolding, so evaluating `∇s ∘ pr₁` at `v` is closed by `rfl`.
  have h₁ : cov₁.pullback (J := I.prod J) ContinuousMap.fst (fun q ↦ s q.1) p v =
      cov₁ s p.1 v.1 := by
    rw [← show (cov₁ s p.1).comp (mfderiv (I.prod J) I Prod.fst p) v = cov₁ s p.1 v.1 by
      rw [mfderiv_fst]; rfl]
    exact congrArg (fun L ↦ L v)
      (cov₁.pullback_apply_comp (J := I.prod J) ContinuousMap.fst mdifferentiableAt_fst hs)
  have h₂ : cov₂.pullback (J := I.prod J) ContinuousMap.snd (fun q ↦ t q.2) p v =
      cov₂ t p.2 v.2 := by
    rw [← show (cov₂ t p.2).comp (mfderiv (I.prod J) J Prod.snd p) v = cov₂ t p.2 v.2 by
      rw [mfderiv_snd]; rfl]
    exact congrArg (fun L ↦ L v)
      (cov₂.pullback_apply_comp (J := I.prod J) ContinuousMap.snd mdifferentiableAt_snd ht)
  rw [externalTensor_def, tensorProduct_tmul_apply _ _
      (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.fst
        (hs.comp p mdifferentiableAt_fst))
      (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.snd
        (ht.comp p mdifferentiableAt_snd)) v, h₁, h₂]

/-- Along a tangent vector $`(v, 0)` of the first factor, the external tensor product connection
differentiates only the first factor:
$`(\nabla^1 \boxtimes \nabla^2)_{(v, 0)} (s \otimes t) = \nabla^1_v s \otimes t`. -/
theorem externalTensor_tmul_apply_mk_zero {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace I p.1) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (cov₁ s p.1 v ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) := by
  rw [cov₁.externalTensor_tmul_apply cov₂ hs ht
      ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2), map_zero, ExternalTensor.tmul_zero,
    add_zero]

/-- Along a tangent vector $`(0, v)` of the second factor, the external tensor product connection
differentiates only the second factor:
$`(\nabla^1 \boxtimes \nabla^2)_{(0, v)} (s \otimes t) = s \otimes \nabla^2_v t`. -/
theorem externalTensor_tmul_apply_zero_mk {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (v : TangentSpace J p.2) :
    cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((0, v) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v : ExternalTensor 𝕜 V W p) := by
  rw [cov₁.externalTensor_tmul_apply cov₂ hs ht
      ((0, v) : TangentSpace I p.1 × TangentSpace J p.2), map_zero, ExternalTensor.zero_tmul,
    zero_add]

/-- At a section that is not differentiable at {lean}`p`, the external tensor product connection
vanishes. -/
@[simp] theorem externalTensor_eq_zero_of_not_mdifferentiableAt
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q} {p : M × N}
    (hσ : ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    cov₁.externalTensor cov₂ σ p = 0 := by
  rw [externalTensor_def]
  exact tensorProduct_eq_zero_of_not_mdifferentiableAt _ _ hσ

/-- *The Leibniz rule characterizes the external tensor product connection* at a point. If a
connection on $`V \boxtimes W` differentiates the sections $`(x, y) \mapsto s x \otimes t y`, with
$`s` and $`t` differentiable at {lean}`p.1` and {lean}`p.2`, by
$`\nabla_v (s \otimes t) = \nabla^1_{v_1} s \otimes t + s \otimes \nabla^2_{v_2} t`, then it agrees
at {lean}`p` with $`\nabla^1 \boxtimes \nabla^2` on every section differentiable at {lean}`p`. -/
theorem eq_externalTensor_apply
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    {p : M × N}
    (h : ∀ (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 → MDiffAt (T% t) p.2 →
      ∀ v : TangentSpace (I.prod J) p,
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
          (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
            (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p))
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q}
    (hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    cov σ p = cov₁.externalTensor cov₂ σ p := by
  -- Compare the two on the frame `eᵢ ⊗ fⱼ` induced by the trivializations of `V` and `W` at `p`.
  set e := trivializationAt F V p.1
  set e' := trivializationAt G W p.2
  set b₁ := Module.finBasis 𝕜 F
  set b₂ := Module.finBasis 𝕜 G
  have hp : p ∈ e.baseSet ×ˢ e'.baseSet :=
    ⟨mem_baseSet_trivializationAt F V p.1, mem_baseSet_trivializationAt G W p.2⟩
  have hp' : p ∈ (e.externalTensor 𝕜 e').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  refine TauCeti.Manifold.covariantDerivative_eq_of_localFrame_eq (ProjectiveTensor.basis b₁ b₂)
    (e := e.externalTensor 𝕜 e') cov.isCovariantDerivativeOn
    (cov₁.externalTensor cov₂).isCovariantDerivativeOn hp' (fun k ↦ ?_) hσ
  have hs : MDiffAt (T% (e.localFrame b₁ k.1)) p.1 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e b₁ k.1 hp.1).mdifferentiableAt one_ne_zero
  have ht : MDiffAt (T% (e'.localFrame b₂ k.2)) p.2 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e' b₂ k.2 hp.2).mdifferentiableAt one_ne_zero
  have hk := (contMDiffAt_localFrame_of_mem (n := 1) (I := I.prod J) _
    (ProjectiveTensor.basis b₁ b₂) k hp').mdifferentiableAt one_ne_zero
  -- Near `p` the frame vector `eᵢ ⊗ fⱼ` is the pure tensor of the frame sections, on which both
  -- connections follow the Leibniz rule.
  have heq : ∀ᶠ q in 𝓝 p,
      (e.externalTensor 𝕜 e').localFrame (ProjectiveTensor.basis b₁ b₂) k q =
        (e.localFrame b₁ k.1 q.1 ⊗ₜ[𝕜] e'.localFrame b₂ k.2 q.2 : ExternalTensor 𝕜 V W q) := by
    filter_upwards [(e.open_baseSet.prod e'.open_baseSet).mem_nhds hp] with q hq
    exact e.localFrame_externalTensor e' b₁ b₂ hq k
  rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq,
    (cov₁.externalTensor cov₂).isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq]
  ext v
  exact (h _ _ hs ht v).trans (cov₁.externalTensor_tmul_apply cov₂ hs ht v).symm

/-- *The Leibniz rule characterizes the external tensor product connection.* A connection on
$`V \boxtimes W` that differentiates the sections $`(x, y) \mapsto s x \otimes t y` of
differentiable $`s` and $`t` by
$`\nabla_v (s \otimes t) = \nabla^1_{v_1} s \otimes t + s \otimes \nabla^2_{v_2} t` and vanishes on
sections that are not differentiable at the base point is $`\nabla^1 \boxtimes \nabla^2`. -/
theorem eq_externalTensor
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    (h : ∀ (p : M × N) (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 →
      MDiffAt (T% t) p.2 → ∀ v : TangentSpace (I.prod J) p,
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p v =
          (cov₁ s p.1 v.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) +
            (s p.1 ⊗ₜ[𝕜] cov₂ t p.2 v.2 : ExternalTensor 𝕜 V W p))
    (h₀ : ∀ (σ : Π q : M × N, ExternalTensor 𝕜 V W q) (p : M × N),
      ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
        (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p →
        cov σ p = 0) :
    cov = cov₁.externalTensor cov₂ := by
  ext σ p : 3
  by_cases hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
    (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p
  · exact cov₁.eq_externalTensor_apply cov₂ (h p) hσ
  · rw [h₀ σ p hσ, cov₁.externalTensor_eq_zero_of_not_mdifferentiableAt cov₂ hσ]

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- The external tensor product of smooth connections is smooth. -/
instance instContMDiffCovariantDerivativeExternalTensor :
    ContMDiffCovariantDerivative (cov₁.externalTensor cov₂) ∞ :=
  haveI := cov₁.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.fst : C(M × N, M))) contMDiff_fst
  haveI := cov₂.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.snd : C(M × N, N))) contMDiff_snd
  inferInstanceAs (ContMDiffCovariantDerivative
    ((cov₁.pullback ContinuousMap.fst).tensorProduct (cov₂.pullback ContinuousMap.snd)) ∞)

end CovariantDerivative
