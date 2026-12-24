/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# External tensor products of vector bundles

Let $`V \to M` and $`W \to N` be finite-rank vector bundles over a complete nontrivially normed
field $`\mathbb{k}`. Their *external tensor product* $`V \boxtimes W` is the vector bundle over
$`M \times N` with fibre $`V x \otimes_{\mathbb{k}} W y` over $`(x, y)`
({forward_lean}`TauCeti.ExternalTensor 𝕜 V W`). It is the tensor product of the pullbacks of
$`V` and $`W` along the two projections of $`M \times N`, so it is a topological vector bundle
modelled on the projective tensor product of the model fibres, and a $`C^n` vector bundle on
$`M \times N` when $`V` and $`W` are $`C^n` vector bundles.

For sections $`s` of $`V` and $`t` of $`W`, the section $`(x, y) \mapsto s x \otimes t y` of
$`V \boxtimes W` ({forward}`ContMDiffSection.externalTensor`, and
{forward}`TauCeti.ExternalTensor.contMDiff_totalSpace_tmul` for its total-space form) is $`C^n` when
$`s` and $`t` are, and differentiable at $`(x, y)` when $`s` is at $`x` and $`t` at $`y`
({forward}`TauCeti.ExternalTensor.mdifferentiableAt_totalSpace_tmul`), and it is supported in the
product of their supports ({forward}`ContMDiffSection.tsupport_externalTensor_subset`). Its
regularity is read at each point in the trivialization of $`V \boxtimes W` induced by those of $`V`
and $`W` there, where its coordinates are the pure tensors of those of $`s` and $`t`, so it needs no
regularity of the transition maps of $`V` and $`W`. Likewise the local frame of that trivialization
consists of the pure tensors of the local frames of $`V` and $`W`
({forward}`Bundle.Trivialization.localFrame_externalTensor`). Scalar functions on the factors pass
through the external tensor product of sections: $`(f s) \otimes (g t) = (f(x) g(y)) (s \otimes t)`
({forward}`ContMDiffSection.smul_externalTensor_smul`).

External tensor products are the coefficient bundles of distributional kernels: an operator from
sections of $`W` to distributional sections of a bundle over $`M` has a kernel on $`M \times N`
whose tests are the sections of an external tensor product.

## Main definitions

* {forward_lean}`TauCeti.ExternalTensor 𝕜 V W`: the external tensor product of $`V` and $`W`.
* {forward}`ContMDiffSection.externalTensor` of $`s` and $`t`: the section
  $`(x, y) \mapsto s(x) \otimes t(y)`.
* {forward}`TauCeti.ExternalTensor.rTensor` of $`\varphi`: the fibrewise isomorphism
  $`\varphi \otimes id : V \boxtimes W \cong V' \boxtimes W` induced by fibrewise linear
  equivalences $`\varphi x : V x \simeq V' x`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_ (2nd ed.), Chapter 10 (constructions of vector
  bundles from pullbacks and tensor products).
-/

public noncomputable section

open Bundle Set
open scoped Manifold TensorProduct ContDiff

namespace TauCeti

section Defs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  (W : N → Type*) [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)]

/-- The *external tensor product* $`V \boxtimes W` of bundles {lean}`V` over {lean}`M` and {lean}`W`
over {lean}`N`: the bundle over $`M \times N` whose fibre over $`(x, y)` is
$`V x \otimes_{\mathbb{k}} W y`. It is the tensor product of the pullbacks of {lean}`V` and
{lean}`W` along the two projections. -/
abbrev ExternalTensor (p : M × N) : Type _ :=
  ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p ⊗[𝕜] ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p

/-- The fibres of an external tensor product carry their module topology. For finite-rank
bundles this is the topology of the fibre as a finite-dimensional vector space. -/
instance (p : M × N) : TopologicalSpace (ExternalTensor 𝕜 V W p) :=
  moduleTopology 𝕜 _

instance (p : M × N) : IsModuleTopology 𝕜 (ExternalTensor 𝕜 V W p) :=
  ⟨rfl⟩

variable {𝕜 V W} in
/-- Scalars pull out of both factors of a pure tensor in a fibre of $`V \boxtimes W`:
$`(a \cdot v) \otimes (b \cdot w) = (a \cdot b) \cdot (v \otimes w)` for $`v \in V x` and
$`w \in W y`. The fibres of $`V \boxtimes W` are tensor products of fibres of pullback bundles, so
this form applies directly to vectors of $`V x` and $`W y`, where
{name}`TensorProduct.smul_tmul_smul` would need the scalar actions on the pullback fibres. -/
theorem ExternalTensor.smul_tmul_smul {p : M × N} (a b : 𝕜) (v : V p.1) (w : W p.2) :
    ((a • v) ⊗ₜ[𝕜] (b • w) : ExternalTensor 𝕜 V W p) =
      (a * b) • (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) := by
  let m := TensorProduct.mk 𝕜 (((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)
  calc ((a • v) ⊗ₜ[𝕜] (b • w) : ExternalTensor 𝕜 V W p) = a • m v (b • w) :=
        LinearMap.map_smul₂ m a v (b • w)
    _ = a • b • m v w := congrArg (a • ·) (map_smul (m v) b w)
    _ = (a * b) • (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) := smul_smul a b _

/-! The following forms of {name}`TensorProduct.tmul_zero`, {name}`TensorProduct.sub_tmul` and the
like are stated for vectors of $`V(p_1)` and $`W(p_2)`, as {forward}`ExternalTensor.smul_tmul_smul`
is, so that they rewrite pure tensors in a fibre of $`V \boxtimes W` whose factors are not
syntactically in the pullback fibres. -/

variable {𝕜 V W} {p : M × N}

/-- $`v \otimes 0 = 0` in a fibre of $`V \boxtimes W`, for $`v \in V x`. -/
@[simp]
theorem ExternalTensor.tmul_zero (v : V p.1) :
    (v ⊗ₜ[𝕜] (0 : W p.2) : ExternalTensor 𝕜 V W p) = 0 :=
  TensorProduct.tmul_zero _ _

/-- $`0 \otimes w = 0` in a fibre of $`V \boxtimes W`, for $`w \in W y`. -/
@[simp]
theorem ExternalTensor.zero_tmul (w : W p.2) :
    ((0 : V p.1) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = 0 :=
  TensorProduct.zero_tmul _ _

/-- $`(-v) \otimes w = -(v \otimes w)` in a fibre of $`V \boxtimes W`, for $`v \in V x` and
$`w \in W y`. -/
theorem ExternalTensor.neg_tmul (v : V p.1) (w : W p.2) :
    ((-v) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = -(v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.neg_tmul _ _

/-- $`v \otimes (-w) = -(v \otimes w)` in a fibre of $`V \boxtimes W`, for $`v \in V x` and
$`w \in W y`. -/
theorem ExternalTensor.tmul_neg (v : V p.1) (w : W p.2) :
    (v ⊗ₜ[𝕜] (-w) : ExternalTensor 𝕜 V W p) = -(v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.tmul_neg _ _

/-- $`(v_1 + v_2) \otimes w = v_1 \otimes w + v_2 \otimes w` in a fibre of $`V \boxtimes W`, for
$`v_i \in V x` and $`w \in W y`. -/
theorem ExternalTensor.add_tmul (v₁ v₂ : V p.1) (w : W p.2) :
    ((v₁ + v₂) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (v₁ ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) + (v₂ ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.add_tmul _ _ _

/-- $`v \otimes (w_1 + w_2) = v \otimes w_1 + v \otimes w_2` in a fibre of $`V \boxtimes W`, for
$`v \in V x` and $`w_i \in W y`. -/
theorem ExternalTensor.tmul_add (v : V p.1) (w₁ w₂ : W p.2) :
    (v ⊗ₜ[𝕜] (w₁ + w₂) : ExternalTensor 𝕜 V W p) =
      (v ⊗ₜ[𝕜] w₁ : ExternalTensor 𝕜 V W p) + (v ⊗ₜ[𝕜] w₂ : ExternalTensor 𝕜 V W p) :=
  TensorProduct.tmul_add _ _ _

/-- $`(v_1 - v_2) \otimes w = v_1 \otimes w - v_2 \otimes w` in a fibre of $`V \boxtimes W`, for
$`v_i \in V x` and $`w \in W y`. -/
theorem ExternalTensor.sub_tmul (v₁ v₂ : V p.1) (w : W p.2) :
    ((v₁ - v₂) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (v₁ ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) - (v₂ ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.sub_tmul _ _ _

/-- $`v \otimes (w_1 - w_2) = v \otimes w_1 - v \otimes w_2` in a fibre of $`V \boxtimes W`, for
$`v \in V x` and $`w_i \in W y`. -/
theorem ExternalTensor.tmul_sub (v : V p.1) (w₁ w₂ : W p.2) :
    (v ⊗ₜ[𝕜] (w₁ - w₂) : ExternalTensor 𝕜 V W p) =
      (v ⊗ₜ[𝕜] w₁ : ExternalTensor 𝕜 V W p) - (v ⊗ₜ[𝕜] w₂ : ExternalTensor 𝕜 V W p) :=
  TensorProduct.tmul_sub _ _ _

/-- $`(\sum_i v_i) \otimes w = \sum_i v_i \otimes w` in a fibre of $`V \boxtimes W`, for
$`v_i \in V x` and $`w \in W y`. -/
theorem ExternalTensor.sum_tmul {ι : Type*} (s : Finset ι) (v : ι → V p.1) (w : W p.2) :
    ((∑ i ∈ s, v i : V p.1) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      ∑ i ∈ s, (v i ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.sum_tmul _ _ _

/-- $`v \otimes (\sum_i w_i) = \sum_i v \otimes w_i` in a fibre of $`V \boxtimes W`, for
$`v \in V x` and $`w_i \in W y`. -/
theorem ExternalTensor.tmul_sum {ι : Type*} (s : Finset ι) (v : V p.1) (w : ι → W p.2) :
    (v ⊗ₜ[𝕜] (∑ i ∈ s, w i : W p.2) : ExternalTensor 𝕜 V W p) =
      ∑ i ∈ s, (v ⊗ₜ[𝕜] w i : ExternalTensor 𝕜 V W p) :=
  TensorProduct.tmul_sum _ _ _

/-- $`a \cdot (v \otimes w) = (a \cdot v) \otimes w` in a fibre of $`V \boxtimes W`, for
$`v \in V x` and $`w \in W y`. -/
theorem ExternalTensor.smul_tmul' (a : 𝕜) (v : V p.1) (w : W p.2) :
    a • (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = ((a • v) ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.smul_tmul' _ _ _

/-- $`v \otimes (a \cdot w) = a \cdot (v \otimes w)` in a fibre of $`V \boxtimes W`, for
$`v \in V x` and $`w \in W y`. -/
@[simp]
theorem ExternalTensor.tmul_smul (a : 𝕜) (v : V p.1) (w : W p.2) :
    (v ⊗ₜ[𝕜] (a • w) : ExternalTensor 𝕜 V W p) = a • (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  map_smul (TensorProduct.mk 𝕜 (((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) v) a w

/-- Two linear maps out of a fibre of $`V \boxtimes W` agree when they agree on the pure tensors
$`v \otimes w` of vectors $`v \in V x` and $`w \in W y`. This is {name}`TensorProduct.ext'` stated
for vectors of {lean}`V p.1` and {lean}`W p.2` rather than of the pullback fibres. -/
@[ext]
theorem ExternalTensor.linearMap_ext {P : Type*} [AddCommMonoid P] [Module 𝕜 P]
    {f g : ExternalTensor 𝕜 V W p →ₗ[𝕜] P}
    (h : ∀ (v : V p.1) (w : W p.2),
      f (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = g (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p)) :
    f = g :=
  TensorProduct.ext' h

variable [∀ x, TopologicalSpace (V x)] [∀ y, TopologicalSpace (W y)]
  {A : Type*} [Semiring A] [Algebra 𝕜 A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousSMul 𝕜 A]

/-- The map $`v \otimes w \mapsto \ell(v) \cdot \ell'(w)` on the fibre $`V x \otimes W y` of
$`V \boxtimes W` over $`(x, y)`, for continuous linear maps {lean}`ℓ` on {lean}`V x` and {lean}`ℓ'`
on {lean}`W y` with values in a topological algebra {lean}`A`. It is continuous because the fibres
of $`V \boxtimes W` carry their module topology. -/
def ExternalTensor.liftMul {x : M} {y : N} (ℓ : V x →L[𝕜] A) (ℓ' : W y →L[𝕜] A) :
    ExternalTensor 𝕜 V W (x, y) →L[𝕜] A where
  toLinearMap := TensorProduct.lift ((LinearMap.mul 𝕜 A).compl₁₂
    (ℓ : V x →ₗ[𝕜] A) (ℓ' : W y →ₗ[𝕜] A))
  cont := IsModuleTopology.continuous_of_linearMap _

@[simp]
theorem ExternalTensor.liftMul_tmul {x : M} {y : N} (ℓ : V x →L[𝕜] A) (ℓ' : W y →L[𝕜] A)
    (v : V x) (w : W y) :
    ExternalTensor.liftMul ℓ ℓ' (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (x, y)) = ℓ v * ℓ' w :=
  TensorProduct.lift.tmul _ _

end Defs

section RTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N]
  {V V' : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] (φ : ∀ x, V x ≃ₗ[𝕜] V' x)

variable (W) in
/-- The fibre over {lean}`p` of the isomorphism
$`\varphi \otimes id : V \boxtimes W \cong V' \boxtimes W` of external tensor products induced by
fibrewise linear equivalences $`\varphi x : V x \simeq V' x` ({name}`LinearEquiv.rTensor`). -/
def ExternalTensor.rTensor (p : M × N) : ExternalTensor 𝕜 V W p ≃ₗ[𝕜] ExternalTensor 𝕜 V' W p :=
  LinearEquiv.rTensor _ (φ p.1)

/-- $`\varphi \otimes id` sends a pure tensor $`v \otimes w` to $`\varphi v \otimes w`. -/
@[simp]
theorem ExternalTensor.rTensor_tmul {p : M × N} (v : V p.1) (w : W p.2) :
    ExternalTensor.rTensor W φ p (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (φ p.1 v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V' W p) :=
  LinearEquiv.rTensor_tmul ..

/-- The inverse of $`\varphi \otimes id` is $`\varphi^{-1} \otimes id`. -/
theorem ExternalTensor.rTensor_symm (p : M × N) :
    (ExternalTensor.rTensor W φ p).symm = ExternalTensor.rTensor W (fun x ↦ (φ x).symm) p :=
  (rfl)

/-- The inverse of $`\varphi \otimes id` sends a pure tensor $`v' \otimes w` to
$`\varphi^{-1} v' \otimes w`. -/
@[simp]
theorem ExternalTensor.rTensor_symm_tmul {p : M × N} (v' : V' p.1) (w : W p.2) :
    (ExternalTensor.rTensor W φ p).symm (v' ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V' W p) =
      ((φ p.1).symm v' ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) :=
  rTensor_tmul (fun x ↦ (φ x).symm) v' w

end RTensor

end TauCeti

namespace Bundle.Trivialization

open TauCeti

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (t' : Trivialization G (π G W)) [MemTrivializationAtlas t']

/-- The trivialization of the external tensor product $`V \boxtimes W` over $`U \times U'` induced
by trivializations of {lean}`V` over $`U` and of {lean}`W` over $`U'`: it reads $`v \otimes w` as
$`t v \otimes t' w`. -/
def externalTensor :
    Trivialization (ProjectiveTensor 𝕜 F G) (π (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)) :=
  (t.pullback (ContinuousMap.fst : C(M × N, M))).tensorProduct 𝕜
    (t'.pullback (ContinuousMap.snd : C(M × N, N)))

instance : MemTrivializationAtlas (t.externalTensor 𝕜 t') :=
  inferInstanceAs (MemTrivializationAtlas
    ((t.pullback (ContinuousMap.fst : C(M × N, M))).tensorProduct 𝕜
      (t'.pullback (ContinuousMap.snd : C(M × N, N)))))

variable {𝕜 t t'}

/-- The base set of the trivialization of $`V \boxtimes W` induced by {lean}`t` and {lean}`t'` is
the product of their base sets. -/
@[simp]
theorem baseSet_externalTensor : (t.externalTensor 𝕜 t').baseSet = t.baseSet ×ˢ t'.baseSet := by
  rw [externalTensor, baseSet_tensorProduct, prod_baseSet_eq_inter_pullback]

/-- Over the product of the base sets, the trivialization of $`V \boxtimes W` induced by {lean}`t`
and {lean}`t'` reads the pure tensor $`v \otimes w` of vectors $`v \in V x` and $`w \in W y` as
$`t v \otimes t' w`. -/
@[simp]
theorem externalTensor_apply_mk_tmul {p : M × N} (hp : p ∈ t.baseSet ×ˢ t'.baseSet) (v : V p.1)
    (w : W p.2) :
    t.externalTensor 𝕜 t' ⟨p, (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p)⟩ =
      (p, ProjectiveTensor.mk ((t ⟨p.1, v⟩).2 ⊗ₜ[𝕜] (t' ⟨p.2, w⟩).2)) := by
  refine (Bundle.Trivialization.tensorProduct_apply_mk_tmul
    (e₁ := t.pullback (ContinuousMap.fst : C(M × N, M)))
    (e₂ := t'.pullback (ContinuousMap.snd : C(M × N, N)))
    (by rwa [prod_baseSet_eq_inter_pullback] at hp) v w).trans ?_
  -- The pulled-back trivializations read `v` and `w` as `t` and `t'` do at `p.1` and `p.2`.
  simp only [pullback_apply]
  rfl

/-- Over the product of the base sets, the trivialization of $`V \boxtimes W` induced by {lean}`t`
and {lean}`t'` reads the pure tensor $`v \otimes w` as the pure tensor of the readings of {lean}`v`
by {lean}`t` and of {lean}`w` by {lean}`t'`. -/
theorem continuousLinearMapAt_externalTensor_tmul {p : M × N}
    (hp : p ∈ t.baseSet ×ˢ t'.baseSet) (v : V p.1) (w : W p.2) :
    (t.externalTensor 𝕜 t').continuousLinearMapAt 𝕜 p (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      ProjectiveTensor.mk
        (t.continuousLinearMapAt 𝕜 p.1 v ⊗ₜ[𝕜] t'.continuousLinearMapAt 𝕜 p.2 w) := by
  rw [continuousLinearMapAt_apply_of_mem (R := 𝕜) (t.externalTensor 𝕜 t')
      (by rwa [baseSet_externalTensor]),
    externalTensor_apply_mk_tmul hp, continuousLinearMapAt_apply_of_mem (R := 𝕜) t hp.1,
    continuousLinearMapAt_apply_of_mem (R := 𝕜) t' hp.2]

/-- Over the product of the base sets, the trivialization of $`V \boxtimes W` induced by {lean}`t`
and {lean}`t'` reads the pure tensor $`v \otimes w` of model vectors back as
$`t^{-1} v \otimes t'^{-1} w`. -/
theorem externalTensor_symm_apply_tmul {p : M × N} (hp : p ∈ t.baseSet ×ˢ t'.baseSet) (v : F)
    (w : G) :
    (t.externalTensor 𝕜 t').symm p (ProjectiveTensor.mk (v ⊗ₜ[𝕜] w)) =
      (t.symm p.1 v ⊗ₜ[𝕜] t'.symm p.2 w : ExternalTensor 𝕜 V W p) := by
  rw [externalTensor, Bundle.Trivialization.tensorProduct_symm_apply_tmul
      (by rwa [prod_baseSet_eq_inter_pullback] at hp),
    symm_pullback t ContinuousMap.fst (b := p) (by rw [ContinuousMap.fst_apply]; exact hp.1),
    symm_pullback t' ContinuousMap.snd (b := p) (by rw [ContinuousMap.snd_apply]; exact hp.2)]
  -- The fibres `(fst *ᵖ V) p` and `(snd *ᵖ W) p` of the pullbacks are `V p.1` and `W p.2` by
  -- definition, so both sides are the same pure tensor.
  rfl

variable (t t') in
/-- Over the product of the base sets of trivializations {lean}`t` of {lean}`V` and {lean}`t'` of
{lean}`W`, the local frame of $`V \boxtimes W` induced by {lean}`t.externalTensor 𝕜 t'` and the
basis $`b_i \otimes b'_j` of the model fibre consists of the pure tensors $`t_i \boxtimes t'_j` of
the local frames of {lean}`t` and {lean}`t'`. -/
theorem localFrame_externalTensor {ι κ : Type*} (b : Module.Basis ι 𝕜 F)
    (b' : Module.Basis κ 𝕜 G) {p : M × N} (hp : p ∈ t.baseSet ×ˢ t'.baseSet) (k : ι × κ) :
    (t.externalTensor 𝕜 t').localFrame (ProjectiveTensor.basis b b') k p =
      (t.localFrame b k.1 p.1 ⊗ₜ[𝕜] t'.localFrame b' k.2 p.2 : ExternalTensor 𝕜 V W p) := by
  have hp' : p ∈ (t.externalTensor 𝕜 t').baseSet := by
    rwa [baseSet_externalTensor]
  rw [localFrame_apply_of_mem_baseSet _ _ hp', localFrame_apply_of_mem_baseSet _ _ hp.1,
    localFrame_apply_of_mem_baseSet _ _ hp.2]
  simp only [basisAt, Module.Basis.map_apply, linearEquivAt_symm_apply,
    ProjectiveTensor.basis_apply]
  exact externalTensor_symm_apply_tmul hp _ _

end Bundle.Trivialization

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]

/-- The preferred trivialization of $`V \boxtimes W` at {lean}`p` is the one induced by the
preferred trivializations of {lean}`V` at {lean}`p.1` and of {lean}`W` at {lean}`p.2`. -/
theorem trivializationAt_eq (p : M × N) :
    trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) p =
      (trivializationAt F V p.1).externalTensor 𝕜 (trivializationAt G W p.2) := by
  rw [Trivialization.externalTensor, tensorProduct_trivializationAt]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
  -- The sides differ only by `ContinuousMap.fst p` against `p.1` and `ContinuousMap.snd p`
  -- against `p.2`, which agree by definition. Rewriting fails (the motive is not type correct),
  -- because `Trivialization.tensorProduct` takes `MemTrivializationAtlas` instances that depend
  -- on the trivializations being rewritten.
  rfl

/-- *The atlas of $`V \boxtimes W`.* Every atlas trivialization of $`V \boxtimes W` is induced by
atlas trivializations of {lean}`V` and {lean}`W`. -/
theorem exists_eq_externalTensor
    (e : Trivialization (ProjectiveTensor 𝕜 F G)
      (π (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e] :
    ∃ (t : Trivialization F (π F V)) (_ : MemTrivializationAtlas t)
      (t' : Trivialization G (π G W)) (_ : MemTrivializationAtlas t'),
      e = t.externalTensor 𝕜 t' := by
  -- The atlas of a tensor product consists of the tensor products of atlas trivializations, and
  -- the atlas of a pullback of the pullbacks of atlas trivializations.
  obtain ⟨e₁, ⟨⟨t, ht, rfl⟩⟩, e₂, ⟨⟨t', ht', rfl⟩⟩, rfl⟩ :=
    Bundle.TensorProduct.exists_eq_tensorProduct 𝕜 e
  exact ⟨t, ht, t', ht', by rw [Trivialization.externalTensor]⟩

/-- *Vectors in frames.* Over the base set of the trivialization of $`V \boxtimes W` induced by
atlas trivializations {lean}`t` of {lean}`V` and {lean}`t'` of {lean}`W`, a vector {lean}`z` of
$`V \boxtimes W` is the combination of the pure tensors $`t^{-1} b_i \otimes t'^{-1} c_j` of frame
vectors, with coefficients the coordinates of {lean}`z` in the basis $`(b_i \otimes c_j)` of the
model fibre. -/
theorem snd_eq_sum_smul_tmul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
    (t' : Trivialization G (π G W)) [MemTrivializationAtlas t']
    (b : Module.Basis ι 𝕜 F) (c : Module.Basis κ 𝕜 G)
    {z : TotalSpace (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    (hz : z.proj ∈ t.baseSet ×ˢ t'.baseSet) :
    z.snd = ∑ k, (ProjectiveTensor.basis b c).repr ((t.externalTensor 𝕜 t') z).2 k •
      (t.symm z.proj.1 (b k.1) ⊗ₜ[𝕜] t'.symm z.proj.2 (c k.2) : ExternalTensor 𝕜 V W z.proj) := by
  let e := t.externalTensor 𝕜 t'
  have he : z.proj ∈ e.baseSet := by rwa [Trivialization.baseSet_externalTensor]
  conv_lhs => rw [← e.symm_apply_apply_mk he z.snd, ← (ProjectiveTensor.basis b c).sum_repr
    (e ⟨z.proj, z.snd⟩).2, ← e.symmL_apply (R := 𝕜) he, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, e.symmL_apply (R := 𝕜) he, ProjectiveTensor.basis_apply,
    Trivialization.externalTensor_symm_apply_tmul hz]

/-- The preferred frames at {lean}`p₀` of $`V \boxtimes W` read a pure tensor $`v \otimes w` as the
pure tensor of the readings of {lean}`v` and {lean}`w` in the preferred frames of {lean}`V` at
{lean}`p₀.1` and of {lean}`W` at {lean}`p₀.2`. -/
theorem trivializationAt_apply_mk_tmul {p₀ p : M × N}
    (hp : p ∈ (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) p₀).baseSet)
    (v : V p.1) (w : W p.2) :
    (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) p₀
        ⟨p, (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p)⟩).2 =
      ProjectiveTensor.mk ((trivializationAt F V p₀.1 ⟨p.1, v⟩).2 ⊗ₜ[𝕜]
        (trivializationAt G W p₀.2 ⟨p.2, w⟩).2) := by
  rw [trivializationAt_eq, Trivialization.baseSet_externalTensor] at hp
  rw [trivializationAt_eq, Trivialization.externalTensor_apply_mk_tmul hp]

end TauCeti.ExternalTensor

namespace ContMDiffSection

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {J : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {n : WithTop ℕ∞}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul 𝕜 (W y)]

/-- The *external tensor product* $`(x, y) \mapsto s x \otimes t y` of a $`C^n` section {lean}`s` of
{lean}`V` over {lean}`M` and a $`C^n` section {lean}`t` of {lean}`W` over {lean}`N`, a $`C^n`
section of $`V \boxtimes W` over $`M \times N`. -/
def externalTensor (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯) :
    Cₛ^n⟮I.prod J; ProjectiveTensor 𝕜 F G, ExternalTensor 𝕜 V W⟯ where
  toFun p := s p.1 ⊗ₜ[𝕜] t p.2
  -- The pullbacks of `s` and `t` along the projections are `p ↦ s p.1` and `p ↦ t p.2`; the
  -- closing `rfl` unfolds `ContMDiffMap.fst p` to `p.1` and `ContMDiffMap.snd p` to `p.2`.
  contMDiff_toFun := ContMDiff.tmul_section (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    ((s.pullback (ContMDiffMap.fst : C^n⟮I.prod J, M × N; I, M⟯)).contMDiff.congr fun p ↦ by
      erw [pullback_apply]; rfl)
    ((t.pullback (ContMDiffMap.snd : C^n⟮I.prod J, M × N; J, N⟯)).contMDiff.congr fun p ↦ by
      erw [pullback_apply]; rfl)

/-- The external tensor product of sections is $`(x, y) \mapsto s x \otimes t y`. -/
@[simp]
theorem externalTensor_apply (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯) (p : M × N) :
    s.externalTensor t p = (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) :=
  (rfl)

/-- *Scalar functions pass through the external tensor product of sections.* For $`C^n` functions
{lean}`f` on {lean}`M` and {lean}`g` on {lean}`N`, $`(f s) \otimes (g t)` is the product
$`(x, y) \mapsto f(x) \cdot g(y)` times $`s \otimes t`. -/
theorem smul_externalTensor_smul (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (g : C^n⟮J, N; 𝕜⟯)
    (t : Cₛ^n⟮J; G, W⟯) :
    (f • s).externalTensor (g • t) =
      (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) • s.externalTensor t :=
  ContMDiffSection.ext fun p ↦ by
    simp only [ContMDiffSection.smul_apply, externalTensor_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, ContMDiffMap.comp_apply]
    exact TensorProduct.smul_tmul_smul _ _ _ _

/-- The external tensor product of sections is supported in the product of the supports. -/
theorem tsupport_externalTensor_subset (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯) :
    (s.externalTensor t).tsupport ⊆ s.tsupport ×ˢ t.tsupport := by
  rw [tsupport_def, tsupport_def, tsupport_def, ← closure_prod_eq]
  refine closure_mono fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  rw [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ hp ?_, fun h ↦ hp ?_⟩
  · rw [externalTensor_apply, h]
    exact TensorProduct.zero_tmul _ _
  · rw [externalTensor_apply, h]
    exact TensorProduct.tmul_zero _ _

/-- For $`C^n` sections {lean}`s` of {lean}`V` and {lean}`t` of {lean}`W`, the section
$`q \mapsto s(q_1) \otimes t(q_2)` of $`V \boxtimes W` is $`C^n` as a map into the total space: the
total-space form of {name}`ContMDiffSection.externalTensor`. -/
theorem _root_.TauCeti.ExternalTensor.contMDiff_totalSpace_tmul {s : Π x : M, V x}
    {t : Π y : N, W y} (hs : CMDiff n (T% s)) (ht : CMDiff n (T% t)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G)) n
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q
        (s q.1 ⊗ₜ[𝕜] t q.2)) := by
  simpa using (externalTensor ⟨s, hs⟩ ⟨t, ht⟩).contMDiff

/-- For a section {lean}`s` of {lean}`V` differentiable at {lean}`p.1` and a section {lean}`t` of
{lean}`W` differentiable at {lean}`p.2`, the section $`q \mapsto s(q_1) \otimes t(q_2)` of
$`V \boxtimes W` is differentiable at {lean}`p`. -/
theorem _root_.TauCeti.ExternalTensor.mdifferentiableAt_totalSpace_tmul {s : Π x : M, V x}
    {t : Π y : N, W y} {p : M × N} (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) :
    MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q
        (s q.1 ⊗ₜ[𝕜] t q.2)) p :=
  -- The factors `q ↦ s q.1` and `q ↦ t q.2` are sections of the pullbacks of `V` and `W` along
  -- the projections, whose tensor product is `V ⊠ W`.
  MDifferentiableAt.tmul_section (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.fst
      (hs.comp p mdifferentiableAt_fst))
    (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt ContinuousMap.snd
      (ht.comp p mdifferentiableAt_snd))

end ContMDiffSection
