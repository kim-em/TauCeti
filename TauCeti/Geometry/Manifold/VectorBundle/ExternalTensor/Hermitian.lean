/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibre metric of an external tensor product

Let $`V \to M` and $`W \to N` be vector bundles over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`
whose fibres are finite-dimensional inner product spaces, for instance Hermitian vector bundles.
Each fibre $`V x \otimes_{\mathbb{k}} W y` of the external tensor product $`V \boxtimes W`
({name}`TauCeti.ExternalTensor` 𝕜 V W, that is $`\operatorname{ExternalTensor}(\mathbb{k}, V, W)`)
carries the tensor product inner product of Mathlib,

$`\langle v \otimes w, v' \otimes w' \rangle = \langle v, v' \rangle \cdot \langle w, w' \rangle`

({forward}`TauCeti.ExternalTensor.inner_tmul`), so $`\|v \otimes w\| = \|v\| \cdot \|w\|`
({forward}`TauCeti.ExternalTensor.norm_tmul`). This is the fibre metric of $`V \boxtimes W` used for
its $`L^2` sections, the space on which products of elliptic operators on the two factors act.

The fibres of $`V \boxtimes W` already carry their module topology, through which $`V \boxtimes W`
is a vector bundle. The norm installed here has this topology definitionally: the topology of the
tensor product norm is the module topology because the fibres are finite-dimensional, and the norm
structure is built with {name}`MetricSpace.replaceTopology`. So the normed fibres and the vector
bundle structure of $`V \boxtimes W` are compatible, and $`V \boxtimes W` is a vector bundle with
normed fibres in the sense used by the spaces of $`L^p` sections.

If the fibre norms of $`V` and $`W` are continuous on their total spaces
({name}`TauCeti.ContinuousFiberNorm`), so is the fibre norm of $`V \boxtimes W`
({forward}`TauCeti.ExternalTensor.instContinuousFiberNorm`). Over the base set of a product
trivialization, a vector of $`V \boxtimes W` is the combination of the pure tensors of frame vectors
of $`V` and $`W` with coefficients its coordinates
({name}`TauCeti.ExternalTensor.snd_eq_sum_smul_tmul`), so its squared norm is a finite sum of
products of these coordinates and of the inner products of frame vectors, which vary continuously.

## Main declarations

* {forward}`TauCeti.ExternalTensor.instNormedAddCommGroup`,
  {forward}`TauCeti.ExternalTensor.instInnerProductSpace`: the tensor product inner product on the
  fibres of $`V \boxtimes W`.
* {forward}`TauCeti.ExternalTensor.inner_tmul`, {forward}`TauCeti.ExternalTensor.norm_tmul`: its
  values on pure tensors.
* {forward}`TauCeti.ExternalTensor.mapL`, {forward}`TauCeti.ExternalTensor.mapIsometry`: the tensor
  product $`f \otimes g` of continuous linear maps, resp. linear isometries, between fibres, a map
  between fibres of external tensor products.
* {forward}`TauCeti.ExternalTensor.instContinuousFiberNorm`: continuity of the fibre norm of
  $`V \boxtimes W`.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §II.4 (the inner product of a tensor product of Hilbert spaces).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped TensorProduct InnerProductSpace ComplexConjugate

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [RCLike 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]

section Fibre

variable [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]

/-- The fibres of $`V \boxtimes W` carry the tensor product norm, with the module topology of the
fibres as its topology, definitionally. -/
instance instNormedAddCommGroup (p : M × N) :
    NormedAddCommGroup (ExternalTensor 𝕜 V W p) where
  toNorm := TensorProduct.instNormedAddCommGroup.toNorm
  toAddCommGroup := TensorProduct.addCommGroup
  toMetricSpace := (TensorProduct.instNormedAddCommGroup (𝕜 := 𝕜)
    (E := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (F := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)).toMetricSpace.replaceTopology <| by
      -- The topology of the tensor product norm is the module topology of the fibre, since the
      -- fibre is finite-dimensional. Install it in place of the module topology of the fibre.
      let _ : TopologicalSpace (ExternalTensor 𝕜 V W p) :=
        (TensorProduct.instNormedAddCommGroup (𝕜 := 𝕜)
          (E := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
          (F := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)).toUniformSpace.toTopologicalSpace
      have : FiniteDimensional 𝕜 (((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p) :=
        inferInstanceAs (FiniteDimensional 𝕜 (V p.1))
      have : FiniteDimensional 𝕜 (((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) :=
        inferInstanceAs (FiniteDimensional 𝕜 (W p.2))
      exact (isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜)
        (E := ExternalTensor 𝕜 V W p)).eq_moduleTopology'.symm
  dist_eq := TensorProduct.instNormedAddCommGroup.dist_eq

/-- The fibres of $`V \boxtimes W` carry the tensor product inner product
$`\langle v \otimes w, v' \otimes w' \rangle = \langle v, v' \rangle \cdot \langle w, w' \rangle`.
-/
instance instInnerProductSpace (p : M × N) :
    InnerProductSpace 𝕜 (ExternalTensor 𝕜 V W p) :=
  let I := TensorProduct.instInnerProductSpace (𝕜 := 𝕜)
    (E := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (F := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)
  { toModule := TensorProduct.leftModule
    toInner := TensorProduct.instInner
    norm_smul_le := I.norm_smul_le
    norm_sq_eq_re_inner := I.norm_sq_eq_re_inner
    conj_inner_symm := I.conj_inner_symm
    add_left := I.add_left
    smul_left := I.smul_left }

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)] in
/-- The inner product of pure tensors in a fibre of $`V \boxtimes W` is the product of the inner
products of their factors. -/
@[simp]
theorem inner_tmul {p : M × N} (v v' : V p.1) (w w' : W p.2) :
    ⟪(v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p), v' ⊗ₜ[𝕜] w'⟫_𝕜 = ⟪v, v'⟫_𝕜 * ⟪w, w'⟫_𝕜 :=
  TensorProduct.inner_tmul ..

/-- The norm of a pure tensor in a fibre of $`V \boxtimes W` is the product of the norms of its
factors. -/
@[simp]
theorem norm_tmul {p : M × N} (v : V p.1) (w : W p.2) :
    ‖(v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p)‖ = ‖v‖ * ‖w‖ :=
  TensorProduct.norm_tmul ..

variable {V₀ W₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [NormedAddCommGroup W₀]
  [InnerProductSpace 𝕜 W₀]

/-- The fibrewise tensor product $`\Phi x \otimes \Psi y` of two families of linear isometries onto
the fibres of {lean}`V` and {lean}`W`, a family of linear isometries onto the fibres of
$`V \boxtimes W`. For orthonormal frames of {lean}`V` and {lean}`W`, it is the orthonormal frame of
$`V \boxtimes W` made of the pure tensors of frame vectors. Its maps are those of
{name}`TensorProduct.congrIsometry`, whose target carries Mathlib's tensor product norm structure
rather than the one of the fibres of $`V \boxtimes W`. -/
def tensorFrame (Φ : ∀ x, V₀ ≃ₗᵢ[𝕜] V x) (Ψ : ∀ y, W₀ ≃ₗᵢ[𝕜] W y) (p : M × N) :
    V₀ ⊗[𝕜] W₀ ≃ₗᵢ[𝕜] ExternalTensor 𝕜 V W p :=
  { TensorProduct.congr (Φ p.1).toLinearEquiv (Ψ p.2).toLinearEquiv with
    norm_map' := (TensorProduct.congrIsometry (Φ p.1) (Ψ p.2)).norm_map }

/-- The tensor product of two isometric frames sends $`v \otimes w` to $`\Phi x v \otimes \Psi y w`.
-/
@[simp]
theorem tensorFrame_tmul (Φ : ∀ x, V₀ ≃ₗᵢ[𝕜] V x) (Ψ : ∀ y, W₀ ≃ₗᵢ[𝕜] W y) (p : M × N) (v : V₀)
    (w : W₀) : tensorFrame Φ Ψ p (v ⊗ₜ[𝕜] w) = (Φ p.1 v ⊗ₜ[𝕜] Ψ p.2 w : ExternalTensor 𝕜 V W p) :=
  TensorProduct.congr_tmul ..

/-- The inverse of the tensor product of two isometric frames sends $`v \otimes w` to
$`\Phi(x)^{-1}(v) \otimes \Psi(y)^{-1}(w)`. -/
@[simp]
theorem tensorFrame_symm_tmul (Φ : ∀ x, V₀ ≃ₗᵢ[𝕜] V x) (Ψ : ∀ y, W₀ ≃ₗᵢ[𝕜] W y) (p : M × N)
    (v : V p.1) (w : W p.2) :
    (tensorFrame Φ Ψ p).symm (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (Φ p.1).symm v ⊗ₜ[𝕜] (Ψ p.2).symm w :=
  TensorProduct.congr_symm_tmul ..

variable {M' N' : Type*} [TopologicalSpace M'] [TopologicalSpace N']
  {V' : M' → Type*} [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace 𝕜 (V' x)]
  [∀ x, FiniteDimensional 𝕜 (V' x)]
  {W' : N' → Type*} [∀ y, NormedAddCommGroup (W' y)] [∀ y, InnerProductSpace 𝕜 (W' y)]
  [∀ y, FiniteDimensional 𝕜 (W' y)]

/-- The tensor product $`f \otimes g` of continuous linear maps $`f : V x \to V' x'` and
$`g : W y \to W' y'` between fibres, a continuous linear map from the fibre of $`V \boxtimes W` over
$`(x, y)` to the fibre of $`V' \boxtimes W'` over $`(x', y')`. It is continuous because the fibres
of external tensor products carry their module topology. -/
def mapL {p : M × N} {q : M' × N'} (f : V p.1 →L[𝕜] V' q.1) (g : W p.2 →L[𝕜] W' q.2) :
    ExternalTensor 𝕜 V W p →L[𝕜] ExternalTensor 𝕜 V' W' q where
  toLinearMap := TensorProduct.map (f : V p.1 →ₗ[𝕜] V' q.1) (g : W p.2 →ₗ[𝕜] W' q.2)
  cont := IsModuleTopology.continuous_of_linearMap _

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]
  [∀ x, FiniteDimensional 𝕜 (V' x)] [∀ y, FiniteDimensional 𝕜 (W' y)] in
/-- As a linear map, $`f \otimes g` is {name}`TensorProduct.map` of the underlying linear maps. -/
theorem mapL_apply {p : M × N} {q : M' × N'} (f : V p.1 →L[𝕜] V' q.1) (g : W p.2 →L[𝕜] W' q.2)
    (z : ExternalTensor 𝕜 V W p) :
    mapL f g z = (TensorProduct.map (f : V p.1 →ₗ[𝕜] V' q.1) (g : W p.2 →ₗ[𝕜] W' q.2) z :
      ExternalTensor 𝕜 V' W' q) :=
  (rfl)

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]
  [∀ x, FiniteDimensional 𝕜 (V' x)] [∀ y, FiniteDimensional 𝕜 (W' y)] in
/-- $`f \otimes g` maps $`v \otimes w` to $`f v \otimes g w`. -/
@[simp]
theorem mapL_tmul {p : M × N} {q : M' × N'} (f : V p.1 →L[𝕜] V' q.1) (g : W p.2 →L[𝕜] W' q.2)
    (v : V p.1) (w : W p.2) :
    mapL f g (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = (f v ⊗ₜ[𝕜] g w : ExternalTensor 𝕜 V' W' q) :=
  TensorProduct.map_tmul ..

/-- The tensor product $`f \otimes g` of linear isometries $`f : V x \to V' x'` and
$`g : W y \to W' y'` between fibres, a linear isometry between the fibres of $`V \boxtimes W` and
$`V' \boxtimes W'` for their tensor product metrics. -/
def mapIsometry {p : M × N} {q : M' × N'} (f : V p.1 →ₗᵢ[𝕜] V' q.1) (g : W p.2 →ₗᵢ[𝕜] W' q.2) :
    ExternalTensor 𝕜 V W p →ₗᵢ[𝕜] ExternalTensor 𝕜 V' W' q :=
  { TensorProduct.map f.toLinearMap g.toLinearMap with
    norm_map' := TensorProduct.norm_map f g }

/-- As a linear map, $`f \otimes g` is {name}`TensorProduct.map` of the underlying linear maps. -/
theorem mapIsometry_apply {p : M × N} {q : M' × N'} (f : V p.1 →ₗᵢ[𝕜] V' q.1)
    (g : W p.2 →ₗᵢ[𝕜] W' q.2) (z : ExternalTensor 𝕜 V W p) :
    mapIsometry f g z = (TensorProduct.map f.toLinearMap g.toLinearMap z :
      ExternalTensor 𝕜 V' W' q) :=
  (rfl)

/-- $`f \otimes g` maps $`v \otimes w` to $`f v \otimes g w`. -/
@[simp]
theorem mapIsometry_tmul {p : M × N} {q : M' × N'} (f : V p.1 →ₗᵢ[𝕜] V' q.1)
    (g : W p.2 →ₗᵢ[𝕜] W' q.2) (v : V p.1) (w : W p.2) :
    mapIsometry f g (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (f v ⊗ₜ[𝕜] g w : ExternalTensor 𝕜 V' W' q) :=
  TensorProduct.map_tmul ..

/-- As a continuous linear map, the tensor product of two linear isometries is their tensor
product as continuous linear maps. -/
@[simp]
theorem toContinuousLinearMap_mapIsometry {p : M × N} {q : M' × N'} (f : V p.1 →ₗᵢ[𝕜] V' q.1)
    (g : W p.2 →ₗᵢ[𝕜] W' q.2) :
    (mapIsometry f g).toContinuousLinearMap =
      mapL f.toContinuousLinearMap g.toContinuousLinearMap :=
  ContinuousLinearMap.coe_injective (TensorProduct.ext' fun _ _ ↦ rfl)

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)] in
/-- *Tensor products of maps between equal fibres.* For linear maps {lean}`f` and {lean}`f'` into
$`V(x)` from the fibres over two equal points {lean}`p.1 = p'.1`, which agree on vectors that are
equal up to the equality of the points, and likewise {lean}`g` and {lean}`g'` into $`W(y)`, the
tensor products $`f \otimes g` and $`f' \otimes g'` agree on tensors that are equal up to the
equality $`p = p'`. -/
theorem map_eq_map_of_heq {p p' q : M × N} (hp : p = p') {f : V p.1 →ₗ[𝕜] V q.1}
    {f' : V p'.1 →ₗ[𝕜] V q.1} {g : W p.2 →ₗ[𝕜] W q.2} {g' : W p'.2 →ₗ[𝕜] W q.2}
    (hf : ∀ v v', HEq v v' → f v = f' v') (hg : ∀ w w', HEq w w' → g w = g' w')
    {z : ExternalTensor 𝕜 V W p} {z' : ExternalTensor 𝕜 V W p'} (hz : HEq z z') :
    (TensorProduct.map f g z : ExternalTensor 𝕜 V W q) = TensorProduct.map f' g' z' := by
  subst hp
  obtain rfl : f = f' := LinearMap.ext fun v ↦ hf v v HEq.rfl
  obtain rfl : g = g' := LinearMap.ext fun w ↦ hg w w HEq.rfl
  rw [eq_of_heq hz]

end Fibre

section Continuity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]

variable [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]
  [ContinuousFiberNorm F V] [ContinuousFiberNorm G W]

/-- *Continuity of the fibre metric.* If the fibre norms of {lean}`V` and {lean}`W` are continuous
on their total spaces, so is the fibre norm of $`V \boxtimes W`. -/
instance instContinuousFiberNorm :
    ContinuousFiberNorm (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) := by
  refine ⟨continuous_iff_continuousAt.2 fun z₀ ↦ ?_⟩
  let t := trivializationAt F V z₀.proj.1
  let t' := trivializationAt G W z₀.proj.2
  let e := t.externalTensor 𝕜 t'
  let b := Module.finBasis 𝕜 F
  let c := Module.finBasis 𝕜 G
  -- The coordinates of `z` and the inner products of the frame vectors of `t` and `t'`.
  let a (z : TotalSpace (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W))
      (k : Fin (Module.finrank 𝕜 F) × Fin (Module.finrank 𝕜 G)) :=
    (ProjectiveTensor.basis b c).repr (e z).2 k
  let g (z : TotalSpace (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W))
      (k l : Fin (Module.finrank 𝕜 F) × Fin (Module.finrank 𝕜 G)) :=
    ⟪t.symmL 𝕜 z.proj.1 (b k.1), t.symmL 𝕜 z.proj.1 (b l.1)⟫_𝕜 *
      ⟪t'.symmL 𝕜 z.proj.2 (c k.2), t'.symmL 𝕜 z.proj.2 (c l.2)⟫_𝕜
  have hsrc : e.source ∈ 𝓝 z₀ := e.open_source.mem_nhds <| e.mem_source.2 <| by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨mem_baseSet_trivializationAt F V _, mem_baseSet_trivializationAt G W _⟩
  have hbase {z} (hz : z ∈ e.source) : z.proj ∈ t.baseSet ×ˢ t'.baseSet := by
    rwa [e.mem_source, Trivialization.baseSet_externalTensor] at hz
  -- On the source of `e`, the squared norm is a finite sum of continuous functions.
  have heq : ∀ z ∈ e.source,
      ‖z.snd‖ = √(RCLike.re (∑ k, ∑ l, conj (a z k) * a z l * g z k l)) := fun z hz ↦ by
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), snd_eq_sum_smul_tmul t t' b c (hbase hz), sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, inner_tmul, a, g, e,
      t.symmL_apply (R := 𝕜) (hbase hz).1, t'.symmL_apply (R := 𝕜) (hbase hz).2]
    -- Each summand is a rearrangement of the same product.
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hp := FiberBundle.continuous_proj (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)
  have h₁ (v : F) := (t.continuousOn_mk_symmL (𝕜 := 𝕜) v).comp
    (continuous_fst.comp hp).continuousOn fun z hz ↦ (hbase hz).1
  have h₂ (w : G) := (t'.continuousOn_mk_symmL (𝕜 := 𝕜) w).comp
    (continuous_snd.comp hp).continuousOn fun z hz ↦ (hbase hz).2
  have ha (k) : ContinuousOn (fun z ↦ a z k) e.source :=
    ((LinearMap.continuous_of_finiteDimensional
      ((ProjectiveTensor.basis b c).coord k)).comp_continuousOn
        (continuous_snd.comp_continuousOn e.continuousOn)).congr fun z _ ↦
        ((ProjectiveTensor.basis b c).coord_apply k _).symm
  have hg (k l) : ContinuousOn (fun z ↦ g z k l) e.source :=
    ((h₁ _).inner_bundle_of_continuousFiberNorm (h₁ _)).mul
      ((h₂ _).inner_bundle_of_continuousFiberNorm (h₂ _))
  have hcont : ContinuousOn
      (fun z ↦ √(RCLike.re (∑ k, ∑ l, conj (a z k) * a z l * g z k l))) e.source :=
    (RCLike.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun k _ ↦
      continuousOn_finsetSum _ fun l _ ↦
        (((RCLike.continuous_conj.comp_continuousOn (ha k)).mul (ha l)).mul (hg k l)))).sqrt
  exact ((hcont.continuousAt hsrc).congr (eventually_of_mem hsrc fun z hz ↦ (heq z hz).symm))

end Continuity

end TauCeti.ExternalTensor
