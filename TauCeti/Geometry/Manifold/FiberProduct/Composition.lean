/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Identity
public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Graph
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites over transverse fibre products

Let $`f : L_1 \to M_1 \times M_2` and $`g : L_2 \to M_2 \times M_3` be smooth maps, viewed as
correspondences $`M_1 \rightsquigarrow M_2` and $`M_2 \rightsquigarrow M_3`. Their relational
composite is parametrized by the fibre product

$`L_1 \times_{M_2} L_2 = \{(x, y) \mid (f(x))_2 = (g(y))_1\}`

through the map $`(x, y) \mapsto ((f(x))_1, (g(y))_2)` into $`M_1 \times M_3`. When
$`x \mapsto (f(x))_2` and $`y \mapsto (g(y))_1` are transverse, the fibre product carries the
manifold structure {name}`TauCeti.transverseFiberProductChartedSpace`, and the composite is smooth
on it.

The composite need not be an immersion. Its differential at $`(x, y)` sends a tangent pair
$`(u, w)` to $`((df(u))_1, (dg(w))_2)`, so it is injective exactly when there is no *excess*: the
only matching pair $`(u, w)` with $`(df(u))_1 = 0` and $`(dg(w))_2 = 0` is zero.
When $`f` and $`g` have injective differentials, the excess at $`(x, y)` is the space of vectors
$`v \in T M_2` with $`(0, v)` tangent to $`f` and $`(v, 0)` tangent to $`g`.

Every correspondence composes transversally with the graph $`y \mapsto (y, \psi y)` of a map
$`\psi : M_2 \to M_3`, since the first coordinate of the graph is the identity of $`M_2`. In
particular the graphs of maps $`\varphi : M_1 \to M_2` and $`\psi` compose transversally. Their
fibre product consists of the pairs $`(x, \varphi x)`, so the composite is the graph of
$`\psi \circ \varphi` read through the projection of the fibre product onto $`M_1`. For smooth
$`\varphi` and $`\psi` it has no excess, and it is a smooth embedding of the transverse fibre
product onto the graph of $`\psi \circ \varphi`.

## Main results

* {forward}`TauCeti.contMDiff_relComp_transverseFiberProduct`: the composite is smooth on the
  transverse fibre product.
* {forward}`TauCeti.injective_mfderiv_relComp_transverseFiberProduct_iff`: the composite has
  injective differential exactly where the composition has no excess.
* {forward}`TauCeti.injective_mfderiv_relComp_transverseFiberProduct_iff_of_injective`: for maps
  with injective differentials, the excess is measured by vectors of $`T M_2`.
* {forward}`TauCeti.graphTransverseFiberProductChartedSpace`: the atlas on the transverse fibre
  product of two graphs.
* {forward}`TauCeti.relComp_graph_eq_comp_fst`, {forward}`TauCeti.range_relComp_graph`: the
  composite of the graphs of $`\varphi` and $`\psi` is the graph of $`\psi \circ \varphi`.
* {forward}`TauCeti.isSmoothEmbedding_relComp_graph_transverseFiberProduct`: on the transverse fibre
  product, the composite of the graphs of smooth maps is a smooth embedding.

## References

* A. Weinstein, _Symplectic categories_, Portugaliae Mathematica 67 (2010), 261–278.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

variable {EL₁ HL₁ L₁ EL₂ HL₂ L₂ : Type*}
  [NormedAddCommGroup EL₁] [NormedSpace ℝ EL₁] [FiniteDimensional ℝ EL₁] [TopologicalSpace HL₁]
  {K₁ : ModelWithCorners ℝ EL₁ HL₁} [K₁.Boundaryless] [TopologicalSpace L₁]
  [ChartedSpace HL₁ L₁] [IsManifold K₁ ∞ L₁]
  [NormedAddCommGroup EL₂] [NormedSpace ℝ EL₂] [FiniteDimensional ℝ EL₂] [TopologicalSpace HL₂]
  {K₂ : ModelWithCorners ℝ EL₂ HL₂} [K₂.Boundaryless] [TopologicalSpace L₂]
  [ChartedSpace HL₂ L₂] [IsManifold K₂ ∞ L₂]
  {f : L₁ → M₁ × M₂} {g : L₂ → M₂ × M₃}

/-- The model of the transverse fibre product `L₁ ×_{M₂} L₂`, of dimension
`dim L₁ + dim L₂ - dim M₂`. -/
local notation "KF" => 𝓘(ℝ, Fin (finrank ℝ EL₁ + finrank ℝ EL₂ - finrank ℝ E₂) → ℝ)

variable (hf : ContMDiff K₁ (I₁.prod I₂) ∞ f) (hg : ContMDiff K₂ (I₂.prod I₃) ∞ g)
  (htrans : ∀ p : L₁ × L₂, (f p.1).2 = (g p.2).1 →
    (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
      (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
        (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤)

include hf hg htrans

/-- The composite $`(x, y) \mapsto ((f(x))_1, (g(y))_2)` is smooth on the transverse fibre product
$`L_1 \times_{M_2} L_2`. -/
theorem contMDiff_relComp_transverseFiberProduct :
    letI := transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
    ContMDiff KF (I₁.prod I₃) ∞
      (fun p : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1} ↦ ((f p.val.1).1, (g p.val.2).2)) := by
  let := transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
  have hval := (isSmoothEmbedding_coe_transverseFiberProduct (by simp) hf.snd hg.fst
    htrans).contMDiff
  exact (hf.comp hval.fst).fst.prodMk (hg.comp hval.snd).snd

/-- *The excess of a transverse composition.* The differential at $`p = (x, y)` of the composite
$`(x, y) \mapsto ((f(x))_1, (g(y))_2)` on the transverse fibre product is injective exactly when the
composition has no excess at {lean}`p`: every tangent pair $`(u, w)` with $`(df(u))_2 = (dg(w))_1`,
$`(df(u))_1 = 0` and $`(dg(w))_2 = 0` is zero. No Lagrangian condition is needed. -/
theorem injective_mfderiv_relComp_transverseFiberProduct_iff
    (p : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1}) :
    letI := transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
    Function.Injective (mfderiv KF (I₁.prod I₃)
      (fun p : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1} ↦ ((f p.val.1).1, (g p.val.2).2)) p) ↔
      ∀ u w, (mfderiv K₁ (I₁.prod I₂) f p.val.1 u).2 = (mfderiv K₂ (I₂.prod I₃) g p.val.2 w).1 →
        (mfderiv K₁ (I₁.prod I₂) f p.val.1 u).1 = 0 → (mfderiv K₂ (I₂.prod I₃) g p.val.2 w).2 = 0 →
          u = 0 ∧ w = 0 := by
  let := transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
  have hval := ((isSmoothEmbedding_coe_transverseFiberProduct (by simp) hf.snd hg.fst
    htrans).contMDiff p).mdifferentiableAt (by simp)
  have hf' := hf.mdifferentiable (by simp) p.val.1
  have hg' := hg.mdifferentiable (by simp) p.val.2
  -- The differential of the composite reads off the outer components of `df` and `dg`.
  have hd := hf'.mfderiv_prodMk_fst_snd_comp_apply
    (a := fun q : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1} ↦ q.val.1) (b := fun q ↦ q.val.2) hg'
    hval.fst hval.snd
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj u w hfg hu hw
    obtain ⟨ξ, rfl, rfl⟩ := exists_mfderiv_eq_of_transverseFiberProduct (by simp) hf.snd hg.fst
      htrans p u w (by rwa [hf'.mfderiv_snd_apply, hg'.mfderiv_fst_apply])
    rw [hinj ξ (by rw [hd, hu, hw]; exact Prod.mk_zero_zero), map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · intro hexc ξ hξ0
    rw [hd] at hξ0
    obtain ⟨h₁, h₂⟩ := hexc _ _
      (hf'.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct_comp (a := fun q ↦ q.val.1)
        (b := fun q ↦ q.val.2) hg' hval.fst hval.snd (fun q ↦ q.property) ξ)
      (congrArg Prod.fst hξ0) (congrArg Prod.snd hξ0)
    exact eq_zero_of_mfderiv_transverseFiberProduct (by simp) hf.snd hg.fst htrans p ξ h₁ h₂

/-- *The excess of a transverse composition of immersions.* If {lean}`f` and {lean}`g` have
injective differentials at $`x` and $`y`, the composite $`(x, y) \mapsto ((f(x))_1, (g(y))_2)` on
the transverse fibre product has injective differential at $`(x, y)` exactly when no nonzero
$`v \in T M_2` has $`(0, v)` tangent to {lean}`f` and $`(v, 0)` tangent to {lean}`g`. -/
theorem injective_mfderiv_relComp_transverseFiberProduct_iff_of_injective
    (p : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1})
    (hfi : Function.Injective (mfderiv K₁ (I₁.prod I₂) f p.val.1))
    (hgi : Function.Injective (mfderiv K₂ (I₂.prod I₃) g p.val.2)) :
    letI := transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
    Function.Injective (mfderiv KF (I₁.prod I₃)
      (fun p : {p : L₁ × L₂ // (f p.1).2 = (g p.2).1} ↦ ((f p.val.1).1, (g p.val.2).2)) p) ↔
      ∀ u w, (mfderiv K₁ (I₁.prod I₂) f p.val.1 u).1 = 0 →
        (mfderiv K₂ (I₂.prod I₃) g p.val.2 w).2 = 0 →
        (mfderiv K₁ (I₁.prod I₂) f p.val.1 u).2 = (mfderiv K₂ (I₂.prod I₃) g p.val.2 w).1 →
          (mfderiv K₁ (I₁.prod I₂) f p.val.1 u).2 = 0 := by
  rw [injective_mfderiv_relComp_transverseFiberProduct_iff hf hg htrans]
  refine forall₂_congr fun u w ↦ ⟨fun h hu hw hfg ↦ ?_, fun h hfg hu hw ↦ ?_⟩
  · rw [(h hfg hu hw).1, map_zero]
    exact Prod.snd_zero
  · have hu0 : mfderiv K₁ (I₁.prod I₂) f p.val.1 u = 0 := Prod.ext hu (h hu hw hfg)
    have hw0 : mfderiv K₂ (I₂.prod I₃) g p.val.2 w = 0 := Prod.ext (hfg ▸ h hu hw hfg) hw
    exact ⟨(injective_iff_map_eq_zero _).1 hfi u hu0, (injective_iff_map_eq_zero _).1 hgi w hw0⟩

end TauCeti

/-! ### Composites of graphs -/

namespace TauCeti

open Topology

section Set

variable {M₁ M₂ M₃ : Type*} {φ : M₁ → M₂} {ψ : M₂ → M₃}

/-- The composite $`(x, y) \mapsto (x, \psi y)` of the graphs of {lean}`φ` and {lean}`ψ`, on their
fibre product {lean}`{(x, y) | φ x = y}`, is the graph of $`\psi \circ \varphi` composed with the
projection to {lean}`M₁`. -/
theorem relComp_graph_eq_comp_fst :
    (fun p : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} ↦
        ((p.val.1, φ p.val.1).1, (p.val.2, ψ p.val.2).2)) =
      (fun x ↦ (x, ψ (φ x))) ∘ fun p ↦ p.val.1 := by
  ext p
  · rfl
  · simpa using congrArg ψ p.property.symm

/-- *The composite of two graphs is the graph of the composite.* The relational composite of the
graphs of $`\varphi : M_1 \to M_2` and $`\psi : M_2 \to M_3` is the graph of $`\psi \circ \varphi`.
-/
theorem range_relComp_graph :
    Set.range (fun p : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} ↦
        ((p.val.1, φ p.val.1).1, (p.val.2, ψ p.val.2).2)) =
      Set.range fun x ↦ (x, ψ (φ x)) := by
  rw [relComp_graph_eq_comp_fst, Set.range_comp]
  -- Every `x` is the first coordinate of the point `(x, φ x)` of the fibre product.
  have hfst : Set.range (fun p : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} ↦ p.val.1) =
      Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨⟨(x, φ x), rfl⟩, rfl⟩
  rw [hfst, Set.image_univ]

variable [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃]

/-- For continuous {lean}`φ` and {lean}`ψ`, the composite $`(x, y) \mapsto (x, \psi y)` of their
graphs is a topological embedding of their fibre product, with continuous left inverse
$`(x, z) \mapsto (x, \varphi x)`. -/
theorem isEmbedding_relComp_graph (hφ : Continuous φ) (hψ : Continuous ψ) :
    IsEmbedding (fun p : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} ↦
      ((p.val.1, φ p.val.1).1, (p.val.2, ψ p.val.2).2)) :=
  Function.LeftInverse.isEmbedding
    (f := fun q : M₁ × M₃ ↦
      (⟨(q.1, φ q.1), rfl⟩ : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1}))
    (fun p ↦ Subtype.ext (Prod.ext rfl (by simpa using p.property)))
    ((continuous_fst.prodMk (hφ.comp continuous_fst)).subtype_mk _)
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (hψ.comp (continuous_snd.comp continuous_subtypeVal)))

end Set

variable {E₁ H₁ M₁ E₂ H₂ M₂ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {φ : M₁ → M₂} {ψ : M₂ → M₃}

variable [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [IsManifold I₁ ∞ M₁]
  [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [IsManifold I₂ ∞ M₂]

/-- The model of the transverse fibre product of the graphs of `φ : M₁ → M₂` and `ψ : M₂ → M₃`,
of dimension `dim M₁ + dim M₂ - dim M₂`. -/
local notation "KG" => 𝓘(ℝ, Fin (finrank ℝ E₁ + finrank ℝ E₂ - finrank ℝ E₂) → ℝ)

/-- The chosen atlas on the transverse fibre product {lean}`{(x, y) | φ x = y}` of the graphs of a
smooth map $`\varphi : M_1 \to M_2` and a map $`\psi : M_2 \to M_3`. Every pair of points is
transverse, because the first coordinate of the graph of {lean}`ψ` is the identity of {lean}`M₂`
({name}`TauCeti.transverse_id_right`). It is not a global instance. -/
@[expose, instance_reducible]
noncomputable def graphTransverseFiberProductChartedSpace (hφ : ContMDiff I₁ I₂ ∞ φ)
    (ψ : M₂ → M₃) :
    ChartedSpace (Fin (finrank ℝ E₁ + finrank ℝ E₂ - finrank ℝ E₂) → ℝ)
      {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} :=
  transverseFiberProductChartedSpace (f := fun x ↦ (x, φ x).2) (g := fun y ↦ (y, ψ y).1)
    (by simp) hφ contMDiff_id fun p _ ↦ transverse_id_right (fun x ↦ (x, φ x).2) p

/-- The transverse fibre product of the graphs of {lean}`φ` and {lean}`ψ`, with its chosen atlas
{name}`TauCeti.graphTransverseFiberProductChartedSpace`, is a smooth manifold. -/
theorem isManifold_graphTransverseFiberProduct (hφ : ContMDiff I₁ I₂ ∞ φ) (ψ : M₂ → M₃) :
    letI := graphTransverseFiberProductChartedSpace hφ ψ
    IsManifold KG ∞ {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} :=
  isManifold_transverseFiberProduct (by simp) hφ contMDiff_id fun p _ ↦
    transverse_id_right (fun x ↦ (x, φ x).2) p

variable {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃} [I₃.Boundaryless]
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]

/-- *The transverse composite of graphs.* For a smooth map $`\varphi : M_1 \to M_2` and a smooth map
$`\psi : M_2 \to M_3` into a finite-dimensional boundaryless manifold, the composite
$`(x, y) \mapsto (x, \psi y)` of their graphs is a smooth embedding of the transverse fibre product
of the graphs ({name}`TauCeti.graphTransverseFiberProductChartedSpace`). Its image is the graph of
$`\psi \circ \varphi` ({name}`TauCeti.range_relComp_graph`). -/
theorem isSmoothEmbedding_relComp_graph_transverseFiberProduct (hφ : ContMDiff I₁ I₂ ∞ φ)
    (hψ : ContMDiff I₂ I₃ ∞ ψ) :
    letI := graphTransverseFiberProductChartedSpace hφ ψ
    Manifold.IsSmoothEmbedding KG (I₁.prod I₃) ∞
      (fun p : {p : M₁ × M₂ // (p.1, φ p.1).2 = (p.2, ψ p.2).1} ↦
        ((p.val.1, φ p.val.1).1, (p.val.2, ψ p.val.2).2)) := by
  have hf : ContMDiff I₁ (I₁.prod I₂) ∞ fun x ↦ (x, φ x) := contMDiff_id.prodMk hφ
  have hg : ContMDiff I₂ (I₂.prod I₃) ∞ fun y ↦ (y, ψ y) := contMDiff_id.prodMk hψ
  have htrans : ∀ p : M₁ × M₂, (p.1, φ p.1).2 = (p.2, ψ p.2).1 → _ :=
    fun p _ ↦ transverse_id_right (I := I₁) (J := I₂) (fun x ↦ (x, φ x).2) p
  let := graphTransverseFiberProductChartedSpace hφ ψ
  have := isManifold_graphTransverseFiberProduct hφ ψ
  -- The composition lemmas build the atlas from `hf.snd`, `hg.fst` and `htrans`; it is
  -- `graphTransverseFiberProductChartedSpace hφ ψ` by unfolding and proof irrelevance.
  refine ⟨(contMDiff_relComp_transverseFiberProduct hf hg htrans).isImmersion_of_injective_mfderiv
      (by simp) fun p ↦ (injective_mfderiv_relComp_transverseFiberProduct_iff hf hg htrans p).2
        fun u w huw hu _ ↦ ?_, isEmbedding_relComp_graph hφ.continuous hψ.continuous⟩
  -- There is no excess: the first coordinates of the differentials of the graphs are the identity,
  -- so `u = 0`, and then `w = dφ u = 0`.
  rw [Manifold.mfderiv_graph_fst_apply (hφ.mdifferentiableAt (by simp))] at hu
  rw [Manifold.mfderiv_graph_snd_apply, Manifold.mfderiv_graph_fst_apply
    (hψ.mdifferentiableAt (by simp))] at huw
  -- `hu` and the goal compare tangent vectors with the zero of the model space, which is the zero
  -- of each tangent space by definition.
  have hu' : u = (0 : TangentSpace I₁ p.val.1) := hu
  refine ⟨hu', ?_⟩
  rw [← huw, hu', map_zero]
  rfl

end TauCeti
